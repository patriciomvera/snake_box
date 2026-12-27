import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s37950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 1062952878098710578) (lf 57349)) (node (lf 2080579601) (lf 810727101253779472) (lf 2080579601) (lf 2080579601)) (node (lf 16443154611) (lf 7084333437505344225310) (lf 16443154611) (lf 16443154611)) (node (lf 14564270233) (lf 8560081958509419560968) (lf 14564270233) (lf 14564270233))) (node (node (lf 40134926016521) (lf 3424599) (lf 1153055660864077932) (lf 40134926016521)) (node (lf 10920940892388331929608) (lf 900799095412162576) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 864795044787683500) (lf 7600896320263237877800) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 15638257863) (lf 936852085981970444) (lf 15638257863) (lf 15638257863))) (node (node (lf 81605370651179753903570950) (lf 878304192119652376) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103915728511117) (lf 6863008534118911098904) (lf 103915728511117) (lf 103915728511117)) (node (lf 565315) (lf 7379535394676855488558) (lf 565315) (lf 565315)) (node (lf 1144045712428351662) (lf 8781587009179482718228) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12013723795) (lf 864786790463569966) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622121) (lf 95662612267036) (lf 35737416622121) (lf 35737416622121)) (node (lf 12249124497688531386380) (lf 900825483691229248) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 25502318700) (lf 9002866883166711824422) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 1138823) (lf 3506485) (lf 1062963873886077008) (lf 1138823)) (node (lf 29140078370853) (lf 711647911062257680) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292339) (lf 9371765731446508404766) (lf 12819292339) (lf 12819292339)) (node (lf 876647) (lf 8560145008904202862600) (lf 876647) (lf 876647))) (node (node (lf 92919001325701) (lf 3408241) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447385737) (lf 900803493189877784) (lf 128104447385737) (lf 128104447385737)) (node (lf 69823350956063) (lf 6862972516317008347180) (lf 69823350956063) (lf 69823350956063)) (node (lf 128108474212521) (lf 6125057700878335901710) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113811198828687) (lf 98966985670684) (lf 113811198828687) (lf 113811198828687)) (node (lf 26941189349391) (lf 900803493458673688) (lf 26941189349391) (lf 26941189349391)) (node (lf 1630279) (lf 927837186387722286) (lf 1630279) (lf 1630279)) (node (lf 1990771) (lf 8560054952304818077732) (lf 1990771) (lf 1990771))) (node (node (lf 810731505810817156) (lf 1144014371850010678) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97318524526761) (lf 927841584031383580) (lf 97318524526761) (lf 97318524526761)) (node (lf 1712209) (lf 139646433132620) (lf 1712209) (lf 1712209)) (node (lf 17249059008) (lf 8707655929791062081578) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 8560226103384309628990) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 7084324422609508073488) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12282405017) (lf 6420241649148895789096) (lf 12282405017) (lf 12282405017)) (node (lf 1990851) (lf 8559928838321111941132) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3375485) (lf 9597722763) (lf 9597722763)) (node (lf 102815948431499) (lf 6346436649659320827928) (lf 102815948431499) (lf 102815948431499)) (node (lf 140200686117051) (lf 837764093791649836) (lf 140200686117051) (lf 140200686117051)) (node (lf 130857723322538) (lf 8781442890692871716878) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 5435957263) (lf 113254932701212) (lf 5435957263) (lf 5435957263)) (node (lf 91277957943850287122169870) (lf 864777994168942620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 99135754527527676485877768) (lf 900818887158333492) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 134706416615604) (lf 1098981674178215972) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10671546503) (lf 105558753960000) (lf 10671546503) (lf 10671546503)) (node (lf 63225610018867) (lf 109956800512028) (lf 63225610018867) (lf 63225610018867)) (node (lf 942163) (lf 7674476113383164837896) (lf 942163) (lf 942163)) (node (lf 3326217) (lf 1153051258388316202) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617368583) (lf 3440973) (lf 1153052359644790852) (lf 2617368583)) (node (lf 6715398561535624495238) (lf 810727102864588816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11585104751532957909018) (lf 6862999535715749363752) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15638241477) (lf 7674593209172499939340) (lf 15638241477) (lf 15638241477))) (node (node (lf 79174300680324) (lf 79169333723152) (lf 79174300680324) (lf 79174300680324)) (node (lf 59926672416805) (lf 7600833261072361553944) (lf 59926672416805) (lf 59926672416805)) (node (lf 7084410014100092207262) (lf 9371873825534146887724) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7449960527) (lf 1153051256509267982) (lf 7449960527) (lf 7449960527))) (node (node (lf 97316511015049) (lf 107212987596830) (lf 97316511015049) (lf 97316511015049)) (node (lf 131404458746027) (lf 1144006672784883740) (lf 131404458746027) (lf 131404458746027)) (node (lf 8560262142083443769540) (lf 9371810780636921724982) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1144050111280365750) (lf 8560054953404329705510) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1946378253) (lf 684626310076760080) (lf 1946378253) (lf 1946378253)) (node (lf 6863008549520194945170) (lf 7600815249972386922526) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777863) (lf 8781388844198808289288) (lf 1777863) (lf 1777863)) (node (lf 3408159) (lf 1153029268558086192) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 90119) (lf 3326251) (lf 882809993186279486) (lf 90119)) (node (lf 4362313753) (lf 900799095143366672) (lf 4362313753) (lf 4362313753)) (node (lf 12685058197) (lf 6715425577628246376478) (lf 12685058197) (lf 12685058197)) (node (lf 1007643) (lf 846774595607740424) (lf 1007643) (lf 1007643))) (node (node (lf 79791760605864921497911300) (lf 3391835) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 1143993478645645328) (lf 128104447402149) (lf 128104447402149)) (node (lf 103916332548268) (lf 864783492532666408) (lf 103916332548268) (lf 103916332548268)) (node (lf 16040911015) (lf 140750105968652) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365067) (lf 107212584878104) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304812884133) (lf 819738700702728216) (lf 130304812884133) (lf 130304812884133)) (node (lf 46734412161093) (lf 9371783754641110941742) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944145) (lf 1153051256911921172) (lf 7449944145) (lf 7449944145))) (node (node (lf 46731190509587) (lf 107214061338670) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719377) (lf 819754091852234780) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644900102929465414) (lf 927847081589702720) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 14093884496544365527102) (lf 8707800042780114944038) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597579) (lf 3424567) (lf 1062977068025610344) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 6420223621556246741008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292327) (lf 9371783745845017919518) (lf 12819292327) (lf 12819292327)) (node (lf 1892581) (lf 8781587002582412951560) (lf 1892581) (lf 1892581))) (node (node (lf 110511187435657) (lf 3506545) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637749897) (lf 1143997876691763224) (lf 15637749897) (lf 15637749897)) (node (lf 34638576082975) (lf 9371729710346070769708) (lf 34638576082975) (lf 34638576082975)) (node (lf 1049465172316979368) (lf 8781388847497343172622) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7600842271574581174410) (lf 100060054863900) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 61026184060967) (lf 927825091357147160) (lf 61026184060967) (lf 61026184060967)) (node (lf 15503794375) (lf 819754093328646196) (lf 15503794375) (lf 15503794375)) (node (lf 16443662515) (lf 7674638258362913259556) (lf 16443662515) (lf 16443662515))) (node (node (lf 98966046916740) (lf 107214866579514) (lf 98966046916740) (lf 98966046916740)) (node (lf 106114751783057) (lf 900822184887795740) (lf 106114751783057) (lf 106114751783057)) (node (lf 5436465225) (lf 114361826435152) (lf 5436465225) (lf 5436465225)) (node (lf 3219847) (lf 1044938479052324906) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 8781695118660283990078) (lf 10000343173)) (node (lf 30239724216359) (lf 774698306382430224) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953493673) (lf 7379472340983537303592) (lf 12953493673) (lf 12953493673)) (node (lf 7315726437) (lf 6493920523659648335884) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957921293) (lf 3473789) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633913991695816810658) (lf 6862945483724127797272) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 140200686117039) (lf 864785691555921964) (lf 140200686117039) (lf 140200686117039)) (node (lf 7315693613) (lf 1044938477173276686) (lf 7315693613) (lf 7315693613))) (node (node (lf 44531361882121) (lf 5637693468) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318524510351) (lf 86867055984668) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035271) (lf 1144013269854945332) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443539636) (lf 8560226089090658467876) (lf 16443539636) (lf 16443539636))) (node (node (lf 1677893641) (lf 927851487487967304) (lf 1677893641) (lf 1677893641)) (node (lf 92484965266054652776169490) (lf 139646433067036) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12544182333624451366932) (lf 6493893499862860808200) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293453) (lf 882808892869345328) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3408207) (lf 1153049061915164752) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 7084369458605781860368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105016045559979) (lf 7600869298665473605672) (lf 105016045559979) (lf 105016045559979)) (node (lf 15906676901) (lf 8560054939110678544396) (lf 15906676901) (lf 15906676901))) (node (node (lf 94567664820356) (lf 878301992559493136) (lf 94567664820356) (lf 94567664820356)) (node (lf 103915728511147) (lf 6715398552731947221016) (lf 103915728511147) (lf 103915728511147)) (node (lf 4362592305) (lf 7084360467899201519662) (lf 4362592305) (lf 4362592305)) (node (lf 8523735087) (lf 7231862348601457147924) (lf 8523735087) (lf 8523735087))) (node (node (lf 114908697043081) (lf 864783498371137576) (lf 114908697043081) (lf 114908697043081)) (node (lf 131403384938639) (lf 837764092583575580) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443769480) (lf 927841584434233398) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1693418338862825560) (lf 8560081975002093977638) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 4228112411) (lf 6420151563962208682000) (lf 4228112411) (lf 4228112411)) (node (lf 8929061901273685835922) (lf 6641602572536254922782) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1630359) (lf 846767998537875464) (lf 1630359) (lf 1630359)) (node (lf 3227941) (lf 9002947953457562779696) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548875) (lf 3211569) (lf 140750240579646) (lf 548875)) (node (lf 319523) (lf 1143993478645252112) (lf 319523) (lf 319523)) (node (lf 16443154581) (lf 810734799445983262) (lf 16443154581) (lf 16443154581)) (node (lf 778271) (lf 936852085713534984) (lf 778271) (lf 778271))) (node (node (lf 84122371432583) (lf 3162467) (lf 84122371432583) (lf 84122371432583)) (node (lf 11342766217) (lf 711652306021744664) (lf 11342766217) (lf 11342766217)) (node (lf 35738356244527) (lf 900812289551695912) (lf 35738356244527) (lf 35738356244527)) (node (lf 860263) (lf 8781587004781436207116) (lf 860263) (lf 860263))) (node (node (lf 96216999387271) (lf 1143997876691820568) (lf 96216999387271) (lf 96216999387271)) (node (lf 8707709976289488486564) (lf 837753098675372056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 97926681115941660810297348) (lf 864786791604420654) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726385) (lf 6494001601647080685604) (lf 7315726385) (lf 7315726385))) (node (node (lf 46732801155093) (lf 927848737702264884) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416605713) (lf 98961147199516) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405666967751) (lf 9371873836529263165504) (lf 131405666967751) (lf 131405666967751)) (node (lf 141304358953151) (lf 8781695105466144456742) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1089541) (lf 3391803) (lf 1071986466303623276) (lf 1089541)) (node (lf 125905692598437) (lf 7084306408210998558736) (lf 125905692598437) (lf 125905692598437)) (node (lf 16577388711) (lf 864777995511398430) (lf 16577388711) (lf 16577388711)) (node (lf 1876131) (lf 9003056017858387312648) (lf 1876131) (lf 1876131))) (node (node (lf 7379454313395251101828) (lf 3408249) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 90067113590792198824411146) (lf 6641539518842936737816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 69823216672815) (lf 810742496564248620) (lf 69823216672815) (lf 69823216672815)) (node (lf 7449976939) (lf 846770197963816974) (lf 7449976939) (lf 7449976939))) (node (node (lf 9346855575561) (lf 107215269134364) (lf 9346855575561) (lf 9346855575561)) (node (lf 25841409253391) (lf 9371873814539030609944) (lf 25841409253391) (lf 25841409253391)) (node (lf 1646665) (lf 837768492375031860) (lf 1646665) (lf 1646665)) (node (lf 958579) (lf 9002803831672416895012) (lf 958579) (lf 958579))) (node (node (lf 3691192343) (lf 1144021520219095098) (lf 3691192343) (lf 3691192343)) (node (lf 106114751733905) (lf 1144016568389681180) (lf 106114751733905) (lf 106114751733905)) (node (lf 5436448785) (lf 129754989428831) (lf 5436448785) (lf 5436448785)) (node (lf 3293443) (lf 140750106214442) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 1153055657777070142) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 6862972500923845558288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 864791196094234776) (lf 9371720700947792756776) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 7852630117) (lf 6272631652368769122316) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 9371702677753190219800) (lf 1417261) (lf 1417261)) (node (lf 140200551866551) (lf 900814488574951468) (lf 140200551866551) (lf 140200551866551)) (node (lf 7315497005) (lf 9002866869972572291086) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473609) (lf 878301993499017246) (lf 3288473609) (lf 3288473609)) (node (lf 131403519221927) (lf 810740295393411100) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035269) (lf 837769591349788726) (lf 128107132035269) (lf 128107132035269)) (node (lf 974951) (lf 1153035864822644772) (lf 974951) (lf 974951))) (node (node (lf 10268876937) (lf 10939433036) (lf 10268876937) (lf 10268876937)) (node (lf 92487031319406406267060242) (lf 6346436652957855711262) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 729159) (lf 7674512142180183867400) (lf 729159) (lf 729159)) (node (lf 3293455) (lf 1071960077219250224) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13355835527) (lf 3375445) (lf 1153052360450097232) (lf 13355835527)) (node (lf 57727112241189) (lf 7084387473004291375120) (lf 57727112241189) (lf 57727112241189)) (node (lf 104466222637234) (lf 7084369471799921393704) (lf 104466222637234) (lf 104466222637234)) (node (lf 9003074085041038983332) (lf 7674638245168773726220) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43432789811215) (lf 107212048007184) (lf 43432789811215) (lf 43432789811215)) (node (lf 95119232770189) (lf 783709903683698712) (lf 95119232770189) (lf 95119232770189)) (node (lf 12953575601) (lf 6863008546213539004462) (lf 12953575601) (lf 12953575601)) (node (lf 140203773485231) (lf 846774596413046804) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 936828446616682632) (lf 878307491996762156) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8781442908838841073806) (lf 927836086473162780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5167996939) (lf 7600923351756606799930) (lf 5167996939) (lf 5167996939)) (node (lf 1007731) (lf 855787294433984550) (lf 1007731) (lf 1007731))) (node (node (lf 10671538318) (lf 7084234350616960499728) (lf 10671538318) (lf 10671538318)) (node (lf 64324987412501) (lf 7379472335485979164702) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385289) (lf 1153012773199069192) (lf 5973385289) (lf 5973385289)) (node (lf 3162407) (lf 1153049059767681072) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3227955) (lf 1071964476071067716) (lf 1138821)) (node (lf 1368227) (lf 6715326490739862650896) (lf 1368227) (lf 1368227)) (node (lf 34638307680295) (lf 6863008537417445982238) (lf 34638307680295) (lf 34638307680295)) (node (lf 843877) (lf 1098981672299167752) (lf 843877) (lf 843877))) (node (node (lf 110512261111943) (lf 3309923) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318121808009) (lf 810731499300290584) (lf 97318121808009) (lf 97318121808009)) (node (lf 35738356211743) (lf 927833887852838952) (lf 35738356211743) (lf 35738356211743)) (node (lf 860201) (lf 8781713105571002810380) (lf 860201) (lf 860201))) (node (node (lf 96217938911371) (lf 92369915805724) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488437388) (lf 864774696439644184) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 109964384813188) (lf 900815588623450158) (lf 109964384813188) (lf 109964384813188)) (node (lf 1657385143260479536) (lf 8781397866791225835556) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 83418980840614172431630340) (lf 878307492667850806) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362477609) (lf 837769590141796380) (lf 4362477609) (lf 4362477609)) (node (lf 114363102445710) (lf 1144024264971223112) (lf 114363102445710) (lf 114363102445710)) (node (lf 140754603131070) (lf 1153052357631524902) (lf 140754603131070) (lf 140754603131070)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 140753461805166) (lf 4630585349)) (node (lf 125906229502117) (lf 6420241635954756255760) (lf 125906229502117) (lf 125906229502117)) (node (lf 135802505322663) (lf 86867056361502) (lf 135802505322663) (lf 135802505322663)) (node (lf 1892515) (lf 1153055654153191432) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 7379409281792660979736) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 96114251527134608856825886) (lf 819749695282135084) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181262891) (lf 846773496498749454) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140973577) (lf 5100560412) (lf 1140973577) (lf 1140973577)) (node (lf 61026049810447) (lf 783713199668314140) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729796874249) (lf 7600923348458071916596) (lf 57729796874249) (lf 57729796874249)) (node (lf 958517) (lf 882808892064038948) (lf 958517) (lf 958517))) (node (node (lf 10268893319) (lf 927847081589628992) (lf 10268893319) (lf 10268893319)) (node (lf 864788446912512144) (lf 105558753935388) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14027448465) (lf 140753326932051) (lf 14027448465) (lf 14027448465)) (node (lf 3178761) (lf 8781587021274110623786) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3457353) (lf 9003056050843736145988) (lf 13221798021)) (node (lf 96218610196615) (lf 9371729694952907980816) (lf 96218610196615) (lf 96218610196615)) (node (lf 105565331456152) (lf 7379481348182792060968) (lf 105565331456152) (lf 105565331456152)) (node (lf 7852564517) (lf 7674584201973245181964) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017453136196747268) (lf 3506559) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 24741897609229) (lf 6862963498122637312024) (lf 24741897609229) (lf 24741897609229)) (node (lf 105015642808479) (lf 927836086473424940) (lf 105015642808479) (lf 105015642808479)) (node (lf 15906717868) (lf 9002947934765865107470) (lf 15906717868) (lf 15906717868))) (node (node (lf 82209907429028706310520840) (lf 878307491057238046) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 105015105904807) (lf 900812289282998300) (lf 105015105904807) (lf 105015105904807)) (node (lf 128107668971721) (lf 7379562420672666271798) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577880247) (lf 9003074047650059616292) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080612379) (lf 1144027568137027662) (lf 2080612379) (lf 2080612379)) (node (lf 133603213615283) (lf 6862945487022662680606) (lf 133603213615283) (lf 133603213615283)) (node (lf 974931) (lf 6493992579054663139336) (lf 974931) (lf 974931)) (node (lf 3473689) (lf 9002866888664269963312) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122313) (lf 3490133) (lf 1153052362060709992) (lf 1122313)) (node (lf 26940786647049) (lf 7379562399781945344016) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115557187765) (lf 9371765736944066543656) (lf 106115557187765) (lf 106115557187765)) (node (lf 7449927719) (lf 9002803818478277361676) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603750407) (lf 83565232750616) (lf 25840603750407) (lf 25840603750407)) (node (lf 130303739125901) (lf 7084360455804573614104) (lf 130303739125901) (lf 130303739125901)) (node (lf 17248559293) (lf 7600878309163263246382) (lf 17248559293) (lf 17248559293)) (node (lf 1144045712696983758) (lf 1062952876085444628) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 936845489248239752) (lf 107213927055404) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1450033) (lf 819750793317302300) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 102260219150394) (lf 44535388872717) (lf 44535388872717)) (node (lf 208915397509228) (lf 1071960076548161574) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 104464276177038) (lf 711647907975233552) (lf 104464276177038) (lf 104464276177038)) (node (lf 1387172460461588500) (lf 9371720695450234617886) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 5973286937) (lf 846773496096096264) (lf 5973286937) (lf 5973286937)) (node (lf 3309863) (lf 9003083061446384140336) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3244331) (lf 1098981675117740082) (lf 90117)) (node (lf 4362330137) (lf 819734300642738192) (lf 4362330137) (lf 4362330137)) (node (lf 103915996995749) (lf 783713201681711134) (lf 103915996995749) (lf 103915996995749)) (node (lf 680011) (lf 8781442887394336833544) (lf 680011) (lf 680011))) (node (node (lf 40134926082057) (lf 3490135) (lf 1153055660998295662) (lf 40134926082057)) (node (lf 97318121824421) (lf 7600959357463881646096) (lf 97318121824421) (lf 97318121824421)) (node (lf 864795044787683500) (lf 837761895305265192) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 15638257831) (lf 1044938477039058956) (lf 15638257831) (lf 15638257831))) (node (node (lf 81605370723237347941498886) (lf 864780748853870616) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130304812916909) (lf 7084369463003828371480) (lf 130304812916909) (lf 130304812916909)) (node (lf 1614019) (lf 837765193303277614) (lf 1614019) (lf 1614019)) (node (lf 7449976937) (lf 9002947938064399990804) (lf 7449976937) (lf 7449976937))) (node (node (lf 97866602414227) (lf 878307492130979886) (lf 97866602414227) (lf 97866602414227)) (node (lf 3288719401) (lf 927837185984806940) (lf 3288719401) (lf 3288719401)) (node (lf 12249124497688531337228) (lf 7600959383852160712768) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2089087) (lf 1153025969352065062) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204359) (lf 3522869) (lf 1071971073140834384) (lf 1204359)) (node (lf 55528894308389) (lf 711647911599128592) (lf 55528894308389) (lf 55528894308389)) (node (lf 12282388647) (lf 7084387480700872769566) (lf 12282388647) (lf 12282388647)) (node (lf 942187) (lf 7674728314962298044424) (lf 942187) (lf 942187))) (node (node (lf 110511187370117) (lf 3441009) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879653513) (lf 83567984214040) (lf 11879653513) (lf 11879653513)) (node (lf 34638576148527) (lf 7379481350381815316524) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108541542600) (lf 846766899428884494) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 6420178585566483398790) (lf 98960543219740) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026184060971) (lf 7600959361861928157208) (lf 61026184060971) (lf 61026184060971)) (node (lf 5302198343) (lf 1144009971320127534) (lf 5302198343) (lf 5302198343)) (node (lf 7852679219) (lf 8707628904894762926116) (lf 7852679219) (lf 7852679219))) (node (node (lf 83572884127876) (lf 1144021519950659638) (lf 83572884127876) (lf 83572884127876)) (node (lf 106114751783085) (lf 100061195714588) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535523156041) (lf 1144027563506171982) (lf 44535523156041) (lf 44535523156041)) (node (lf 3162371) (lf 1153018273038991402) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 8707800055974254477374) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 7379472327789397770256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953510057) (lf 6715389554328785485864) (lf 12953510057) (lf 12953510057)) (node (lf 1990819) (lf 8707502790911056789516) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3391869) (lf 11476770955) (lf 11476770955)) (node (lf 129205167038635) (lf 6420223625954293252120) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115691372703) (lf 7600896322462261133356) (lf 106115691372703) (lf 106115691372703)) (node (lf 1941613) (lf 9002803819577788989454) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398543) (lf 113262784528412) (lf 44533509398543) (lf 44533509398543)) (node (lf 91277957943850287122137102) (lf 900806791724777500) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 99135754527527676485861384) (lf 9371846808334429126708) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443654324) (lf 140750106165284) (lf 16443654324) (lf 16443654324))) (node (node (lf 12282224791) (lf 107215269298240) (lf 12282224791) (lf 12282224791)) (node (lf 32439150206995) (lf 1144024264971190300) (lf 32439150206995) (lf 32439150206995)) (node (lf 679955) (lf 8559919828922833928200) (lf 679955) (lf 679955)) (node (lf 3178765) (lf 9002812845468741419056) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4765048839) (lf 3457357) (lf 8707908152260916215888) (lf 4765048839)) (node (lf 8486322024707362447522) (lf 810727103401459728) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11585104751532957843482) (lf 7084360464600666636328) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15638241445) (lf 8560036924712169029644) (lf 15638241445) (lf 15638241445))) (node (node (lf 774698310208405636) (lf 107212047613968) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926672416781) (lf 774702704428941336) (lf 59926672416781) (lf 59926672416781)) (node (lf 9371810785588751548590) (lf 1144008871808499756) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7449927759) (lf 9003083042754686468110) (lf 7449927759) (lf 7449927759))) (node (node (lf 114908697059465) (lf 1144001175226703902) (lf 114908697059465) (lf 114908697059465)) (node (lf 131403384971407) (lf 783720896249823260) (lf 131403384971407) (lf 131403384971407)) (node (lf 7969930299079227113608) (lf 9371846809433940754486) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1693418338862825560) (lf 846773498109362214) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1946329101) (lf 5829855753602429288464) (lf 1946329101) (lf 1946329101)) (node (lf 8929061901273753084066) (lf 756691604454309918) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2023641) (lf 1153011673687425032) (lf 2023641) (lf 2023641)) (node (lf 3490079) (lf 8560226095687728234544) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155655) (lf 3359023) (lf 1044939579771912254) (lf 155655)) (node (lf 4362313745) (lf 79169937702928) (lf 4362313745) (lf 4362313745)) (node (lf 16443220149) (lf 6862999530218191224862) (lf 16443220149) (lf 16443220149)) (node (lf 12765696389844098957338) (lf 7674647250169005228040) (lf 12765696389844098957338) (lf 12765696389844098957338))) (node (node (lf 79791760605869319544422404) (lf 3490139) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879653543) (lf 927820693713305616) (lf 11879653543) (lf 11879653543)) (node (lf 105565801316524) (lf 7600923341861002149928) (lf 105565801316524) (lf 105565801316524)) (node (lf 16577781927) (lf 8707745985290935238668) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387275) (lf 927848735823216664) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739076749) (lf 9371765728147973521432) (lf 130303739076749) (lf 130303739076749)) (node (lf 55530505183301) (lf 7379562416274619760686) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449944113) (lf 1153052356423565332) (lf 7449944113) (lf 7449944113))) (node (node (lf 29139004497941) (lf 1144021519413788718) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416605737) (lf 837768490630152220) (lf 35737416605737) (lf 35737416605737)) (node (lf 100948774286038799349235726) (lf 105558754033728) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 14093884494345342271550) (lf 8781587019075087368230) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1335443) (lf 3506487) (lf 1071984267280367720) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 6641584550441164013584) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292311) (lf 7379562407478526738462) (lf 12819292311) (lf 12819292311)) (node (lf 1925349) (lf 9002947931467330224136) (lf 1925349) (lf 1925349))) (node (node (lf 110512261177481) (lf 3359091) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560081976655523119240) (lf 6198817661073102192664) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 69823216705583) (lf 6862999537914772619308) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108541313192) (lf 846767998940528654) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7600842271574581174406) (lf 107214597963804) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34637904994319) (lf 83568521478168) (lf 34637904994319) (lf 34637904994319)) (node (lf 13490512007) (lf 819754093865517108) (lf 13490512007) (lf 13490512007)) (node (lf 16577880243) (lf 8560081973902582349860) (lf 16577880243) (lf 16577880243))) (node (node (lf 98966248267908) (lf 927848738104918074) (lf 98966248267908) (lf 98966248267908)) (node (lf 106114751766697) (lf 102259682131996) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436465169) (lf 127555966140499) (lf 5436465169) (lf 5436465169)) (node (lf 3227907) (lf 1062952877561839658) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 9003056047545201262654) (lf 11074084997)) (node (lf 56628540153895) (lf 9371720687753653223440) (lf 56628540153895) (lf 56628540153895)) (node (lf 12953493657) (lf 774711499985092648) (lf 12953493657) (lf 12953493657)) (node (lf 7852597349) (lf 846758103201513484) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143965709) (lf 3506557) (lf 42333143965709) (lf 42333143965709)) (node (lf 8633859947400709554314) (lf 7084306412609045069848) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 140200686117023) (lf 7600923344060025405484) (lf 140200686117023) (lf 140200686117023)) (node (lf 893005) (lf 1062952875682791438) (lf 893005) (lf 893005))) (node (node (lf 3288473613) (lf 13086916636) (lf 3288473613) (lf 3288473613)) (node (lf 131403519221931) (lf 1144001175226662940) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455614601) (lf 927840484922605620) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023543) (lf 8707800041680603316260) (lf 2023543) (lf 2023543))) (node (node (lf 10330573011789929414664) (lf 109964249694280) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 92487031319406406334308386) (lf 113255335444508) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12544308436063486623764) (lf 846754804398145544) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162383) (lf 936852088397889584) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355786375) (lf 3440975) (lf 8781713142954398154832) (lf 13355786375)) (node (lf 1384489) (lf 819734302119346192) (lf 1384489) (lf 1384489)) (node (lf 103916399648939) (lf 810740297540993064) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443547845) (lf 8707628891700623392780) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 864770297789153296) (lf 1171471) (lf 1171471)) (node (lf 97318390292621) (lf 6862972505321892069400) (lf 97318390292621) (lf 97318390292621)) (node (lf 175926223028272) (lf 810743595539005486) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449731119) (lf 846767999343181844) (lf 7449731119) (lf 7449731119))) (node (node (lf 114910844559501) (lf 878307491728326696) (lf 114910844559501) (lf 114910844559501)) (node (lf 131404458745999) (lf 864785690750451740) (lf 131404458745999) (lf 131404458745999)) (node (lf 8560262142083443753096) (lf 1144014369366638646) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 206716105719896) (lf 8781442903887011250214) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 4228112399) (lf 6641512492847125954576) (lf 4228112399) (lf 4228112399)) (node (lf 1482805) (lf 6715389548831227346974) (lf 1482805) (lf 1482805)) (node (lf 2023575) (lf 7674593206973476683784) (lf 2023575) (lf 2023575)) (node (lf 3260709) (lf 8707908134668730171440) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548883) (lf 3244337) (lf 936856487249707076) (lf 548883)) (node (lf 352291) (lf 6198817656675055681552) (lf 352291) (lf 352291)) (node (lf 134702322458773) (lf 7600869293167915466782) (lf 134702322458773) (lf 134702322458773)) (node (lf 2105553) (lf 1044938476770623496) (lf 2105553) (lf 2105553))) (node (node (lf 92918464454791) (lf 3195235) (lf 92918464454791) (lf 92918464454791)) (node (lf 15637749927) (lf 756688302966538264) (lf 15637749927) (lf 15637749927)) (node (lf 35738356244511) (lf 900812290088566824) (lf 35738356244511) (lf 35738356244511)) (node (lf 7047274537) (lf 1153035863212032012) (lf 7047274537) (lf 7047274537))) (node (node (lf 96217938927759) (lf 1143997876692082712) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707655931444491223180) (lf 837753099212242968) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 97926681115943859833552900) (lf 9371810776238875213870) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315529777) (lf 846768000416923684) (lf 7315529777) (lf 7315529777))) (node (node (lf 46731190509573) (lf 837769597188259894) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362477613) (lf 927840484519739420) (lf 4362477613) (lf 4362477613)) (node (lf 131405666967695) (lf 1144019866924777536) (lf 131405666967695) (lf 131405666967695)) (node (lf 141304358887615) (lf 1153049059096592422) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 872488965) (lf 3522875) (lf 1099008064067895404) (lf 872488965)) (node (lf 125906229469349) (lf 7600815242275805528080) (lf 125906229469349) (lf 125906229469349)) (node (lf 105015642841255) (lf 9371810767442782191646) (lf 105015642841255) (lf 105015642841255)) (node (lf 1925351) (lf 1153049057083326472) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793297612932) (lf 3424633) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 90068884532267570048622626) (lf 6715326495137909162008) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 69823216672799) (lf 6863008545114027376684) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315742763) (lf 7674611224670521081870) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140973581) (lf 109955994902556) (lf 1140973581) (lf 1140973581)) (node (lf 61026049810471) (lf 1143997876692221976) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729796874309) (lf 9371783757939645825076) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852679221) (lf 846774597486788644) (lf 7852679221) (lf 7852679221))) (node (node (lf 3691241495) (lf 900827140743299136) (lf 3691241495) (lf 3691241495)) (node (lf 864788446912544936) (lf 900825483422728220) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5436416017) (lf 17181409363) (lf 5436416017) (lf 5436416017)) (node (lf 3326211) (lf 9002866885365735079978) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3375433) (lf 8781587035567761784900) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 7084333429808762830864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105565331554472) (lf 6641611585233067819048) (lf 105565331554472) (lf 105565331554472)) (node (lf 7315693637) (lf 6493992581253686394892) (lf 7315693637) (lf 7315693637))) (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 6420241640352802766872) (lf 26941055131685) (lf 26941055131685)) (node (lf 105015911243935) (lf 7600959372857044434988) (lf 105015911243935) (lf 105015911243935)) (node (lf 15906717924) (lf 7674728318260832927758) (lf 15906717924) (lf 15906717924))) (node (node (lf 5435957257) (lf 878304192522305566) (lf 5435957257) (lf 5435957257)) (node (lf 105015240155279) (lf 819747494782369820) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455598217) (lf 7600896327959819272246) (lf 114912455598217) (lf 114912455598217)) (node (lf 974903) (lf 8781695104366632828964) (lf 974903) (lf 974903))) (node (node (lf 14563877013) (lf 13086916684) (lf 14563877013) (lf 14563877013)) (node (lf 102816619602099) (lf 6420223629252828135454) (lf 102816619602099) (lf 102816619602099)) (node (lf 974937) (lf 9002677715489687502856) (lf 974937) (lf 974937)) (node (lf 3490065) (lf 1098981674983522352) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3391829) (lf 8781713156148537688168) (lf 11208417415)) (node (lf 26940786663433) (lf 837748700628860944) (lf 26940786663433) (lf 26940786663433)) (node (lf 104466222637226) (lf 7379517376979811090472) (lf 104466222637226) (lf 104466222637226)) (node (lf 1892455) (lf 8560081960708442816524) (lf 1892455) (lf 1892455))) (node (node (lf 43433863553039) (lf 927848735286345744) (lf 43433863553039) (lf 43433863553039)) (node (lf 130303739125925) (lf 9371729699350954491928) (lf 130303739125925) (lf 130303739125925)) (node (lf 17248559295) (lf 7084369475098456277038) (lf 17248559295) (lf 17248559295)) (node (lf 140203773452495) (lf 855787293226024980) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7674638247921714299016) (lf 94563100622883) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8781505959783715651726) (lf 94563637493788) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388921925) (lf 864793388674187322) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007723) (lf 936852087726800934) (lf 1007723) (lf 1007723))) (node (node (lf 12751986838) (lf 684626313297985552) (lf 12751986838) (lf 12751986838)) (node (lf 64324987297813) (lf 774706002426953758) (lf 64324987297813) (lf 64324987297813)) (node (lf 729173) (lf 846770197561163784) (lf 729173) (lf 729173)) (node (lf 3211559) (lf 8781713125362212110384) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 1098986073835339844) (lf 1204357)) (node (lf 1400995) (lf 6862900443329807499280) (lf 1400995) (lf 1400995)) (node (lf 11437512784544503578646) (lf 7084369466302363254814) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 876645) (lf 140750105935880) (lf 876645) (lf 876645))) (node (node (lf 84122371432581) (lf 3342691) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104984289445) (lf 819738698689249304) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823350956087) (lf 1144006672785244200) (lf 69823350956087) (lf 69823350956087)) (node (lf 7047028777) (lf 9003074034455920082956) (lf 7047028777) (lf 7047028777))) (node (node (lf 113810124955787) (lf 95668450738204) (lf 113810124955787) (lf 113810124955787)) (node (lf 1433647) (lf 7600923333064909127704) (lf 1433647) (lf 1433647)) (node (lf 1026930679425286276) (lf 927837185985052718) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1657385143260282928) (lf 1153012775078117412) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 83418980840616371454885892) (lf 900827140072210486) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288670225) (lf 864791188308672540) (lf 3288670225) (lf 3288670225)) (node (lf 130855844044942) (lf 927851480038883400) (lf 130855844044942) (lf 130855844044942)) (node (lf 140754603065534) (lf 1153055656166457382) (lf 140754603065534) (lf 140754603065534)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 140753864458356) (lf 1409392645)) (node (lf 125906229436549) (lf 6641602564839673528336) (lf 125906229436549) (lf 125906229436549)) (node (lf 9076653868811560468630) (lf 1144001175227039774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 6493893502061884063756) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3539321) (lf 1006739467) (lf 1006739467)) (node (lf 102816082665643) (lf 711652309108768792) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115691405495) (lf 819749695819005996) (lf 106115691405495) (lf 106115691405495)) (node (lf 16040960235) (lf 7010555459613533536270) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854089) (lf 10939367452) (lf 26939175854089) (lf 26939175854089)) (node (lf 34637770711055) (lf 810734797835190300) (lf 34637770711055) (lf 34637770711055)) (node (lf 99135754527527676485877828) (lf 864790090139303988) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852433461) (lf 936852087592583204) (lf 7852433461) (lf 7852433461))) (node (node (lf 12282175639) (lf 927848738507571264) (lf 12282175639) (lf 12282175639)) (node (lf 864788446778294416) (lf 1144019866924613660) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14027399313) (lf 5239505895649074839560) (lf 14027399313) (lf 14027399313)) (node (lf 3211529) (lf 9002947950159027896362) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3490121) (lf 1153049061109858372) (lf 1105927)) (node (lf 127005875314855) (lf 6715425569931664982032) (lf 127005875314855) (lf 127005875314855)) (node (lf 105565197238424) (lf 783718699776720936) (lf 105565197238424) (lf 105565197238424)) (node (lf 6778560549) (lf 8707601870102859120652) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743115) (lf 3539327) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403964965) (lf 7084324427007554584600) (lf 59926403964965) (lf 59926403964965)) (node (lf 140200551833775) (lf 94563637755948) (lf 140200551833775) (lf 140200551833775)) (node (lf 130307833233580) (lf 1153035863346249742) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 79724190736521) (lf 900827138461597726) (lf 79724190736521) (lf 79724190736521)) (node (lf 96218744414351) (lf 92364077334556) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311039013001) (lf 864791189114060854) (lf 119311039013001) (lf 119311039013001)) (node (lf 17114783975) (lf 1153051257985663012) (lf 17114783975) (lf 17114783975))) (node (node (lf 3959660571) (lf 139646433132579) (lf 3959660571) (lf 3959660571)) (node (lf 102816619585683) (lf 7084306415907579953182) (lf 102816619585683) (lf 102816619585683)) (node (lf 974919) (lf 846766899026231304) (lf 974919) (lf 974919)) (node (lf 3473693) (lf 7674728336952530599984) (lf 3473693) (lf 3473693)))) (node (node (node (lf 22541129293831) (lf 3539285) (lf 1153055660595642472) (lf 22541129293831)) (node (lf 57727649128485) (lf 864770298393133072) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115557187757) (lf 7084387486198430908456) (lf 106115557187757) (lf 106115557187757)) (node (lf 6912794663) (lf 1153018271025725452) (lf 6912794663) (lf 6912794663))) (node (node (lf 43432789794823) (lf 83567380234264) (lf 43432789794823) (lf 43432789794823)) (node (lf 103915728511141) (lf 810731500911099928) (lf 103915728511141) (lf 103915728511141)) (node (lf 141300197728433) (lf 819750795330633774) (lf 141300197728433) (lf 141300197728433)) (node (lf 1144045712696983726) (lf 1098981673104474132) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1204243) (lf 927848737165393964) (lf 1204243) (lf 1204243)) (node (lf 35737416622125) (lf 837765192095219740) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551661581) (lf 1144016568389828666) (lf 59928551661581) (lf 59928551661581)) (node (lf 25502367860) (lf 1098981674312433702) (lf 25502367860) (lf 25502367860))) (node (node (lf 2080612377) (lf 756683904920027152) (lf 2080612377) (lf 2080612377)) (node (lf 12685058227) (lf 6641611579735509680158) (lf 12685058227) (lf 12685058227)) (node (lf 729113) (lf 7010555456314998652936) (lf 729113) (lf 729113)) (node (lf 3326247) (lf 1153052358302613552) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 140750106279986) (lf 155653)) (node (lf 4362330129) (lf 837748699420655632) (lf 4362330129) (lf 4362330129)) (node (lf 134702322573477) (lf 783713202218582046) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007699) (lf 9002803816279254106120) (lf 1007699) (lf 1007699))) (node (node (lf 79790579942186610048679940) (lf 3539287) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11342766245) (lf 927820693310636048) (lf 11342766245) (lf 11342766245)) (node (lf 105565801365684) (lf 9371783751342576058408) (lf 105565801365684) (lf 105565801365684)) (node (lf 16577847527) (lf 1062952875548573708) (lf 16577847527) (lf 16577847527))) (node (node (lf 81605370723245044590043146) (lf 878307490654584856) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 130304007577741) (lf 819738700165857304) (lf 130304007577741) (lf 130304007577741)) (node (lf 1630403) (lf 7600896323561772761134) (lf 1630403) (lf 1630403)) (node (lf 7449976913) (lf 9003056024455457079316) (lf 7449976913) (lf 7449976913))) (node (node (lf 1220629) (lf 95668450983982) (lf 1220629) (lf 1220629)) (node (lf 35737416622097) (lf 95663149137948) (lf 35737416622097) (lf 35737416622097)) (node (lf 1695823) (lf 900825484228100160) (lf 1695823) (lf 1695823)) (node (lf 14093884496544902529118) (lf 7674728331454972461094) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597575) (lf 3359031) (lf 1098992670905106512) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 9371657637358869921808) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12282388631) (lf 837756397210255390) (lf 12282388631) (lf 12282388631)) (node (lf 876611) (lf 8560226073697495678984) (lf 876611) (lf 876611))) (node (node (lf 110512261111941) (lf 3457393) (lf 110512261111941) (lf 110512261111941)) (node (lf 15637815465) (lf 927825091356753944) (lf 15637815465) (lf 15637815465)) (node (lf 34638576148511) (lf 783720898263105580) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108541542568) (lf 7674584203072756809742) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7600770206283894702214) (lf 100059182293020) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637904994343) (lf 900803493995544600) (lf 34637904994343) (lf 34637904994343)) (node (lf 98531217785703672605851654) (lf 6863008549512073887796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 111830139851395719213236274) (lf 846773497975144484) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 98966248267922) (lf 864793393975787578) (lf 98966248267922) (lf 98966248267922)) (node (lf 97318524526737) (lf 1144014369366392860) (lf 97318524526737) (lf 97318524526737)) (node (lf 5436465229) (lf 1071933684510777356) (lf 5436465229) (lf 5436465229)) (node (lf 3187075) (lf 855787294702420010) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 9002947961154144174142) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 774698305845559312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953510041) (lf 6862963506918730334248) (lf 12953510041) (lf 12953510041)) (node (lf 8929278100447367282850) (lf 8781289767206029213708) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 129205167055019) (lf 6641584554839210524696) (lf 129205167055019) (lf 129205167055019)) (node (lf 140200686117047) (lf 9371783753541599313964) (lf 140200686117047) (lf 140200686117047)) (node (lf 893035) (lf 855787292823371790) (lf 893035) (lf 893035))) (node (node (lf 1140957193) (lf 5637431324) (lf 1140957193) (lf 1140957193)) (node (lf 97318524510375) (lf 86866519113756) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455614661) (lf 927840484519936052) (lf 114912455614661) (lf 114912455614661)) (node (lf 134706416615604) (lf 7674728330355460833316) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12282159239) (lf 1144021520621748288) (lf 12282159239) (lf 12282159239)) (node (lf 63225878454323) (lf 113254932774940) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327135043605) (lf 8707493781512778776584) (lf 64327135043605) (lf 64327135043605)) (node (lf 3195149) (lf 1153019372953288752) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3490125) (lf 8781695128555888640080) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 9371756716550672252944) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11585104749883086422042) (lf 7379508369780556333096) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16443613413) (lf 6494019602851450667020) (lf 16443613413) (lf 16443613413))) (node (node (lf 94567664820362) (lf 878288798419763216) (lf 94567664820362) (lf 94567664820362)) (node (lf 59926403915789) (lf 9371720692151699734552) (lf 59926403915789) (lf 59926403915789)) (node (lf 9371810785588751548574) (lf 6715425586424339398702) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7449927727) (lf 1153055654555844622) (lf 7449927727) (lf 7449927727))) (node (node (lf 114910844559503) (lf 1144001175226966046) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015105872015) (lf 810742494416699420) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560226109437932765320) (lf 100061195894838) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 206716105818216) (lf 7010555472807673069606) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1279038238836817932) (lf 6198790635077291409424) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8929043885775664726162) (lf 9371702681051725103134) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777815) (lf 6272640657369000624136) (lf 1777815) (lf 1777815)) (node (lf 3178789) (lf 8707800048277673082928) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548871) (lf 3457327) (lf 1062953978281427006) (lf 548871)) (node (lf 4362280977) (lf 927820693310242832) (lf 4362280977) (lf 4362280977)) (node (lf 12148056213) (lf 7084360459103108497438) (lf 12148056213) (lf 12148056213)) (node (lf 778319) (lf 855787292420718600) (lf 778319) (lf 778319))) (node (node (lf 79791760605869320014209030) (lf 3318163) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318121824393) (lf 9371873810140984098832) (lf 97318121824393) (lf 97318121824393)) (node (lf 1564735) (lf 864783493069537320) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 8560226075896518934540) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431691) (lf 89620398899224) (lf 113809185431691) (lf 113809185431691)) (node (lf 130304812884109) (lf 7084387477402337886232) (lf 130304812884109) (lf 130304812884109)) (node (lf 55531042086981) (lf 864786791067549742) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449747505) (lf 1153055654958497812) (lf 7449747505) (lf 7449747505))) (node (node (lf 46731190542357) (lf 837768497676632116) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941055115281) (lf 864790088797028380) (lf 26941055115281) (lf 26941055115281)) (node (lf 100949364644900102929465358) (lf 1144019866924712000) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 115457101795695841518534718) (lf 9002947947960004640806) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3522871) (lf 1099005865044639848) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 6715371526736136437776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16577454263) (lf 864777994974527518) (lf 16577454263) (lf 16577454263)) (node (lf 1990885) (lf 1153035862943596552) (lf 1990885) (lf 1990885))) (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 6346391613663047041048) (lf 1400875) (lf 1400875)) (node (lf 69823216705567) (lf 7084360466799689891884) (lf 69823216705567) (lf 69823216705567)) (node (lf 128108407095464) (lf 7674593210272011567118) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 7600842271574514024582) (lf 102265520603164) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 61026184060943) (lf 1143997876692156440) (lf 61026184060943) (lf 61026184060943)) (node (lf 15503843527) (lf 9371765743541136310324) (lf 15503843527) (lf 15503843527)) (node (lf 135256306770098) (lf 8707655926492527198244) (lf 135256306770098) (lf 135256306770098))) (node (node (lf 1237015) (lf 107214866645050) (lf 1237015) (lf 1237015)) (node (lf 97318390276241) (lf 927843783054671900) (lf 97318390276241) (lf 97318390276241)) (node (lf 5436448841) (lf 127555966140511) (lf 5436448841) (lf 5436448841)) (node (lf 3252619) (lf 1071960076816597034) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 9003074061943710777406) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 6641611572038928285712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12148088985) (lf 7600833269868454576168) (lf 12148088985) (lf 12148088985)) (node (lf 7047258181) (lf 7231790286609372577804) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217707533) (lf 3539325) (lf 42334217707533) (lf 42334217707533)) (node (lf 8633913990596238000266) (lf 7379454317788934766616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 105015911309487) (lf 864785692092792876) (lf 105015911309487) (lf 105015911309487)) (node (lf 892973) (lf 1071960074937548814) (lf 892973) (lf 892973))) (node (node (lf 5435957261) (lf 139651063988252) (lf 5435957261) (lf 5435957261)) (node (lf 105015240155303) (lf 774711497837576220) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595147913) (lf 1144013269855010868) (lf 128106595147913) (lf 128106595147913)) (node (lf 974963) (lf 8781587017975575740452) (lf 974963) (lf 974963))) (node (node (lf 10268893333) (lf 1144024269602144328) (lf 10268893333) (lf 10268893333)) (node (lf 92487031301390908245950482) (lf 1144027563506122780) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 729171) (lf 7674485120582419595272) (lf 729171) (lf 729171)) (node (lf 3211535) (lf 1044938479454978096) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10134610055) (lf 3457359) (lf 9003074071839315427408) (lf 10134610055)) (node (lf 26940786663461) (lf 819734302656217104) (lf 26940786663461) (lf 26940786663461)) (node (lf 105015911276715) (lf 9371756729744811786280) (lf 105015911276715) (lf 105015911276715)) (node (lf 16443547813) (lf 846773496364531724) (lf 16443547813) (lf 16443547813))) (node (node (lf 17043571204103) (lf 878307490117713936) (lf 17043571204103) (lf 17043571204103)) (node (lf 130304007577771) (lf 7084333434206809341976) (lf 130304007577771) (lf 130304007577771)) (node (lf 12953575613) (lf 810743596075876398) (lf 12953575613) (lf 12953575613)) (node (lf 69826438094895) (lf 846773496901402644) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114910844559497) (lf 900827139132686376) (lf 114910844559497) (lf 114910844559497)) (node (lf 7010555477762724118670) (lf 900814488306286620) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5302231115) (lf 7379562422871689527354) (lf 5302231115) (lf 5302231115)) (node (lf 206715971502168) (lf 1153018272770555942) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 86441664369572064459407374) (lf 6715299469142098378768) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 29140480991253) (lf 6862963501421172195358) (lf 29140480991253) (lf 29140480991253)) (node (lf 135254427353238) (lf 8560036922513145774088) (lf 135254427353238) (lf 135254427353238)) (node (lf 3309861) (lf 8781695110963702595632) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 1044942878306795588) (lf 77978150488493595035746308)) (node (lf 417827) (lf 6346391609265000529936) (lf 417827) (lf 417827)) (node (lf 9002857884217955877012) (lf 810734799982854174) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 17248755921) (lf 1062952875280138248) (lf 17248755921) (lf 17248755921))) (node (node (lf 110510650499207) (lf 3228003) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447402121) (lf 774702701744455704) (lf 128104447402121) (lf 128104447402121)) (node (lf 69823350956091) (lf 92364614500392) (lf 69823350956091) (lf 69823350956091)) (node (lf 860261) (lf 8781695091172493295628) (lf 860261) (lf 860261))) (node (node (lf 113810124972175) (lf 1144021517937393688) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709976289488486540) (lf 9371783742546483036184) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 125907571875973) (lf 900815588086579246) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047094321) (lf 7674593222366639472676) (lf 7047094321) (lf 7047094321))) (node (node (lf 46732801187861) (lf 878304194132918326) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288702993) (lf 98961684070428) (lf 3288702993) (lf 3288702993)) (node (lf 131405532684431) (lf 927851479636213832) (lf 131405532684431) (lf 131405532684431)) (node (lf 140204310388927) (lf 8781713119864653971494) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1409359877) (lf 3162431) (lf 140753327587436) (lf 1409359877)) (node (lf 125905424130181) (lf 756683907872915472) (lf 125905424130181) (lf 125905424130181)) (node (lf 105015642841239) (lf 900806792530427934) (lf 105015642841239) (lf 105015642841239)) (node (lf 1990887) (lf 8781713103371979554824) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793767399558) (lf 3449251) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 90068884478223274941366282) (lf 6862900447727854010392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 69823216607263) (lf 7084369473998944649260) (lf 69823216607263) (lf 69823216607263)) (node (lf 7449960491) (lf 8560054940210190172174) (lf 7449960491) (lf 7449960491))) (node (node (lf 26939175854093) (lf 109955995164700) (lf 26939175854093) (lf 26939175854093)) (node (lf 34637770743823) (lf 756691601501437980) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535120437257) (lf 7379562419573154644020) (lf 44535120437257) (lf 44535120437257)) (node (lf 958565) (lf 9002812838871671652388) (lf 958565) (lf 958565))) (node (node (lf 10268893331) (lf 107215269232704) (lf 10268893331) (lf 10268893331)) (node (lf 797232803100295312) (lf 105558217064476) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027448521) (lf 1071984262045827155) (lf 14027448521) (lf 14027448521)) (node (lf 3350935) (lf 8560226092389193351210) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3408201) (lf 9002947964452679057476) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 7600842263873569800208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105565331554456) (lf 6715398561528040243240) (lf 105565331554456) (lf 105565331554456)) (node (lf 7315693605) (lf 846766899294666764) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 6641602569237720039448) (lf 26941055131661) (lf 26941055131661)) (node (lf 140200551866543) (lf 900814489111822380) (lf 140200551866543) (lf 140200551866543)) (node (lf 130307833233580) (lf 8560226076996030562318) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 44533509398537) (lf 864777994168983582) (lf 44533509398537) (lf 44533509398537)) (node (lf 131404458762415) (lf 837761893560287260) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107668906181) (lf 837769591886659638) (lf 128107668906181) (lf 128107668906181)) (node (lf 8523800631) (lf 1153049058962374692) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877001) (lf 139651063988300) (lf 14563877001) (lf 14563877001)) (node (lf 100617462112403) (lf 6641584558137745408030) (lf 100617462112403) (lf 100617462112403)) (node (lf 729111) (lf 6125057697579801018376) (lf 729111) (lf 729111)) (node (lf 3178773) (lf 140750106263600) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3424597) (lf 9003074085033454960744) (lf 13356032135)) (node (lf 57727649128487) (lf 837748701165731856) (lf 57727649128487) (lf 57727649128487)) (node (lf 103366643826858) (lf 819747496258879528) (lf 103366643826858) (lf 103366643826858)) (node (lf 7449944167) (lf 8707655913298387664908) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603750411) (lf 107212048072720) (lf 25840603750411) (lf 25840603750411)) (node (lf 103915460059277) (lf 6715425574329711493144) (lf 103915460059277) (lf 103915460059277)) (node (lf 141300197744817) (lf 7379517380278345973806) (lf 141300197744817) (lf 141300197744817)) (node (lf 140203773452463) (lf 882808890990297108) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 936845489248256140) (lf 94568939356204) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8781505959783715618958) (lf 1144008871808172060) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388921869) (lf 9371810782835944980538) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007675) (lf 1044938478783889446) (lf 1007675) (lf 1007675))) (node (node (lf 12751986830) (lf 684626313834856464) (lf 12751986830) (lf 12751986830)) (node (lf 1387172460461703204) (lf 7600833264370896437278) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5973385241) (lf 7674611221371986198536) (lf 5973385241) (lf 5973385241)) (node (lf 3227943) (lf 9003074054247129382960) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3309875) (lf 140750643232836) (lf 1335429)) (node (lf 1466531) (lf 7084261372214724771856) (lf 1466531) (lf 1466531)) (node (lf 11437512780695877238806) (lf 819741998700740638) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 942181) (lf 7231979435594699227144) (lf 942181) (lf 942181))) (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (node (lf 11342749833) (lf 837753097467166744) (lf 11342749833) (lf 11342749833)) (node (lf 35738356146207) (lf 6641611587432091074604) (lf 35738356146207) (lf 35738356146207)) (node (lf 7047028777) (lf 1153051256375050252) (lf 7047028777) (lf 7047028777))) (node (node (lf 96217938911367) (lf 95662008287260) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189349415) (lf 864774696976515096) (lf 26941189349415) (lf 26941189349415)) (node (lf 1026930679425286276) (lf 95663149383726) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1657385142991847472) (lf 6494019616045590200356) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 99516071190675) (lf 927848737836482614) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362477585) (lf 900819985864507420) (lf 4362477585) (lf 4362477585)) (node (lf 1071971074416623758) (lf 1144024264971288648) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140204243271870) (lf 846773498377797674) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 7674728344649111994430) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 6715389541134645952528) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953510069) (lf 927828390294700062) (lf 12953510069) (lf 12953510069)) (node (lf 1925315) (lf 846754804666581004) (lf 1925315) (lf 1925315))) (node (node (lf 2885787659) (lf 3187075) (lf 2885787659) (lf 2885787659)) (node (lf 96218878664843) (lf 711652309645639704) (lf 96218878664843) (lf 96218878664843)) (node (lf 106115691405487) (lf 9371765739143089799212) (lf 106115691405487) (lf 106115691405487)) (node (lf 15906726059) (lf 7674638246268285353998) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898505) (lf 5100822556) (lf 44531361898505) (lf 44531361898505)) (node (lf 61026049777679) (lf 819741997224149020) (lf 61026049777679) (lf 61026049777679)) (node (lf 99135164195684672269221896) (lf 9371810779537410097204) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852433461) (lf 1044938478649671716) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546515) (lf 105558753935395) (lf 10671546515) (lf 10671546515)) (node (lf 1466419) (lf 109956263641116) (lf 1466419) (lf 1466419)) (node (lf 114912791167120) (lf 6493884492663606050824) (lf 114912791167120) (lf 114912791167120)) (node (lf 3227913) (lf 8781695107665167712298) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3375437) (lf 9003074065242245660740) (lf 1006706695)) (node (lf 100617059360903) (lf 6862999522521609830416) (lf 100617059360903) (lf 100617059360903)) (node (lf 1531963) (lf 9371729708147047514152) (lf 1531963) (lf 1531963)) (node (lf 15906709733) (lf 8781388846397831544844) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743109) (lf 878285499884830736) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403964941) (lf 7379472332187444281368) (lf 59926403964941) (lf 59926403964941)) (node (lf 140200551833759) (lf 1144008871808434220) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906668716) (lf 9003056021156922195982) (lf 15906668716) (lf 15906668716))) (node (node (lf 97316511015053) (lf 107212987531294) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403384971431) (lf 927833887449874460) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035209) (lf 7600923349557583544374) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114783927) (lf 1153055656032239652) (lf 17114783927) (lf 17114783927))) (node (node (lf 3959676955) (lf 139646433132611) (lf 3959676955) (lf 3959676955)) (node (lf 133603213631667) (lf 7379454321087469649950) (lf 133603213631667) (lf 133603213631667)) (node (lf 974871) (lf 7674584199774221926408) (lf 974871) (lf 974871)) (node (lf 3522845) (lf 8560172052492199690288) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541666230281) (lf 3359063) (lf 9003083094431732973676) (lf 22541666230281)) (node (lf 57727112224777) (lf 864770298930003984) (lf 57727112224777) (lf 57727112224777)) (node (lf 103916399665325) (lf 7379535391378320605224) (lf 103916399665325) (lf 103916399665325)) (node (lf 16040927463) (lf 855787292689154060) (lf 16040927463) (lf 16040927463))) (node (node (lf 43433863667727) (lf 107212584484888) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318390243469) (lf 810731501447970840) (lf 97318390243469) (lf 97318390243469)) (node (lf 17248559281) (lf 9371765740242601426990) (lf 17248559281) (lf 17248559281)) (node (lf 1076488969238724782) (lf 140750106034196) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3422724115) (lf 837765192699297838) (lf 3422724115) (lf 3422724115)) (node (lf 26941189365777) (lf 864786790262095900) (lf 26941189365777) (lf 26941189365777)) (node (lf 12249124497688531386436) (lf 927843783457488954) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 25502367852) (lf 140750106181670) (lf 25502367852) (lf 25502367852))) (node (node (lf 2080612369) (lf 774698303697944592) (lf 2080612369) (lf 2080612369)) (node (lf 12148170917) (lf 6715398556030482104350) (lf 12148170917) (lf 12148170917)) (node (lf 1777865) (lf 7231916385199915925512) (lf 1777865) (lf 1777865)) (node (lf 3457321) (lf 1153055656837546032) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 548869) (lf 3309867) (lf 9003074055346641010738) (lf 548869)) (node (lf 1946361873) (lf 864770297587531792) (lf 1946361873) (lf 1946361873)) (node (lf 12685058213) (lf 9371729702649489375262) (lf 12685058213) (lf 12685058213)) (node (lf 1007691) (lf 1153018270757289992) (lf 1007691) (lf 1007691))) (node (node (lf 79791760533807327459983364) (lf 3359067) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 92919941079177) (lf 79170474967056) (lf 92919941079177) (lf 92919941079177)) (node (lf 105565801365676) (lf 7379562412976084877352) (lf 105565801365676) (lf 105565801365676)) (node (lf 16040911047) (lf 1098981672567603212) (lf 16040911047) (lf 16040911047))) (node (node (lf 81605370723245044590043142) (lf 900827138058944536) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103915460010125) (lf 7600878297068635340824) (lf 103915460010125) (lf 103915460010125)) (node (lf 1613893) (lf 837765193840148526) (lf 1613893) (lf 1613893)) (node (lf 7449976881) (lf 9003074038853966594068) (lf 7449976881) (lf 7449976881))) (node (node (lf 29139004465171) (lf 927848737299611694) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362477615) (lf 1144009971319816220) (lf 4362477615) (lf 4362477615)) (node (lf 61028331806735) (lf 9371846814931498893376) (lf 61028331806735) (lf 61028331806735)) (node (lf 14093884496544902398014) (lf 8560226090190170095654) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1204363) (lf 3408183) (lf 140751448539216) (lf 1204363)) (node (lf 88255274414894044227608610) (lf 6346436645261274316816) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16577388723) (lf 837756397747126302) (lf 16577388723) (lf 16577388723)) (node (lf 106994141370981130044981282) (lf 8707800026287440527368) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001391241) (lf 3482023) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104984289417) (lf 83568521084952) (lf 128104984289417) (lf 128104984289417)) (node (lf 69823216705591) (lf 783720898799976492) (lf 69823216705591) (lf 69823216705591)) (node (lf 1049465172316979368) (lf 8707601871202370748430) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7600842263877932630150) (lf 100066497314844) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189316623) (lf 9371846792941266337816) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893181639) (lf 7084369478396991160372) (lf 13893181639) (lf 13893181639)) (node (lf 16577896691) (lf 7010555471708161441828) (lf 16577896691) (lf 16577896691))) (node (node (lf 810731505810817156) (lf 878307492936286266) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97318524493969) (lf 864793387331960860) (lf 97318524493969) (lf 97318524493969)) (node (lf 44535523155985) (lf 140749300195376) (lf 44535523155985) (lf 44535523155985)) (node (lf 3195139) (lf 936852087995236394) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 8707908142365311565886) (lf 9463472261)) (node (lf 1368103) (lf 7600833256674315042832) (lf 1368103) (lf 1368103)) (node (lf 12282306713) (lf 7084324435803647606824) (lf 12282306713) (lf 12282306713)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 6715371531134182948888) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 106115691307167) (lf 7379562415175108132908) (lf 106115691307167) (lf 106115691307167)) (node (lf 7315693645) (lf 936852086116188174) (lf 7315693645) (lf 7315693645))) (node (node (lf 26939175837705) (lf 10939432988) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015240155307) (lf 927828389891653660) (lf 105015240155307) (lf 105015240155307)) (node (lf 128106595147973) (lf 98961684267060) (lf 128106595147973) (lf 128106595147973)) (node (lf 134706416615604) (lf 8781532974780047196196) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1253401) (lf 109964249628744) (lf 1253401) (lf 1253401)) (node (lf 63225878470707) (lf 5637767196) (lf 63225878470707) (lf 63225878470707)) (node (lf 12544308436063486623812) (lf 9002641686692668473352) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3244301) (lf 855787295105073200) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 9003056057440805912656) (lf 10134560903)) (node (lf 8486322021408760414342) (lf 6863008529720864587792) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 105016045559987) (lf 810740297004122152) (lf 105016045559987) (lf 105016045559987)) (node (lf 15906676933) (lf 846770197829599244) (lf 15906676933) (lf 15906676933))) (node (node (lf 94567463469188) (lf 878297594512916496) (lf 94567463469188) (lf 94567463469188)) (node (lf 97318390292645) (lf 6641611576436974796824) (lf 97318390292645) (lf 97318390292645)) (node (lf 1581121) (lf 6862999539014284247086) (lf 1581121) (lf 1581121)) (node (lf 8523735119) (lf 846766899831537684) (lf 8523735119) (lf 8523735119))) (node (node (lf 97316510998665) (lf 1144021518340046878) (lf 97316510998665) (lf 97316510998665)) (node (lf 131404458746023) (lf 819749693805658140) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560262138234951729288) (lf 1144014369366573110) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 206716105818200) (lf 7674638259462424887334) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 1302559) (lf 6346364587667236257808) (lf 1302559) (lf 1302559)) (node (lf 8929061900174174208146) (lf 6420241643651337650206) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2023623) (lf 6494001586253917896712) (lf 2023623) (lf 2023623)) (node (lf 3195173) (lf 8781587024572645507120) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3178801) (lf 1098982775300456510) (lf 155659)) (node (lf 303139) (lf 79170474573840) (lf 303139) (lf 303139)) (node (lf 16443154597) (lf 7379508364282998194206) (lf 16443154597) (lf 16443154597)) (node (lf 1040479) (lf 882808890184990728) (lf 1040479) (lf 1040479))) (node (node (lf 79791760605869320014209028) (lf 3514795) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128104984289447) (lf 1143993478645710864) (lf 128104984289447) (lf 128104984289447)) (node (lf 35738356244535) (lf 9371810772940340330536) (lf 35738356244535) (lf 35738356244535)) (node (lf 1908841) (lf 8707800028486463782924) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365063) (lf 107212584943640) (lf 87420906365063) (lf 87420906365063)) (node (lf 6936768500368374268044) (lf 7379535382582227583000) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 97926681079912863791333380) (lf 7600923345159537033262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726417) (lf 6272640672762163413028) (lf 7315726417) (lf 7315726417))) (node (node (lf 46730922074117) (lf 864790095440904244) (lf 46730922074117) (lf 46730922074117)) (node (lf 3288703017) (lf 900818886352863260) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929432590) (lf 927847081992372288) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141304358953199) (lf 1153035864956862502) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 140753059151976) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 6862945479326081286160) (lf 99517413531813) (lf 99517413531813)) (node (lf 12282290327) (lf 7600923336363444011038) (lf 12282290327) (lf 12282290327)) (node (lf 1876163) (lf 8781695088973470040072) (lf 1876163) (lf 1876163))) (node (node (lf 6198790635083801870468) (lf 3375481) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 32438747504683) (lf 6420178589958019465240) (lf 32438747504683) (lf 32438747504683)) (node (lf 34638307647519) (lf 810742496027377708) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925227) (lf 8707610878401625505806) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 107214866432028) (lf 1187857) (lf 1187857)) (node (lf 34637770743847) (lf 927825091759816728) (lf 34637770743847) (lf 34637770743847)) (node (lf 8486430125394151096454) (lf 7084387492795500675124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007157) (lf 8781442902787499622436) (lf 2007157) (lf 2007157))) (node (node (lf 2080579607) (lf 1144016570873266234) (lf 2080579607) (lf 2080579607)) (node (lf 106114751766673) (lf 102260219002908) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535388905489) (lf 129754989428819) (lf 44535388905489) (lf 44535388905489)) (node (lf 3285391) (lf 1098981674580869162) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 1153052359242137662) (lf 10000375941)) (node (lf 88859811120685952419553314) (lf 6715398548333900709904) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953395353) (lf 774711500521963560) (lf 12953395353) (lf 12953395353)) (node (lf 7047258149) (lf 8707529812508821061644) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143932933) (lf 3359103) (lf 42333143932933) (lf 42333143932933)) (node (lf 8633913991695749628042) (lf 756688305382555672) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 105015911309471) (lf 9371810775139363586092) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315497005) (lf 1098981672701820942) (lf 7315497005) (lf 7315497005))) (node (node (lf 44533509398541) (lf 819744752982736926) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318524477583) (lf 783718697226534940) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311039013061) (lf 7084387493895012302902) (lf 119311039013061) (lf 119311039013061)) (node (lf 1040503) (lf 9002947946860493013028) (lf 1040503) (lf 1040503))) (node (node (lf 10268893321) (lf 113262784528460) (lf 10268893321) (lf 10268893321)) (node (lf 92487031319405306755432466) (lf 139646433132572) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 778329) (lf 8707502788712033533960) (lf 778329) (lf 778329)) (node (lf 3244303) (lf 1062952877964492848) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 1153051260938453072) (lf 11208351879)) (node (lf 22542605918217) (lf 9371765723749927010320) (lf 22542605918217) (lf 22542605918217)) (node (lf 855787295844221098) (lf 6863008542915004121128) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15369543845) (lf 7231916387398939181068) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603766799) (lf 79169938022416) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915460059301) (lf 783709903146827800) (lf 103915460059301) (lf 103915460059301)) (node (lf 106115691421873) (lf 9371756733043346669614) (lf 106115691421873) (lf 106115691421873)) (node (lf 140203773485263) (lf 9002803822876323872788) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 792713258540826760) (lf 927848736896958504) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8781505959783715651750) (lf 94563100622876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7181279307) (lf 864793388137316410) (lf 7181279307) (lf 7181279307)) (node (lf 1040507) (lf 9002812839971183280166) (lf 1040507) (lf 1040507))) (node (node (lf 105014031999119) (lf 6862873421732043227152) (lf 105014031999119) (lf 105014031999119)) (node (lf 64324987412517) (lf 7084324430306089467934) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 9002758780282980319240) (lf 1777753) (lf 1777753)) (node (lf 3326245) (lf 9003056039848619868208) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3195187) (lf 1062957276816310340) (lf 1106053)) (node (lf 1351843) (lf 6641539514444890226704) (lf 1351843) (lf 1351843)) (node (lf 1499191) (lf 9371756724247253647390) (lf 1499191) (lf 1499191)) (node (lf 17181638864) (lf 1071960074534895624) (lf 17181638864) (lf 17181638864))) (node (node (lf 110511187370119) (lf 3260771) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879653541) (lf 783709901133414424) (lf 11879653541) (lf 11879653541)) (node (lf 35738356211759) (lf 1144006672785178664) (lf 35738356211759) (lf 35738356211759)) (node (lf 860233) (lf 9003056020057410568204) (lf 860233) (lf 860233))) (node (node (lf 113811198713999) (lf 107212987154460) (lf 113811198713999) (lf 113811198713999)) (node (lf 8707709974640019669132) (lf 7379562404179991855128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 125357748953282) (lf 7600959373956556062766) (lf 125357748953282) (lf 125357748953282)) (node (lf 1657385143260479568) (lf 8560036937906308562980) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 83417800140907063963435012) (lf 864791194952532022) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416572945) (lf 1144013269854748700) (lf 35737416572945) (lf 35737416572945)) (node (lf 130855844044998) (lf 109956800544840) (lf 130855844044998) (lf 130855844044998)) (node (lf 140754603131118) (lf 9003074048749571244070) (lf 140754603131118) (lf 140754603131118)))) (node (node (node (lf 2483101701) (lf 3211583) (lf 1099009163579523182) (lf 2483101701)) (node (lf 99517413499013) (lf 9371702673355143708688) (lf 99517413499013) (lf 99517413499013)) (node (lf 135801968418983) (lf 9371846796239801221150) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892547) (lf 9003074032256896827400) (lf 1892547) (lf 1892547))) (node (node (lf 7379454317793767399556) (lf 3473785) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 90068884532266470469812234) (lf 7084261376612771282968) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 96111964126363120197550110) (lf 7379517379178834346028) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8255266859) (lf 8781415869095107444750) (lf 8255266859) (lf 8255266859))) (node (node (lf 44531361898509) (lf 109964249595932) (lf 44531361898509) (lf 44531361898509)) (node (lf 61027123585067) (lf 774706000279355420) (lf 61027123585067) (lf 61027123585067)) (node (lf 57729259970569) (lf 864790089602433076) (lf 57729259970569) (lf 57729259970569)) (node (lf 958549) (lf 855787294299766820) (lf 958549) (lf 958549))) (node (node (lf 10671562903) (lf 927847087293972544) (lf 10671562903) (lf 10671562903)) (node (lf 864788446912544912) (lf 927847081589604380) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912858284177) (lf 140753058463827) (lf 114912858284177) (lf 114912858284177)) (node (lf 3514795) (lf 8707800044979138199594) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 3424585) (lf 8707908145663846449220) (lf 13221666949)) (node (lf 100617059377319) (lf 783705505637187600) (lf 100617059377319) (lf 100617059377319)) (node (lf 100067639099544) (lf 7084333443002902364200) (lf 100067639099544) (lf 100067639099544)) (node (lf 7852564549) (lf 7231862344203410636812) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416811) (lf 6715389545532692463640) (lf 59926672416811) (lf 59926672416811)) (node (lf 140200551866527) (lf 9371846803936382615596) (lf 140200551866527) (lf 140200551866527)) (node (lf 130307833233580) (lf 8707800029585975410702) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 5436219409) (lf 864777994370547742) (lf 5436219409) (lf 5436219409)) (node (lf 131403519221903) (lf 864783491727163420) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595131529) (lf 9371783759039157452854) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114783987) (lf 8781713118765142343716) (lf 17114783987) (lf 17114783987))) (node (node (lf 972861642219094152) (lf 113262784577614) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 102816485367955) (lf 6715371534432717832222) (lf 102816485367955) (lf 102816485367955)) (node (lf 680007) (lf 6272631650169745866760) (lf 680007) (lf 680007)) (node (lf 3227925) (lf 8781505959779352690736) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7305658333200028598407) (lf 3473749) (lf 1153051262549065832) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 9371783738148436525072) (lf 57727112241161) (lf 57727112241161)) (node (lf 104466155454634) (lf 819747496795750440) (lf 104466155454634) (lf 104466155454634)) (node (lf 7047274535) (lf 8781442889593360089100) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789794827) (lf 1144021517400522768) (lf 43432789794827) (lf 43432789794827)) (node (lf 130304812884139) (lf 6862999526919656341528) (lf 130304812884139) (lf 130304812884139)) (node (lf 12953559217) (lf 819750794793762862) (lf 12953559217) (lf 12953559217)) (node (lf 140203773255855) (lf 1044938477575929876) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 936845489248256136) (lf 94563100811308) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8781505959233624260750) (lf 810743593928343580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551710789) (lf 900822185693216826) (lf 59928551710789) (lf 59928551710789)) (node (lf 8523833403) (lf 1062952877293404198) (lf 8523833403) (lf 8523833403))) (node (node (lf 104464276177038) (lf 9371630615761105649680) (lf 104464276177038) (lf 104464276177038)) (node (lf 1387172460461703188) (lf 774706002963824670) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 729161) (lf 8560054936911655288840) (lf 729161) (lf 729161)) (node (lf 3260711) (lf 1153051258790969392) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 1044949475376562256) (lf 1597573)) (node (lf 1351717) (lf 7379409277394614468624) (lf 1351717) (lf 1351717)) (node (lf 11437512784544503480342) (lf 819741999237611550) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 827459) (lf 7674701293364533772296) (lf 827459) (lf 827459))) (node (node (lf 110510650499205) (lf 3375473) (lf 110510650499205) (lf 110510650499205)) (node (lf 15637749925) (lf 864774695634042904) (lf 15637749925) (lf 15637749925)) (node (lf 69823350956079) (lf 6715398563727063498796) (lf 69823350956079) (lf 69823350956079)) (node (lf 128108608430249) (lf 1153055654421626892) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113810124955783) (lf 98959536447516) (lf 113810124955783) (lf 113810124955783)) (node (lf 34637904994347) (lf 9371810764144247308312) (lf 34637904994347) (lf 34637904994347)) (node (lf 125357547602052) (lf 1144009971320061998) (lf 125357547602052) (lf 125357547602052)) (node (lf 1657384043480219696) (lf 846770199440212004) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 99516071190661) (lf 107214598209590) (lf 99516071190661) (lf 99516071190661)) (node (lf 91880723694654925561987088) (lf 100060658843676) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 130855776862350) (lf 113255335444556) (lf 130855776862350) (lf 130855776862350)) (node (lf 17249067201) (lf 7010555475006696325162) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 8560172060188781084734) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 6862963493724590800912) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12282405033) (lf 1144001175227105310) (lf 12282405033) (lf 12282405033)) (node (lf 1925283) (lf 7674485122781442850828) (lf 1925283) (lf 1925283))) (node (node (lf 2885804043) (lf 3219847) (lf 2885804043) (lf 2885804043)) (node (lf 129204361732267) (lf 9371657641756916432920) (lf 129204361732267) (lf 129204361732267)) (node (lf 106115691405471) (lf 7379535393577343860780) (lf 106115691405471) (lf 106115691405471)) (node (lf 16040943787) (lf 8560081961807954444302) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288473615) (lf 13086851100) (lf 3288473615) (lf 3288473615)) (node (lf 61027123585039) (lf 837756396002066460) (lf 61027123585039) (lf 61027123585039)) (node (lf 99135754491495030974873608) (lf 900818886621462580) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16443654372) (lf 1062952877159186468) (lf 16443654372) (lf 16443654372))) (node (node (lf 12282159251) (lf 105564055699520) (lf 12282159251) (lf 12282159251)) (node (lf 32439284441139) (lf 927851479636181020) (lf 32439284441139) (lf 32439284441139)) (node (lf 696403) (lf 846753704886501384) (lf 696403) (lf 696403)) (node (lf 3293449) (lf 9003074050948594499626) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 1153051260133146692) (lf 2617319431)) (node (lf 127005875364007) (lf 7084360451406527102992) (lf 127005875364007) (lf 127005875364007)) (node (lf 34638576115755) (lf 6715425583125804515368) (lf 34638576115755) (lf 34638576115755)) (node (lf 16443580645) (lf 846767998806310924) (lf 16443580645) (lf 16443580645))) (node (node (lf 774698310208405636) (lf 79167186239504) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055082509) (lf 774702703892070424) (lf 26941055082509) (lf 26941055082509)) (node (lf 140200551768223) (lf 927836086876094508) (lf 140200551768223) (lf 140200551768223)) (node (lf 1957999) (lf 1153049057485979662) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059469) (lf 927848736225869854) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015105904783) (lf 92364614205468) (lf 105015105904783) (lf 105015105904783)) (node (lf 128107668906121) (lf 864791189650931766) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781943) (lf 846770199574429734) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946378261) (lf 139651063988308) (lf 1946378261) (lf 1946378261)) (node (lf 133603213598867) (lf 756691603917439006) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038938879508502) (lf 8560027915313891016712) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3359007) (lf 9002893910262034235440) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40133852274697) (lf 3408215) (lf 1153052362329145452) (lf 40133852274697)) (node (lf 57727649128457) (lf 9371810759746200797200) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115557138605) (lf 837761894768394280) (lf 106115557138605) (lf 106115557138605)) (node (lf 16577798375) (lf 882808890453426188) (lf 16577798375) (lf 16577798375))) (node (node (lf 81604190059559036492267526) (lf 878288798956634136) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304007577765) (lf 9371756720948718764056) (lf 130304007577765) (lf 130304007577765)) (node (lf 1153027620231151792) (lf 7084387489496965791790) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1144045712696787118) (lf 9002866873271107174420) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 12013707411) (lf 864786796906020910) (lf 12013707411) (lf 12013707411)) (node (lf 3288719405) (lf 900815587817930780) (lf 3288719405) (lf 3288719405)) (node (lf 12248998395249496195084) (lf 1144016568389894202) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 208915397509228) (lf 8560145025396877279270) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 4362330141) (lf 783705503086903312) (lf 4362330141) (lf 4362330141)) (node (lf 12148170901) (lf 6862972508620426952734) (lf 12148170901) (lf 12148170901)) (node (lf 1777817) (lf 7674638242969750470664) (lf 1777817) (lf 1777817)) (node (lf 3162411) (lf 1044938479589195826) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p37950 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x389c32490c88f5b442c11a42fba152388a11ac3d1053e38941428deb0cee444c87b8e0b04d60fac11d8dff042e25dc00d803100a2016411a80551b82388c6e885010c9a448c6fa90ff05f643641e088030af61eb471388950c4e1abc36d512392e6448635e86da92e7388c6e08e270af625ca4bbc29f1c4a0fac11d8dff042e25da880c7ad0fe9434610b82450cde388c3348e27047637fc6e0857b21a1432688c86b3113720243dac6270f6a226a1e8c3eb047637fc10b82d107a244046fa43d185a20a7c71282851bd619dc88990f71c1609ac1f58217223e432471483d1048a18ac32386690cde19b41668e271c4638ac35885010e46384431384691126387c3d484190fe6093a1e8c3eb223e0b4414f8e25050a37ac33b911321ee382c135823b1bfe085c028823500aa37046e882e307e205f47138e111c561af416684691c3e10643a0824f0e421fdc87a83d0a1930fac88f82d1050a37ac88990f71c1609ac10b86bf05960d8c1b08dcd1c3e018420c824d0fe61ea43d390c9048a00c4028805900aa37047118dd1017614040be8014a1930a7c712823b219237fa88fc2d1047637fc10b8019018609146e0866905c6389a889c23b22260a143565113863608ec6ff8217050a0a7c6f58329064e38a46e686bf018a0b2c179910f9c4a431c6ff452f8a0a01c42ca86870a5d43de1f5821721ee374402a9113048a18b48879088a23b0b5c88dd0dd1be9443e0bf83eb221d446635982b2a22743dc6e8826b07d608ec10b91131bea4464142829f220a37ac3568e25082e440c33b90891002200c31a863b0e421ca43d487ad1c561fcc44a864b04a236540068dcd0c4e1ad43598e291c4e0c24239836b0df61e4c716510385a208ec8818dfea22f37d488b8dfea233444c87b8dd102fe0fac10b83e1082e441288bc6ad063e10cc70f51059bea0b44135823b220a37fa889c2f31c4e08ec8898dfea22b1fc445e880ea21f111c0d050f7847637fc87b8df5221e0bcc7139113853e44463888e24a21f0fac10b910f0c5618b4708846b07ce009c166510f87d6085c1228019003643741f3863b059943ce23590f2a1ef0fac11d8dff042e443487b910185aa0b5c6e08e2700a219a412250f7a202105c886829f1c4a0ab411d82850d5a37ac1358dff21920fac8878e2b0c9619dc10b8245003600c4028805907ca3704711863b0a0243642bd90f6a21f085c3368729048a006c1f2510d847637fc14f8e25218e442e1848e10a21338ac883c7290e814406156826b047637fc88082d1220b0a1414f8deb0d5a389433b824f0fe61ea4400910385f60acc6e086b30616389a880c3eb21ff0ab4135823b1bfe085c142829f1bd61ab47128677049e1fcc3d4880105f6370402882450cd2389c35982d705650bee05e82d5056108ee17d823aa1fb1fcc87dc8bf100143ae1418217068a43ec12086290c5643aa87dc0170032099431982caa1f305f41e450f78daa389a87ac7af1035431610b84032189147628180590cde1472879c6bd059943c645e87fea1df093c1e590ed8fe622fc40b50eb84ca008416547c9911a1f2228fc5030a3d0bee17d8e10a1d31f1c873c8ad1095438e39483e684770a5c10b90e11c46438c11d90e5a1ae08fa3d2c347058d08ee02a8dd100a23704018801b0032140410b862b0c5a191c33186690cda08ec7128e271c5615ec2e28513108e1e943f887ff112243946fa82130d6602f416e82b708ba122470850e585960c6c1a58349068a38a46e68deb0d6219d403082110c4e0954391841707ca382a871c297042e435c11e50e1842e01643378240a1bf014406f50db915a1fa24bac655008208b24b9ccaf12ea0fb46ee90db048a08fc6ff829f050a25cc71250dba1b6374414b823f047a18ac33680191c560b341f88e0b21bb11ac70850db80aa0a5c11e50d192ea25de864824492e743446f5827521ae32bc33b831b12e625d44bb801b0062014402c80551b8243047118dd10c9a43646fa836321a5436605e80d90f4a1fc43ff824f0562105c1df845d07c2382a06cc7c3108e03640ca8512a1af101c70850d58f5a225431350d38e1638a2868cdeb12ea0de465286ad219f0c9c1948dcd1c52433606290cb8d7e0b2a864c669218f1c4471350c588ce430e1f083e3003618b412250c19b820de46e68173026a291285ec30d0db31b6431586dc9b2b084c030833104a11f7e46887de825719ac28b4129825200840954a83950616cc2d690bc9507365485e85a5150536562d885ab1b2942de85b907aa17f16b434b9062a17b2a142d48a80a1773cf41f98ef6a173017c33b8250a16f42043819082a16b1ca432f873ea167031435e82cea16322cc45a883e97bb1a5c34c8bdc90b3229c42c46ad9bd637fc18e8df48d571ab431486aa9bbf09d41368ddea15f084410782131e1d42b61ae856aa15715542a385ec8ad71afc37e45658ad617842b250a98a0619ac28f50a7918a21ca437c56d0afd1ede3db886ea14b16d4851c5270b39428629385b50b31427e3ae879d06c611ca380c6bf059d1bfe38086330dfd42763f1888f11b1426e0ed8460a133197c3515097877e106a84ac5e70bc602b42b350938bf61d9a848c7090e0a40a2847c1d7014e114a846ce291c4e1c1c6ff508b8c7e18ac02a8244a11305fc1f25087841e08a2842c04f01c1) (ReplayFast.packedGroup 6 0x83c16982b08d631abc013821d07c618b435886d31c4d1ac635786b30d62422e1678df48d631acc3588df506c638a23acc00d1bba083c20b84231bd609b412747459bd600346ee87e5007a195484382711c4a09ac1f5865f08a6116c0dd908b08761d643a2508b8cbe441a3d7c6a50c6a1d123d4c65d0d49101e85586a6861300346ee86470cb24422177c2930477197c352423580ea099a06cc0572151003611a82850019004615a80110c4d003670882ef001a0ff406c90cf047632b427c8e2c8477003411d8421218908ee11d8dff09d2387a006ce0b21a2003411d86ad0f5e37ac11a826b001a37d4109823b0d5a0a7c7128677061220043d487f3049e106470f8d951b9a37fc1b590d2861337ac11a829f1c4a19dc006823b0d5a37d4177826b01b20c24886845d08be384470f84072115443610982b30562188c004800f04a243b41e74309801a37d418480bd1c220c1c6e0510584261fc43ff825100120ad23e2c8bf0f8943e68698e24a1df23444574309801a37d410982ef056a1acc70883091c4d435e40191011b29434670890cf846a0a7c712823b220a37fa860c6b51c51297631d86fa92ef1e8c00a47af85de036486b8c9c8e030d6c03782cb0c6609a2325c67d218100364bb800c88271fc445e880f073d003620986bf21ae003422e8235053e38941778217059a006406190d08827104c11a46498f4e0052006c235001a104e14f8e250476434c6ff400d801a382c1fe8235053e38941428deb047637fc35f864b082619243888e270cd21b52324cdcd01b208ec6ff82f1057637040b9813514b9104e20982f10c91192e35f83fd046a0a146f580d9047637fc10b80c506c60b2c38082f108da370470f832502f2052c52646499b82036411d8dff1b9a05cc09a83271499104e17780d9047637fc10b90cf19390036006864b046a0a146f584130832387c4bb86488c9708d41428deb04220364207840d1c563744391817d079d192617780d9195611a47084413801a08d414f8e25050a37ac10880d9047637fc10b83cb21f21c8c6e88e2b00aa104c33686490489003611a826b050a37ac14f8e250cee205c3d487f321c608ec6ff8217001a0c9c1948dcd1c52031435f90ee801b08d413582851bd60a7c7128677102e1ea43f990e305de036411d8dff001a38ac20786491939003611a82851bd6205c3d487f3042209ac14f8e250cee09440308dcd018a0034871881b0f5e225c11d8dff042e192c39186270d5e43be32482caa1c7084418d824f04a210640308e1f06be3732177c23504d6036411d8dff042e0b44177862b0cc619a43368e251c4e38ac17182d71b8237d470880c305960b3418d845d223a11a47058e1f042a1c8c1428deb0cee106487742ef9c220b4411d8dff042e438c71382e305dd438e168821721c60bbe6e0805105dd442e09f8dcca1cb147c71145138a02195c2e28512a1c70b4411d8dff05aa44846fa42ef880e091211ac217046a0b448728235047637fc3348e2705c63704708840705dd08d611a8e10a1b31a0c35250c980e217b2861c0750bd943063c986fa878b19f43534235880e08ec6ff82350cc619a486142ef842e0144183823c846b08d471590ff1c46195c2808217047e090c1778307061200c402a8df5078a37047138dd1042602f4359857b0b8a0ad428987ff117a211a4b9c06f04c91eb61308263004218cc16746518cda085c32842358cda085c11a8651881e08fa1e2cdf5047637fc3568321078a01bc6e643c59bea08ec6ff821706361ab419182650d1238a206cc3c512e603647158235a2161eb206cc3eb078a085c864824300aa37440288dc10062006c4b982d121fe388c2808651046a117411d865707e2382c70883e105de0c2488b8df51c4e430405e857b056a43c406c50c98cd24322861d0c71c4925ce1e283eb042e08fc33490d8878b4434328823508ba0fac10b83c50cda091400d90e31c1638444b98df508be387c845c4ed090525ce10b8651046a11741f5866d048a006c8718e0b00aa37440288dc100b2006411d8dff059a1af471382e312e50f1671583c51c16430c70843c5853e389432582851bd619dc886826b0ca208d41f5823b042e0f141df83f11ba2015412286690cde389c7118501211637d435686b3049e444631387f3117e224a845c3eb21160154328823508ba085c16680c3223e4342861d10d0ca208d422e83eb21860fac8868651046a11742218480a187085c86151058612431a881c8bd0fe119461088deb050a084c6fa83eb042e194433482f3047d19464bb90d8846b0fac11d8dff042e08d432882d1047e08f433480511c4e0b8c6e0465187d608d410b86510cd2442c11f465187d608d487f8e230a02085c71387ad1c56194486090d912ee37d486482430062014402a8dc11ba202f42bd80d921e20ada864ce27047643246ff50ff842e01643378242a1ef1944280803f0af61cf428950d99c4e0fac11d8dff042e08fc864c6632221430671383eb047637fc10b86af0d621acc7148df512ee438411e8e23003201441658dc106c615ec860497785de38423d6c23b0cda389c6ff8711211a38941e8c67d0d4908d611d8dff053e389411a83d10c930bcc86343d1846a0f4414f8e25050a37ac33b911321ee382c1358df5220a440c1e088010f521fcc128800d0f5a)) (q (ReplayFast.packedGroup 6 0x13b484682f7090542a60068ddd041e08941138031008a196471190a91c55447e35e80c305f20b3288ec6650db5446e00686b11bb91e9606187a481d30d5486080e8a117087484540e9801a3774107831b06a60ad405f8dcc81cb039400c80e88d63196c06c8e22886f087439584370d62099a88cc65d221b1a0c14786a488cf1ad423351058d760c5a87bce291b9a42ae35a8339017e0ad264ec34f0d060a3c4b9461b80c20cc4107861b04a218643108227226a1d1230dc20f0fe21fcc45e88bf0fca2004113861b0e89212e0fe8a9e8e8b02fc19882b488cf0ccc33c9104861301d41324303818a44c2008c0111c210ade310825480230adc2118421221a109c21283d308ba0044184846b09ee37d4181911f1c4e119c6e083010915119e0068ddd041e387c6f5832f2232200c456884b0fd21ffc45e84f7007a3274114874504e238ac71283f321ee3744711850300ae42ac330851a86070adc886801109ee0f4c168848a856f44340068ddd0606389c15b82db22350ade1818e27001a377423391331c561964886845d0022083c88e8dc1007a38441fd846b09ee37d435980bd22460ada88ec011223a0c04708513989ce114a88ec011001a377488e80411ba238441ff84f70915447623391331c5600346ee911d07d60fcc6e89137809e06a288ec00d1bba119c8998e2b0cb24434107822d22361f9445e87ff0606389c0068ddd221a1174008821d041e1acc88c82b70636447405f8e1f1b9a13c40ae83b6a26b43c43f25133843a100439483e4a23b0cd4197911d1b9a01bc6f5484d911a2132898c34905950c0e00886d906063842897c65d07a144b688187e4a25718cc352512989e20a2c1a683b2a24f18b431d86d688cf44340068ddd004e006c23382d11c2211ac6fa82d901ce3702233c4671c214496332874088cf00346ee817f1ba2010488683d700461174008821d041e0c24235846709ee37d470f911d223e389c88c9123900622b43f4822904d6114a890c2711bd5447e27b8303091532760068ddd041e08b43f288bd0ffe446415982b11c4e1ad405f83031c5237341ab8c9ca23b0c6c1978deb05160982886c011221a384427b8484a22f071c22a50f385a2384427b84808f4713c41a983b88e4313c41dc46ad8a5600ba076c6350c5a1a92008c21d001a37741078dff002209ac136827b1bd63894211868304ce0084011807301da0f841f483eb07fe1004316863b0e56374471591070082196411687ed0d52223429890ab109a388c1efc5010b8a1442076cdff001a3774008826d1bd609ac211821d04f63894341826700e601d401191170c5a1cac1ec85ed08ae180435440119bfe08740068ddd041e1ab421180ed08ba43cc18d91211bea0b4c3d1911d04ce384414983fb0612389488f872107be1ca471591230fca22f43ff8891218a004405f8e2906d23732891c00d1bba083c113822907e600c40d48dd0a23f00346ee82d3063608741079089223e3744714804106d208a46e687e5017e22f43ff82b0a23b00346ee86350d121a0c7148e250c9e447a3d1c45d002e008c03a807300de44746e6872b0e520f642f687a31c5544866ff86ad01da43cc87cc35d1c5242343858e250cba0a4c86c50f38846087487c911d21e5447e10e800d1bba083c16983230d6a0acc40188ad0fd2089c11483eb008242246e8511d884608740119117a21a0f92889c0bf218943e622e8423043a18d41ef872b0e520f641348e2b002e01d4039806f0bda373488d87a3801a377432c820f06420b4c05f82b1100622b43f4822707e637440e981a081db1ab42118dff043a03b487c86350f4609a287cc21d08460fa401190f384c209a4149868921f138b610e86330c7609a4358c02307d103b63568423043a1ac407687a3804643ca358cdff0d5a1a2434190f881db37fc35684230d6208740068ddd041e099c1498e250c9e444c6fa82d31c220fec1f183e10e421ca40bd818102fe38ac6e8804107e608943f287e7117a22fc3d187ff112220440088e2906ce0da470f81f91b9a02fc15a90c50c4a005488b839f01da38b427c8c0ca22f124c2478c0880231ad433a8010a22738946ff86ad21a70d7486950f3a21a0f82358c21d06361ac4845c021004e09a431a83e88d630c6c10e86b104d2008c03783e91b9a18ec190908a8d630c6c3198689059e38a41918df48d5b37fc10e8deb0d620c6c19386ad06520c946e68e291c3e031435f846d059d1ac66ff800d1bba083c35888bd0fca38441fd90f3061208a4018804121ca3742184c3fb061143ce10e800d1bba0b4416f82d305c237046fa8e27018643ca872c17f03511d66332800d1bba00c402290e48d6337ac6ff87590d6244361fd8e10a2131e4c3d050dd8cba1b4a868c0bb026a034a3acc7ff0fe208740068ddd041e105c3ac824d0c4219e400480611c52373486882b51bea1afc1b180c521ba0b3a868c21d001a377416882df05a637047088df5018611ac1b182c68d6337ac6ff821d001a377435883e121a200346ee845d041e446c867c7ff0fe20acc158862100120942358c7ff1bfe1ac48678e111c5a13e42425107801a377416882d3059a37d2867c00d1bba433c868c2d32235433e22e800d1bba083c159911a8d6300346ee87ff0fe237ac6ff820f0c42094400480611b9a1ac422e911b218b) (q (ReplayFast.packedGroup 6 0xb7c6fa8e271b821af406180051ba201041f6817d0016003c11587e5117a20541e78723223a38aa007c0071bfe00346ee800305c2389c1698df505a21af432386da8017001c6ff800d1bba000c1708e2705a637d416886bd04f600c2002c04f01cd000e00980071bfe0c6c0088e0b001a377410780050006002c6f580e91c4a09ec85487e5117a1ffc40a82ef079e003c862822285df000c0038dff001a37740748e2504f642a43f288bd0ffe002c6f580130636083c31182b321a637d2111cdf506b6442a074c0111c160bbc7158723001a377432c8003001637ac14986830432001400980071bfe0f3414986830022382c0068ddd041e105c2178431079603a440d8e23113a011411142ef8006002c1778dea879b099c037910a8793030c06f40038022382c0068ddd07de38ac1f5800305f719943a44003800637ac0088e0b001a37741f78e2b05f60bbe34182ee85f7001c88740038022382c0068ddd07de38ac0038dff0006387c18d820f083209b417d8e250c9e19dc12787f1117a1f941148759218d0bee0088e0b001a37741f78e2b07d611a2002c0071bfe000c70f84e90009002e0038dff001a377413680111c16000c70f841900260c6c10790a90fca22f43f88815049a002c1e442238fd608b2002c013000e37fc0018e1f06360044705800d1bba083c0028dcd044637ac1b4835b1c5237d435a82b3100222fc408839f04d609ec1e64223883209b41cf8813115a088c17d4005800e37fc0018e1f06360044705800d1bba083c0028deb083209b4030839f222a0932002c0071bfe0044705800d1bba083c20388ad0fd200141f583ef1c56120c711865b008a08a413d84691c49120e335874888d3197c3a444078026001c6ff831b001a3774401881322260e7c6fa826b04f60d741e6ce25211a0ade34187a8800b004c0038dff0022382c0068ddd041e1fa440c90a904f638943418005215209ac11d40059c561964391822d000a0f3a074c661080d004e0038dff0006387c0088e0b08be37d487c80128063389432e86d68027000c70f80111c16117c6fa821b08ba001c6ff831b001a37741078deb083209b40098dcd06c638a433c824f0fe222f43f280e91b82447c713865505c200c2074c00d1bba09b40088e0b041e0b7c01e90a904520fac1f786470e9238aa009c0071bfe00346ee8deb04da004470580031c3e1064708845f1bea117418d820f01d601841ba824d0d7e1fc43f988bd117e1f943d3801321520f0c0748dc1007a02ec114861f002903a610d80c305ea0b32009c21b001a377416f910701863702003c0031c3e0c6c0088e0b001a377410780e91c560fbc32c8723000e117422f8df51c220d241a2834b1b9a37ac7148061083219e412a87f10fe622f445f87e5102e0f34002817d045a374420490f2800f004470580e91c561c8c0068ddd0cb20fbc18d820f090637d40038deb06a20d3c2348e291b9a02fc15c8803115a1fa440c8895079e0014009822d0c4e0b6c33a8e2722323892003c4831bea004470580e91c561c8c0068ddd07de000c70f831b041e10641e5881b113a1fdc40282b71b9a0d5c71486b50cf2001a15bc0bf00c20adc15c44838022382c0748e2b0e4600346ee83ef0006387c18d820f06920d141a58dcd1bd638a420c80610cf20f2c87682548447187430c820f0fea20641278223079511a61a28351218237d2074ce11081603a4233c62d0e8503a62058748800f095400482b8800700346ee80e91bea001c16d8e2705a637fc001834d1bd609c471282d10cba1b72074c003001a37741a383591bfe09b46f54007800600346ee820f000e22b440180e91bfe09b46f5836706ca43da003c00304d60c6c0088e0b001a377410787e90fea22542338469069a0d4c1aa8deb1b9a38a403086b50cf209542788417000e38ac24184531c4e0fac3ac822c800f083c1f78723000e08b2241c00d1bba083c241446988ce1fa4001826b001a37746ff826d1bd60d9c234908c8907114c1f5841112ea3742234c0111c1600346ee820f08d238ac1f7822d008200f46e88dc11c2213b4204830d091511a6214800d1bba083c3ac822d07d63844276845288cf2064001826b0022382c0068ddd041e187432c82231c56119c6e8817d079a105c70884ed0816114a233c00d1bba19643588e2a80070044705800d1bba083c0018deb069a0d641b383651bfe37d47148dcd05a642ac40188ad0fd242a41f583ef1c5600c4323874880630044705800d1bba42a41f78e2b041e08a43ac908c80070c6c0088e0b001a377410784691bea120c71386550d660b6c23383ef1c5600c41df82fb115a200c15a8003001208a4896824c85f7083c3f487f5045200041264031801a377416d8655041e433c45e87e5045200c402282fa890738442348df5063600346ee820f0906117427782d31bfe0d4c1aa8dcd1c5202fc35a867921ae0ae2277ce11090611742348df506360044705800d1bba083c23390cf07da0fbc45e8dd11c561f9488d87590451120e241846707d613b4242446788d237d40068ddd2152186c3f28dcd117a0dac2338e28890711a46fa800d1bba0b441698dff09de121a003c0070c4d11a60088e0b001a377410d834706c237fc714867921c61fc445e87e509060b7c1708dc11c22389c234911e890742a41f58e1108d2) (ReplayFast.packedGroup 6 0x86c8594ddd8d1242b2122c2170489090e10b82428a2f140c28b423f842e08fa120c217048108f610b823c84cf08641334269843209a2163c21b058d099610c826484c7086413142618432098228cc5030a31146e281851a859f086c16742c984360b22166c21b05990b2e10d82ca801b00346ee43e7843a0f9a1f4c21d07d10f9610e83e487c308741f043e3843a0f8a844c21d211143de26790f68e5b1d5c3964c9d84323272875c2e721d5459e0e19166a31f14a42f6518d8a4e16dc2b4518b8ada15f20d3c023034d4626089918789a607d28c2ce2b0ecd460e02380aea3031374234517f8cbe1cfc31a86a4a2fb06c420f517b8a4e17b28bcc5070ac545362a685ec8d1b1cf43464857a29a215a867c8cb10cb223c432468d8b7e1a3285ac8791195332e291886f0a7a186e30d885e8d1b1dec0ca868c825704ac56d88050d3233342fd87371186313c3b64cc78bf61cdc4618a41989e1da24b8c109021e00ba461c5fb219d04ae402812b14820eec1cd88c2825704ac24388050d32332436c86cb20521aac2dd914920420ecc8a185a51995230e5208cc90db2039436580cb1ce904ae4618f2717de07f45208ccd0e6e230c402869919921b64365812b0b7645241d984d5228608a46658bef0b4a418c8369043216a07ac23b83491dad04ae6648ccd100a1a644b88cc70d56142483a812b20ad45de2f48568a2eb1d4c3b348c3999e201434c8ccd0e9e1dbc2f987370ec622c446288c30ef21b2c66451738e9e1dbc39c910b0ef545c64588762a2df1d3c3b7916d8be61cdc3b388b1118a230c625516ba16213aa44ec217113945a617784eaa2cf13640fb5165873213aa8b1c60f0e9e1e1a8b0c8b510ad1f7642287dca2bf082c10489e6a2bb06dc05481d6919f1dac45788d10c1e233c3c348318eee183c25387550f0d0f2e1e58830989b1ddc2538c4c902f149c2db8816a2b71d4c3b5515989ba002a8abc86710a5455609090a28b9316fc2e45153819615b42c045418a4615028a8c71f229f22cc8a6c8b51145452e457876a8f63005444687b0a2931804054817902ee03040738053009e451e2b191458bd2075a3ecc8590fb1450e08b90a0a2831dac373911ba23622da43cc88f10f1219e4688866a27b183c3a7913ca27f12c4889513d8dd21c743c5913b8fd2227a898c5d50ba6107a891c5bf0be6065439d85caa23f1a3c3b2511b8e3a229645388a4a22b1a643b5509f8eba427c40c4f2789ae08a26fdcdfb1eca09bc79351138492107a887c8d7101b229c406510b8ece43be87788c2a19b1ac441e509f89a243dc239909f2199441e2fd85bf031a1cdc2e590f9989e1d9a867c5bf031a433a87bc1c303f143ce25d879f001543be46288b090e71dbc3a785bf0be61cdc43950ed8eea438e39c877a92eb25d43b150d38b7e433e39b85caa19713440054c518b2604a205bc0eb016d21ce2e5887310f2231444788b111a6232c3b187850e061de2627d0a711612f4604d8091005d2d363ba862295831cec3b34805900a2d346278bd103fe07ec5604c4f900a070c0f98c4f091a137439b8c51188f1d3c2034ac1988e111456050c783ba431620d90c188c2209c854c8c51061426e3b78758a12f011c071482591a22092846d0ef104938ae3f488ae90fb234443e85de98871d5c3ad8644908721144214a2791ae21b6453886c900b2d346218805144e2f426e8c7390ecd31263a99096944f07fc0fe81fb188e289c56085ff1ba231443cf8c489ba31dbc6e8875898971cdc3bd4c498c2e16ec62586d90d563124620c6cb0d2e41da402cb4d188620146208c511c53132c3cf8e0b8f3231162f581f298831d4c307876f1882289c1038ac1036e21d46224c418ede183c3a98c41188b311425387871ba3233c46888c11ba21dea620c76f0c1e1d4c43a84bf036e07d45608113188212c43c388cf11a222bc6e89092989b0efc84d4805969a310c623820b0412289c56081b7100a31346284805988e37046228487091e382c4024e238d2e1b2c8144e0b8c2607cc62586d90f26137c3659031076637d68108deb8e1a3f3a402d01109be20126e0c4d703e531360db87530936313462287771b821f8a6e8c737189d37362fb86970ed5313630781f303e2134c08a8c41189a1bb43c58dc1919e23444608c4f0e6e08d23ffc60f096a1ffa4bac5db0a812276331823e912b17ac43ac4bf03e5215620d8829916a20a2177c2ef119d20b6265879890371974353481989ae1e7240bc1150b3102de063816e816b02d400b80b6902b1b7c38e46f18de21bd43224805988e31041d983871fa920063ba877a8fff1ba43c447f7898611a23fac10903e11fc6422882c8fd70f2c43947e991a2233a3f1c60f0eaa126c3c347a783e611c40de81c307c91d66307875509661e1a3a1c7550936101a36ec5270ad11ac646288c28d1b231c27785ca8c4721d43bd88b5118d187e2a1861d90e6186e462885489df22d443a4483899e11a60e181f2880f183c3b782350f0e0f3646183cb918a234a184c88f0fc50bbe468883a846b1dbc3bd4229836e07ca111c045045103a6061835d219500c604480138fe222f43dc40118d1a1a2c2f6400f8d7e1bea005c75d0f31001e10c868d0469001610c8453086217b4346830880070044705800d1bba083c0038dff0026000c16882d305c2)))) (q (q (ReplayFast.packedGroup 6 0x49f63cf844f0892110c93e8b8915ea34b493fc74f220d49f63cf844f08921d4c8b78aff220e2e5a93dc1b31891467e284919e9893129462452798c16232a93bc753246d20862e583f790420fda93ad0db0f8d49ce368877ca2171ce4885526da4da49d49398f9ca4eb0b4c16f8e66a4e70b64736526d9e4a49b478f527185a60b847d5526f85b63f3a936c2d51ca9069e00b81a6a4d749ac25a84ab183149ae5fe84ad19e149a693284a709662ffa933c6972279499625784a3096230a2931c0ab0ac9498602b851ea4bf045c0bb525d9c561daa2acc5590a9217b292dc6810cfe17b230fc5ad0c3d496662785caa4af084c1698222a4ab40ec80283ef1e85494e3a7875314dd49467fe813f1dc9493e2f9873b23a1493628485c8a49742d411a5249896612d467d52478e7246163b791850f0d49163a787531ad5490e3a787531615490600c82caa47f113c22481a4a47b14248fc523b897a48e615d8472a46f17cc91ac73723a1208643c8820a4671ed43f752319c5620c2917c7e91061442e88590eca45b06c442ac7531062129c1df885511a948ae87d8810a4531d4c8835227a30a20c2912d20d0ac1488e3b784ad10020f343c341ab897611e490341a58356006c0d252218e6e1d9a8f7d1ef17e5487e374878aa43b0e24374871ca43703140175219813200ba380c0c50e01485e3658580a42b1dbc34652138eee12ac3c352119106424a907c0c305954836026851ea417142480952098bd607e2350c4ab237d1a7e02882448a4b1a7c3508644802b149400a520787a611c2902c3690df9480e123841ca40308b48ffc84f0fdd1bbe37986ef0c8947d6333851aa3a7046c0f84ccd90ce162a664c6e70ede1fa48e9878901d612340fb4cad8dd61c6a095ccc9199a47d40c2812b195a17cc39e85cb09de231c8fec6cb0f0147ee4608778a33f171c8cf8582a3f321bc8cf85c6a3ef219446c4b6b9482171a56dc775107104ae56d8b6b089a04aa8facccd15b62dac095844d195a122c8f9c46711731cf40ca8efa90a3214445c51f18cd6145a8f7c0cb23db1b2c74e483388c220cc46651eb8a4e165a8f4c6990ed9479e3038580a3cb0d8c2b551e38ada20e28f0c5e30bd6075a8efc0530a31477629188b2823b046408e802ea3b71a748ad51618eaa464a4bad161110625d28ecc66f0a3d475e347918ca3ab158c28385c8a3a71fa4433876f0dce1e142ed858e8c3f142430f85c8a3a343e42e551cf80a6146a8e6d0b50ef1472e2c48a270f09472606080e2a38f16043038778a38b064439e85caa3871dbc8ddc74f2375470626b8798a37f1ba43c451bd8ede1e122eec5dd0ecd46ee3738784a373013c06f51b791a646d63588800a36717ec8b951b18ede46be3a78784a35b1d6471590928f6716fc2b485650a42141c3d990a70b8d426632f9099235718d439f4ccf8dee166a30ec61d0b8d06fe0df8ccea2f317d42df81af0c221d4c84988af116221f4853852122f2171a3dbc7b7119546a62938598a34f148c2c551a5809a14624bac737112f1a5c4ba41c5838a225a086c10d2141468e441876aa343289c2c4519f90c621da8cec8251891466e2c4871723331edc45440b78b1602dc2c0461b8a76186c2be5197837a00ba8cac74f23271dbc3c351918d961c6a667c3d503052fbe06380eb02e12b6e56d8bef15b633340c68b6a996b313c2e34bef999a17d439b85cb214e22c45b5916f03f6333c5f79181212632d23a4c6970ed9119e2338748a2bb15b42c5513f8c9e421a85cc1bd030542ce34482689bbf03ac2c549778f62221a468c7770f0d2316330851a916b22d43b148bf8d961c5a45ec0590cde091245ac5db0a7522ce2b68588915b219c2c448ab8dd212c43c548a78dce16223ffc76f0ffd22663d587c680d701ac2f64897837e00ba449c5a50d9622462be858910ce2172447c755227d212e100884a8447196c11147ad84361eb2380c21b0e011e9617587a48e8b08443a2488d84e6377a422c27721710936108824c879f08541e742518422094212ac21104a9093e108824e856b084c15a42b184260ac2159c21305650ae610982b88a1f140428745118a021442113c20f044d08b6107822c8b1718342c545cb8b7e172a2e3c5bf0b8d1e1e307878683db18440f647898c1e1e223c2c60f0f091e36307878c8b1f18342c745898c1a16222c6c60d0b1908ae107822a844b083c1124833908a20ca411c8451045182e447860a90a3223c42847d3911e1f4a42dc88f10b51eae45687aa8faf22b43eb47bd915a1ef2442c8bf1109192645f8648909322fc42447e7917e1f9a431c8a710c51ff645387fc90ff22d443f4883916a22ca40fc8b5103d2206462888090bf231442f472591a21c9241cc8d1110520be468882e90172344405452590721492427c839109d1f4644687d08f7f22343df4889917a2222445c8bd12ed20d645e88348f9722f43e5472591561c92313c8970c4d22264488626910f226431348859126189a305c88b0c15220e443860a9103222430545df910a177a43fc8810bbd214644185de8f6721fc2ef452590a2149200ac7b300291eae3d5801484a70844129442588021ca40c0842507c91e2e307878aa1271d4c849468b8c02457221bc68b086d144e0218512a157084c855430384360c0a4b9c21912e503a610d80e8a15b) (q (ReplayFast.packedGroup 6 0x1a863bb86a0a61b11f490347698ea61a743b4530b9cda3c941728fcea613013433085570a350bce35e866905e61b5a983c697126d4ac63a792b0a60b0d2c16552db8a621a8a6f3c69916b1376634b8c649bab376413d827504fe37526eccdd904fa09c46f34dd9a5b63762981c01b01c14c067d48f3d05a63f3297fc6bf241d4bf679e8e8305be3f3297dc69910094be60e881a4a5ef07ac5ee52e5a5ee4b9473382db1ca94b9616e92e4a5ef3a1479f82d91f554bd600c80270345265600b80230345264e4c9899518854bce13882751e494bc651f8b690196330273ed00d1f4a0b7473e52ef8cd20902726c041008a00f472652ed8d322d4a975d00b08be3ea2974c66d047d4b9e97380d1019229ca96fc73b25bd4b9e50280cd17554b961728f1ea5c7014411e52e1831e115a96fd123032a21ec41183f8a5bb0d2c164c6bf05914b6e13b8f10a5b30a6411e52d7804e06a296ac73b14814b4e334823ea5a303440f252cf8cfe1d82468c74f11a14b3608f811b005d4b2e02992c981820382963c0c301c14b1634792a0a58718dc31e86fca58319f435192bf8c561bf295ec6cd0d9632ba95dc6030b11263610e821b08de263295cc6f70f354ade3038588a56b220c6e651f78ada1b9c2c091f70f091ca63949124a5671dbc958c7671c561e12957c01701c14ab607092ab8b62032c73852a98c661a8a8d0c6ed0a4615b48d0878c92e34a644b881f4a54f042c088802ea54b030409352178b62485a1f1c62d07c54a8e25f84fea54317942f48566a53f006c1f25299837a07ca94bd1ff0a1d24360ee8775121949ee25281b324f60774415830903d94a2625f81f4a47f06f443a51978e76448c0ca83bf07ed225644a8798a2ef31341e58830a23f011c07050c18ada16327aec2bb08dd229e0e09196905b16b42b68523114d06b608981f4831f06b40c784430892113c8bb882d21821cec0ca9299247e3d72860cb130e722c240ed8775121a2af48da88d31c5220c4599490d877e1294860927a905b06b48bb818f247e113c2248443251220b45848abd121a243c3a98875097e17942f481c1037a07d42338739253e4a840f18e87018200bc02380531c522ccc8b98235252e231c2b38883223d4a8639c84f908f62b8c59586d10db2420294fcefb253713e4786482da51206b48bb818f089e110c2f9873b032a4a6494d882d15661d4c8e8529ba2ee063c0d681950be61cec221844f25354a662f9879f25354a260d69177031e113c2248443251213cc27c879f2486119c39c9299253b17cc0ca9234a5332c2459984b3201d4a260d69177031e113c22484430e724a64584875325124a5c59286970ed222c435884670f0240ec366847b15c54a262fe86170b764a2294cc1ad031e06542f9844f22ee1ce422192992537490c8e85299835a063c0ca85f30e7213043cc874b23a14a5e2f985f716494a260fe89f4917f07f44f941ad831e45dc2278aa70e7617cc2218a9b117e06b40d98a9110ea2a749138e291551489e3a99226917f113c8bb844315361d4c0c78aa70e7617cc22488bf15521d9c4588c498d6208d245fc753154e1cec2f9879f105a2a4445f8697154217f4551861708ce16ec2da910b0d9627845528a9d210203c436c8ee508f648ec09448bf8f3e20b454887530ed222bc45b8825114a312454e84c10f361e6436f85e30c2e168445f8aa2a2ef063c39c917708864a245d187530bf62f1c94ac6cb25271d9c948c8b10d621e02944c443089248fc0c7917725121cec0c88f5ca51b1cec0c8928ca51313cc3cf92890e760644946928f8ea61d3c5d2528d8bf64742944c5fb174649145e787390ede1d9c8d688af16921fa48e1878517961ba49408b84a2ef063c91f8449031645dc27c84670e723bea8bbc18f031648fc2249176a50b368c3758d22a507131c08981f6a4fb1ba43738d20a2ef119c39c8f0c90a321443b55153a36630fa7aec4671e1931162fe85bb0ad120b62658c4510592a36307860d1519248e276879890c3131c0fb418f90c217cc93e923f089e11242218467031e248c57a87370ea61d9c45886b10f0240ec40086cd15ee11ec56a4cc78ea6331a491c18d0e6e3c3248fc5fd0b76185a0c7c5f304d62e2448f892315321cdc3a98f0d0ece07240c788b11c72429c35882a305220a7415485c71ffa3e6c7ae907b0c9a1c4433b822b0ef21f943b9877111112bf634b8d42948317cc52085ca90c311244308883250a34c42278afd0bf62e542218d2b22ee456a430c449172a49f443092830d2e35042fe8d470c2e1b2c8a952839146235422492851a62110c695927d25063534260879b0f321b7c2f186170b4222fc6a352838ea64a0c84d84bf18294a16224844f15fa110c6959285251a231c944528d8bf61d4c8d1528988924a22945c6cb0ef94a266a392878d961dd43be52858eea112493e8b951a8e1b2c3be88cb10ca1a5c6a085fd0c2e454e2d085b50b76352c8a98a62a4fb113c224844309e613e427e879f24fa34ac57e8d4d248a17ec3b792851a62129c4188fc711a6235435888830efa1c443b5528588921e7c93e8d4d088634ac2278afd0bf62e5492284f325062354441876b22ef1a3c34b8d41250a17f40fd8207182a298c43a85bb22ed4a16055820714c54a0e3b7909b0f0e470c60a84b11a9633b4940c12103e9) (ReplayFast.packedGroup 6 0x1bac860540b802e006409154098bfa16d436e439187320e444025407a2a21daaa02c399072620128f3d1e70ef9486644f88a10fd2217c8f387868a4b14942fe85b50a4e15842b4804d2431500e39c91fca80317ec3b553ff90ca22a29fec5f70a121cec5b553fba1de1de29fcc7530e9e35829fbc7390e6e34ea9fad00d1f56117c80053f38a0a17b29f3c0db01ba00ba65ac5f319690976088825d27cd4fc61eb93ec9c9339e42e28e48a7df18ac31986a8a7db06d40c153eb9de613a49f4cfc91fa617147764ef39de640242e2900ea28b17848a253e78a5601da9d0c0a918924e829dcc49327714f962b4856327c7198428f53e180ca011c05853df8c02075c0568452a7bb17cc560514191a642a423050f58b7e22026f3c947129600ba495c92b124e00ba456c6971bcd1d9637386270e3a1744456889e8c4f1d3c8a0461d8bee142439b861d0a75023e87a8626811b0234000808e8d8f16b4363850b0af9174e3b285d30ed94f6e3a78739080d4f6645787e927594f5e3a7878b8dce1e2c51390c0a72317cc9c8511b8e7617cc1cc8699223647a29c8c6970a1232d665a876c95b7077456d52c58be61cdc2e3876d0a0e4b124a8c5f32721253e4a78951005d4f560dc809703ad43e62fb85090e7643e29e9c49527894f4626981f2a79f1d3c2508406a79b1cdc2f9874f094246128d4c5b723514f2e3a787770dce472a9e4c75d0eae0f929e3c6cb0d2e16b42b6852323354f163a78737080d4f0e28491f68e9317dc46388830e914f0639b8509100242d42e353bf822e1bdc2ce53bd8b4a1c6a888d11104a14eee34c869715994ee624784951841264e3ae8992a5e34b9c97852b38e9e4aca30fc5f10c3d4ede2fd91e8a683126c9a048ab8eaa22aa986c1bd03e149be268930c912b135c44a526b85a649ba934d26b0f0649a291dc47b2475481e2689206a76b17ec8ad47258b821c92425c20510951f8e3b787e2a60b1afc9825317818a4c5a96cc04b25b147162fa91c48447083c11147a584361e929d9c72b0c7618d437e879c90e7183c43953b1836e21d29d6c777092a458a9d3c3d90e594e76452871ea3ef1cdc87cd0f90b8d22462b68890912715b44494ee381064e4a624c6370c5e1a92311c73d0c45272685a85ca8c47188c2e549798d961b344bc49c791a623d6358877891e716948fb48e38c8218bc39f89c7275218f40148637004a079c471812511ea23cc0fe894301e23b943cf89c9274d23ce47a88f318924e9c3cf90810d9623c2624d1c31883312446949c98df21b9c77148e3938e238c9d689c711ea2722471c5030a0a18dc31785fd0b6a15842b186a5015a238a47ac73711ea07f44a549c98c5e18dc35186cb275241d434b8699031e25b24e3d3a918821e7c82b92c91392271c4ea89cf20fb1a5c3a785f724ba470a4e4c6370c7a1be431786a30d9627244e589df13ae1a5c373907293931904317873f1391415e31e85050c6e16e49ce859893931b2c31786370d46140c31e86f91392142434b9056939327344e487370dce41f2964c5030a0a18dc31785fd0b7615842b180ab0d49310632086370c5e247c39f86a3003e00b4014802518824b244e386970e6e41ea620c6cb1882272c9d7c73721014eb649f81fd11e14eae85a8780a75318bc31e86d2a74f25340fe88f6a7231cdc9c853a5815a4e829d1d0631fc61c1c832539d822e1bec2cb4f178df6167a6f6c2990481262e34b890691fb1bac373898a91c737b447e820111c537b60fd81fd11b922366ea939d111a3c5c13c8deca743140c28286010acd4e7e28293998eba4e62905c5a324154e766ea8e011e5609bc7b4539b85364dea9ccc1bb0bd94e5e4da850913854e564ea89cd0a12277a9c9c5a90a82215e42b871ea72347342e551918b624642202c47d05760c44202846ea71f1b3438d538d818a1afc98b52318bf648c48ad538b8bf61d4c0d8915b115e209420e40df8042037a9c4c053270f199c28f5385802e0064096538389522fe29c0c21d043611d2422c21110894dfe03480aea5df0144977537d81860b1a9bdc66326f30144120537788524dd63418262a6e71c8c1e75365807a4d929b8c6630542012c1205357852a4d5a9b7c08926db1efc3f646d78c661b5a9b5c203166d4da62ae80b0a6cf00f405d9365a4ea08b29b1c68304cd4d861338370a6bf01a40328370a6bb28942498a76a6b707f453f5339a67230ca9acc4ad1a9d4d5e341806904cd4d5635982b4a6a71a241315351833a06fa9a7c06f04c14d360348264a69701a413053498d0609929a3c13100ba021235cc6b917ca12bc63c46b9896a12c45eb46b78d6e1ae493c877ea68b44b499853438942126c24a8c18a4eb49d406953418966129c611533f83c6034a99ec1eb01fd4cee02f932ea67312946ba53378d12099299ac05f04a54cce09780e0a663018419e932f8cf20942915c6b524554cb60608124a65727c450e81fb140d4ca60328124a45748ac1cf53278d1225ca992d13505694c8e037812ca64312ac25a8beca63f03141ad82caa1d300fc28790e901a94c7603a806f0b31481635d86890b26481298dc03d210d4c662a9851ca45748ac15a531786c60b2a98ac84f0f814c4e26381aca6231bb43c452c993a627440174435808e056c9644181830210d41f2530f8d761b4a8cfc5f1233d))) (q (ReplayFast.packedGroup 6 0x44e42238ba28f0f41142f981ff04061cdc9e688f917162e5c54c93c1291a2e3c45891750f0e2e2247cd04503fe080c2f988f92236451c3a9890d27862ea288dd421115a111c47dd419154123e627388f908a61154056911a91f341140ff820308ce081439b84e7090a40ec3d085fd0e6e139c962845b13c223ec47c8a9d0bb2508405591d715494b163ae8737207616fc30881bb088e45ec96281dd092652348768775201e20f4460883909b61e4c21484eb0ada40dc7bd832917054b16a7c8b54a08b411496281ff178252fc5ca52c5a08a4b140ff82031532505455052c5a08a07fc39b92c527222e3a962c73703fe17cc9629147252b1d4c94a53df8be62e94a6b8bc2a58b508422388aca28f50645ce5045a08a451c0ff8203154d451e8228737040a07fc10189e1153216eca01942111961a3c34c8879152621dc05585070ac94116822820503fe283c5ca80a92272500ca108447118223343478ba310ce210ca048c45093213ac5e58521298144e6a7c8b5ea08b180423385f30e6e08140ff93cd208a28045cb85bb01521e1c5c48753246a47dc0c28507228d1e1e30081bb088e1d748bd8786a08b411488d80ad2271446e39b85f309ce500c46588c710f2220c2e592c5030a4f7a822d3cd03fe081427390450f42247c5085045840a07fc2238737208a12740f584e9223653e45a7511b8eba13443ce844709ce541424595012236540c4fd55059fa60d5c767511b8eba13443ce86df2a02446aa81c5bb074a3fa2a80c2bb0eba13443ce86f70c024e7c0dd85a10bda11dc295821d07b653fc2d28a0ca9ff02a41d293e702f141163ae84d10f3a1b7c223873729fe41142dd911b13f553fe0dd875d0c0245ec22394f90b4a2d723c3cb5117261b2c2d28786a9fb1b2ca0354fba1de4a1aa39c69728e553e634c9420a6b312cc9ac54f78a1221da3c3c3990d321e1aa7ac5090d2e221a8c7c69918f921de2f985c68f0f45443b6457f90e221dc3f488630afe1e1a3afc75f231d53ce3ae84d10f3953c63a988011182231c46688251106210ca77c41f0ba609d427554ed8cce145a443c5f7110d433686684eaa9d7149c2db93e4a9bb15b407894dc96d717cc5b554e9a2021f1aa73c257055522d60758598910f171c43b90a710b222c445a486f8d32174a34ac5a710dd17662d286cb0ada18440ee8775100247ec46088cb118e17342eb85d90b82170c43394a110ca220c3b1858b0dc61b842be85810d2a03dc07d8887007e1ec2a72c4a12329538e24c900ca9c322848c854df87122bb2a6ec5a70b15536e35693e4a9b31a5c9da54d78ea64f0aa6ac5fd0a4e16d42b154d3845e1162356c5050d59524639c9490a38f217c35891c6a9a316c41c49410a99f4f940298562a99b033474e54cb8ea629a2912c5b50a4e17f49129408a9930a9422d54c78eba136c3ce54c58d2e1c7aa61c507009a32d43479408a98315b42d2870b0b1152fe34b9420a97b1b3c2c054bb8bae22023f0c8810fc152e636594b78ada47eaa5ac0eb2141188e0c88622a9671dbc3ba8d748d47197435154b1908a017c01854af87fe11d2a56c75b0f3952ae2db90a2a9531a5c2d6871ca94f169407e940ca94b1a648d1c7172336228c2ed91a2a947174c8a78716a94315b443388390bae22ca3a0c6310c861d02a4fc1790b2605baa4ec051289120ce4198800a93718bc3208740a933004413354978bda51343b094658c525192782ceef1e0e1c4478254958c6e19043b093f2a92718bc31b86a2a9231cdc6a64f178c6e141431e8f16a91f18c431c86a4a3a317cc8e8457f8c0e15faa46c61103ba1dd42bb548b85da1b62a44c0650245476602c91d8a1eb15b487a88d2a4b31d3c3bb84ad119d47a639d819124b247a2895c62b2255521e20680550485521634c9406a907157435550ad86be42b2a40c0c1024549762d69406a2c71d3c8b1869924b951de34b9476a8ff09841318073002151f63678395019a39d276ed04b03d63b72a3dc21704360c3aa3cc11104b20dc2a3bc389227951d634c871ea8e71a64649539da73a23226ecc6991bb123162a888c4a8e305fc1ff83e4a8df17cc869546d8cba51943d4546b8cd2090aa34c6bd0da51ebe32f87aea8cf197435194658c661b4aa31c065015d51463b79450898b1e7c005c4c50015518618586d8a8bf1d4c3a78c78a8bb18ac31d873ea8b71bb4959545985fe1b62a2bc0530a3d5156a2683cea8a71aac83b51fb8eea2b6c8fd5451938e4652a27c3050db15136316863b0da54fee76b81eb20852b6e3088ada8ecf4fec3b3544b858211caa24c66d0485511e2bb88d2a48f1d3c9235203a4060dba1e7c6650e7d023e20d841f079e19ec0475445822e166aa21c2bb06dd510634e8509196950fe260879aa87b1b7c95940e38622038aa1dc7370e7234aaa1cc77524e5234625688d0a86f13043cc54358da203342c054338cce4982a18c28d285f01a405845778d62429c2f987370b8e15dc87a542d8cda1d02a15c66528534c3c3ce54278da21e022bbc5770ef150963478568a8471a3c2b254218e72507ea01941da1de174aa0dc38709221bac275871d1083229442054198e6e4e42a0bc38707262b4aa0ac73b27214ee624c84931aad4d0e9a193b91851504e27590cd0f015046375940d23321c6aa07c5b10dd650348cc9190a81b) (q (ReplayFast.packedGroup 6 0x42d489141c5811e1db458e873727222c5c48f87a10b761b2c2df8903120a071458d85a50ada47ec586920724de1b64205906c838b1d742dd85fd0a4e04348bd81c5013e530c2b14edd8ea646a2535c7b30d1e1d8c5b588af0a0e21f42908562927b0dcc0378266913706cc257911284971dd40d981d90ea6129486283c7115e22c43ef8825105e1ac40f6841f08c62004939877d0492092c35980bf056a1cd444d49359632500c57c48fb8e7245d23ecc6eb23ad072e0e587d90a811db60fd808f1772071c39b8bb511f616ec2fe85fb0eda2e3423381a5032247a47818b570b4a02ac5db94eb298653523b6c737176a23ec2dd85fd0d961db434c8b57015645e421f8b9a8edb1cdc2fd92910ed924ce055845891f723ec2d68bb2925308bc1d6831891f753d45d948df8bf61d4c42847eb845e0aec23e83108bb346543f5946e8a1b1b34948412d8f42247a047c1ff040a023c03193cd141d018e04794e511aa20a444188d30d62429c3b7820303fe018c096850d030a067c0ce946f178e49cc5b98441174606cc2ec8771889a2d7a2eccba323b6223c5e08b85074a52fa286d4e511aa220c3a7844d088244442ff94e511aa20a444188d30d621dbc250874f1746251c4a58bc716be06cc20d888f24e6476c1de8b8516e62f042dd93d527da53fa096d3cd154d023e0ff820500c623ec98b812d140606cc24c861114061d4c46f88e107d6282c3658a0f089a16fc2f98737246e27ec8ba91f70ece53c434c808e825b4c5c2ff88fb03fe018c27385d9025a06140cf819d0a1a247c2dd80a90f4211341ff8409297e11c49c084d5236a0eca286d4fb089a3b72096c5d9262e17fc03184e703ce1134286891f0b7602a49ea91e1228a31142b193e50cc2006402981710f421a9433e91eb0f3a1354096450d83fe23ec98b8063089a4f0c2ec845d07d6184482588ad29f624f43a98499036614345ad8bbd178e17dc6e685bf10a222bc2908523104a2f1420f85b9277e09245c0450d8ea61b2c4928933126a2f042df85f30e6e29ac8fb8767011f214445d850d0ee61dc43f8808f02fa106a492c5f724b9176698b85ff11f607fc03193df030a067c0ce94d729f616ec05494eb081217643a99237175e2f1c5e592870b4a15b44608da915b517665d1892512522e645cf85d9174153ee49e8753246e2f045e385f70d2e16b4a7e54d783fe0de4a5f893d0ea648dc5e08baf178e5306a7d8dcca97f17fc2dd80a927ca05e48a4852b01b624ac93b8de6a7bf07fc47d931727be17fc03184e703ce11349e194bf123e16ec05493d523c24514622856327ca198400c805302f205c43d086a50cfa47ac3ce8353025952fe456858f09d624f439b883f0ea64ad45e053df892612645cc53c38bfe07fc1bc8edd0b7602a48a48179228a03749f24edd927a1d4c76e839916b22d7c2fb93c2927b24f45cf504ba0964f7c5e454af8be61cdc8ba9421a1de20028edc5f723b54ef62f9873722e94c5e47d820303fe2a6c3a9820303fe2a8c3658aa7235317cc39b929291f7018c2209421040607fc1028063155227843ae8aa3295e0f4c268879d0dbe1b2c553873711f649bc23b86bf262e1e048d488c9154a22949de54af95462a74249948da19a4a1aa10d4210882018aa10d421087e018aa10c20303fe0e6454953dd806e08aa9e0c73710014e3e26a922188fa48e28f3c49d19e147761cc8b5ea36b06740cf93e50d5a0b04a5751478a0e32d249dc4d5127544462f99220a09707fc5e7500f8cb608b27d9c7531f653f66266893a9f67061491b4ed18d9a1e02594cbc10b462f2a539c49d09322de2535c75322ea373439b8bc0927b451c5d1493b88fa3d723edc7db0fba218c46691e68bb31cdc2ec49398b464772378c6f1298d1e1e1ce838713d1018e3c3806303fe2e42362c69d0ba5018e03187870e7207fc9e78bc880c71e1c0ff80631721097607b897680c709743c380628cf717dc34b85230b7e2142031c1ff0e7218445cf8939127a2f1c3a98499036616fc2f993dd252647dc45788bb0ca61b14412887d1086107c20d938f09d619ec03183c107324442303ca6b121a29ca2c7d16b0ba514be233852e89b721ac2c7425d8e7207fc3c3825d09b62eac9c791b5107914be242903a89b71ce412e846703fe1e1c2738b8109b62eac249846b890a403a12ec4670eba080c0ff878709a21e7412e831b093a403c23585fd154606ec22385ed22f61a1c37e862b0d4a412c34c8b5a88d70c6c27386070bfe06ec22380050bda10ec7c0852f08d63b441988fb28c0f139c590845b070e1a5c7ec82a520950976268875d0f3a119c10181ff040a1e1c27386070bfa2a8c9cf8b8112760974807493b840a07fc1018aa309ce07ac274950504bb06ec49d848b14160aec1d285bb015205e412e847707b64f9a303c1ff040613443038b2915de345422386970d56412a594c4d10eba1e745518b29088e3b761cc8b5a8c0f07fc10184d10eba1e74274860717022ca622386ab1652324634c869719212ca676e83571fdd181e36f8aef16421bdc34b860716514e3e24e92c5870e13aa303c5d30b52148c45788b110ce1ac42c486070ef5475e38e91990b1d44e615286aa8bbb17542ee511b87264e3a822c77d0c0e15f247cc8a511911e1e3c3904511f207fc5ca48f983fe080c5d78aa7121a) (ReplayFast.packedGroup 6 0x50429ebc16303e14e3e0909166a5431b2c3b7882d10d249ee358877ca1cb16e49f8507f8372043c0f8478b8b4a1e2a0cbc17d032d40167a18efd07da4012716ce1b0a6e40726a5c023004e049a695c70b0e2241fa694c019271d18e648f8d2908f6113c9d0844b0c720ebc27980a90b7605e423880dd21ca38b2694c44f274218e41d7950701ba49ec71681852542247c22793a1088a112c27989711a5202a430094eb0b761e7c0bb80eb1a9634ac4398d2c9a9753fc91b8c151a6235346a584a5236b16949eb4d29815218046088d291a8e16ec30881b323694a86a8383af01ba49ec950891e9c5b02a43008e2d03ae06d49f352a18896111422784f9015218042dd846727ca17a429587392a1549ee30080a90896111422785bb0c2e05dc9f2879f09e603ac8a28229030a49ec636887318d549ee93d950f190549ee950950f24f631daa87d45f249d5436a368318aa1738647e9827f04e640b47bd925b04cd5426943856d0b7e49e23f0d4490ada1f829c7c0c5271d4a86a2f8be3249e2f5231cc0a90c0218c431c801d0056113c28f844b254206a40eb52a181521a94950536da6da088aa83c0a9075e16ec0bc5505a1fe090c3318566aa071a64a51550180d209a20fcc4d70f321e6c2f5938d03f14c5698a850ea9ff1d3c3a98d2ca9fb0e0c7b254fb918e220c88854f5809653c63318242a9cb0314163544983ba06cc25281eca7030174019813101114c2e98593809dd320649c68472868709241a14e57881e5122726c061064e0942723ce4d1dd2391c0218e569dd300ec01f8ee8a617539498582df1d09539617282e11cd94e0679f93812615535e25e84cd08a9530e3aa841ea97f06dc0f8546b815a5022a0fc753113550363ae879ca7e304542cc85e903e14f860db81f6a7bf1ad419b82b2994310a46504ca78a6e143a651c0bf056132861b2828504c1327e51c820716c52f9e64f8ca9194e2f9c5b18873025606349138ad2993f329c65287372722328c48f879f16c604ac9ea820915a52f9e39b85f3011e4f4c5f38ca10906327c8ba8e2b0fc54f56095808f17ce32943658ca70e6e4f5445886b110021de4650876f1e4e32a29eac7370be645d44378c9f088e2012913cca70e6e17cc2228c9f27aa2f9c9d8922719414f5625994510d963292970d2e108a94d0e2d2940c937b26f49a147698bee1da2926c5f12499422e0ad93e09c5b18049ea443388660d64236908b1c5a0b3a35bc6b30d6d25d62f88974a343168c8d04ccb8b46332a3d3c24b0f4d4f0e14783b8a77313543ce538f862a51ac187538185c6395298bc73d1da13af63b7877c828f38fc0a38ebca5231dbc3c446858d0a1d82939c4a91a9d205634c839b102949be34b8716a4bb1cec8ba52038eea47a6366877ca3cf0e248c847638e6e1d8a8eac73b2246429c45885d29c4b38947a4826f1f0d412e82588d2a36b17cc2df87530d32434c42888b10a42429c8ea513d870644f284ed09d03d9466e92d86a4a2f3105c22951478eee233a889c68f0e2d434e34c915aa0db06d40ce81d68c0b16b441686e70ada148c43591cb0c0a21fa825d0a908c53f6624c91e69a6b2e8c2848b9e919f1d3c4674c4f80aa08f2535c19d27e10db615d836c9383087410c843a937b12849dc492587a63f623b6c2732675163e1cc86990b1d1bce1d681768d8b2e5c0c88bce8497087410d846e838b1db40478611038a2c646c585bf0e6e17cc1258d810d2e1b146ad81b30ea61d8c45787df0fd221f484d85210a4636346c485b9277e34342578599176a03ac0ec81ec8d8b1cdc2238c89176a110469b9123189e1b12125c737124a2ed46ad8447088232248898d36838b07141258737137a4e4437949bd8e6e17fc2dd80a90d9627048a29425137927062f98737030a4eac86949bda28a451c2b14925815216ec2f985bf0bfe18440d9875314d51bce1258d35011e1b2c76e8d58849734d40e2808f1772357c3a986cb0de636142fb824b27ee4a4a125c24b089a3232125c5ad0d2e1b2c3a981b3138226f48ed8925115e22dc1258379071e0e0c41287e9114a35cc0958d1121361c5c15d8d930dbe24ec26a83bd24051bce04786cb038a16ec05486f308ce4fdc69d9403118e220c2e9868f188a1594a04914524c2363c33385a520d91bce0e2844d123e1e840e280a90b76023c69a8d5f177217fc6468699209617448bc8d8f23d65024a6a86f30cc21a928bcc7a101521b2c4df89c30b4a15b48cd86df0dd634448bc819f033a4f942f3852b0f3a53fc26a86d92353121c81051798152075c9ea9145036a158c2b493e529fe51b4029812b218b0344747504b8d321b2c3a989c1137a456c457824b104a35cc44d8d1122864e3c6c7812b0b4a0e3ca034d359a6a50648624d35838a111c04790c51a6a1e8448f8d87190e1b2c3a78699209534d62f987370bfe111c0dd875d1a6a16ec054844103ae45ec0c290d3214e13bc45888c70ba61a3c2b28057035205fc40091790d3231ea8bcc75d09a21e7421d8ddd08ed34d639b8bb3190e110469a9113a246313c43750c5838a111c0478c8d0d3211049fb941f1a7514f629185a30a7924d642c8540838b1db40478611153e2c7439b85f30d964e4458b85fd0b7624d40e28b0303661d4c825868f0d321ecc0558acaa09717cc39b92910ec524d657c89351e07))))) (q (q (q (ReplayFast.packedGroup 6 0x27ce2bc814915011c9639280c901a227ca399c73914011c964f080cd15450f063a9873307821c922eecbc90bba082459645ddaaaa352439c95530bba35ec6b390ed29de231c64b9557910621baaaac4411ace177439b8da0aaa71ce42ee808f1ace120c61d54ef8412111c59645dd882e1774aa98c968bbb023c61d85dd2aaa35ea2eec7531002123c46088c7119a209444188430bba53baaaac753036e08a49e8848d1a3e0e0412484eb107620fc41288830bba107aaa9cd670ea6023c61d81b72aa635ec11493d1091a347caaa8d990bee4b168ba88bb10864b12aaac5ff011e30ec0db80ad03ae06148e88da0aaa7123c871844d1a9155462da91eaa3ff196c28891ff0445551eaa3924caa9f044c8b3554d8eee1e22a1ac56d2869552e4149130a30b1cdc3a79184aa93134c114554790e2219c49c554581d607d2aa1c02101c11a560658694a47b17dc39b923c90c306dc43053d7836e4f5aaa0c7750b7e1cdc30588cb100154fe2c986fea337198c8cd553d96aa2d845a784b509622cd42418b52994f1934653553b89ae11caa88c6790d6a0ccca885539a20643c46ca86210e8954de7d48f7506623b22a9ad5351e2a09dc7125535843e09f471254ad84c64d4ca56553380de0d6c13046278b56189aa95d033206e1c0c816545d843a086c23b4c0f981e142460a54058546075a3ecc0f30fb146763838780a1c71dd43a990e3221623042ea919ca7bb5014095838f072a28c2702ce79028a38127eccfd927ba30642488bfca7bb123c24b8bfea7ab04e40998dbca4e30514700526b8d963092913c1b900d53f662498fd8a37f0b7478e46d78c521b5a88ed45d22393c7e39b836c994b19649ee4c9f9b92051471d4be78e6e1ce460a4b6399fe30042528cf288bf117c197841919e12b4e2a580b0951706ec0db84e0947328e45698be7193d28e65f38a39194a1b645b180e5151532a607594be951f123c2754a8ba7aa1b2c0658e9d244e1e7c6544a6d94da29f6848901f0e064082536d02320561c3c8184a6394c649c49358f9c94c73c9479f82d71e3d295e39b8801216a51ba524c29b113928d6a25802e8b2b16540944a2385264d8a46cc1d111b127d601b9335225a421a46cc04905460584a314005a8fe10bc00248958dce16ac3b79191113e101e43387e91166176c3c2436d8976298c2038a7d14ea1ce41b684672076063c27b847b146a3ff41c78a48897729d42038a7d112a130454788d913ea12ec53681b1097e288c25e8a570ffe2354414888f2a6522562038a7d031e2a2c21e88952a76288a44aca3514da295c124836d14ea101c53e81f3112a179454784b1237d2a2e2038a7d06da29d423c84ff2a76288c0fa834908e5283e36f943e91b3101c2258a7c86db283ca958a6d080e29f453a8a8b2762288c3cf8a8f2136236418488d51052234c358876f096606cc3a981d903da03ac8f48a492a7a28d444d94c314ae091c25e83a306d92a2e4fa9535151554ce0c78a349517101c53e879f151e1dbca958a6d0bf61d4c3b588cf115e12cc25887e91446295c8e19281151554aea9989f514ea54ac2418a22a6930a3c9a4514181a21b447424a75aa6a29d446a88832a722a3c3a7876b080e29f48a085fb2a6d54d6a9e8699146929d6a9c8a8f14ea101c53e9535228154f6203818f14f954e62038a7d2282283c7149539144554ee2038a7d141e54e60fd9537889627d2a9ac831087a29b28a0d5351446450453a8a63080e29f4a9b84c5151d54de39c874f244554d68a084070fee29f2a99c407088a29f28a0ca6314ea101c53e8a6d2a66288c50781db1c522a3c3ba84a7228154ce5368a75121a298a8a0c3bf228220c28dfd47f1f0511ae3b791be880f101c51181ff141d101ea9a840714da2a3c24d846b14ae22ac1c3916888d7283c203846b14ea134ca995535941e101c2358a7509ae54ce1149532a4cf0e1c93344078386101c52b84d903e5101ea9a848314ea12448c08a8f0e9e101c39c844114c5503621f940c950f01d4132446baa6e29b4247845d09ce2a1c94388cd108613ac1cc8387011e28d452b8a2309be54d4226846aaa6f29b42478a8f22c2234c3589287150d54d64fa8209141d54ce10489f488d7298c233873908d520ce3ba83bf10650bbe1778830aa6340d47a182db1f6154be904879caa5b1ec4403552b83f6283aa94c3d308ed5036a06875d264e10ea86bd0d70e89549e3c9836b0dfd54961ad868312e5548e2ff8616aa431564355551f8bca10bc039551d8cc2515a9a2c1bb0c021d7a988c68300e7001c13380730bd9400e2ab93109de34d141154a558286161c52a46b385b61aca776c1fd17653bae01080190161397e7758f3303c6397c1368e6c9dd73b9c776826d1dd50fb61f68ef09e67078c72a4ef19dce3d041f88f3287db0fb477883ef1df50fb61f983ed2005546e0108019015d1ace32a822d0fca43c435987448cff10b433f85e30552546c15486aaaa371574a8d862d0ec21e4430b551b8cfe1a9277ad51b0082011477a551b9dce010c79c551983aa157c05a419982fa0662a8bc65907e60104115536d80724db40445515817e42aca89c1030fa2201a404c64f04551fee3fd88092a23094400482b4aa1f4b2c21a8562a62319843545281898e4a02513ca272621542e46995078d624a1a9f8c6cb070e) (ReplayFast.packedGroup 6 0x13f47bf831f1ed1290e0db9283082e4d3ca5f44078dce101a420c8410e3528f6abb820504162cda51dc5230b521b9c95b91ae942b14c425d48b38b6622ca2c8c5910dfd22ce24f9266913343dca79909f271a54a424547e189be044c9f0460b8a46168c1c386eb2952466445945759132034a27dc357076d12ee52184bb0aea13ec095860b0416081459b8f27090655245ba8b6714720e145b788ab0dd2235c45291908c1713ec095860b03fe07144fe460b89f6182c7938229297e120c24680eb0fc229145258a3d0eaa1e2c52385b50f42548a3f0cf270259182e50a8bf7015216ec8a48bf30bfe1b643058bf5231a450c15283b28c171b2c2d290210916110476e8bea8aef1694365876f1d7a1b9c20388c089f74ec42bb84fb10ee285227dd3b10aee2fcc365812f0b622cdc07287e109f61e7c5fa8a3f17f115de30888770c1627f452281d914761e7c525876f15c6291c2da836d23d615dc36f88d323612b8e3b7874f0b4a15b48e186e717e2472a51dc8770c16291436586d906da40d423c8a3b0e7a2a3623390808c1721dc07286d903fa2dbc2d886cb09f62dc451f8b750f3e112c5b98467275d13ee36c85b50a4e548c747814b0b3247ac7f2938d09f613d42394575948612ec3058574947f1dbc571460b8db2182c43b80e5147e2a345b78b6916ea16c4365877515c62dc42da95231d1e052c7f284fb20412b8e36585b10ada1b9c44a8407029621742c04a8d8c1628fc43b80e50db22a346628cc125e21b2c3b785b1088a3a3c65985b50eaa23cc6614a8d83fa1b645468ae301961b2c7428e9d09f639d41cd8151100a02b46e24ae399ba336422286e71972129c1e5844b195d2a3636c85b52a462a345f984f304512a3606585b10d963a3a51fc877147e27f40ed8a8d0b6a21dc8f58a4514960db436f860f0eee511c8d84a8d83b621dc5228a4b148e2a341b687772a112b7693c928690ef16ec48f84fd2291182e36c879f1c52247ca9180e50b6a13143058a45147e291c3658a150ada36e456d88c1250d182e3f0860b16d11f8636c81fd23dd182e5b78b3716e62dc45b387750c2203c40ee85bf0fc115d652184bb025621dc2ba86d913fa03945b78487073a1b2c7428fcf028a0eec0568e148aeb21dc095820b147e076c51f8a4501ca121c36c86cb250e1dd46d88daf1d0a232c305856d0aea291c2da902090ef1b6424385bb2292247c0e287a110ee2b7459b48778f421b6456e8bf717e62fb40ed87370d964a1c6d890212a82232c2b9887910ed2b760db81f309be1e4c1d98a95854a29b2521c4bb16da2a540958add19ae33441058ae314852fc6a5d88d295c71d3c0e28bf1045252fc872848d01d61e2c6694add99a212ec5b68a950256023c5f88f27197e2b74460877503b6121c36586d91b6236bc41c820b0ada290c8728cd2952b12ec54a8bf11c524ec466b8cbf15ba23043f48831088a32da56ed28719a12a5625d8a9519ae1e7c66a873719a21b6436590810896119a54ac4bb19a21b2c66a873728a211142598cb689772a5456e84bb025608245b64ae18242461a54ac4bb0256338c56f8a950d96389c5718ae51d7a23043f487e315ae07fc55690e503862b842d28cc895c7337c57191811dba2b5a713d15f1529338e25d812b041204ac9b5812b0db22dbc3658ce30c2608344fe8b7321ca431c5b891810b4a2d9c39b875323a211640e480ab1c4d431e5ba86cb21ca2dc42d286e720d61bfc8c491a899c7247caaf4cdf811e2ab225dc4bb2ab91d9e8d888d710da551486044bb8ece455436c90c71c521b2c25d8ae50ede1d3c66f80e513ce032c2d888f31d1e16d45704cdf8e9e1dbc36590e515c62b8443981e311e512ee36c8e290bf612ec2dd90e50fee4c4c51c86ff19be338c65e818d0ea648d266fc6cb24fe1ba466f85a520d512ee1038a4b236628ec93f84baa2ab1d9c8638adf1c52337491191c32362336436f86e90b6a455451c522391a6429c4618cda8ecf2dbc8638a950d9638a45ba876f0bf61d3c5b987370ecd431e91190c7166d23d639b88f4a18f2dbc54a956113fa247c3cf8b7316ea1cdc43986cb0ede46b4a2890c716ce12b40d58b68aac3080454a5223aac62ab4ab08adf123e1e7c5718ae510e61cdc3a786cb032a488ca288ad515b212cc0d58ad6aac7081c0fd8a152ac6247c3cf8bf8aac749fc5fb555d95ba2db4aae8b6d2ac62fc471490e519ae334c8e188d3214e230c66a555d840e290a8d0c75509624682863d0c72ab955deabb89fc90fb21f443894f6aaf716e4a9155798d2e2fc2abbc1ff142931360fe8a448f1b0d24a7243cb8eaa1ddc62683cb0f1955d60d8888eaae7030484243f7a24606541fb4ca78072329aab8cad903f62fb2665c509199555be2149352aadb015c28c555daaba2d92ab5c1d3039a17b2ab4d34f03e94b563a992d4aacf081c1b6556583fa0db296ac19525a9431e0c590c6aac707ec5b6556183fa279a863c18d196112663aa81b309321ddc1df90c6aabf08344fe55478dda551aaaec19103162dcaaadc33100c2365407f87d10ff1544e05f83390b0e544c15c555986a24cdaaaac5ed08625262aa9c213017e017444543df80860f7a129c05f0cee09dc129537380ce073c057484f82fa4dca3e0c84f0f82022aa77c2a303a2116a6f6c04b1bd92a060198579194d)) (q (ReplayFast.packedGroup 6 0x16fc27687750e6e23dc4828e2911e252e448b49058e6e17cc276894d0dce4ac247bc7370eea16fc0ed880112d623043f491bb13aa23c671488e312b923a634b869912d9216614f94868c3b1cdc4c840b38c3a4b2430e80b309da262442c81db128617f447888e9120923c630688f70eee4eb487a88f091d34e7ca5788e89287082c42cc5f30c1a007c0168029004a24fc2b688590e6e2004aa0894d118e250c4419175230224aa4c4c94b0166241e105836c920b082446e48818c024e6230ec0b309da220448289890412241c4c5890f0a4616a430e890893134c1c4a58737130f507440048df8362237a4b5c7750c1a15b456e49058a0a17fc9cc8905133652bc4e549058a0a17fc9cc845d003e00b401480250b5217dc34b89051bce07fca0d89611312137c10593e1022629d2482c5ff003e00b401480250eea1cdc4c8874b0ea6023c9f981b7129d2206059863d0c6e1be4a4984ed0a061e843ba8881139a1a5c9ca905a91034eb437388d320f21ac434b8c4b139521fe104891490b3007c0168029004a4f4c6f346ed822652fa18ecfb11faa0b5c81a40b3863a02cc0db85ff27e61d2c4bd89c2816702cc29dc99d11d90c764ac80b311da07f449840b3863a02cc4e7896b09da4b248c08699136626642fb85230b52476c45b8859272e14ea059c4ed138a273c3a78777063a02cc9d081b70bfe26cc4da94950a46168c2b6954f23961bb44c140b389da271418e896b003e18f431b862f004a241496486a50df21a6437389b30166020c71744db8e6e270a18ec88111da0c7448285ff088e07144ac81b7130e525218fc18d14ad0c7644088ed139e11744d585fb110223b431e8029063a136c167431d910223b42fd89ab063a266496481b1063e260c26dc11303ea123426f914713890c7e4cc875309da18f431b8025063609a437e86eb0c1a524c4d98fbd1f2236d429185a9066221fc26d431d93562204476845d09da18f40148637137614c4a4989cf2a9e260c16786fd0dd63ef4157812b075a3fb418f831d209210a47c849cf838a25624ddc9b311024b2447649ab910223b434b92c9136522064408987133b24141038930930f14142ff939913321d4c4c3877513861cdc2f989918ef61ac48b849878d1e1a5c9d289b2910313b44e286e70eee46bc469863d0c6e1be4097860d003e00a449881db136a03842b680cb1b4a22024b7c369024d257e7ca8f890b0e3aba4a1c1dd03b6245a3a1c73d0e85242e104894a89db13b44dd895f121608244a146238bea188a4afc94312be250c4c3899d13ae25bc4ec84ed1376120c4d593ad11a6429c89184411321261e2ff81b712de105ca4a496f8bfe25bc0db8dc127e626ac3a589d712f7444439b942092df250c4afc4ed137607fc4af44ed928613b4485896f12f6267424181fb12bd25ee2768cd5121513b6225896f0c8218bc39f844513ae1cdc9d8895f03b2007c016899107ca06a40ca91231df621ec27687dd12de273c23892d108f625ea4b7c96f1322334c4a18987133a33563a9910713ad334e225890a930f25bc21e899092df275c016864107d60f9c4d5801f0c6e18bc012873b2936334c4ce83bf031e25bc13382431ede3cd4124826d0442261c7e183a312f5334e4d587750be61114311890a99a30a84a7a4cc39b221bac6894cc188f61b6265fc34f12e532e6291850911251636365856d0b4a32e42c6886910ce217c44f858102961c6a65cc6cb026604fc8c893ff0b011bce05586f2996f0b9c6f64c59853a395a2ecc5d90eea130c26384cb18b233f46918d1f0ea61cdc3658cafa9f61de262cc5d9098e12348ca88d30d62291c9438d1c97eb17c434b87628bb313cc25f84c3098e33c42658d090eaa1764528848d1a0e2fd430b8b7b0b421dbc8c98d0311a61b2c065885f11e6160c68285090b6a34025fac5ff15d6081c5bd4b6796ce28a25f6cdf917d704fc6e54b7181824abc9524b6d96fe2e045b4c509170914f629185090ada14f48ab858a96cf2b0c1038b4e948f465439b91b68bb343942ec84bf0986131c265848d16ce33c467e8cf90eee1b9c523878896cf176426384cb091a2da43a991071a461d4c88385fb091a1dbc467869716cd2da65c385fb230a2e12523c8d511ae220c43684f3123e2da45238cf729b234525b4ccf929b2345a523c5fb105a33d4869818f18b1176626584c70bb22bcc25f8aeb09862ba441888d30d624a1c57745d98896291c25f84c7099617646848ce70be645ca2ecca470986131c265848d16d233f46728b79032a17625b4ca47098e132c24685f316d246146774b69948e131c2659197170e291c2f988311c564972523c4c7148e2d9e279891f1a31291e26384cb089633b46918a458bee45ca1f1c3e3048528566ed82731e25107e41494c2858f0b1c9898a38858f201420b831b058e55a420f8a15049213f4a7e4a43a7660f9250ace29083e13f42588805058e105c18d9569049207d408a8ce106361bac37f83831ed5107e40282c7082e0c6cab482491f0612c471481f5022a338437586ff1f310b1e40282c7091a132c25f841f15b233140d8888f105223548b0441f899612344028249058e290c57281b10ea6107c41288af1429290e402883111aa220c50ad1db09750b1e40293b1036e4a0c51c82490fea0b1c5218a150d564bec7b08f9309e6) (q (ReplayFast.packedGroup 6 0x6548e843f787ee2d4c87688cb10f2448c63b43f78e7224341df8b3507ee2f8a4d3ca2f145a28ac4868a1292a31ce46ec907689c3113c22389a7089a12342708d0319ee438c67544e1888e269c2ff8a8b09c2029c22681d7030a12343658d050eea254467690e319f5269e2268229088e113c0e289a717fe2ff48718bfa9a0b111c67885ff014e06dc0eb844d030a1d4c673924f1a0d23d68728d051a0638a468486cb23861dbc46988f51a0d3d9e0db81d69e5b46f489d871685b30b7c7968fa105b239d27adc6970b661c724d3cfd9134e3d6c25184af18453d6e9398c1a9e6b135c238465386c601942c981631e45143e329803f0a1d3c8e06281269e2f164c2de4013810a004c99d4f0b8c9e09f484345838d6a0ccc15a4571817a09bc16c89c48adf00cca58430783f62dda180c66305361a9217ac2071e1616c494386cb0196232c43285830b0215bc2b882f5206a3a24a2a944f2076063c7ea873707362f8a17ac2f51d3a515436c8e9f08fe2f9a17ac12f217a0bd40728301060e3fdc7e082d11eb60e241cd932524ad3c2e3ba8abb187217cc346844b18213c262dc94449dd30ea40bc4eaf8d32261a735c21904360dba72dd1c9002e4a92728cbd503f62b126d2cda51bd138be99582071c4f07f455b444388862a4a3fdc7b50ff537b60e392e09ba3006c0584dc58e6e2e526d2cda51ee936d65e881d69b634bac7ff4daf86620ce47bc4da584fa3c4a694c6cb273a4a1a68fc6cb16dd34662dc925e9a2f0a9ca41487d807607ac0f1887c9a2b4c849c18cc49a0331742598bd2849f0ca41274cf98aa6469267ac75312b533be20b845899c714c43554cd384ea334a670c7930dfd337e13a94e919a53376143934c849f19e41274cd9864648aa66bc76d065209cc2094cd5853e53c2669c6771c9932c6026938698b314c405a476d86521db25b1c26f1de10fc622e83f095bb1cdc6584a7580ba04ec04448dd864e237252ac58713e74cc44efc7f90fa2040a4eccfcf1cda0b747ce42df93b20b7c17182d51e4527664ec8e5b05a639aa4ecc2d705c239424ebc5dd1b192756314862b0df5274e7cd907b04ee38e236ec601015a1b724e7c53513e5273637d800f2209272e29891f4938b1ad4199933b21fa0ad2485c28d121526ee7248e6e93071cdca7b48ed8bb208a2473c8e713060e2447648e7870e0e7447349ad8a6e14424b7c0c102be164c037896e935717aca8f49a9867254524d3cfd916c5268e1968a54933f030469447638be61d8a4aec38912b92456022891491fb00cc9a3436b86d623f21e5c4a70795267602291fe92030b5c480484f86ce55ba1f8c3f1109d266e154951887bf195c1ef499985264dda4c9cf170165262e82b80b29313012c62c497385fa4e6a185c30b25dd0df61c2837d025525b61ad89730c664c7a302c60f0c09072e2fc81ca92cf1834a5049618b4a50424aec0f3281d256e2f991f692b317ec6e8495381e653424a6c5f324b924c62509358925f011c8e4492b95fe06345cb42f585ea039248ac65b252e088a485c0692ab1242602a840d04790da61b4932692030c8405f935491fb1e4ca9f48f791ee23f479482751e9123f6138826d1fc523de7c38f6704f63c52474c23f047a18ac00c82cc91cb169ca1a48e38c02028c0eb48dd84da04fc1cf881321b6440484386191c9921f609980bb00c2034c07f87cb0f851fae39b8c3088d7127c23545ef87421faa276c4df0dee0484a9740b3816617bc27681ff03fa07144764767897a0ea427f46378be616fc306852310f917be2768931011e02ca29dd08120be171478444ed91c602ce27680b311ca256c29d89b1125e240493f89ac8a7724bc4808e290412269a276c8e5090613b4472895b0bde14ec71484bf0ece245446e863712111d9e00f802d005200943b389a3125649fc4cf47678bf6007c0168029004a1d9c4a68de70dce21fe39b92b28ecf1d4c88389df13a60db431bc6e70b4e1d9a29dc5ef0c6e256c29d45ef8c6e13b4472895b0bde17ac96491892586206447e887f136a4f1c4d9487fa5c2524c23c844911d240aa31bc95b11ee139c2768503003e18f4320802d0c6e18bc39f86f90f42068c43f890b0dce243e841895920c1242e485890e91ef139c47285ef0bd618f431b84d70f3a07d437e88f706c63ba44a984768bdf23946e088e5292a17bc4ae887503e6270c4e2848d2309257647294950bde256c0f9848d09ce21fc00f802d005200948c2890f0412379a4adc8e5036e25744b085ff12b525864728f2712bb23940db80b30c7a190431785ff27e61d2c4ae8993135a1cfc91b8edd0be61cdc0c291f723c207cc0f889a9086a1e442bd8e9e92bb02cc4d884ed0aee26a24adc483292921fe4e2887f129925662e28f0a92a70fec245494f922e20624a1d1c1122f17ac6e048ff893e4f12472c8e512b2258448b820911fe17fc00f802d005200948b78967273e253c4a18edc91cb258448b80b312a613b400f863d0c8200a4317895d12da32e44ad92c911ca038406586d312861cfc39b8e9a92db1b7c4b686e712cd25b63cf943e92970334747425d81f609724a1c6cb12b9150634d854091ef0aec26a8641005a488447b49058b8a3be247bc3e508ed23c63bb91ba816713b405988f10c1a252c0ed88f713be2b8c4e948f79c52238c4b048f18166) (ReplayFast.packedGroup 6 0x1f7a67dc60f250e23043f486a115c6348266ccda31a46431c6ce49d18d2e3cb23efccfb16261dd455e8d8b055e139c36592871182232c46388c90fbe20bc3f48865110622944688b330f3e365c58484a52892274423180bf06da247c59285ad0d2e476c93790690e3e33642dc80d1297a15b45974d9799f62af458982af250e23043f488d1098a2cca67dc2af03f6309c6cb8c3f19f618dc60f4d9783f6309c103836d055e1e7c48f8c3519f6307c3a994c09b1707640ed8c2699f707ec2628cfa9af30abc36c80e523d932ee25891b4858f0b1c65d4d6b81d64d0a6b2c7391321351e3848fcc941f283c60a4d1d8bb24f8267dca0f087a305266dc9d106d932563cf9259179d30e60fe8c3e8fb30e243ec4b2b954e2d2459581af03ba42725e3c5b328ed2cae4688bce941f454c55e49d1840207f4553486b9ad61a8467d4851890630c23c4c6e91809180e24d849f19f516260c78be2898f0f4ca0643cb88fa0aeca9d42af855e162461c89d107961e7c6c58bc7098e2cac2ff8789036e3c9c6b28d79091e1d4c8718d4704160db43fa844d192a459441f88831b9a365c34580a90b76067c0ce94da898f0abc1e5879f22e10f2e6d084c71b162f1c3018b2b2366351c1e5843d1ac90f2e6d086031656162461c83cb094e12c46bc8d1d0eb34624ab343cb8c062cac2638d8b1b4246cc6a385fb0ede233c34c83ca8c07131c6c58da10b1230e43c493b11aca35e48bb844b1a8d131e15784e70f410abe1578b2b22e20abc5958589187238a46d084c70c2e17942fe88751b2e1fdc6bc869724623592263c58918720abc59584c71a3a17640fa81130c05131e2c48c391c5236841578b2b0eb24a240fa8d7909861a846b288d5245a20a426347598b1230e47148da10dd20c6ca9f87591af2120c25f8d650962413a3acc589187238a46d086e9063654fc1578b2b0d4212ac46a904f1052130c6b2922d098f55d46a383cb88923252157c58918721e240db95231aca07c40f98bc70eb238a49d888ed098e3684a9f8d790dd21d540ed83cb055e40e46a3847f19b51d662c48c39036e07c407595230b4217fc6c5875921ca247c9eb811302ca367c6cb81d71a3a148c375956d070e475c7f085371c0d1d668a38d8a8c0746141b645898b1246641b64589a2aa362c8ab8b2b0bfe18443ac8da10f3e185c48f84c50b4216e46cb8d651b3e06cc8d4886b1146231c2c48cdb0d9a480c9378a0f1af116266cb85230ea61a5c2fb83af10a2180c6db8da70b12519c3838db8a353365c3a992b48eb345546c5915716561d642228d648eb31dbc3ac88d311aa1ac444191e919b618e46cb91db089e32528ccc1fd178d46161038bc6a2e3362c1048bc6a2af07ec5e34789888a362c8c08da122ae1e2468e5157a28e553c8ab4789a2ae1e248a35157987245560ff8bc68f131ba43c45149a28e1e263b78bc704122cac0db91490f12234c358823522aa455c68e915f822607c28abc381192a1ce42268d46a2ab2f1c1048b2b0ede45248b48788a28f451c1b65149891a08a28a3c20b178d44162b68da321fb081c0fd836d21ca30fa834d06928ce41ba5f8d0291e7a0b947414935926a22da2a0c5f901061502478c8f10ada2fc49e550f589fa05e2863c6eb278d3d9e2ff8f66a13f0f941f6508980a253c256ec73915b9420e10e821707d9418670d8f4304fa40ba16ece89206a0b747d8505b809e01240b842d385a63cea7d3c267002e008407342d39f4e0b4c7e545058a0a165c0595057853e4dea825c3d708e1412606182cc9ccf141ca1149d98d6a544a16bc4b516ed0b564ec82d71cce0b547424e679f560b5e17182d71ccd3e660138f989e3b03740b74f119e3a0ccc7884fc384f23fc27e0c01d005606a27d0c023002e06a27cec11d03e90b7e49781f085b30b7c16c42af8eee0abc255904b2425399625384b31815394e0ca818b16650b6616c8e5305ca46fa729ce5305b63992672cf9d19ce129c6724f9d895612c46924f998036039a354d25b0d513e5600c92d69f2301240d04f7f8cda1a7a7bcc37902aa04ec0a34f6f8c5246aa728c3f71009341633186a48deb1bd43ad93b89a03019409481270452546a393c7270f3933de008934c99d727541e88c6b8dfe27549124c5386da21cc51b4b67804e4c0a52ec63514b92a2e5158b5103fa2f521fbc4fd15162d9c27884f707460ebc1d583f725c213142338c5318d631b464d8c778e7a40ea635c4ab096a31ac5f18483190531ae39b85f318bb1ba49594c539586314c62e8c5b18d3064443943f7888a548c11486b90f321e6c3ad875707ee315623984710ad60f9484485b50046006c05891e097fb432c22b4a8b89ee13f4278901094272a2c5098aaa95172a2c50989e49517080454546b98d72340462a4b6797fa0eac1d184fd09e2112c21e84f716ce2b0c5638c6915a12d9e21e83ab17fa0ebc1d184fd09e2112c27b85fb16ce31ac1038b5316c212c48c28b5e98d728dc5168c69896240425fece2907560ebc2258bfd1427284c10081fb13f5284e509820716692ff64f28e2915562a2e0fe8a92934f28dc1038b608c6f542c41843f787ee2f545a88c6118be07fc0d98753094a318c7288c6b0bfe1cdc5238c6d0f3e185c63389a7123e16e4632863718d10fde1fb8c6f15162d524d3c1fd134d2a2e3a987391906)))) (q (q (ReplayFast.packedGroup 6 0x6ac9d882c70d96365c17a42c78356033c07b86ab08ce4ec415786cb248a51cc25982c729f230546a08ced1a9a16b4924913c89674ec425e84b3198248e436c44b3a0ea411ca488be7096650ea2c4c5b10d96491434c81fd187e1e24796450b83fa2f8a254d2c706210bd6157836d01961b6407281fd1cea0e545fb42c78d96326c62d8c930dd216b4796425d839606ac225879f019e063c26081ab0f3250fc3ab875b2a460bd412e8c5509fe0d2c239425d855e0db406584670356033c9d8847b19820b1c072825c85eb06aca9180cf01ee16e416387670ad611ca163c0cf1982063c3558467055e1b2c4a8908084bb14c425d86cf03fa2f9c74d41cb888a06aa067c2af03961b2c06781ab1c5211146bf8d550ede1d5412e836d019616c44798d7d13a2341c0908d1c84bb38a46bf81ab088a06dc157928301ee43942eb88f483970abc0d580cf03960abc0d584450f0621ac6cf812110c107a60ed86cb0fb607920e5ce29031e112c64d94f91a99033e067836d03d2072a067c0cf055e07a4613876f0d9609747038d0684bb033c15786cb035603dc6bb85ad254235f43a786971e121b7c79641e98356033c15781e90c6e111460f41e9819e0abc3bb86cb0efa03ee1e688d0819f033c1b680fb039707f461340fb98721e7c0fe82f4819f033c0d580fb1afe341c2ff80f70f3e113c2228c830d5651cca3f81cb1aa903ee0d580cf1b160abc07d8c3f0eea348c07b8d9d0b5a12a436592871182232441788a508c649bc34b83230e3d03ee0d58d8b0bfe03dc3cf844f2a461114a3f85a10b7203ea0e5c2491f2503ee35582af0d964a1c46488a501f60ebca3986cb1fe21c5c6db8f9312d60ca469040fb8d561b64a399076819f06ac6c582af019e309c6bf879f09921e6c0d786df1afa07f49e3836d01ee35da067c0cf06da0abc07d81cb09921e6c0d786df0b1a36820e5cc3906d906be26492b881f71e7c61c40cf835603dc1d482af0d96033c2dc811724be548c0ba80a70f3e326c3558d9d0d3242fc2d690bd203d033e06782ae81ef18e443b40cfa50e232445288cb10ca230443386cb0eea06bc61f89db13ba368c6ce856d12d6169449c91a70b021b1c2e085c30dc21b8c07b80fb019e25da0d7c79f0992548c3cd85a1031e1b7c4b387171b361a6c64c40b790ce219405b41ab858e06ac7148bcf055e07a4944848301d62e8c3aa81af170a1ba445584b111ae1e2c4528bcb21ca072a0f4c2c7035638a45e782af175e06bc5c2950b0d41072e8f3836c835f0b1c0d58e29179e0abc0d7836d147e4a045e541afa62606ae1638b4919b60b1c0e58baf16922a9c0d583a907622e145af8da7179e1dbc25a85fb22c506ae16382af0d962a9c5fe8bcf035e2f042dd81e9170a12d43ff945111aa235c39c888310da2e54a5381ab17962e8c8f593b50d1e31aa0f4c2c7035e2f042dd8bfd179e0abc3658611097a450c91d8bcb0db2169457181e9208506be1638bfd179e0abc3658aa7035e16b412e8b850dd21ffc46b88a524dd097615782c70b5a2a9c2fc8bfd179e1b2c34b874f0c0a3cb45e586df1e11072e1638b4919b60b1c5a481dd055e18440e5891f0f3e2f3c2568ae3165652d45e541cb855e0b1c5e085ad154e17e436581cb179616e434b8c9520d1072e29182af0ada16b41638aa70bf21b2c0ee8775035e25244a2818f16be020c2a0869b10a6072c30d886715b6259c021850b234e17042e186e10dc60972261c0172a850b1e15782c706da032c2618589090638a42d8898b16662c24365876f0eaa23cc597928115e227461c486e90962486438d498baace0b1e2618589251203ac2418e29055e439498982c716662c245978cbb15e10b1e2618589058e38a498990e5164a262c25f81f30bd2179494480eb09060abc309945d12e233644e8809f0ac6014c87a49d19b7235a46cd86cb0eaa16b44e84db98b4a36e266ccb2519b2368c365809f0bf615b42d291a30d1e31126dcd0c110da235c8d842c7a62638a487286ff164a12fc0f985e509064a24157861702ca057c951847b1982063c16380d10d9e3a62592d27d250916262618589157a559455e8b2515e20abc3658db916661dbc703c7ff24f6234a6dcc2af0d961e7c5fe891f075e0ec49dd86d928a52c961d48bfd166612f45928d9788f648e2592cabd03b2184415786d91b722c948a18d969b731b2c2d692a1165e16e408b93fa97fb1e7c5fe4a0f8b6a185a2c4d567098636e46d382af03f630fc365876f141e17ec3a781ab183e381c60284b1119e1a642c44e07986a12f48a19221187a12ec06888f29b4f1e7c6d34db9855e36e43cf81fb187e1d3c34b92a10d9616b47968c3d0dbe3c243c44cd9a1fa33626dcc53109860abc6d381fb187e1b2c95085ad187a16e434b90689b4f1304a1b943f0bc61d6c30b85b917fa0ea42b584f708e52ff626084ff08f2063c5fe4da183fa30f23efc5a712cd175e6aa8d77234235f2261c7df1c520abc2eb8b131666076c31b860f250e2c2446081c309861fa40fb86a115e204846cbcae3165d21ae31b9287079a21aa2ebc7df1b2e0abc2eb95670ede183c15790e51b4235f43a786cb15c607844794da1855e367e0ed860f0c6e2b8c6b445d79c5235fc88286cb03b61dd487e877d1b4623042d2896b10ce259c2eb86eb0b161764aa24d978fee) (q (ReplayFast.packedGroup 6 0x183e1f58467016e1cec0ca84e7034a3bec786845b08aa121424587a109a23bfc5ca860f075a13a47774b9589ce0fac23380b70e7606540d28f0d0f42460422a4b2f8e9e2cae94e80b6964b494c91b4a3b8dce1c7444f88670fd228ea584c5a527e12bc602980e093eb09bc4fa49ad8c9a26b2571c0371e15143e2bd850e925f056c4974adb80de3282543c0cf1771231602988c494cf0d5c0b28c50949f02fcaad4a2b80f254d24eec5a32479276e24790e293a329dc1c28d089383123c24b8a50937f07fc55a498b836e1fd46da4967836e423a429c2bb10a525466928ce7049231824a4c8011a65183e104860e8a7b17c42d1853c928b043c483493d81664a9a483c1b70fea43940598906927710247b3492b8c1a478a483cbd1005e067c7b348f591ea355c2488cfc91eb125c2478d0891e7303c60840118bda004454348f189a648e2468c19512550bbe17791649133136423448778fa203fa436d16908d521ae55f8b2d21ca46243658b310dfe2bcc2d286eb070e4fc438d8cb901d6228459381f103d216ec0de8f0120b6068a2e5d24b0b95218629185a310ce4572201c40305b1214e49e9442898f13743ae81c313820f4c263893b1131131e0e184c721ed214616580190481210626f84ed253202cc7ce47db89ae1e6a3ecc4df06e51e2e8e084d7241111de26b84768f132f540fe8a2a8efb011c77580e08ecf0c4484483148e330c44a4e83148b1718d42c546e1870e0e645e946c794ce1244527460f841607fc4f14605892e0d022c5c63b0df915062d48540858f1b2c38c41e98d62217c36591fd0b8a411205bc2c7019e07a405b858b120e07fc302860f21ca1b82307c1ff0c0a0abc37f8b250c1e0e1c37094bf0f42548c0b28ffa8c1f348c6908c050c0632a48da4605855e18148728c05183e0e1c24b86cb09d6504c41d883f17ce209444185d7089a2f8a302c2af0c0a1b1c79383870eb235543078d7c8ecb125c365873928251d661c3849129191b1e1c38c1f187a183e24b86cb0b4a1bac42084ea8c0b0abc6908c050b4a3c9c2708d0718b60e642fcc6991a51162e05b82c703d2241c0ff82af088e17e430288c71106162c87284410c1d162e22382af0bf21b1c2c545f9890617e2363c387055e181446088cd10ce210c275848d0922309c6be8d6b27c11816157928728061104698458b98b6348460283990d3216942418d291a0d02de16381e9019e1b1caa48605016e07fc60f8be30ea60e6434c820b06da162c370cc3f055e1e84a9185770b7230f22c5c2af2a92163461e85a50ada1b2c38f9407113e22842e885f710ce217c61a858b0b0202a42dd8bee816f181416386c72a9207a40ff8c1f0ea602dc61f849b089a4f6c60a40b784160db415780a7074e55242c68c3d0b4a15b4365844d182a2f9ca0192931182232c2e880b68d8f07a41638605120e07fc15786c70dc2309c64187e121ca0e6434c8d7f1afa15b42d287648dc31bb41578c1f17c6123c8b2950710791b1e0ff86ed184e07fc3768c1f091e1b1c1578c1f0c6e30fa363c7e1183e438c2268c148c0b07a416380cf0c0a241a307cbe317ce21ba302c1c52a9e111c15785f997c61104a7c8c148baf092489890d28b83043c03b446389ae07d20f4c2c7019e170461881b703d2364c3d09523045207c4157848d01d646d46c790e5024216d41b68d11178e36120f4c2c7019e17046188f271ae6076c3ba85d71a2217e41b683892302357c25182af0b62032c94381e91182232c4648185105e1f4c4528f6708c6464403c833902b117e63ba81db21ca0abc6c7850b8b4a4a1c375850a8baf033c16385c11862170e26f82288b83033c0e295648b13440c42244b38eee183c47842c789660b1c2e08b0903fe2af42c48b1304160db48c490e515e22cbc1c384970dd613ac41d88670fd21f8c59984d703ea0abc07585a5218116260ff8abd091e082c1b690e5165e1624275838715e206b459986370dce45222c4c5891079170610484b28b1b13542dc86f7277e179c3ce44b3819e2c741638d5f0b1a364c3d081fb1862170468886e9115612cc46b836d114a0e248c882ae8b83033c6af956703f630c42e091891ae517069188697123e36122c6c0cf058e357c58e858d03561d64688956709ae17ec4e189bf21ca12cc6e0894f12e2363c2f285e90dbe170415786131b0a1b2c2b685a5013e50948d141ab819e06aa2c6c0cf163a35cc0ed8775040e07ec1b68c3121ca363c0d68d110dd616322e0c60d0ea61a5c2d48dcd0a4622bc46f8867257506b626f81ac8b1b0abc94385a50a17259c46044b3a1ca247c6c78d85218e0aba163c0cf058e12cc285820916264eb446985898d624a1c15744b3963a16242598d728b1307ec618956703b6553c8728cfb055d0b1e2c482c68a17120c28542c7858e033c58e84b3aace071442841ab835630c2163c0cf0966033c15782c70b1316241048b328b134604285c20903fe2af2163cb1d1b264a1c4608867040e0db41638c3103861374aa790e503ee34446b58d8e89672c4c1048d7285eb148c3ec42c7811e06ae0fd8b1c819f033c15781ab031e112c5af94f91729097605494ea839709247c040cf839609740c781ab08960b1c1b680cf27620abc17a85890a150bd6157818f0356112c163836d01960bd427e83a31af10bd606784bd055e) (ReplayFast.packedGroup 6 0xaec27186c72a9202746068c1b013a55246198755253a30c2271c2bb09c61b1e25e847b08e5138e04e8b1f16061d5457c929d16390f361e684e30d8e23d4222809d1a5e34f467484ab27ee311a47ac445013a23d46118c01120e30ca47ac8f527b6123423448f5813a1b866ba809d21da232c43c91231b251b1e04e86c715f21fdc55846c789c61b843fb86c68dc302745868aed120e2c7a271c09d0dc2120c27184451819138e2228483013a30042718c328dc31b842418ab08dc3120c363cabf155e138e39c823511821fa437491b0879b0f3427186c712921b8493488f48dc330846038c17185249940ed86e09293259c4a449a1948e033a4c9d123019d259e4b38ce51317311c4c2c737019d259e3a78832929325146ab8d2d0e7243b4463888310de113c63c4945928a34cc3ba8753019e52442f98a571322061457e86991ece02b463649458ea620ce94e80ce8d8f0f3441986c716022ba457a890789564f6a363c6c715ee18dc57d46c7a2ee1ce43638aea90672bcc5858b1515fe076c25186e18e7220ca271c09d0dc2138c60d8c23186645dc60644e389c608a2370c09d161a2be45819177163d0f3637092e127620f32376cc3b283230da1e6c6ed11ea0f345fd8c0329f2113c35c43cd8e9e12c43748c09183a46f41e6940291eb1dbc8ca8c4711a61ce4358928b18211bb660b8c3b29f2113c5f246e18dc21bb4114848d013a4fdc62388f3813a4fe469e929d1b25238e513934290d71b2c58c46e1813a306c6008c330dc230323c3c0cb19111bb604e8af915da2c0c58f86e18e721b1e2588c4122c116a634794008b1b1d3c90f8e2b21a514360cf88e289c302cc08a899287ab06741ea90b8880b44441b6421f830a3d9a105c5a90d2e28ea04ec09d22de02da104c19d120d07fe86990b122c902760ff809c83d316a4a62412d8d624f0204ec0b70e6e082c2f9812d013a07a410485ff043e06ec8c0894511e6111c220858d29e630445ea8c130dbe1b2c2d2856d2949087e39b812d043e1f843c387531dba256c8e8897b030a49ac28386c309aa1b2c3668c1117e60e9423e840527d5087e2e18a191dba1b2c510420983d2027405b82090e6e082c096821f09c2553c55886c7087e24945558aad0a1a21ba270c4e713d6138421f89ef1d5e279210fc21f035a2acc76e86cb1575087e4f589e313da1b841e58edd0d9a279a0f4c09d016e082c096821f03d22c9443541e983d223d43768c21295e30a247ac5dd14d6183e3658edc83d32894929954912f629da04ec0b70e6e082c2f9812d03d2027430788f50bfe46040dd894911e7259c9e08a571196061443c844103ae171c05488f292cf11046054949816e082c0f4809d0c1e23d48c0812d128b110450b48f5816e082c0f4809d0c1e082439b812d23022ac4363cab52782231c441886f087e2aaa307c7370be604b430786c711ea3f643c388210ea625ec1c38bfe91eb17fc09690e511ea1cdc273894514ae261c0c286990d2e1a2c4b3844d18e525166788d531aa2349437585a50d961134a51869918dd23d687280b30e6e17cc3a98edd23a225ec0c28f67013623d441083870d96340a47ac48d092e25c436589848d8f183c39b812d11ea1b1c52d858f089a28b247ac7370be61d4c4e0882112f60e1c528460f84121b8430789bf295e2aca307c2090c1e0e1c47a460f8c1e2ba247ad0e5041216fc47a8b01160e076c4b58b0491eb1cdc2f98753104225ec24b8aea8dc327b4a5789ee813b07a405b82090e6e082c096809d0dc23c9c220844718222f548fe90ef10dd1b86a7986df0e6e17cc27384e109062abc1c38abb23fa4e4446588c711922ae443c8883114a16ec2e3886f058e141c555868f24c513864f584c713c50276104812d013a3c9c3c384e111ea113437048f5870e2fea3c3c737183a30248fe88c7110621bc2268bd689c31cdc2f98edd1042125c3658c02813b1cdc2f984e1013a2abc55984972589027639b85f309ce135c872945d0166250c6e081f5253225c40e080eb0c2623d43c38379282e4f9c0bc809d08b123d65748b0716122c123c3d175104222c424b86b123fa2bba270c9ed13d2125c3c3882083d3082c05b812d03d2138410f886b90d62e542ee80b7025a23d4465887928de260c0c284410d16350a47ac73708822522435c44114c9087e0f480b70412082c2df89f7043e2c5487281db0eea4f0459888c112561772270c7370be604b427384e111ea138c2ff886b0ea620848e8897b13a2061461489af13624a644c5486b94de308469689a1297e4a644a241e9816e1cdc10585f3025a139c59287a110d629ac3a9917523a222c4a9185a103d21772435c0b70412082c43589f6964b04b45928483172b110460b4b258906087a535ca6f184234b44d094bf14d62512410d16b22e91a462d9897485eb16ac34b82f48c1f52bc57544e18412490c4bd8b14843f082455f412d83fe2cbc05b912309de231c94e875323aa1a6434b86910be6065439d8821077a4b7c327820b0c1e04b410f844728062f7a10fd403183904b60e383eb08ce087c39d84e7164a1bb4096848524aa3bec0e887a11c32460404684530f7213848818387266a3f4c1458f7a825b120c793812d1ac52c960e3873b07d6139c59284851df6074470c8037011a1eec3f39317210d2c962418f271649))) (q (ReplayFast.packedGroup 6 0x902038c0711b49307e7658e3d05ca3a8a60acf3d05b63ea2038c07104e209dc6ed478d9d460b6c75840719e7a384c1378f7480db1e340628c1500da01c42cb8875025130768108f3b05ca3a0260acf230246165c2f48874982709bc6fc4c0f82fa1eaa1c8c08f13f10e3633183d086fb0e441be838d18ad302e17892fe834f069c1324c09a1ce0f7a603d5050c02115a602c53714e92fde025937e824b04945fb90c8980700cc0444bfd853e2fe633190d897ef01b40924befa1e254425f5c15117d50b8617090288ab701a402381690ab52fa65f48ddb04fe3cf25f4c27b04f2384a50aca1504f209b46f4415782ae40825f1c329265d26661ac899897bf14dc48a4bd583d628725e9c5310a352f1e09781229773011c0b39372972b0b9c1a583b4899705b41ab859314ce54fc1dc84cb1a012cc6173834b0d7e2142597c2a51ca20ee2583c34b0d7e2c1a592c05d027a040a583c2eb241d2c062ab86aa95b3019456c429580d20a5457b4aff85a20a5c1204afd886217b22add3730162152c2ad955495ef011c0b4936895df02ec5774af585ce4e32577c13715a92bae1388ae9aa721f9411149df8176334c03089de95b3058c0584ad58a6615e432690e89563199c8e74aab97022f1407e8b4494ef09c48174a6b817604c40694a57943a0e246004a3b84ee40ba51cc6d11db9289e2c991e481e303c45534a1f85a20eea50cc4df1c1527ae50c89eb16f6123c5bc4a19974e2df42518b9a941f38b481749eb8922125c5cc49e593ca2df41ce89fe93cb0e241c38a0693a316c42d68a08938317f4507496392c61b9c3748b829327264c54f49bf97922f0c2d18bcc81e34f1455440ef81de03c45c149b1968a2d0c2848b48935f1a5c5a149a1953e2d044c9c201038a281a4b3c697143d25962848ba892c72e1c3758bcc92932f242848bc2928b281c0788bb6920f07744b548fb8e6e2a1a47ac737283923ce3768c3e91bf125450d48378d9630b2249c8371b1a124c6bd484b90962d044fc820d1521212e425888f940e080c4f04837894212b46b7483394221ba44ff482f8d9a347a22fcfbf200e413422f8f968c3b1d3c3b7861c903f071455b41e5a8de21ec27787dd118e07943048c4a8fef1cdc58e46b7813a1adc60d46e1813a308c0fe8a708b971cdc6b944e3813a389c4f8441d813a28740658c2c85bf1b8416f84e3077e1072271c2df077e071c3d081a5019e119c0c687371df512060688e84877f0b7c1df848105a2122c067818d0bea12240fd84e309062f9c2e58c1689c7138c06744818fee120416f818b038e0efc168848909f2120c0d284671e1a07ec5f347f79bda0b7a240c2df077e1fdc8d982d10902027424181fb18651fde88b82de8a5f07ec29743f984420fe216fc2df0ff61b8238cd0b513051b8637083be8967076c25945cf813a173a370c2d1013a122c9fb84670f4240ea2e7c0c901a229ea16fc3bf05be173c38c86e08f0b1b4474e47198e321fda370caff0e32173a16fc3bf0dc22bfc60b809d1a7a4ec469982d1091206dc3c28a650192033c233949114ae3a1c0c282df1ecd1b861df86e10e33033c39e819528de13bc4638ed08dc30274619809d0dc2120c47946c78d1e26421dfc3bf03f60efc38c86c70ff71dbc3a7916d019d1c661df86c70e322bfc3fbc78503fa29923c2c0f71a92033ca0c8d428e330efc3638719088a033c0ca946f0be6429c27788b1118e23eca018d668e331b1c57280cf08ce069472988b914ae11ec58a46c78d8e02740e281fd14bd1b1e59785ce8d6f07f453445cf813a07149ad441d838e1072259c5a50965173637486e71a1d14be04e820714390fd629188de879b02741038a70877f0efc1fa83cc899b2354414888e883b033c0d2818d1df90fd620e83f5099a305a1fac18b083a071c06781a508ce2f9c1fa44e3a9fe441a266d27f019d12de88380ce88cb0aec791441d8fee37b21fad29b11710f361df83cd013a30348d98c32879b02740e39117016e06949fb8467031a3bec241848486870e0c1a143c1890611521dfc3c1079a107425d8531077e2fa41fa8bf8877f02740959549088a0efa20ecae515aa291425d43cd878228e41e6841d08ca2fa45fc8d1527b5119604e812b0976111406785f108ca48546728a471955119604e812b088a251465e441d95b22b944838ad4879b027409583cd276212ec5f48bf90a620fd62fb874f0ede55e46b243cd95ca2ab456a93db090612c456b43c187820f321eec7750d190f061e083dd083a22642228ab507ea2ac220ec09d1132308c60690ed119621e48918c3087bb0f0420e83a3090611ec2228abf15621d3c3b784cd057611bc1ee845d082e0c6c04e93db0e7212dc11a8837118243ec3f487850dbe4f7ca218faf04ae449438c441d899a02742418c0d18661dbc3a78739046a230446387e911061e1436f84652886095c20e4465874210764378bda8783138c29786c7077f0efc47a83c11812302c73289a087830f0460c83f5a1da232c43c899287831d5441943bf863623d46148c2112c6259460b81db0eea0efc87687530e722304463910b130e209441783c1103e173c2ea85cd08ca0fd420e86b70c9e09c433b87fa91eb0c6c47646c78d8e1dbc06785f3189648544608af5245e2bda363caff248620ca297c4e3013a4fdc3d0852e89c7) (q (ReplayFast.packedGroup 6 0xba41dd84f9077e121479381fd181a02dc8ea929d0d321d4c5ed8da1888e1ada595c1fd040e2adc57c848316061d4c5954d9b8d6246726cbc1211635358e9c681f48cf7183433d4409840e2c321ddc4f905d21e841dd8d9b0816102405b8a43016e1cdc0e28d631b1e11f409586d90d9a38dc7838edd0392365a6cfd3ab1185290e18f8a429b370ba427c83bb0f422a1c6cd8b9b230236760e28b409b373b743658bb49b2f2adc8c08b029b1f308c5869181220e1d4c6a74d779ade50646b64d639276110460d88371db934c676e8c1a948711746b18441089a34621ddc4f90f420ba41dd8a8711f6290c23e8ba71002231c44191110ba61d4c34c8cd9973610fc5ab4a438256121c3668edd1aee2e6a1ddc0b71486336405b8d31077533662058409016e33640958d3188fa34c46b1c737161a20044c388c70d32220c5659111087e1d4c5814d319276110422686e11a331cdc4008987118e1a6444193bd18e1336605b87370be61b3476e8781119621e42e38cd913e211045344cd9872a03247fa90bd1c910eee09583bb0d9a10fc76e8b0314d224ec0fe8c1a9487071c883831f0ea6081c9958a71098e29a2493d2991f39224e9a08c1a908307f453d45a9877639d2174c2e90b5235fc04786f38d9621022d4c4e70f42336417486f3090a53cc36f81c5013a2cec5a28739280653e44638b351106111c2e98a910d1e26bca0485fd0b7615942d48b470a0e224a379c6f308fa027441784e7124e0714420c09d10822cf2493d4f308821b7c696809d168a2cdc49388a10d62509c39b8b48924f0e4c04e94a922360b1c5a185a50d1e34c2379c6f309ce071404e8b45167a1b2c420cedd16911bce22086f3088234b421f831b088202745a28b3f15222cd434c83991a52169468c46f39a5a027459f8d69167223341c38d6285d3139c3d08cd90de6336487280b309ce1e84242848b2312120c26b8dc1253251740e093e70c2605e41748a4308ed1bce8c08d79013a139c24386f3070e21043a981ad16f625ec5c24841924e21045bc46f389ce121c872809d0de61d4c6c78bab12f60aba6c7c09d0d963b746c784eb091e2eba6c7c09d107a1ac49438bae8de702745cf8b99174215b42d28d291aa64a1c3478699173a23045a985bb188a219c37985211bbd362e0758b089ac7210c24884ea9abf1d4c8be4cd989ce1e8404e8cd9090a362c425808f167627e45a28739280653e41ce86cb1afa16c46b1941311962cd436f88b1091a21942e9879d0d1e26bc84a94090a0e462c6af4d8b89ce3c9c1e04d7f813a023c5a24d7d873a53846b1c6b1013a500c6e291fc99b3139c3d0809d1a9a11f441786d901ca358c6bc884b19b2023c4fc8b45019a39d422683ba9af311f41fdc4d7129e0fec0fa4d77890635da6a6c09d1af235f449d808f13f22cf459f8d69073a35326bec09d1aa2282c50186cb1dba0db26a8c09d073a083454d8aa31aa22a726bcc09d09ce46046bbc441109535ae6aa809d13f22d1459f8b350bf316c42fc4d69968a4a1c59f4d65840a2d2a6b1c09d07260e744fe4d5f813a28341028b469aab02741cc839d13f5346627384871aaa0e9404e82031a322d1a6aac09d04062ce2235d0e5013a34f42bb88c10fd211ac3f18b832a9e2e826a0cd4114012c4e58794191625354e34b85ad1a51237e25088de9aa34a1c6a6c48f219935068e2836c9a7b1b2c75e43fba71a0fec23b484190820e940898f1c9a6350245a34d2d813a139c0e2884a929716c4367894a84172dfc1058b828b5314842ed85a90ad134960fd81c509c5348e38c82349a4312b45384d1f813a2a9c68f93c50906126c54d4d1f813a2a9c9e98a9c9a3b02748b78b4896672c545938ae51666345638c9438872302741c8414f8286053c6dd4d09829238ea683cbb513062eca681c4b5248d340658f93c5163933f62508b3899f702dc5434cf18bf62edc47d945a99db02746728a1099cf02744254ce5a2de0db266dc1fd17b523fe04e8b7f013a2f0c47f8bc099b302740478b36997332e4752461d8be6187265dc05d13b132e60988e58995714e49b78ae28827104c1284c998036013c84f4c399872326257ec42f15f932a680a827b1e7126b601c89ac993702745184c99a03e384429b9012992b326464a8c9a9943012c1214c99993238f264dceb9026e3f2a64cce6d02863a021f0c01b07c132560a781351d8d324e06190969827392c73f85c51d0d28566098a151ec50b961728e88990701a40e7844503aa5262639c68906ba003a5f4cbe91e4a37e413e8fcc85130a242ae804b285d31be025806917ee4d140584bdf84fa2f7a06fc01701bd2fb606182f121bd2fae5f68beb02723ae2630c13d14a5316e0a9902098ab19f42c9856a94a7294c04e89fe98a305ac1ab85931cb501ae033806a988f266c9b9925a982728546098f249807017c6014c41881a53ba614cc291c7a04e46df46878dfe003c9c68686987f08fc11e862b248130f67998ee6878b198c1e247a5960e50fc3d2879a8d0f1a1c2cc4c3b86623eaa0d3c629034d30e661d90150a72383a197c32f187130ee29985351c25305660a9028865f30ec755832f1d6130ee19d83351ebd30e67628f7106623e9261bd02b1f520ce47644c358272050400142db9f4a3cdc16d900c985304cc0a28dca984f098c1308629002e) (ReplayFast.packedGroup 6 0x25d44de812f19f60f341fd49bd831625d40978cfb137a2a7c5a6847d05bd2d3658c812b01ca1c9451ec6d10db23a724dec20722de2eea4d7c6d90d9a3a724bac12f041a02744258d1f1551255636c94cc926b027446dcbc9112f45bc15747f7968234745a54751937a1d423b8c4c525c11c6618f8a1a8c1f081c53c46038e324f022c7cba514722f3a1bdc09d22de2e8c5c2860316e61f8c1bd916889f3023c6e64397813a46549e288db06da210c3b8839709d5131e0ce93ec87f72eec1e0d16f150d0ba662588c7110611049fc91108317062c3fb88970b1e13e417483fb090a0f0404e8b3b0e722d14a0194f9118e2cd444180ab12e90fee4aa84c708fa0fec263847d0fee062c04e889709f20ba459b8b49013a2d1439b89af21de509a263c4c70bf6062c3fb8955013a0ba451e90e5230224d45cc8baf0c1e2eaa49acb4d013a01e45d18935091e02ac0ff8b5e969b1dd404e8b2912f623d4055875325d92ca604e877512f623d43a98a438d2e2e7249ac09d126928f627c818b0fee027444b82e91ad2231c4418b49135f027439b86e110de02ac59a47f792aa1fdc0c5858f09f2460467347f7898e062c04e89af0fee1ccc50190931162429c6a049af8316255427c858f19ce35e427c818b013a1fdc6df89579406252e3a9897b06d91fde0c5820d098f062c04e88970b1e2a4426384830b1e062c04e8a9b154e027476e86cb1545131e0c5858f013a13e42428a9d098e2a6c3ba809d154e23d434c843f1525131e04e875312f62a9a0c5c58f09f2062c4ab889709f2062c5a087a10fee11f4263812b17361b3476e8cfa8fef13e40c58ba70eea163c54f88fb150e312c4638883276e424c66c418b89f2225c2c782e90fee12141e0894b181a062c39c8467034a02dc4c9845b05520a8c3618f0492972adc241886b1a611fde27c87f7129611f409586cd135d252e05b84f90f42163c44b894b0fef1fdc27c87a1112e163c1748ab7163221ac8728b1b0b4a28f4586847d09ae07d409586d9125e058c8624a3d83b625ac2df80b692970c7c6c747f789f2163c3fb847d02561b3436c80e5129626be4c980b6929727c458c86131295264e39b8d9e8fef13e43d088970b1e0ba403c87f7079a02da3fbcab713e22c3458c886b250e16c406588cb10ca1f4c43c85810ada2c6c27687f7016e2bb4a7b8389162e52d40ac43cd863e0f3244bc89703ce163c69648978b1e13e44c981e70b1e13e4692458f8b1e13e424287a11e4e225c04e82e9011e2cec5a28739280653e44638b35110602b44bac9af0ba5225e44b82e9014e163c27c848512ea2e345ab94f9176925d605382df1e4e07146068da51859225e2c784f905d2121403c8975171a281c5da8739280653e42d888cb118e2d5c42d8883015a2ecc2fb889692eb1e847938691816e1a4453d8a5f1e06500a348c1fd181a10740ca81e48b53111c534458f89f20ba403c87a10b52029c05481c50d22027437090e523023c9c3f089eb0b1e24d61578b291269163e04e87371a32163c5aa46e19b723734a0c8b448d23071405485f91e4e33ec39b89911aee2d3468345f99b6a30b22d4c4f90f420ba42fc847d08823c9c2d48a43013a01e42f98737147a1b343c088c7110645d44378a0316a602b43488b9c8b5313e43d085f91e4e110423e82e919f6039409586cd00f217cc39b87811196231c43c88830dc216a45cd89751a0d16a636c812b0b9e374c05693dd0b5125d605690d316ad1b86441897517ea16cca6545f985d21b8404e85f917562ebc36594190e6e1e045d488c7015a220c4378b548bf334646a980ad1aaa0274157836d0bf22d7a6a9c09d055e0db45e0839d1aa5346604e85f30e6e4f04463888322ea21bc220844d16a524d604e8bc117462f2c2fb8697126a456a521c36d102b08146e646e189f21e843708ba7102a2d045da9287118e220c47d8a870be646048ba8b9a902b13e450382e9150e2ed494388c9114a232c43c85b103ba16fc683896b015a2edc5ab85b5102a47aa370c4f90f421b8405b8991948635bc36591811dba353a370c4f905d202dc4c880ad0dc2110468c4ddf83fa28c24c8c737088226440fe8cc5283229ea4c8cc1b1b72308c3a985f70d2e26426e9ca7903fa30aa49fc09d127d3736618809d1691371604e8b3e9b7f29c404e8a049b77287404e89f89b7330ac04e8b42998b29e404e8a0895cb2b9418f8cc49b6f28441008b4a9b6b30aca0c8c309b4f1bdc2cb4da5a9f22f6a6d1c1c517b536865998b2c93231dd44c84d9b961a20c45814d31963a3b745814d219a6230c247ac8f51895327e69093d5193d34860a8813f029636ea661c62b255117362e68cc2965703141ad9322934307146164931961a129c58147518ea24ce46b0489394fe1dce6908a1c8ea324c444943bba566366c45842e985d20eec27c87510ee6255e2428455090626824aac4f90f411dce3a882e909f20eec5c68a87176a1b2ca7c8edd16ae111c5cd475185d20eec27c8b2b1b42121424582d127ee119c05b81a5038a0f0455b895712aa3034883818b0c464b7c8ea87510e9a374c3b9864f24662b8a6d0c485077e3c9c0e28c0d185a500c4658879224602da595c3bb09f212141748da108aa2cac241932a9b430eec27c83bf090a0ba46d18a5f1e4e02dc8ea929d0d321d4c6d08a309b47)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9a45da84890316330441784f71fed09a605084e7091504b61ca8ff6815b14241bd406380c62eca050c18b015a247c050860301f604b423c847f019e20bc13485b90c2e178c49142698b7e1cdca0c8ba9296e2efa096c0ad038a0282056c0ad08fe062c0678603025a270436c80e504d2506425d426985d25064504412d8c06062c05680cf0b7e11fc36c80e504d2028409695230b7a14c425d82e9140a241c506412d815a11fc41786d90316180c07d812d150616f4837412d905e033c29884bb098a1b6407287370f020ba41e688c72422280a056c26903160284301812d174e077454385bf283225ac05642698c06062c23c847d01ca04b41df8a06825b023c05040b989aa4ae2050c18b0c0603ec050891f01722d24a0c8b428173247c714894322b2286405c811b950e50645d940b9a1ca02e45e58b850c162f0205cc6950ea62ca45cc40a18316180c0508b4913f217cc39b86cb28321e045a188cb118e27044328883168e239425d847f08fa2d048ba8d6b087e2cf2050c18b0c0603ec7148a190142281c5438b7d28322574056cbb313822eda050c18b01f6250c8ac8603143204b40568e2913ca121c6a686e1234a17fca9194bf036e16f40328f17023610d43cb874b0eb609a405c83b9014250140ce86951bcd02e60c58e7b1fc23fec7b68b6d0af60ccc7fb82f71f4502b60c580fb1286456450c812d1c5227942fe86171382121c1688d4d0aba33e42a586e1045252fc0db80ad012e352c2f6826107723c8c09387570f2a3db47d18ff11fc202e41f48ffb042219e435a8583066619342808fc510062dec5bc83c721a91b866a889e0825b03ec71489e513d603ec71484eb041a20f41b6812d1b7d1a564ad897b12c9180e07d818b0c062d140478bb508f22eac3ba8603168a023c5da82af0e6e1dec46388830d2a112c55146958e6e424c21e8b9e8c070abc4a19159175652bc5cf45dd8a1217c40658ccb0d2a04e4430885c8b5f1dd40ed88388b1f16eca914581840e2c5a27cca7b040e2c62271d0cf0b0111ae04e8e2e87f717c466543bf82561b64174c0cd0f0908d61388df081f703ec16f818b046a0ba41df847908fe247c06783fb08962ccc572840b8da2264a1fdc0cf123e0b7c6bd831f089636821dfc2e9046a03ec04e818b13ae364c48f94191b0d0ba63fd823501f6062c05b876f05be02744398c4b031a232c43c82e9013a2c644c1891f162d08d607d82df046a062c1df847f01ca0fec5258a8901a228f21fdc23519c90f3636c80e513ce1b343928e9c877f03ec04e8235072f339453f437b8a46224207dc0fb046a062c0678397123e0f045e49419178503ee0c5823501f60dec1df8d9d079a07145a543cd923e071427143bf8722281a1bdc0fb046a062c1bd891f090a120c94783bf13ae2e5c5e790f917850efe48f83bf08d623ec2ee43bf855e2e445da8743173d0dee5088a0127b645cc24685fb0452278207dc23503160dec1df847908fe03ec48f84e7150e0f045e48bb116ea34545e143c189ce0f0207dca0b13f228444fe8a0501f650e21dfc37b046a062c1df83cd2a4607142dd86e0879b27e45088a07279a0db21dfc37b0fee07141bd8235111e27e21bdc37b09ce11e4543823503160e5c48f8737077e45bc5d88bc3100242d4a7b43bfa2de2f221cbd16f14210dee11a818b06f6548c11494bf127612340b18a11278a0db21bdc23503160e5c1df891f06f60fec2358bb1179e180c5e1437b846a0efc872839708fa4624241837b0b1e2dd21bdc37b153e33c45be43bf99da281a1cbc935176908d611a85af077d08d61cb823508ce062c067873709f108d61cb83cd019e11e411a812f08fe039439b840b102a348c25d42358e6e2f245d58235118211143f48831173d16be1cb844b079913e627b8ffd24a205440a58e39086a3a7a1e6c3cd0b5e02dc1cb812f05be11e423f80e509f21cdc2058ae489f304bc2d7839705be11fc07283cd09f202da2d7c397019e16bc1e6818b102a119c39b81a515521b147864815872e04bc23f80e516ea1cdc20545af8ff60e5a27cc76f0e6e1dec4658879130612ec205c18b019a13e21e6c8db112e081c5964397879a0e5c2d78d930e6e062c5dd8d8d01960b7c0fe8c33297e24ec21a840b1d3d177616f8a872496341a2d7c3cd072e17742d78815016e52cc1744815974e2a1c3bb82e88bbb0e5c1df83c08b5f0e5c23e85af025e11f409585cf031603944d745af825e062c072812b176a033447d84f98da23a7c88e8e9c89c702745a18a4516750e5e1e684e3072e177404e8bc30b5e2f3c2f989490e6e260c44390a70d3a22c45b09175088e2e921cbc4f9072e25d440a4397879a13e4242812f045212341cb44f9879a062c44b84e3013a22cc27c85f3125611f4a0c9173171d22ce04e82292a92123447f93c511662e12271c09d079a138c5e785f30e6e26f42428bb12782231c441917508822e924dec09d03160f3427185dd1aca0274a9194bf2a9216d40758b8716122f324bac09d0e6e4f4c9e78b3e89c70f340c58897013a27042718a3f1795138e2718955845212349e244e38aee138a495c09d025e0394495882f12a924ae04e93cd166d138e04e93cd168d0f364ba83cd153e26f458681db163204bc2718cfb0b7e2c7c3bb8d011896123425588c103ea2bb44958d96879b) (ReplayFast.packedGroup 6 0x48e4cf81228397115c2ff81d7037251fc8a294810396014460341cb88ce2234a3680ed095232645f584671e3e285c52681cb14b5219618c83ed289a0f92430c18f08ae4d2c2f5847b09fe512c88f94890c26325440248418d962f22402c2df0ae6201241ec2df13f515ce2b98a02900b201453748398c5a0f922f5c5ff031e11ec3cf879909fe1e6ca91847108e617ac3ad93c90e56299c0eb8023003615ac85080b08e571caca38482984c6098431a802307c9205625893c4839712bc0e544cd899a12c49e28abc900b28945328a5906da507c846894c8fef1b0c3ed457393fe0e0c2b947f594061e544ff47df8e9e25623edc74f0ede1cdc65744cd8366133484d47b7956612c45574795aaea12c441488d523291e2e25a8b788f0b17ec681477f8d324e2a3bdc69907063fba2b7c4af049215bc257824929f91dce6db8aa88ee34c7499b4765849628d23abc69d231d1d0e35d86f88e67008c6e847198ea62fd2379c0a120951b8655988ab155d1ab630086aa8d2b0e6c1c48c5681cb0b44072430d861a22aa348c48314d119ee054868b0c0206dc3fa844d033e0674220947f0cf512a625483188cf700bc35685c08c1745bc5324607869e55a2301c7031fcd17e678f846713a507ce2f481f28b47534c1e3458d814224a22adc4d70ab515ce12484b11ec915be27e8f828ab7253c6b1953a880f1694203452f91be1dca285c1e71a5913e62278c8289170a442ad4489826a277a243c09d14e502b62d180ac890b04f465d447f86c631521bec2d106f911e60198a6a88ef033c6e64415850e2fda201c2a317710f360509206878f028420a42ef892a0bba1dfc2770add0eae19d887c823b0484059811c868712c42c6430da21e0d0a174cb4b013a30ca0d7c9ff024228320cdc37f071e315a0c5c4a5174d04b60ed87750a1503ee3eb819a81a31b443bf40a1825a062c07d81af014203441748467035e033c39b830d07550ba62628467019e247c71482e9089e1aac64880b920f50eae0d780a1019e03ec0c584890db250dc840874b253a4af2174c3bf03f62bec58281dd8ea64a72068c2e9035e11fc23c80a1025a062c07d844b0db2033c71481dd01a2033c48f8e290d9e16fc39b9419132642040f28ab9161e47c40ef91fb12d6417c2b98b230b7241ba174c2e9089606ba174c1af08fe11e4050812d019e062c48f80fb1c521cdc17481fb063e3092174c6d916422b7c34b86cd20ee4264840412d825a06bc1e38467019e0ba41d58f1f061b17cc050818b061a1b2c3c081e313910eae050818b01960c3639b86cb1d3e0c3484042e9825a0f1c0d780a1019e1b6407283cd031e0ba425d8add28822012174c46701a251f478f86cf1d3504b61e380fb035e0ba422280a1019e38a409683ab08f6100c53086071441100e2f981fd18220f74612412d835e02840c580cf078e03ec71482d1091250dc3a583cd05a204b494e8a60879b13dc0d743c7835e112c17443ab989a2fca096c1fd0db228845f986cd02590ba607d81af0ee206bc05080cf01f638a40c5847908fe0eac07286d9078e0ba41038718878f07f40fd83cc85d3278c1748aac87570f1c0d741f9840e2be20d7c0a101f607e40c584850756250c04e81af0b1e07142fc43ab814207e424280fb031606bc1d5809d0d2107e605080b703f20714201847688fb07f453c44038e6e100c2f980a103f2027436581fd0f02231c441844122ea29a223bc0a103f202740e28840880702840fc81e71a4907e605080b7014202740c581f9080611dc2c785f888ef028404e81f908062adc04e88371325100e0c5840312764f5ca9144038316247c07d89430142027420194190d96264c58b4403813a2c6418f8d6e83f302840fc8403013a20dc2208d20880702742978ab683f3028407d81f91e4e02744c841f9814202740fc812b08fa100c6df831f13e1100e24580a1013a062c20182071382506458b44038142027424580fb0316081c50c886b1636254c57641f981f6062c168848701ca1b643c587db03f213ec20184768917028404e84f8878f028407d8e29078e2aec1038a20878f07ec45f43bf9bda2aea1d5c0fb1e4e12120eec7370976260c27788c7100255c205cc737055d028605c81dd014203ec0c580cf123e131471487712af609a41d59419173a1cf42f9929487572d145cf8bbd178a0bde3a981b30cf509a65c89419171d077605c80a101f6062c2428943219607145a286f3168106be86584548173028407d80b91c52131413481af140a28044fc890d140506be05080fb01721314714818b04d2122417b81dd035d0dee4bd80ce83bb1b2c76e80ce835f0bdc59e8b8917321ce43ba81dd29f21b2ca018b5311820eac0d78b7907123fdc17d8ffc835f06bc2648ba10f361b7c3ef42f797222eac5a2890d173d09a605080b904d2062c23d8b650e721b644178a8c8173028424280fb031602e4503808f128636ea05cc18b01f6432c05082f7128602e41bd8b9b0d963b74543437b93ca081459e8b3b0eca2ce205cc4d501721e6c2d886df06f62e345a08945176e500c3db90c086f713543cd86df1af90bde5da89431afd09a616880a10912028407d82f704d20b44072818b286e1d2c417837b14021ccca7c929313f617ec22789e086f7330427b947c85ef0b44050848a84d30b4450583950142)) (q (ReplayFast.packedGroup 6 0x11c4239842508ca16d405a87370d56274a077c0152762120c0c784bf08f6115c43a81c1247e092cab492891c5203bc0d990e509c24f9c4b88237063251b44468163013e012447b8e5f03b226fa0d9c0ef036607662fd80cf24fe1cdc3ed92b30d961ba45c041b388f6063c00a84bf2512120c43a81c109fe03bc2f48e290c2611cc06784650e6e06cc0ec85972882081c4ea8bc307a248920f6c841251e52120ecca1124a6441a0d9cbc9032748a46b340ef802a4ec4241818f097e11ec22b8875038248fc1258e2901de064c27093e712e2033c11b87f70631064e0778015097e11ec27f8875038217a4944861308e6033c23287370be650f42cb41898d961f6a077c015097e11ec0c784832ad238a49d88af3161609241c18f62802b063c23d845d01de0ebc2fc8015019e03e40c480cf03f645bc5f24189831210f422285eb1589062606786b90ae6048e22582de81f354f41d54015802a11ec07783af0bf2033c07c843d0246071c06785eb24fe07ec60b412388ce048c0c48c69167506263a793c5251a0b5a091c1c7034a2e1c362949107063bba07cc0ef019e005423d83af0bf203e493f81fb2452308207cc0cf01f2048c067876f0e6e4f148d6878a81f32e1c5a58ba5283e20944578260802b03bc23d83af0bf209a400a80f5887a0b7a00ac0ef08f60ebc2fc80cf002a133431c916f11e50056077847b075e17e413480cf0b8e112c8b781d90c2216fc579891312222c2c92187370be612bc44d81b3104e20ac41287f10bbe429c18488af28de07b43b187690326062407e80f901ea1a4c00a45c788f60ebc2fc818f08ae119c31c85ff0d56171c8b78d43283235222e3c73d11723f4c81681d128fe09d413f8dee84d309a42228a91152e2aa425a80f084d3033c2c8844b0c7209a42e38b4b167a205459c45c78e7a17cc13088b1214e171c4a48b6d096a4f122fcc4c10f3e13fa077c18f01de111450985f90e66081c39985f901de43cc21e81fb144a46cc50b47338bf203bc879843d0c1608045a58b3b16721b862fd873918b9182e5008a1113f21e144ff45f981de43cc222843d05be167a2f5c0cf034a47ca2cfca9915222a5c55487390ffe555c46a44cd957e1edc266459181e22a6c54884af152d15ce9e28ad084c34a3c34c8762830308045a58123967a1e5459c40ef831e03bc24684c1019e048c22582610302081c067848d03fa13369e28abe84c303c41d5824304024f145a54243940627fc3ca8a10830320149e289f6824703bc27984f10982063c23d845708ce17fca91818104c2090c0e68f951f424214a438123193e18a431686690cc63c7c3b085ed0b2242da121c18f01de130422b85ff09e6548c0c0826128fe033c278848d08f6075c0dc812308ae4514a9184cd075615cc2de859f13aa090c0288c9f1079133622b91452a4613342b986ab0b7a167c4ea824300a2327c2fc457388ae45142338c0700a2327c45c860a899b115ca9184cd0b7a17ac2cf8c9f13aa014412144cd9382301c37f8051193e20cc4ff83831ff5098622b81cf0096090c314862d0ec2489c56985ec8303063c07784f3019e13c4260847b0301072e9e28b968303115c2ff947f030206140e88f951f4242141308123193e2234629418188ae17fca3f952308ce072c0eb81b902460b7c246818107574f145b0418188ce2234076818107da2fac50041cb88ae073c0e5877d0e6621941348e5f1515072e051854b292e12a2077c47b01de072c2b984cd075515ce1fe82e708dd0eae2b981cb09fa0fdc0c7847b07564dd483043ab8ae6072c27e80cf07ee063c23d906105a245fc35589c1025211cc17583aa8bd72824a0c8a0a8ae7072c27e80cf01de112c23d818f05a2546c9a59489223e11c4379913307571cdc1d541cb81de11ec0e584cd87fe11c2130d0852a19072e077844b031e284c0e5847b09fe1e7c077844b031e15cc9a780cf04c20ff423782f1193e133440287f50ee5098613182611ede4d3c1e383bd0bd61b8443045eba69e098412385eb0dc3130c64f45eb93c21dfc501457388f6063c07784ff03961e7c22580cf0bd6103c1fe91d908de0bc42b98861193e04a4a6a81fd0dda2f7437045738f3e112c2b98c9f07361a6409489bb29aa1aac93845eb9baa2234a3686ab09520c6402994d50bd621840fe886b0dc31d3c2f9876b115e1fa410386e090d72afc6638c2090c31334402c18d03f621cc51244cd93ee27b426689e88bd737543b985730be60e6c3138dfb170612d45a341cb88f6063c077844b09fe1e7c50980cf03960ff423845738ae61dca0e5d51b223e4d2c18c8e5f0d861f6c3b940ef831e11ec16884570bfe17aca2581cb09fa0fdca9180cf08e211cca3f82eb29160b9c07781cd03a21caca90906081df548c2ff80ef03ae06d41f280ed20c103bea44948319f2119c1d58f1f17ce07f4077873d04d103be0fe89c118d603bc4878ee10e063b7a1d5cf9b1e1a3b9482883ab1d3d072e23d944b031e115c2f5886103963e841308123210a327c402883c8397218423d818f08ae17ac2ff81cb03ae20f40dc812317d521860c784570bd607440e5847b0d72512c88f80cf08ce218487f8ef290c3119c35c831919623bca0e5c47b031e115c2ff886103ae06e4091947f0bd6072c64f88048397115c2ff947f03961aac44682f108e5) (q (ReplayFast.packedGroup 6 0xf8e719826f1f250f865ed809d16690f7662b809d169d0eee1dd8fe31fd61c147f643bb87761c3c3848ff28777180c7f243afa7461c34389907287471c2c38a906a86f728ac712912100190d0e5be8bbb096a2d02186d30b26fa298a184d30b0792298a16bc5a5080e1b9c44f871684d3045c49e426196ee1a845c542438bf644520f6c70f1f99072e39b945083671ba490e913b2379062612488ab09620d0caa588d4830312c4374830c81f346445ad40f58eea188a00ac18f002903c63a09082802b03c407a80150312060407c418983122d64067941916b50626067891f0f3e2d6c0c48b6081f303e406781cb036607b42258242839703e413080cf098a072c134844b28322b32134c5f307ba506463241cb98ea2b3c8cb844b18cd03e607c8b5303962a4a130c0cf01ee247c549879f048606ca00ac0f501e2033c05083af002a2d541308ac9031a09a448f84ff18fa31fc0fd8bd91c5243942ec8c852a8e3202134c79f24fe3212130c63918fa506463f420191861cdc3ba91cc83b316ec8a18ceb23d503d616b80f483030c7c06740f581e2033c1d780150302112c21e81d9087a112c00a80f50402063493b927f1aad080658a8189162103d621e844b002a38a43cf891f01ea08040fd8cc7183108065898b1083b3033c39b8b990ea62a749db88af104a1fa40ec8bb106121dbc8d691c3097d07660508e290f3e2cfc27f889b09922dea0c0c0f1019e06040ec8457098a0b7a0ecc3af002a111431c81d901ea45bc6ab92d51a6507662ff844501421e7c27f84c928fe1aac07a8f9323aa25420c0c0cf002a2e2c0c08457153a13140c888731761060600a80f1019e111431c8b9901ea2ea45d5875327f9048e1f083e281e3063c091818101e207640d98261087a0802130c1d905be0602100c207145906ce0d9844b087a2b1a0d9c0a10366033c2f5844522de31e20ecc18101e2048c71484c517ae07f45164123831e0604078812303b2080422580cf0486081c93f8a3684872b4425385728403033c0f6d19703da129c63641eda32e291c63641d99c5203c40ec844b142507667148181024603c406791970f11048e0c080f1002a28bc0ec820702462b220ecc0f1002a28bc0c08e2903fa2f620c0c18f01e200545aa81d903022d4c21e8b510eea188c06741d981e200545aa81cb142638a45b084a70756033a0e5c44b16a2243459a8e290b3e2d820d9cac5088a317a0c0cb5301f3111422140f584d61d5a078c0f901e203d416b801501e203e416f844b03021fec1038b14830303c407c82df08961fec53789f70ea612da077c6e701dd03e607c80f1002a112c16b8e290302081c0fe8ab48303286c0fd89ee81f31e7c0508467019e1cdc81d40f1802a03c41bc84f109fa0e8c07c80cf04d606cc0c081cb087a0c24ab483f71f064f145c382491749072e23492e0830309a421e8243030216420d9c0cf0be609ac22584450bfe548c11484670b4251fc0f681b324d21cec82840f99c52033c13580f9001610f41bd873710de22bc41281cb03b22ce459e8a910492128c6af41d984022a6ca0f8a96839727fc501941f13f103e671480cf014209ac225844508ce52b463b81b28017002c22b40f1839610f422581d901f20eec24684c904c21dbc06780f10bea458a1ddc0a109fd0c2654e8bb116f61e545cc40f981f20764067826b0e6e1a64125cffd22fe3fc20ecc1cb087a112c00a879f03b2092c130843d08960c241dd8425094e20c40d8923111aa09d420f44258736280a1ddc39b13c10c2621e844b06120eec253898a8777280c54d85fb0d32189c9408ba0861310f44c584ad094e2cf2130ca11155215bc2fd8bc90b6207b2125ca9d140a2ec41bd85fb07361a64313846483b31e7c279843d01f20c24125898b03b212ac5bc424b84d62e941308b8683970054212824b03950dee54e8a0504022cfa0e5c0a109fe033c233848d099231dc0e5424b802a10943cf824b088a0dec2b7852d07361ce44f085fb07761f7a1bdc4cd014211ec3a7837a899b2a745028bb10bf60e6c34c82010c4e2cfc9c78bac849709ac22b879f09e6005421284cd09c20e6c125459f894e21542ea92468497280c114824a8adf0e6c508452d87362802270c26b08ae1e7c27980a11f8e11ec25684a704522cf2266cbb117322e2c34c876f0e72174c45787e9213646ec25fcb3f08cb4a045d642698b3e182c1008b39167e2cec5a585fb04d1109605080f91faa03e4212844509e61e7c07c80a108ca3f1c23d84ab095a11a459c447b84d62e5c39c86991fa61ebc7e64465953a2ec45bd86e1171510960508fd5014213cc3cf83091f8e0fde0ec8b7909562e92184c26b16f62e64130c1d904c10b5e3ba869911ea033a134c4ab248d09861248f650f5a4d4c9a78f9f1fae0ce475d424b93f228144868a008487090c4f041d983b2128c2588bb083b32dec2538b86838316642cd852d001d06ce5c48b770ade2cea07cc383073627fa077c5f310fd005691d801510ea070491f847b097e092c71493b10906063c22e80ef07ee115c0d984e127ce25c4067823701f20c6436181d928be441a0ecc7db15a106ce00a80ef1c524ec4241818f0366033c8b7818f1c52269a0d9cad115862b1c258898a81df005443a81c10bca4a2425f818f090655a49d8847b01de13f41d78617019e) (ReplayFast.packedGroup 6 0x4aa313c2d120ad18461688f7e8c170b44497460985a23e62301c9cd025517e616893dc8bdf0b4448445eb85a222722efc2d1117913ee16884fa8bb30b4452445d585a21a7a2e3c2d129c9167e2f7812a8b23249409543c985a20f221d5c3ab0255163e16893708ae70b449bd456f85a24bfa296c2d125b90b2616882c88a4b0b449c6450585a24722281c2d125b113e6168870086070b4418144f785a244a2074c2d101d113d616890e085ff0bfc0954237846e04aa122c2d104890bc6178812a85fb0bf40954305860a04aa17cc2f902550b9e173812a85db0bb409542eb85d604aa15fc2bf02550b0e161812a857b0af4095422f845e04aa11fc2d1047d09061688240847b0b4411e43b385a20eca1dac2d107690ede16883b6874b0e9409544f385a21b62073c2d101cd0b3616882cc85970b441654319863204aa189c313025508c6118812a847308e4095430f861e04aa1d6c3ad02550e861d0812a85770aec09540db81b604aa06ec0dd02550b06160812a89c3011c0278e1509b7072477c44cd896a033a25fce8b1d36171472744bda2062fba25dc037090112d69f48c1305c63be480b85c5206512069b7822a889f1afc068401f803e4b32225c01f0de1102e00f867a87f3007c3b243c1803e249a1d8c01f114d0eae00f93e68417007c29241d9803e25c20c9c01f0ddd03de00f8c4281a3007c322402f803e00ba056c015025602b40c980d1075203dc37f83b101421b6436686ab14da40a40b58481192103de06883b103b216e487280ad01a20ec40678025002a04ac35586d904161bb41e0869701ee0eac64b43c1964e102c6cc43ab8d3203dc0fd8b2c841703441d880ad019e009410583ab24fe2b321d5c6970c39082e34c861c81ef16b43679062815b03441d883a9002a03dc0c980ad041616e487286ab097e20bc36c906320ee13d482383ab096a2dfc85f8b8087572d142d68b42841703441d480ad032603dc1d88379002a20bc36c86ff0d5612fc83986e9041502b607b80d107620ea45a786e903262d64067801502562d6c36780ad16ba439459a84b50755064e0c980d081ef034407b819389fa247a07bc0cf004a2aa42fa80d107622d841bc801502562f0c041869b179225242d686cf10ae150a068c0cf031e034407b8b61032610f45d2898507822f0c3b488b1214e53dc5e443c181a2063c07b8b61002a04ac2dd81d917922f341c786cf0db216947f2419381a203dc0c78b61004a2aa406780a1002a04ac0d28b970d8a088439d8ee725d23bea07bc3c101a3033c012801502561fec07b80d111a2063421e8b0b14722cb2068c737002a04aca37887b09de208c3ee88c707f203445968d49087a064a07bc0150256063c067802515a2063439b88c310f613bc3ee88c7192e0346968860901a10096227844b08ce033c00a86d901ee1aac0508025025612ec6328e2318cd12ee39d84458d9a40ca170c0150db1009625d82e1004a0ea4135844509fa386c2ff858f28fe1aac51d8f7c897700940b684fd2a450b8627b80258142009413580f70d5500960128445089609ac00a82e111d208f411f8c3f003618b425e83e508e10b86225826b002a04ac26684bb17d202a427c82e11bb208849798f1285c33cf41708fcc899b0094225826b002a04ac97e84cd111a25b40b744cd84d602a40e88dd9044230f425fc26b115912ee00f8025089600ac2228015018612ec7cc8bd0897709ac00a888d0dae3e9a012c44b04d6005401286d903510c3600a830d025512de0958317260a4c2a256cc2d013a2d12254c5310d4d129e0998ec285cb3d0c1729034877f14dc1df44a38cee115a23dc1331cb1107e1c3849f10d903c604e891a80573f04050802b01e2107a188c21b042e51ec936812a83530c44531812a80570284321821700560074318821d08f606a43a383ec88f711ec4c68015025618fc10d8631043a1b5436693f488f70054095863f0436085c31886d514c613d4a9840e38c524afa059c0a109ae1e9a016c01f0436486a014cb77013a33a2012d2d3047a014416a401fa752128c05080b30a06007c012949318924b24a6a82a1054e12a2012c0e3013a18bc0599225126e129c071809d003e00b4014802508f64e446f344a7927e038a251c0e312f218bc31e86db013a0284320873f08f640ca071c0e3130a136c071c0e3095a26d2071c0a10c8218bc39f863d0da612dc07184a70945038e317863d0da602840598503003e00a496494d50b6a4284912850506ae0d8c62482d50542038a25bc62f0c7a1b4c320873f0166140c25684a30d964b24a6a922511ce31241538ff4895b18bc31e86d30142190439f84a7802a25e481944a3938650644d9447b803e00b401480250e6e379a18ac5331c410b5616a83150255115e0f58a4e862f0c5c972812a88871d3c560412b88ae110c16f844308ae0274095879f0142119c56e903a888711ec22b809d0256128c225809d0256129c56b8cb308861d2c3a78cbd0f3e50da221d1070885129e22184bb094e22c4853898311862b7a253c7532222110a251c09d088612ec39b812b063e2004463888308961c6456b447b88ae027421e812a88cb02842fc4457888612eca0c8b6e8887110c04e8b728887033c09543a386f20e8c1d74425813a2f1220fc98f013a2482203c07515f90fde4b4809d1231)))) (q (q (ReplayFast.packedGroup 6 0x192a0f6c8390e2607b241cd01f0e223f2a418cfcf105f40a438590308eff13f405082e10efe0b52015c3c7005520ae03794808e53100439448298e1e1c547e743f387e63cfa3b9c0a1002a13f43b98318904f3a3c74687031d21208e0e28db8902b0cc41df48058546287a2c4c05f0a6e00e4044837f0b121ee2129c0390a6e017c01882528f3f1e7c38787091ead1e7e7a587031e99002e3cf800a8fff0e8411d47fb8c6a18b41d686a48fef17141b647f5854a287a213c42723c110ee26e843a8fe303dc3ce47a597662a1ca0a8bb48877070c21d479b816e2e8a3ccc4fd054a114a3c3c4fd299117ae3c38a3085af1dbc36582d685b30a7c2f5423d88460a1411e40c5818a030416c47978ff21f4499e4785840e178a3b5c00926d91da632c865b20b11d6e6ed8e0907de3862368c217043606a234fc1eb0272259a2b8cf411f5e3dec70c85711d0d1a465da85a5176d1a3658d85a5163114be534852f06d919c623585e38bc629fc503836d12aa49fc39245e386da281c2f187371e4e1c9446190a71162424c34845e394e20db450385cf063e1c922e7c56714d2281c538836d0be61dd4346844114bd159e4a58a708a5f1cdc2f9929514f513169af80ae819b173c06644bf8a5e4d7444944218842108c1bb40cd940e03345da445f993627ea18ec1b703e20d4c1144119823207c2189c2771e1d0c361868f6104de37da186c27d04e2379216dcf551e3609dc6f14245852e0a94338400b802a0b6c0c7824509e21e6c186838d0fe20b6c00a818f019e131412284f10f361da417080a1063a00941d4831300161a7c35f83fd08ea1b3439b845e863b0b6c00a818f0bde033c12284f10f360c348ec876905c202841da8b950dee16f42fe84730f32179c2b3850307fa1b349fa92e7097d0c4e16d8015031e0c3412284f10f360b84050891f075216e4071863906261b34814431385c20284122801509e239f4714879b061a299c0c78c9117ba07ac3688eca861b09142788784848b005416d818f0bde47643b482e10142133416d82e1048a18ac27f80a1002a0c4c36a831c85b70b8405082db06320c3427f42db85c2005405084f10f36063c16d83170f2e0d2c2f1875b0c2e15ac2dc83b485b7063c27882e11c52005405087a505b6039448f815d0d561dac97b8c14848b01441224797a86e005429687968fe305ac07246238d7e1aec0d444e78eea1fc404e84e70e4a1fd43b2862306d91fd604e843f13f61a6447a836c8fe302744ab47258fe227c400a80a10e491fc604e89e08fbf01940174443a7b2110a3eec7dd11d6027447047dd91c2005405082e101ca450447747db85060d441dc46118c220bf2021c501008626b4aa988468f83033c6b947b78642240409d805d10ee201a3d6c0b723ba2a1a3d3c0cf163a0274553444984c22be2007c34b001d091600a8245089209023cac7150e123f423c6ceb71d6a1c24759478b8a6e329c01c87c08f131e7c056476b8f1a3b2a27fc0e50029132626484fd09fe132400a84f10ed603940b587858c2e178c3cc476b89fe1dac00a44ff802a028417082e48993005405084c909e60c62264c0150efe0394186c015014202b418984ff099213cc186477f802a1dce3cf876b815a0392349c693079d1da600a818f05a11c9627980e50e4a1d9e3668e848ecb09845c644a7819e34ea11ec23d047e006c41c4343894e39e2183c2df171900a61a18a4d060e2b9c0128028860f0d0c526826119d202b4714830717f511a609780e486872ddc014820715ce23b40fe8bfa84c30274130808f1675098613092e1013a06dc1a18b770eca28048728b93172211a45844765813a0d0c5bb838704c22e2424b84e70eca2e5c79386d7291a2e423b2c09d16ee0e1c45588d7114a2ddc37491911721133e09081f08687139caa486d7013a09845c485c3172e0d0c418446981d607c2130c46909ba133c26c809d172e027427386d704c20d0e46986b1250e2e420a7c14f06851d8e028876289130c9c2444733804a0712395c045201d119610c8732889f086c227431388ca02b216cc2d906250c3e936830e884f109c395406d80da00523b1c3eb19311d861548c4684b7096c6374757a9da47648ef8319a6160c623a3cd83013a2efa22ac0b7175d0f6e1eb83db08a91d0610689fa83f302740fc4155811e36ea0a7c09d029e33f45c3414f89ce127424f82e8828f083454b4143828e000c0a1814f1b91051e0aa81468e77116c1e9845888d711ac4254733818201bc017470180be00c43b646f1813a2e020a7cf79029d113e33e844e8b833d1c29b8de08287050c09b8dbc82ab04f42e04147828e055468446efa4ea421a376c42310511b86a6f89f08db71b6c1b9443b8eba10ea36dc42906e11b6600a83dc8daf2e2c04e8d2e8b833de40a381311ce10ec61d885c1005d0eee5db838717050ebe1d881f087470eec1d18711075d194620683fd21710b4616886508dab0b4482444b785a212da2adc2d10ab51b3e16892e286130b44184412b9eba04aa362d44b02550fe61fc812a802b005409545a38b4604aa2c6c58d02551a1e168868681bf0b4406f46b985a2324a353c2d126f11a861688c508d3f0b44613406d85a201b2349c2d1224d19ee1688c4e8c8b0b448dc464190a604aa31ec8f1025518e616888508c5f1d9c09543cb8796) (q (ReplayFast.packedGroup 6 0x17c1928412819b028403181631c2a057c742803301ae0c647e7812f206220c43318bfd1eee004c0e488591df1004e139805f0652004a031c0a101ae3f3c03191d903520c64029815b019a17f4a75851f0c5219848f2882e819b02843ab40638142408406b8fcf0e1a40c4119871300c61e843c980cd038a0592066c09d04661c4c4d08115045203320b2c0a101ae08cc8108fcf0e1a40c4389806302ca1e843c985fd013a405c2bc85a51d0a056ca6a856303e630ba0b2c0a12042035c41490291f9e1c34818901704661c4c18181651045018e050902101ae20a48148fcf0e1a40c4119829b00c60c0e08a81132581018e05080d7046640847e7870d206220a4814829b202e1c4c0b280631b710a6e050867d0e26035c7e7829b0f4202843898793201a13a46ce429b81421c4c08a8113102e46048f295272a7627ac80641658142035c29a85331c2a40a40ad86ab05420c6206bc0a1206a0284249829b1e7e035c1a481652042058470a812f060613f481483b304fa1c1402f8f7706d229b2181c0a109260a6c79f80d702c238540ae8e85006604bca928f7704de0c0c89c853118061ee43dd91030fce089484383eb0c324cd420b8798860744ac181449381ae05941d685250efd0c061458f768537028406b815d1d0a059481081611c2a43ac1738af51eee0c0c02f862b0c660c0480b84f5053629b2180c0a10aee00cc0978535010e1eec4248a81060240a206bc0a102ba3a140b2902102c238540978317042e035c18d83a5074e0d5c1a78ee902260d4c27a8f77201a405c1df85792052198c25686c108e61fc424940d78142059481081611c2a035c2988539227240a206bc0a102ba3a147d580bd062e058470a803302ca4084097855b0cda405c2b2857917fa0a6c3318f770aee017c04387bb0f8a035c16283b28cdb02840ae91d9062d15de05081c91df20a5ca43455b81420c5c2ad851d202d156e0508e85204215e45de809d058a360228dc0a104fe09e481485731e7d13262f78ef8888b028466890210af20abc0508989081a241481940e780a6039a171c0a10a6214dc28d9016858f0284139827f1eee549481442c58e2608ce0509034819b028404e9021016e264c34640c981420274072844501920c640668693035e3a1a064c0a10192039422284c905e608cc1638766846702843668fce835f1cdc05b40c981421114072809d09e603249fb846705c640ca064c0a1088a03942798319035e132416286f50622032406893a7089a0b42064c0a1046619b42fc8fd31cda032478f44c9814213cc16a4445835e287c22680a1013a13cc9fb846708890dfe050855a858f03241bf8a52835f02842ad846a8303027450894bf030206bc5054181a97e03ac114848d013a28443b784c913ca294c94888d7114a282c36588e3058e1c6c506868f0b42274436e89fb013a2844a5f8a0b01d606bc2648a53252206044698a030d62120c9438dbe835f027418d8577035d05560aa820507c2355425685b10d961c7c419c8a3110621bc39b847683370e4c0cd4817902e1bfa3dbc0bf0f6d0ace89a82b28fbf011c06087de8f1301a49a4455f8abe2bf23c3c29d19411d7e3af907920ee1c1c7f8432b865607ac2748c008ddf00f4377475f9a563fdc38187111ff50c1e13083068e0b00dc65546c9875a0e9436c46558b7216d4662450f9f96351c7e843a98c6218fc36986d085b3028438282d909fa409a16cc705075220cc1a2834906961dfc16c82e705d61b247a68e910caa00f411687ed109a41c43c391390f3206ec30085310ebe143c352866120a51b2618d86c90caa1e2476d8e3f0f0e44e43cc803d03761804298822d0ebe1fb4352884d0cc2143c76947898caa0c6c3c48e931f1e00f40308679045a1f94881917904a91e2632a878722721e640dd86010a621e24730803d0ebe08b435287ed0cc221342878f848f131e6420b91390636018433c89f504aa000c3f994ef0aae1f9c723822c8d9339647a88ea51e2a1e1c89c879900c219e40dd86010a62105c3af82550d4a1fcc33088490a1e3d1216cc77f01421b2416c8a1f183a059c00190231e76028401b8ec716c63dca382c3a90e0a1b341d2470581420d2c1d487050f120d243bf8a1f10951e2627e9038875320cc1a2834906961dfc3c488510752214e1da8a1e87530b6405083a910a6307c8188587227252ac1308d3890a70ea416c877f02ce0984631885710aa09bc4af885290ab3d5c42a8ea690af373c71a88558b0e214e2cd8d3890a30284810478986920d2c00a83a505d6212c76b8e8f02661e22425c0150f1216c42d985ab1a7e42946a2483d814229b241cc167143d20ce050834b14d91e261308a5e8eff028454a43c980a60f2234fcb5b16ba15dc5b044cd852e287a264c397013a20ca1dac3b5002a1334264467b81923a12266c18f047d0ed6389801509920ed40c7867a876b002c05084c90cda19a433180150bbe18ac31480ad01ca1334281818f09e20ed44c290b706ae2e5437c81f51cfa535470d907b0d3e3b923b9c5bb0a3514b61ae9336862b1b542968318820b041470f903d0a6e4102082c1051c3a14e481f41058a6a0c52004c1050012041a266d1d909990b8e7e982e31d0d1c4e17087730efe0b8427e80150142063c27a82d10bde13343c48bec899b133400a464b8d7e) (ReplayFast.packedGroup 6 0x18c76590eb1f5602341d280e9200210342078ef9206605f4021819ba3b2405a021c5c5008503a61fe86ec811b028427a82d10bde405c8198ef90b8a010c0be900107fa08f2018c0a10072018c765812f02ce05ac70a902100ba0b14018897305fa40a404680e904d609dc1d98f7707fa0d1427b83511f564fd44ec903081d3028401c81671c2a00c404680e9006a05962068ef881d3028401c816b2042059c70a803112e640a429c82fd058a018c765805d025e02243dc910301d20ecc18d884514da0d447bb40e980720a5c018408d85fa18442ef85d5048a1b3a039d3311eed00c6050803902ce385479f803702d640840318ecb025e00c4046831b00e603a47bb81651f562c1c1a39031201a161c99881eb0ff21f440044165814200e40b38e15006e00c403980e91eee0c6c16280631d9601740b59021025e02fc0b2900d06aa29548184165817e00dc02e845703d6186407f87cf21b644043de822b049a02141f58417038e1142074c0a100720e9418d80631d96059c70a805d02d640840978219068a13dc1a88fab201a40c405f81eb0b0e121407f93f50f9e10843de8007010a167427083c117c101ce0508039074a00c4162816b2042059c70a80631d9609bc13e8f7720520d1427b83510d063eac818848508ba4fd4210843700e61ab422c408d81423cfc01882c50072059c70a80631d960ecc1758fab019a02341ee40cd81420ce4198833520623ddc427900c811b0284137827d1eee40a49a4913926ea17f42034031814200e40b38e15006e018c765805d02d64084097826b074e0eb4152883d051615bc8148f771f5619dc29c80311b2900e605080631d9604bc7e7803920620234074826b02ca3ddc99887f30fce066c0668f3f035207cc70a82ab006e1c0429880a101861c3481088c5202e330c165822283e702840f940e78e1a4082066c0a1033603a413580631d9600e481881651eee4cc43fc87d10fe643ec0308fcf065a04bc0668fab017e42ac081858720420a7c073419b8142066a0b2c0a101d200e4149883081d3028401c8831014203a47bb80a102ca38540f9cfcf007240c4386902102d2066e18c80cd05a9059605080631d9602347e7803920620cb413990350e26066c36c40e9814202340318ecb1f9e00e4818832d0d06099486c934d17fa00843158e151e7e06a416582790db10236050803920623f3c0318ecb011a3cfc0d483190e1a408481a81690e26385413c80e902ca3ddc1ac900d09d207ac0fa8bda82cb0284074808d1e7e0c6401c90311f9e1c3481081691c2a00dc13c8831025e338c38040e98142023479f803910620c648188fcf0e1a408446290170cb605a470a803704f2018c76581a9025e0a4c7bb837526621c040098ef10fe614c40e383eb1986535c3f386d5044502360318039011a0dc4066c0a11f9e00e4818870d1062408414f80d72906033206bc57305e10336031816e811b028401c8bfd106100e6050808d1eee03345fe80a120520284066808d1eee3f3c06b82d502ca0284066808d1eee018c7658fcf1c2a09fc01c8367201a07d427481eb206a1c4c1428bda807302847e780cd011a3ddc06b8fab1c2a018c0bb80e905aa014407180390ee6405a01cc0a11f9e03340468f7701ae3eac70a806302ee03a434486fd0d5e038c13f8ecb00ba0b5405f8321025e00e429b80890f7243c415a82850d4d03a6050827f00c63b2c02e80bf064204bc2c285b7020614743e790170f7a00e460240d78d120d746ee8c0b19ba527a066c0a1011a3ddc3448fcf0da2018c76581a90632188c1ae80c318e603a406e82cf002a0ebc066832b2a02134480640cd814202347bb81a91bba018c2dc8176811b02847e780631d96023406680d71e7e06a40f988dd006e011470a829ba612405a0f9c0a109d240d480683610c95035e05080cd011a018c7658fcf01ae38540bb816f04e6231417890171f5600e4a9c87b914ea14c414f83c481af0234150838c819b02840468fcf019a09cc1368e150b1e3cfa066c0a1011a3f3c0318ecb019a38542c781a90632188c18a856f23120d84119900d0e2613a40f582a917b50336050808d0cfa018c7658fcf064e0184097807902ee05bc46290170072035c04281c703923be43138f3f0352188c18a865b0ade11741b0900d09d207ac06687e50456041e1f581a4819b1f2c41a80cc81af0284046806300f205bc33e8ecb1f9e0c9c030812f0f721f2c41a86270352188c18a856f08ba0d8480684e903d6033625c81070f06161437c408d8142018c7658fcf064e01848148cd30ff21f4409780cd1f5602fc081858504ea19dc52782d503520144881880f0f7e1fcc87d8457201a035c0b48e15206a1e4c073839f056a080c357808d0df218a417140e7814205a470a80511f9e40a413a812f0b12405c337877281af02840738fce819b02847e79029019a385406b816582d2039e38a902081af02847e780631d96334c3fc87d1064e01840978e850176122407f858503d640341b086ff0f2640d2066c0a100f21afc7e780631d96334c3f987e702de030c06684e9201a0d841658c0b15c63cfa066c0a10186018c7658cd32206203c13a8327025e0e7c2c480e7202d018e050812f01ae3f3c031816302be385416a8233019a289c23f836b0a4a164c6ee8673205240347bb827f09d2))) (q (ReplayFast.packedGroup 6 0x3b2c27e87930766403419d86c8811318d4314821b007a02ec097858503261a1c00a913f0fca1f2c0e2810080ab028401c816d00120332012c0a1001240a40028f3f007209f41388e1501f63dda004c0a10072002402a8629004a3ddc147826304ca01d457e85fd0d55009605080631d96022470a805d0012015433090170a02197c81986470c5600c474280051e7e00f41078317017600e4137808d0fce1924652931b2a2e05ec1f582cb1df2091400c83b3004a0682046c0a100c63b2c0188e85000a3cfc01e800900aa191c330901701123854137808d20421fcc99890310b72038a046c5350af24c549c04089814202340449030811b018c01c800900aa0a9c07190a10d550226050800900aa198480b80311d0a00e40b690210af21e247bb80631d961b7c19e85871a3652ac89c4009814200c474280051e7e00f418b80631d9602ec01c812f06360e941a58347068a40c48068f770cf201840448e1502da40840f581650b0e002411087cf0f9a0b6488087c504aa106480083ff1df2078c06a85790535022605080631d9600c4002831700720d147bb8061068e40341a5903106363cfc74280bb025e020e13787972675015601c82a50142018c7658039221a3ddc03080311d0a02ec09780551c2a05b481083d1206219e419e858702061f3c81a910109fa44e412a80a919dd015605080631d9600e48868f7700c2001479f80311d0a02ec097826f07a240c419e93310ff21efc3e888fd01fe07ac101900d09e2315a021c061067a27ca002c0a100aa00143318bfd00863dda002c0a100aa020c77c80392052065405080550332061c0318ecb011a385400280311d0a19bc80b853727021eec4248a810b72408202ac0a1033600c4742808d1c2a00cc0318ecb00ba020c77c8055000a02ec01c812f06360e941d38103048213d43e78663202e1ef481485370111066e05080831df200e42c2818703320e941d385ee83330284818808d1c2a00c474280631d9604bc0cc8f7700860cf43378663202e0efc8144199814240c4002803900c63b2c14190eb1f560ce481a84fd07b9061e05080831df200e40c380e3032b010c7bb8283290d010e01c8195075a010a0cac0a101063be402a8aff0071061e050808d1c2a020c77c805500623a1401c80631d9604bc1d283a706960d4427a82411f563ddc80b8663102a40a2046c0a1000a018c76580311d0a02ec01c812f02da40840468f7702ca40c40ca81870b0a06647d5819b074a0d542c7900d094640a20cdc0a1007202347bb82990085066665b834b0c5215aa0cac0a1025e018c76580311d0a02ec002803902da40840468f7702ca40c414c831b06620cec7d5900d05ce0b2434384c10765061e05080631d9602347bb8061000a00c474280bb007204bc08187cf0f9a440487d82510c4219dc81486630b1e32dc15a8faa82cb018419e8a54811b028401c816d05322fe40664083814200e4041828317f2023407dc16d019b242c536408d814200e4041828321d63eac002808d014200c474280631d96078c0668b4e811b028470a803901060a0c8758bf920523eac0318ecb011a0e92041c0a1000a018c76580311d0a02ec01c812f1eee0184041902102da38540f181c9058a23f43dc91030f964cc481880fb06360e9c1aa824d01fe538c5ab40fb814200e47bb82970085020e0508f770062018c2d081710142018c76580311d0a02ec01c812f0532078c02183a50b1e13d48148ad5202d010e05082c5000a00e40318ecb07660f741738c3a800b02840318ecb00623a1405d8039025e001470a816d2042010c7d58083074a03ec77c803b03c6034c3e190f10f9642ac818890b1eee0184198810301fe16140f385a5155503ee0508039010600540028c411c29020e0508039000a38540b6902104d600c474280631d96140c2c784f52052405c57781e302c9010e0508039000a38540b6902104d600c474280631d960b9c2c784f52052405c57781e309910016050826b00c63b2c0188e85017600e402e8033000a40a433180431f560b9c8758b3109ea17641208f772062405c00c8055042219e42808ef905a20ff481990010cae05f439189770f621abc40e83f10599010e05080052052198c13588591df2010c04190330b8a066a041c40f0f5d010e05080052052198c1358bf91eee216477c80390086020c07d87fb285903ee0508bf91eee198c42c8ef9010643fc80b8039074a018c7658331005200c4742803300ba02ec09790330cae03ec0c380d30f8e439c2898b690a2103ee05085010426018c76580311d0a02ec44587b1108e201c28890ab0a620f148184083814200e41d2801500c63b2c19880311d0a00cc1f583fd200205f4041862513021d1404e80fb1005020e0be82130066017405d888b0f86078c23c404381420014814866304d6216477c821300623a1401980631d96017405d803909ea1764168901707d60ff48198501200205f444587d5108e066404183de800b02840188e85006609ac0318ecb017600e413b8f7721d63eac066808d074a03a4800804321fe00a480b85010c9a14dc0028511108e43c4aa983c30561001605090ff202e140401c83a500c63b2c8758fab019a00a400a800501d2400410980311d0a00cc02e80bb025e065477c81d3034e521a0cac17d032a15d2021c0a10072) (q (ReplayFast.packedGroup 6 0x24007801304d600e470a806500820c640398316808302841358af7205209c40444039814209f413c826f00d9004e0508039063206a47e786d10012001402080131eee20ac02287df08ca385402784e102a23d9c392404590564a6421995732171004e050801300aa011470a4055814200e418c8fcf001e3cfc3b6912d00a90116050803900120c640628005223d0106050801300720c640d48fcf0da2003c0048f3f0dbe0c6c1ad835f05763ddc80684e9008238543ef9299008a1fcc3f38223202e23144184045814200147e784e9008a010470a80150dbe093c0418bdb055220c2041c1fd0315011600a839f143a29c440984a52202093a020c15119ad004e050800900720c640d48fcf1e7e00140209017008a196c041835b1eee182c70a876d02a21fcc00987e7038e072411581071df1020e0508f3f000a002418c8041202e01140d48fcf0b8e037ca40848309f2141435c8f7709c238540a880128073020c01c82c5000a0eda01ec0a10cf219d401e40398142020c0028039165e40a201cc0a1002a00e470a8f3f15c61fb43df8085010600141dc830101423a140a28697180502160508083007238540078f3f010a005402a82eb0fca3eac25e8f77051600141dc4085800a00c41db408381423cfc18d80391c2a00241a78f7726761fcc3f38005001e0d2418b805500821fe43df8fab0d6a19e481a80a1202e140442487e700be00dc107800509fa1fd4814864f101214dc4d6888501161d34946404180a6141201cc0a1058a003c0048f3f000a236415188051df201041dc834f06923ddc7d584bd29061f9489f9028801f028400486df0072385404182a3001e29b2041c0a11be9003e0508f3f11b23be40208005058a201400790170cb601cc18b804721161d84298823b20660fcc90083de80e70b140028349077101b67e7803da05232747bb4039807a028403680391f9e40840048f3f193a3ddc137807301063eaa039c26f002a00dc25e80730fca071c11283eb2991020e05082a5002a408400282eb1d0a052422f406d814200e47e780090dbe001401e808306920a940368a1e810702840028317054a13fc50f407386664cec3fc87bf00be022c2d98084807b028453e40398142039a004c0a100723f3c07380a11d9600e47e7803d1c2a04ec79f8279006e01740048073038e004c0428f770f761f9c041805480e7028476580391f9e00f470a813b1e7e09e401b80090352030c002872500e60f2480b865b01063ddc77886450142001477c819106d9020e05080391f9e1c2c8148293014200142fc8713206901ce0508fcf027609e402e832d0dbe01543f287e7220620445f1839f1eee20c40508fcf09d22664806405581422b8c1119029118a405a01ec0a100723f3c07380a10012011c01c81a901863f3c7658f3f000a00f47bb806104da2f8c3f987e700aa088c578901680ab028401c8005061100f6050800900721b7c14a8830807302840048ecb1e7e00e470a803d05d63eac8558803220201548108073010602262458f7680e70284135828d00e5020e050933100c709c4a41902880ab028401c8e15001200f4175870920520a9c1628047000a0ee402a9357286215342af40558dbe00141bb8403133644e433f914c807b028401c8e15000a0b144024039814200247658f3f000a039405082eb1f5602fc19c90ab1006201c86d87d115c640a401c8223202e23148108587164900e605082eb1f5642ac40190db15c640a419c8031006e00141378f770d0600e4116872b0cb2405c81988c50ffe31848104039814209bc7bb826b0d0626ac7d583eb08a610c4214842327ea1214a9090208063001427f400981423b2c79f8e8506320c5c00480310072385416280a10262001401e93c31eee0cf4529403d8142017409880bb06360d1c1a2900d01063dda01cc0a10632345c018c0a1062e0c6479f8005205200c4135827100aa3dda018c0a10062405c8148f3f0c9e3a1401e83170632001401c8e150262017429b938109024db43dc83eb22060ed49988f77068a0eda01cc0a1062e0c640028039051a01561a282c5077100e60508f3f2052193c742803d063200147bb93311de21fcc1f587e7227e0ed44024031814240a418c8e851e7e00140188e15009a154c15194311eee04cc13882c508bd00c60508f3f1d0a00f418c800504fa00c43dc87bb22061f9c998880915c63ddc1f5828b10a500c60508e851e7e09f447e84db01423cfc13e8e8511fa071c098805d007a00143ee864f0176083c02b80311eee4cc477887f307d619240bd81a08063028479f827d1d0a04c418b8319000a0a2c1a28a29067e1c84806400981421b7c0048a6c804b166c51940098142002470a80051d963a1481081370b0e1b7c00790170af2166c542400f8aae44e2004c0a11d9640842c38e85026e02ec36f8709205200240508ecb1d0a408409b8005202e273c2bc90a31509002605090210cc20024135826f21b23dda004c0a11d9605948868f76800b0014018806302e2184c119400580720a8c050803902da40840128031000a0c5c0318ecb1d0a02ec09780551eee05948188009011a003a004c0a1007200c40028317025e018c7658e85017600940b6902100aa3ddc0b290310696002481480611e7e022437f808da06a028401c8031000a0c5c1a5802500c6) (ReplayFast.packedGroup 6 0x40a45759016802701941ab85932549003e0508001206200140a9813920423b2c1ab859316e100260508001206200144858e15058a00243ed800f02723b2a007c0a10d1225bc51383168013028400090311216316c70a40018142003c8108deb0002001401a829700110006050800f2042004c742814d014200240128e15002a0004002802d0532117a016c0a1001e37d2012c0a1001e40840128f771bd6028400482e7005a3eaa012c0a1004a00c47e78c9d0142003c84890208063028400780e6804b02840098e85001e408400080090dbe001476580bb0b0e04dc0218f77004a385402e89a91f560b9c6f54025850e0092009c0a1001e408400482fd1bd5003e050800f1c2a004c7e78151058a0004002845f0142004c00486df053e20c2007c2c500120a74050803100ca004c00782d50dbe2bdc41840318142004c00782d5011202847658fcf1f560c8c35a800100121b7c00282470cf20dc486b829d0065003e05080131f9e0004004803105e23a1401c8f770cf20a7401d8ecb1c9a04d405d87f30f8a003a01dc0a100960a7472b9033000a2b64a31855303a2405c77c814b0fed00e6050800900261b7c0028289106100c6004829d006100ce1be8a28806302840098fcf0062052c09f8e850c163b2a018c001000a117a009c2c50012004c17380050999004e05080131f55003e050800100120014518809d001d00b6050800100120bf44e280bd1d09004e05080131c2a002414b80a1058a00040048005143e0bf4742814508bd004e05080010012085c002804b05320b140098a1f1d0a00c47658133193600b2018c031013a17aa018cb5713f608141f083b906a60f02016c0a1017a00248558133100e1f24007c0d3007e4c6480b4001814209ac002802d00620b1450f800f1d9600241738fab2156201c3e4833900263a1405d813314a600cc000806101a63ddc04e834d0bc62f548064033814209ac0168031058a00140078ecb0012004c7428133143e0b9c7d5833914a642ac40387d11006440405d89a901fe1b8c0f381eb201a0d347bb825500661a640aa4033872e13542b34031814200b4004803900620b9c7d5403181420024016826b001e3b2c01880391c2a3a14019813100ba001405f8339215626a440188070b0a161c3de87c90fa2408423c80ff0b7a14c40fd8086807309ac0028035858a287a018c005006100b6050800f1d9609ac00480051f9e00b401d8e1500ba04ec13f851b0fba40a4178862f0cc621647d583fd1df2084c05f90ab200200d401c403b8142002401680511f9e003c765826b0dbe001401d8415016a3ddc13a902901ae157426290210b36268a01dc009005a00145f680a103aa09ac0028009005a01449b98fcf001e1b7c7d5803b205209d47bb806919ee1b6ca4c403b8142074477c81d504d60014004802d00a24dcc72b9033001e3b2c33185730ec242ac80186a91006405c2988c08805b0284004802d1c2a012c0078ecb1f9e3a1409a826b000a00f40208787290e0fac1fe8ef92002078c0be8215007604d43ee80bb21a21f1c3eb87ab032e016c0e380ae8083028400486df0cc620c201ec0a1131209ac00285ef09ea12d41b6402d8142003c7658fcf1d0a04d416a832d04d60024002805d04fe09cc01990291eee198c341899910b200b4120823f0716005c9b1843d088219c2016c0a11df209ac0078ecb1d0a02ec00482170dbe001400a8a5305760afc068802d07fa108c091402d8142403400287dd200208540be86490f9a03fc0f384bf0e4e1cb2007c0a104d600240078e15005a00f47e782c705a900f60508009001e3854016826b00823414050800500120b1450f8e15193a3ddc02f803d1d0a18d4022831b06920d4c7d5900d0d6a02f415a88032202095420b841920020ff494f8cd4808b028431980090cc6385464e8f7700be3a14019806d1f561ad405e833300aa0112036c63905cd015600287a2808b028431a866310b23be464e8f770422001402283fd19aa0ed400d940b07ce08a439d404581423eac800846f27ea05f415c897d2a590106050800f1c2a00240168e85006609ac002902904ee3ddc1a790eb197e2b6c0748fab0c524034800846f27ea084c35a80bd290e0cdc52882b912fa3be403d8039981e200a016c0a104d600140168fcf00630bf40188a1e805b0284028826b04fe09cc8148f770cc64224037936308ca21640df400f814209ac0048217000a019402580b1001e03043ef80131f9e00e4814855d01420024135800f00263f3c06082170fbe00e4016902880730284002826b0096518c0da80650162180413a8f7715b6526494c8afd0a4e4ca2016c009000a012ca318065016218042a6950e80270b1441c82fc801f09ac0048005001e00b400980a11d0a0024007802d04d600141628a1f05ce3eac05e90211eee160c40387c90142236477c803b029a4cfa016c0a11d0a0014135804b28c6019405886011f9e0b5401681b500723ddc13a90290aae111480b403986b633da007c0a11d0a001413580090096518c03280b10c0215742a59029001e3f3c16a82751eee2bf4a99400f814209ac0048005058a287c1738fab017a003c009c34f197e096c9a7400f814200241358005058a287c1738fab00ca012c0588553202e14c47bb858313122364401903318123be2004c0a11e7e))))) (q (q (q (ReplayFast.packedGroup 6 0x28c4103800b01f202745658325001604842ff80f9013a0c9c5188c8900660ee434a80f303fa4aac2938bdb2a1e52fa019c00b01f20274644803319160ca45ed81b7099d0ca600580f9013a0c9c6ef4033801603e404e8327006628c2090c00b01f202741938a310b6a322c64480f30067336c00580f9024206dc9e884b3006503ce005812101f2027464586e7064e17ac518878318ae0ee434a86ff01e639dc5b88ec0864b002c07c809d06490c9e07c8121001602746468da312aa49fc5654121801603e404e8121064b321c64494191919048600580f9013a04846318c892806232c43c91231919048600580f9013a323c1fb81211b4646046468c710ea6063c8838aca831f1f842054121801603e404e8c890d9628c41038acb088231c476e8c8c81f3002c07c818f16ae023c0904323870e32b2090d181166903e634f80f900162d5c872832281f32d6c0058b571aaa27ec5b086cb0b6222541928b5d0e3603e437483dd02420c9a07ccb61065203e41928b5a8653002c5ab8d5513f62d845ac85b316b61b2c19288ad0e3d0c9e10283e0864b22843588d3c81f3002c5ab8d5513f6429436f80f8831f002c0c78b57064a2d8424d93c516bd0c96005818f0ea60c94019897b16bd0c960058325166a2d5c7938a930e82002c26b8b5721ca46245ae81f507ba362c5ad43258016023c5ab4323811e0f82025c04700960942170c00901ce09ec11d42dd886a0a441b842d9801611aa168c21100b614d403241b986ba05920c7c00b16a6027463840ad8372430a01ec00b08b1009602f8024802b0b641d6400b802a002c05640158e2613fc170803d05ba0052067c323000100f617080cf09fe1c4c01e8014819f063c00a82d109ea0bcc2f780cf0e261b3429d432380c61c0c0ca40a18142143a190c0a1187107b605081ec8633028433d431781420ea218ac0a10da10c46050879480e30284038430f81421d6a184c0a10ae10c0e0508db08603028431142e58142283a171c0a10c790b7605082e485b3028425b42d581423072169c0a1062104ae050812a859f028436242cd81420fe2165c0a10ec50b260508ca8858f02845f442c581420cba15cc0a1186d0ad60508bea8563028461442a781424fa2150c0a117e10a6e0508dae853302843014295814222e2146c0a105a90a260508f34850f02841694283814254aa13fc0a12a7509e6050953684e7028477a426d81420fb2132c0a11cbd096e050900484a3028418c424f8142482a126c0a126010916050830e8483028485d423f814211d211ec0a11b5108ee0508f1284670284741422d81423dd2115c0a11e7908960508daa84470284743422181423dea10ec0a120490866050900a842b028480d421381424022108c0a12039083e0508fc883f3028480a41f38142404a0e9c0a11d8d06a60509018834f028481141a181423f420cdc0a11c2d06660509036832f02848154195814240e20c9c0a11d9906460508f428317028472a418781423cda0bec0a1062d05ee0508dda82cb02840d4415781423ffa0a6c0a11f8d05260508db2827f0284239413b814211c209bc0a11c190496050901e82470284709410781423f32081c0a1205904060508dac81ff02847e940fb81423862074c0a11e81039e0508f6281bf02847e540d781423a0206ac0a11e75034e0508e1081a3028477b40cd81423aaa062c0a11bd102fe0508df8811b0284767408b81423b22044c0a11d45021e050846e810b02847d6408381423ea203dc0a11f6101ce0508df280df02846e5406d81423ae2032c0a1204d018e050902e80bb02847be405b8142386a02ac0a1207501160508fd48087028480840418d9a000201ec0a105b900ee05084d308e500e61068cc4806f0834550402b843a00aa01ac1f90ec900ce63d809d16a900c652080b6804b09dc3c54013a61a0d4c94c400f814229dc7a1400981424bcc7e6826d1e7900160508a148003028416280012062009480690350f421e3c00780130dee028400282c50012178c6dd8a07201a07ac2358ecb0bfe173c09280c90d89004e0508005058a00242f18dbb206a00048188a53095e29a40f5846b1d9606ec009400f81420b14007802581420b140008025206100b638987a0804b442481a400fa01a028400284e91f9e003c1db83b904d60a94151828b052e40a470a8f771e7e19dc02f8037227e193c3f289f52206125c128400f814213a47e78009000240c418d835706a20d2c7658f771f5607ac03080bf001e03fc3e787cd220243ec3a28ca30c42123c12a40138f1e16542ff85ec801f02840009031000a13ec76583b706963eac1a88f77143e09ac0048a4f0cee1fd48144009814200247e780130142003c01284351d9500960508009027e3f3a007c0a1001e00247e7800120623a1416a81350ca63b2a009c1511c29003e050800902ae3f3a004c2c5014200240078e148013028400481451d09003e050800f1d96002400090310026194c2658299062d004e05080091d0a0534810400f814200240998e84801302840028009001e3b2c09c88051c29003e0508009000240c4350902102a6182c70a4009814200247bb80012062003c70a8013204205047658357000a0a8c1dc401381420bf479f800120622c1c7d5800500263b2c15180251dd62bc480b806315d10096050855d0aa6) (ReplayFast.packedGroup 6 0x67c01743a98752081c1f044e196d6290428483ed031a0eda005c00b0b5100d6005803489b7002c4d041558016055226cc00b107106060058180860f002c18344d380161952267c00b0d29133600586908893002c22444cb801614ba264c00b0bc50f6e00583da898b002c3b244c180161cea256c00b09590eee00583ba897f002c36b414f8016053a25ec00b0b450ba600582e88973002c40f44b7801624c225ac00b0ea112ce0058d9a8963002c2e644af801636fa252c00b1b75128e0058a528927002c2e5448f8016295a242c00b106d1076005841c8903002c4f5447f80161ada23ec00b13c911e6005894488eb002c3f544738016275a0e2c00b038911c600593f688df002c9fc446b801626e2229c00b08a51196005898088bf002c4db445b801625fa22cc00b143d0ee600583b888af002c481445180163582222c00b132d10f60058d8c886f002c6c44433801634da210c00b1859106e0058d5a8833002c50e4415801628c2209c00b176d102e0058d388813002c6c844078016343a201c00b16350fe60058d7087ef002c61743f3801635721f8c00b16390fb60058b1887cf002c58143e180162c7a1efc00b174d0f760058d4e8793002c6b743c580162c321e1c00b13490efe0058b9a876f002c5da43b58016281a1d9c00b153d0ea60058bba874f002c22d439f8016297a1cbc00b1a4d0e560058af88727002c67f438b801634321bec00b1a210dd60058cf286d7002c576436780162df21acc00b16810d560058c1a86a7002c618434b8016308a19fc00b18010cf60058c0c866f002c55b433180161392197c00b1a250cb60058d748657179430b4327911a0aae1558032864b1dbc4e391bc857b108c9a9428d857a0a3217ac0a9006d09762b28036805718c410b86430e7e00aa11ec00b175a02746b841ff8eba070c8bd40158b7217fc00a825c821b149c4404059801602a449940158bfa149c04f856300b2014c28a918d021a47ac1e8930f002a09420f4c96b0b4a08f20f3d1eb006d052637a84d529e61902090c4470065046e005812101662ed400581210166046a0a3c775028d02ce05b80b30eea00dc0a3c7370e92312a090c0b30eea048404e9181148623d45d141218ea600dc09092b5107d048601b80b3024200cc4ed8261091e13ac0a3875312f602741c38b84828f02cc226839d035a139a090c48f0bee07fa07cc44d04c103d621f80328193002c01b9415016e1e92059c00b016603246df80f5174e102400580370bee16cc34b80f91ae213b467f91811ade0e246a786cb0ea6501a07cc00b006e0bd42e18cfe81eb460400580c9013a02cc6df803717321d4c07a8b7b070a02742fb85b30d2e501c3658baa81eb002c064809d016636fc26f820d04522a72064c00b016600dc13f8289077a3c9c064809d090603d450187250ea606c4a6c88af116e2094452841b092e294c27682bb141a0e4c36681e881eb120c13f80f506fe0aea07ac0b3019202747938147129e02cc0648385006e17dc04e8f270dbe1a5c7ad88a3110608348ad8a9a8193002c48b88190dbe178c793803701920c6c07a8a9f13ca16cc34b871d1146120c44193b5173503d60058037122e032418d88190dbe178c79380f50dc216cc34b871d1146220c2418b030e322c7207ac00b0f09032600585e31e4e09fc07a80c90576081c57640f5801617dc793827f153e2df403f84ed05761a5c366839527262eda059c0f500163c9c26b945d04fe43948c4848306fe07d44a781d901ba47942c594650166163422c40f5801600dc07a812101f246046a74121801643946b887e11ade431c67f40f9801603d434b8ba7161a331c67d40f5a1ca02745d680f50dd606b45bd40f5a78e2eaa079c28d048a19a436940ef874200ca01cc6cb000100de00580ef198a00dc079809d178608341028aa11b723c9c5d4803909da2dfc3ac8bbc81df002c41181e701e6439401c403780161e0c079809d011e36e401c8bc121ca03bc01b8cc481e7002c0798d8701ea04849e28d8481eb002c07c8db881e7002c1928cc501e62c5c0a487331b7103ce0058d8500162ecc0c685bf1b020c9466280f518564394079856d0c1a230c43885af1ada120c93b8d588243002c09084ab09620caa07ac00b01e90c9600583251b0e36141938c2b1766081c4aa8b16865735b42418d58864b002c1938c2b176616040a4c00b23023c9c6ac8d6d0ea625ec6c241218016342c0a4800b064a30ac3d085c3024105260058d0b00160cac53c832518562ecc0a48d6d2a9216020a4c00b065629e41928c2b176605246ac84d9045216020a4c00b176605241928c2b1b02002c0ed863712d6361c27680f28657002c1928c2b176646248728d6d01e6076c195814912d63602195c00b064a30ac3d087e102410ca636684f300010c9e0058eec864b002c07cc0f917661ccc23e4121801603e46158b17176604848c48d6d063e3612090c00b162e183c5d940f980162c5c07ac1fb176500e6005809d01e636e45e085f30e6e00e455080ef1e4e2ea49e088c7110645d48c08b9c81df02744aa8bc2807302745e0803901de2f0a01cc09d00722e742418ba90eea03d447a8261087e22b201cc00b0e6e17cc04e8753036245d44bd88af1752209414483bd0836125c5bf9189007103ce00587468067002c07c809d064e)) (q (ReplayFast.packedGroup 6 0x18cc3d48164804700d4180824502be0dc40b48165003618fc27983ab04b200cc2dd803727de1a6c01681a08037009c011801b08ba0914319803501ce0c04357862b06361824060815f06e2099c13587730c2601ea060c245004618cc01a80e7060203041b8826705ba05da060c245004e04fc01a843506ca0c9c0d18164804f059412280350036009c07383010182038419884b506e6057c9c48105034700b448f946681c306f48af40c18c7e10d41b983af0661013e23b927702f500d612281a316ce18fc02780e1023a52fc97a8165048a0c0407381a3006a18ec0168b6700760fa4060404f82ca091418080e7034600d431d802d16ce00ec1f4804f0183096c0608306806b2d9c31d803b07d218fc279800b0fb210d4ab9811d1ece515425e82cb006901ee022821100f60644159925683470c040d182450c66130c073843506e20b7413341ad8b6216ac5e241a3848a130c0b2863301ce06b40d1844d05b1068e01982670f522232060c24509862d9c31d81650c66039c18083cf078e013c06081a3089a4d820d6cb670c76002c1f281ad16ce449489b826c835b131413081fd0679039e180824501ce10d436d40e78c7618cc315863f08960c040b281ad04ae539c1b7842b085a1a8c01680450ab2039a0d6c165006618cc3d482c6834338cc7e18f548183013c31f80c104d242120bdcb3d013a0d520b7c09d152105ae39b8cfa820b041412e415d8b0e0ce40a040e581ca00020aacfdb0a6e3f8a0a9c09d173105065c1809d080d03b634c803281a7034c07681d2827b258c04e84b081db04f409880d681cf0194386819481cb06b40d08711032d019e05f8067020d0346128866505dd033612890ad048902a60b78c9f0015022e378838a810f03440fc85c5020501be36583ec80a301640008051010601bc054868f0016022c0aa84850d9607f41db406f80a2021c16c808316ce130c066936300dd03362ff81bb088244dc0eb406f80a2020c35584c301ca021c16c803300b2000422983eb00de014404186ab010e0b642ff81d7009e039c2f3861327c901be2ff800b0bd20734a6788c50b6a4cb40378973056901be00282eb04e601bc09c817b00e61acc062406f80de0334137808881cf1aac005803303ae466c2ac9573000a0ee461a81d302a601ba043c051010e020c02886ab098600f407380c12596535444c812681cf002c15a91670771021e7b381b72ae607c2041c03300a2016400080830152021c054800b03fa027402c800101161212054c4c32305021e02880870a06014402c80010066022c041408780b2000401980510106021c1ac808b836e10d40f8408780b200040198051010600cc34c877d086a428423c808a8107002c1cd8083056a041c38180e706d20682041c00b08b20ee417e8071069e0d440418703033604e40c94083824604e404540518066016400080c700a202a40e2869901da05740b5836d011620f40388b07109e0d4404181f504320af419a808706062ffa076c0a902460b1c0f6810702be0e3c04582f10f6e020a073c711017e09dc07340a982d2059c0f6405180a2016400081c50d9612b2028c6ab00a2056c054814103e10146a4780ed00a215cc8448d0517fa036c3408651076103b635585fd01da06dc0a0c1c3007903b601980ed00b205040ae81f0828305940029525028207dc21c8791259d050698881c32a9e004202cd44f00b20e7a033c537041d016602c84d90609016615b814100b2460c03381f105b10166a3280590f5200cc34c810680b30c5c18584f30066050415b86c307324e240d8946d0f5a12e416481c5132601644d8400980120b8411641b181b6011c1d74141856e0c2c01981b100160e6c03683b50282037c2618af6876b002403680e70282122c06f41b1806605a4054803715621a6ca5f9465103606c409283990b5a136a15bc30b076a10140198435056e0b1a202c45906090ed60ae815b073f0c2c1cf8033056f0adc002439f86160b1c01941b181be041c299820e835b1c1c38181068353066c0d48537032d016602c90e50359016648f8413076e1cdc01684cd0d960e7c1d98059035b07141ac40598c1a16ec2fe85f3035a46041b383bf0dd606c43a980590f661a3ca51439f8e660d648c0868b1f660efa1c8c1fd00150db61b6845909ea08cc0b5816706431594190803686db0bf411942ef84a251a41224181a81200da04cc099006d03e62938036801703e42648419076a060420b82ef073e07ec392800b082a1a648ea836c85df03e4177844103010bbe26482d88303132c07cc09d072212bc2028a110886280c177803308fa0604252849901f111f61c884e7095d110e23e836d080a060439285f5072212bc04e8a110eee12542218261119e1a6407a4243848603d2202c09d080a280c0479181094910161c8894b095d0e46202809d0ea6280c241839088fb12941018725088e140a202c4051176210c04e847d093a284425184a109361442251c8af0fd2464a24ec505072111f604e84a308fa13ac24b849d0a23280c24184a48a1f134c2cb450586fe0b8a281c0330d320552280c68f0d2e51ac01b44ff8bfa00da27ec24901cd13ee1fb809d168d0ef61de84bc89f32a8c04e83ec89ef2f3404e840889e30aa401e44e18bfa149ca8790a0875333ec1d487370e9e1382272cf6720da) (q (ReplayFast.packedGroup 6 0x4bc0574127825e049a159c12f18b105e609783b8825304bc094400b82f2002a0b8c171001505d60ba800a82ef05dc005409f813e002a055c0ab0015025604a800a85330bd40054287874a002a13ec5b90015057e0af800a82c7058c005416d82da002a0b3c167001505a60b4800a822f045c00541138226002a13bc3ad0015024e049800a82b7056c005410f821e002a088c1110015045608a800a8213042400540db81b6002a06ec0dd00150246048800a8137026c005410b8216002a0b0c161001509ce07c850e84a709dc12942698c9e1da2133c39d099d02c629880b084c314c428b425b8a62146201bc569006d09662b0803684af158c01b424d8aa200da121c553006d08d62aa8036813f027c01b422d8a9600da108c547006d082e2a28036815702ac01b40a5814a00da104c515006d07fe2a6803683db152401b41d98aae00da0e9c55d006d07362a78036812b025401b4097812e00da051c0a3006d07162958036838314a401b41bf883602745cf41bd87ce027454d416f82de0cda0d9c3c9013a2eaa0d6c3c5013a2a720a9c15307b9068e6e2834a832b100c04e8aa482e70f8404e8aa8827b0cb404e8bb082770f0c04e892c81e303c422d410d88d602744a040fd88ca027448e40f585b60f8c13e823480930f5c11f401f888210ca00ac01f01fa027400a84fb02e6012200ac0f5002a007c04e80b7063e068a07ac01501ea06bc4c340f58d3206b2064c1b1095902d604e813d0805012620187330721005600f809d016a032402485b9021a0d2c0ca801f05d21ba400a83d3063604ec11f81c1091a0ab4075929111ae20341a0838301e906561e680148093032407e8015013a01240b9c01f01fa04f60fd84fa81930324086c1c50169032600f80fd002a027427d833d05be04f408680c9095904f604e833d08ee119c0d28294816b002c00f809d016a07f41a540b5816a002c0fe800b003e005418d809d091e0cf416f94f30dbe12b408dd40311f2464205ac01f016a0b6200fc0fd002a007c08d84830479046e07e809d003e005408d91810811046e07e809d003e046c201813d002a12ac374954d11aa220c3a78242823704f405ac441002901262208402803f005409e844121ca070c18d801f0236002c1948173006e17f4a0494d5214255448ec92cb24b60a6200fc015027a1104872831b009206fc21f83b9016a17f42da84e105a607fc872800b02e600dc8509551003e275463580a507a105ce04e86970751012600a813d088243944ca8049087e02ba08dc11b0bfa07fa09ec01523020b7a07ec17301fa161418d813d0dfe00b42d290c712ba41c4096c0370b76002a07ec015230205cc07e90c7006d03f60b980fd001602740fe848512a503f60b980fd0b7615b437585a50d964d0c4b0886910ce0e0c42f889f006615f438b80ab1ccd03f62dd80150eba05cc2c2831b013a03f42d2812d069653cc24284d101c650a4821833506763edc6ee8f8882e71bac2c2831b02e61bfc016819482e700540b9800b230212b439981b183f613e20b9c18f23020052059c20709f1029e053800a802b02740598173016e06c491484b9016e02cc0b981b10e6e077404e8733067a12142569419006e005427d844d0dd61694a818032836302cc0b9800b03fa027400580b708ea12b420e84850b62471c45893bc835b140401941a389720b620c7c1fd095905ce0c7800b040e02dc0c7800b01661d4c39b8173006e046c2d993910d2e06cc23941738e6e063c00580b3063602740d1802d02e606b44ae843d12aa13e20b9c5fd0b6a55441958172835b027425881b0834702cc0ee8753031e002c1c4831b035a06f40db8f2712f6068c25f823d089a14342da91d307724ab20dec1ad016607743a9809d0806115c22481bd12f60f120dec37f09ae0a2413f82cf0de60f64161820b007906b60598753031e002c4ae84f903470274793897b0791063e059831b013a06b40de80b70ea607740c7922903463c9c345897b20fe0f0c10484be83470c6c04e84f908ae04b40d183c4831f02dc872809d0816117c0c781a308060c7c11e41bd835a00b448f41b189ee01ec3658755064906b687280370236027405981ad0d2e17dc3a9914a835b0c6c25888670fd222ac23989390811068633083d082e72974342917a816702740b981a121ca0fcc0d680b3083506b604e8173034243941f986eb088a0c6c2dd841b0b4a04b41ee81a30dfe069a0d1d0e509ae0a2413f8dc1129e07649d985e901c6113c04f8c448167027401b80b3254211420d0c173013a002c0d0841b0b62068c1f381ad006e02cc34b845108de06ca0d6c09d0bfe06dc005841b019616d429381f12a1e035a0d1c20700150686005809d07e6257420d417382f605cc399847e82e702740bd81fb07cd05560f68000820b05cc00540e78f3e09c47c487031f1503862b2803701c2039c0aa8dfe81cf14cc29c8dfc81c3159401b8fe31c0214d47ee40c1840a12b203dc425086d00d62d585b1035a027421b40278b6a00da00dc2bf0035008e3008036800b0b1c511800480370c0401a801b004e1f640114027806a044c011c0e702ca1b0c0e284771dba05ea00dc03502ca0c0431f82450036008ca3c84f30755008e0118301004e01ec1438311049901ee01a802300360c0431f8245075604449af8176804f) (ReplayFast.packedGroup 6 0xaf49c2856d0b4a04bc38f8521199a227a024c4ff027a09cc07c81a1006d0026024800906520374028861709fe096c1684051818e0274028843f089a02dc0f2818d07ce01bc76e40498012007402480c70192056c05b805b0c2e5064055805080b702dc04e85e109fe16640d689dd014607ec1fb40498012548c053805080130ca400e8287022e05d4169800b0222042c032809f053202ac01780330012016c00e80c90d96169400080d705e6078402481e90061002600d8251048a2cac86e800880cb0a1c005807902ea042c08880eb05a6045c00e806500ee17fc04d80a7005e00cc0da9351033a131ca4c83fd04c901de04e81ab013a01dc0fd80a3813a0fb4127819480ef0fdc29e842080cb06b412d80dd0015016e00e80b4809707ec1b5401d80b600741948065050e012c06d828c8097007402d832900ca0a1c18a804b02260eba025c28701ba012c0fb4065802a027401c838a80b7007402d812d00ee01948c380a280cb007402d812d0bee1a5c13e85a10d86005404e806480ef007402d812d0bee1a5c13e85a10d86005404e811300cb0e2c15e856d0a46186c284837c80b702dc00e832900b6005404e8065253207d40758113022a043c08480f107160af401780dd046e01dc00580790a7a027a03bc27702c2181c019946d0b4a0dea032c7370d8600741948015013a12340e5806504ee0a1c019832f0d32135c4c3803080cb1b0c24681cb0be61cdc00e805b002a027403281770016044c08a81ef018e4e241ba838b065e0af46e0875313ba00c412e87750d8d0196361848d0396007400a809d00f201940ba80eb022604540f7838b065e0af46e0853d00620a64100836a80cb007419480db01ba056c18b83ae803b007436684f308d20c6200ec0b7013a007410383ed0196079404e801d040e0fb400a836b0b7e01940ef807709da0f2c201896b006101de1038173013a13fc0a98027147e100a032c01d00b602742d980770e5e0194059820707da0f9c0b983f1019614243aa85f10bba06545708031096e12cc0ed87770afe234c2e490a9030a0ef423040b38796028e05b8147006101de00e805b013a081c1f683f1013a0054103836b0bba53dc201887109da2b843f484b302e5007604e801d002a0e2c06585b1036e01dc15e856d242e21744318cc911920cbc94380979e4e00c203bc44d003a00cc0bc826700ee009c34d8ce3020d01de00e826702f206dc8e9809d002a0e2c07885ff03e24aac08f843509c900760db811900ee18c400e8217043618fc99986d302f901de0db81192a9217fc05980cd0026005c05184e48027004c0db8119078200bc08e834d012e071403b40b3889a00cc34d839b19c60c7408340b189c61de203ec2bb0061019600a809d033d016e22082c902760194194843f0b2200cc0188699016200b402d807d02e6187405b40b180661a6409d84ed0166338c05884ff038502ce0ed8225024601f40ca896b09f102c60e087a900021b2c0594065887e0b2409d844100660acc34c84ff00ca00b405881c3045a07fc01a812483871d740e185ec80cb04ec03181d3271e00d403242cb869205f2164c441013a00541b5837d063e0b0e2418030833f081c1b540cd836e046401180cd20da075c0cf9333023a02a2066c1b70232028c04b9333078207c4017865101990afe2cf8030857b00540a0423d838200da101c3b7002a022a08bc287022e05d20d9d4f30061068e061933282ff05fc0e883ff1f2104f607c84d304ad02c607c80271b4d00c6018813d09fe02c40d1413d836616b4058813d006200b4032413d8d2e00c409e827d03660b5c11e41ad809a096a0d1c12d02a700b430b413b8226459a018c03108aa06cc36591811dba054a018c031034604ec0fd80308277080c1ef40b18062083410383de806306b401882bd027a11542f98737057e0f7c10281a3016204ec8c08481070a20840a940b1835a0af409e8031057e0f7c10280b0857f06b415e813d006200540fe813b0163170c0d1406980d202c215ec1ad0f0600c4016952308aa1cdc0d99391147e009c11e421f809a015c7b341218d3204820fbc1130151078e06d802e806306cc018812d04fa08f483e813d218e506409d81e30346023c3e041e3836e07da09dcb7b013a0e4a018c031006606cc0f1813b013a0ca40478277034605dc08a80eb022608f45848b7a827700c401981b30bfe078c09d83df0f8200541949419072609dc223800b02ee054c06e80db02220774097802f097e06748a240318366078c15e812d0bfe1a64a7c84bf0882054c3a98031013a023c5d781a3043e48da018c3df0f82124c0188cb5030a141c8a28256857b1a740d985ad0bee09ac365941929f212fc22081530ea61eb4a0341e383c612fc05380330532026c0d9825b057a1f0439e850908ce085215ec09d175e1cf4a2041e3857a0afc14c80a700661a741ef809b058609f41fc81b300f21f0430f81e307f50b0e1ef80150726548c3e081b304b6093c11e8ccf00590afe1ef801507260a6403c80eb022e0fe43e0853d03650af60538033053204ec04e869d057e06dc15e81f102a6044c0b0934f16f60e041248ce31ed10afe04781a2857b06ec048809b07aa07c4084802e856f105c019947f070213f20fbc4df022607da15ac0f90b3904be01b93e304ad02c609780b0815f)))) (q (q (ReplayFast.packedGroup 6 0x1a4029807307420a1c00991d900c20ddc17682eb018a034c580800301ce09bc65c40e79d5a04c473040d381ce3b54099882680c301cc03483a1050e004c8ec80c500c23a9434c8f4919c6076461a406180d2014c03983a1050e004c0308ce303b2000c1378c351d59018603983470d32014c00980690636141c8328f871daa3ed433c80612156200c8808255082e015a062c0ef00e501a603982870b66004c069405380e6002c1d082870026014c18280c500d2076441e40c580e6014c18283a1002620f433086830952004c0398053060a20f41d086a504be04a4011803c80a7002c8ec8073068a01369c3817c801701cc1d0828700264764029804d00160d3c1a2817d01ee000c062803281ef16cc069c2b50069031688c86991daa04c4746400ba3b2004c03982870742002c0268053018a51b40be834901a503162d980350422165a005c07307420a1c00991d9006601341bd85b3001600d2039c01323b204140628073009a049c4464073802601cc28f40c580260414062826b19c604fa062c10504d6523c00980730a3e476400d80f700a6013412880c528510416009807323b2006c09c8e6b0fe2004c039810504c204fe11a8152820b041409c836f00260e8c17c91d9002601cc1774139820a004c039920d23b20c9ca8e80c580264764128824505f20d7c06241298d0608f2093c053009a09141ad80c4820b004c8ec8033020a051c17c8293074504168ec8013048a0d6c14880c582860412039c6670cc20e8a009c01300e5005e1a881b88027005c121824d23b201c41358013002e082c0e680c4814f04fc0184073814e049c00b812d01de01ca053c013002e09341058243039a4764094812723b20e840534129806600f457e8070824f005c009812d004e04dc1068117814613e44ae819481b3253c018405180a21bac05a40a78cce4e241774013802e04b4126820b048607348ec80d90066004c0bc807f1119004e00b8243039a004c0eb81bb1ece0364019850700af1a6408b808f02f633d423b4013802e0364019812d0416141c02b956b0e961a644ad9433022e029c039808f002611da06cc017025a476406c83a1003601cc071c6670da5036600b812d004e0934105824323b2111c22680d702520364ab58427061e04e40a28057286649847d08f9501c64ccc0938e451c821c0c7214129848607340eb80d7036a04a4316866b029104a6013812d04863d9c09494570561016e243817b092e016a0a4c3e504d9051e0b2813da7120912072c30d1bae0c4c79040c595fa00f203fcafd28fd01ce8ec825102ca014c0d14019889a035a00bd1d9027a005c03b86cb0002199c5e9805305dd005e072813d00ee1b2c0008667261e51941768bd3009a051c1d0869700a2013400c801700e601fc037821f178e0a9415c407380e6066c0918333051e03120a3c03309521a6c0408122827b04f4072c27d04c24764333866100021b2c03d80e504ee0a1c01980e301161a6c375819681cb09440b280e502d23774193413d841a04ec00086cb09f2030410f825a8277199c130413780ee02d44ae80508143083427c401d803a028438a870d032d048670281510296371a08fc23f0061047626b803082330a24018411799f605ac65a41158a7e17442a1411381ee00b205bc4d1006100fe01f80b6822304dc29b8212801300249b2410f80124d9a085c009099904260048d3481e3002437740d780121312066c0090775032e004814e8193002442040b78012434205ac009082502ce0048bca814f00244a340a380122a5a04fc009077d02760048bce80ef00241db406f80120eca032c0091709016e0048b3880a300241b3404b80120d62014c4f305a9007605081250e16069a00ac009073a0e241b3400b81f213fc01b40098012027400584330d96027400484a7002a00a416f800108e2119c4c98395003a3b741cb401d888e531c090912f0205002e004809d08e2119c05b9123052a077485384ef034a22c4463886f280600cc223841a80130ca40258009003a0274032800b0012113401981af07361a644c385d3006222dc4528051005a092a028c0330736027402885b1006a080c37b814880a3027438e871f0dbe1b2c0a482028017002c03785070012007404e8077019601441a983f708ea17cc2d391f88017012c0048015013a002c1b5844d02f1002e037805b01f2009c27f83a1013e002c01b820901460f4415a40a386ae165a04fd1d91962027c21a82ca813f03e4013859880df01bc03bc009003a063a037c379003a005404e8051067e0e84019806f07ee15b400485b10196007404e8485242e217c450947480df01441bc805b09fe009c07c825704b201e434780090b62032c00e809d090a1c7c45487d3116a0562032c1fd066d016e04e801d00a20d4ca0c842080a307f4004404b840e0022024c5a50ada15f4448885f0a4222848898036803f00c415d8164801713fc07c812e8013002413e812d013a002c21b82af013a007421082f7083606c41f5809d003d002e004812d283202da004c01d002a0274004833f07160df400580490532012a024c1ad0b5a14240f9400b803a0024005832901b6037404e801506fa0e2c00e833f01e2506427f812f038a00bc836804a8017002c194827700661a640b880eb06f2027400a837d0716506436584ff0092) (q (ReplayFast.packedGroup 6 0xe8c193931d2165004605584ff064e00dc1ae80748017001c0028467081e034413b84f30542025c34b812d0051001e002846700620064365872f087e113404f806f0ea617ec9494005801600cc0028467081e01c2002c011004200443978033006a002c22980070822103c2ff807f23c202b401580048043110423340118e5e00cc34c85d311621ac400583a7007a103c008945500e210a44008069004231cc01680ce8043039c0d980690c2a377400b87708023002c01983a7081e01c400580330d3200f41d3840f0042018c016842f085250ac0088017298d00ae1948286804310c43ae802d01e9002e397802b004200cc34c803508ce002c01e875d005a018a01ac033073600d2015c1d5074e00f420080790e5e00cc34c85d3116e1ff427f945500c600b430a80470d9642fa010c021005600f41d3840100f21cbc01986990ba622c445b86b10ffa018c01680470d961de400087750cca02dca1440478d3201dc1cc8281048e10ec01fc50b095900ae019846700171cbc4c482990d3a174c45b87fd039e0744048809b00f21004220803f01a20de40b0828101a21a740f894550056015c0c1817d0542042401782870ea60924005897b00c900fe048809b02ce0c5c0c1832903c50086397803f00da011c4c4802105f60222010c3170042073c0e8806d008e2624200806b030600bc061945502c902260d18164804301b402380af00424cca036c9890e5e034401fc379006b00cc00c86990ba61b2c2d891508033006403b400d81321af4347800d014a1a3c09d8320801b0284036800d04f600ca006c00d011202ac019803f001a022404a80ab00da1c2c17984f305da00d434782750152058c7a6852d11ed02a6754852d1d4100fe0068089012a02ac35e80e300da04b438584f305f20bcc01a8f4d1cb23d14296803f19be3c52044c03505e6035434e86bd001a038c036870b09e60be41798163006602247a38ea91cba00fc3e3910119a60a4478c408981520224006816300da02ec24684e903d607d402540bb811201b427982f905e606440c3818b04760d84670858509110226179800d02c60222054c27d1bb90036036870b09e60be417982ed0d1e02ec34e800d0026170405492050555003605d82f30d7a00d4006853701c63d1205dc6bd0d1e04b4052c0e304b901b627982ed00da0bcc01a8f2901331a5c096406d89e60be4176803500da39c404c869d0259026627982f900da0bb404c8dbd0066028634b80aa813313cc176806d05f200d473880131cde14dc096406d89e61af4176868f00da026407180e0813301b432782f309e60bb43478013058e02fc033820f0ed603c2036c64f09e601b405d810f01e20fac135869d05320e9a036c4f305da00d4036816301bd00d638a8035012e13cc17686bd01c6083a04bc70f000100d629985070b421a3c02d85a10d1e141c299825d006a02ac07640838f2651943a1805b81f204e2018c0190d96016c194839d000200c406b82fb02361ce407f830528b2522c151828b061100c602d844d00610066060801900620e7407b809704520b0c0458473091a06fc8b488aa8033016c0188019088e06fa00cc9db0031016e01885ff073a020c0bc805b040a12b404c808b092201140a682b7005a13740df409980b6081425680310132025c23940998066020c02d808b040a062425682c3037d016e36585b1006600c41ce8699040a34a438f805b113e228c3f48883232a21bc39b8477012e0272041c0310bfe081404185a10b6200d40a984ed0959020e10280330d3200c41ce80830d9634a438f80f71065020e34c8031095a032c07b4031841a020c0b984f9006202841ce86cb112a02640ca40a38cce4c3c0f340998d1e1a5c01684ff004e03e48378037196204e2041c20d00621a3c19486970d3213fc019813f0106047408c8129022e009c07c80370132029409881048107083409f84f9073a4a1c466884323022a3c0de40318142020c1ce820d040a13e40b782c3037a1b2c38f889f10161fa43f18173026603bc06c803101460ab436f80eb0c0902862d880a081070e74106808280b70e7402d80330d3234a4065c775014f23d415740839a5213e202dc205041a1234194839d0106016c0b782c30079016e67184ff091a0e7411480a702f2032c02d80df03da4e62053c32900fa029a041c0330d3204940838063002605e404181f9024e08cc09581450452048c25681d10af6000423b8729010d01d603a90b2827f01bc047816e827313fc12c403188c600c2099c505006100ee01d803082630f6c018412b898200c2094c2e30061049e095803082231bcc0184105859a00c207bd549006103be13f803081cf432c01840d388da00c2062c4d5006102063c98111043101ce32e92da80d354a40184061879a00c2007c00f00b9008e011829904ad014e6828ce30d0213fc12b404d881a1e1a005c2c10061000e005825b00e6000c1a4805300160e84143801323b20184019803527c60dec21a804c80c3004c0f34003802601cc14383a100a601a40308033018a0bac1bb84df01a6000c04084ff02a5034e03980c50742004c1828b011079031603983a1002600cc0348053018a039c0698ead04de09c40018b011da9039e730826f04e2000c5808e8c81a701cc0998286818b01cc0098069050e476423d8ea480c3) (ReplayFast.packedGroup 6 0xe840188028800f000c0038009807201da003c003000a001c004800f00620ca413b826b0e6e00e400881030d2e1c0c38880ab00163fe419380170115004682e8f5920ea1a5c48a400f80120014019873700410036143801e800f000c00380030652003c11c80d700021b2c118803307320014006873d25f206947d08283042a03ec07f8103038e55640128220801f00c40028009001a0614206804d290e035c142873d0442085407d810324ee094a006c003000a00340198699010d003614b8001054e1c4404340098006001e01c82ae8007006c00184f305fe0054003873901ae08bc01986990732041a001c015000e5194279800d0dbe004401380130cce000c36986bd001e08ac00e8125289e1ce40bc80330dbe19640048e69005639042cd815c8057058465f8dc304de398a004c10f001202f43c68161197e0392007c0270cce003400a8261001d006600c8276804f004400686df002a001c279802b004e09dc0808225003a010421f844d0e6e04b413e879b0f4e0fd405940278066001c39c8007002a009c2d08737055e16b42d2813901f202ca013c007002200ac0b583990d861c7c4518883004e04b413e802f0e6e035c3d3844123b61e6a017c71f1152216c0178541016500be38f88a910b6228485385f11dc601ec284924d03920452013c02b0022005400384f3000a3f8c176944f006900460068015000e1a6434b8033001e009c0088032801f1b7c27980130006028c028803104ee0072006c0070e72003c333930f001a513c27982ed002a001c39a8037003209dc01986991f7a3d4c0178e94803316c400c403789e6199c9878003002641947a68fb91d221a6434b80bd014603c40188136801f001c013800e806b00dc7a482690069003e00684f304ee00cc1438015008e00ec02484f3050e09dc1769465064205849a6800f058a09e434e8083010a0a6c0c94049811616b42d2805b0281011e00684f304ee00cc14382ed002a001ca32816d008201c41318429084601a434c83028077001c01d80418e72035a01dc00d289e13cc176800707d600ec98790531e9a3ee47488657005d00ee1f584f304ee00cca2782ed002a191c34c80359f6a3a347a4802f817a0022006c015000e13cc361803505f20bbc333873901ae00ec013800d005e011c7f180410e2d011e05c85ad04ba02ac01983991ce615e47ee402f80ee00bc092403ba8ca001c00a803509e60be41778647004e168439c80d709e60be4361800d0e2e00ec0b580419146220c1cc8387006610fc2268737008213e49da81be80832284358928700fa019201dce731fda3cac513810f1d7d00de1208321045605fc1f78156806b091400a801b006e04f401a803b0d2e049201dc03102d20054172803128ca09f403381a909d202043a14035827a091400d8031002a04b401a4037848a006c00a80072712168401a85ad017100d6018825d01560162017c5ad00b6042a00dc16b000d0056003946509e61b0c34790dd0cba1aec00a944f28c2006c015946d25b61ce413980d7087e1134017810b00a2027c0378717229e4ed2017d0dd0d760054a30944f09e6006c01586c328ca197435e92db000e1ce439a946d04d60aa414982730e621cdc357812d09fe00d401b899d00760e1c701802f1ed500ee0458049028100de7978f4d070e03342d2808a806b42bc01a822700ca0e1c78840358fca1fbc01a86eb0dca0434444403581fa050437187b4805f017c25d402b800e009e018816a802b437435e946d053e0a941224007800e009c01980150cba0a7c15282ee802b009c0198007000a00ac00a8e97005e0a8c0a58fee805f05147184015805600c4013803309e600541d082a3005304dc34b8180802b00ac003802f048a51940028029006a00541b1808d026a088a01ac0190b623fa45138342805f009c0198007000a0a74090401181560042015c0270066001c002810309e609dc00680f30d7600a607f870b0331009e135946d000a008634c8102800f5184a2784f3000a008400c80dd000e00a407f80e90206085438a8bdf043a05a407d402180422284434944f28ca009c2d6802f00e600aa017c0c70d8616b48cf84f305f233ec018827d02be02cc49c856d105a0c8c36f80b1013a01941b98775018900ae002869720cd009ea2780050052009c07f8103002a1c54096821c804f00a401088691162518427982f9289e031c361800500361b4c333802b0b4204b4013803119f602d42b680b10eea00ec02594dd0bb64442015c25d086a00ac13580ab052216c47c68f4f1f763b645749054805721bc0194029804222c434785d280431ac43618780802304b412e400b870e1dec79889151fbd001e03b9461289e13cc00989cb0146199c03d86d3261e006c04583870dd63fe2002c72f000a1a3c2e988b1000e002c14f80d1018e0084a2a8010804300642d886cb238d004600280410cbe00447b792da8023119c003800500160a7c06880dd02ca030c15483170822100409684ff025e17a40e28183005d002e8bf8004800f0014152917e800b119ca2a800b000e103c002832904ee05940088169064e09f46ee86130ebd00462078005000e002c21f832904ee0e8c1808165062e037406d840108221cbc00886970ba63dbc45886b110020afc37d86fd0042024c0178183022217943c986168043))) (q (ReplayFast.packedGroup 3 0x137401f400f800e1a3c001800f0eea00e4053400f8016003400382a5005a0ca40018005001e00441fe82e7023d0046671803100220ffc08c801300c200f2009c1850882023c0274011825a0f1c0958299228a008a007d12b291e00b433091d92a3a044c1e8926102fa1e7406983c6801b002c0188329000e1a3c001800500221b2c1578737196a174c28388b10d622004007800d01160e1c07f401180060002007c00b0062001c331829f071a00cc67186a5073204b4340804500a6008c01681b309e1002e0018008800f0ca4005800f000e004c09280190006001c00981548017003c00380030652004c0aa82a304ee) (q (ReplayFast.packedGroup 2 0x3240078799230235fa007c73900a9002e0018039001e0034194800b00620a1c00382a500661a3c0458011002611049ba81bf04920172009c03d09f2039c2fd84730ede127c4674011801a0ca40058031050e022c0078007054a00cc1bc80030922000420f84eb0086032441d883f104a220c2eb81bf0882) (ReplayFast.packedGroup 0 0x180090016035c003800d0652000c0028031050e0004365808b083e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37950 : (runProg 6 (evenMask 217) (s37950,get4 s37950 0) p37950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6583 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h56 h60 h62 h78 h92 h110 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u106 := (R u112 (R u110 (R u109 Z2356 109) 110) 112)
  have u102 := (R u112 (R u110 (R u109 Z2357 109) 110) 112)
  have u126 := (R u112 (R u110 (R u109 Z2358 109) 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u64 := (R u62 (R u60 (R u56 Z3275 56) 60) 62)
  have good : Claims4 f s37950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R Z7701 u30 30),(R u1 Z3 1)⟩,⟨(R u16 Z782 16),(R Z4755 u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u92 Z1337 92),Z5225,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2277 107),Z6824,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z160,Z3719,(R Z7851 u64 64),Z160⟩,⟨(R Z1014 u28 28),(R Z4868 u102 102),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R Z1566 u78 78),Z5366,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u113 Z2604 113),(R Z7003 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z322,Z4080,Z322,Z322⟩,⟨Z1135,Z4991,Z1135,Z1135⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5533,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2838 u120 120),Z7280,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4383,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1206,(R (R Z5107 u78 78) u102 102),Z1206,Z1206⟩,⟨(R Z1967 u46 46),(R Z5753 u102 102),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨(R (R u62 (R (R Z3184 u30 30) u46 46) 62) u64 64),Z7544,(R (R u62 (R (R Z3184 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3184 u30 30) u46 46) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3569,(R Z7783 u30 30),(R u65 Z24 65)⟩,⟨Z894,(R Z4776 u102 102),Z894,Z894⟩,⟨(R u92 Z1387 92),Z5257,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u49 Z2495 49),Z6858,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z181,Z3827,Z181,Z181⟩,⟨Z1031,(R Z4912 u78 78),Z1031,Z1031⟩,⟨Z1582,Z5420,Z1582,Z1582⟩,⟨Z2670,Z7068,Z2670,Z2670⟩⟩,⟨⟨Z346,(R Z4138 u78 78),Z346,Z346⟩,⟨Z1151,(R Z5021 u102 102),Z1151,Z1151⟩,⟨Z1784,(R Z5566 u106 106),Z1784,Z1784⟩,⟨Z2893,Z7418,Z2893,Z2893⟩⟩,⟨⟨(R Z506 u78 78),Z4510,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1228,(R Z5131 u78 78),Z1228,Z1228⟩,⟨Z2049,(R (R Z5827 u102 102) u106 106),Z2049,Z2049⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),Z7574,(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,Z7803,(R u1 Z43 1)⟩,⟨Z932,Z4803,Z932,Z932⟩,⟨(R u92 Z1442 92),Z5313,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u113 Z2518 113),Z6896,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3873,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1076,Z4937,Z1076,Z1076⟩,⟨Z1602,(R Z5456 u102 102),Z1602,Z1602⟩,⟨(R (R Z2731 u101 101) u125 125),Z7115,(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4163 u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1172,(R Z5063 u78 78),Z1172,Z1172⟩,⟨Z1862,(R Z5619 u106 106),Z1862,Z1862⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7459 u30 30),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4567 u106 106),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1258,(R (R Z5159 u78 78) u106 106),Z1258,Z1258⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6725,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3359,(R Z7629 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3674,(R Z7831 u64 64),(R u1 Z100 1)⟩,⟨Z983,(R Z4830 u102 102),Z983,Z983⟩,⟨(R Z1489 u30 30),Z5341,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2551 113),Z6953,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z3979 u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1108,Z4959,Z1108,Z1108⟩,⟨Z1619,Z5493,Z1619,Z1619⟩,⟨(R u56 Z2790 56),(R Z7169 u64 64),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z385,(R Z4232 u106 106),Z385,Z385⟩,⟨Z1189,(R Z5087 u78 78),Z1189,Z1189⟩,⟨Z1884,Z5671,Z1884,Z1884⟩,⟨(R Z3047 u124 124),Z7496,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z673 16),(R Z4733 u78 78),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1301,Z5201,Z1301,Z1301⟩,⟨(R u107 Z2228 107),Z6790,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3462,(R Z7672 u64 64),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3525,(R Z7769 u30 30),(R u1 Z8 1)⟩,⟨(R u16 Z789 16),(R Z4759 u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u92 Z1345 92),Z5235,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 Z2311 45),(R Z6830 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z164,Z3735,Z164,Z164⟩,⟨Z1019,(R Z4882 u102 102),Z1019,Z1019⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z5374 u102 102),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u113 Z2614 113),(R (R Z7008 u30 30) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z328,(R Z4092 u102 102),Z328,Z328⟩,⟨Z1139,(R Z4996 u106 106),Z1139,Z1139⟩,⟨Z1742,Z5541,Z1742,Z1742⟩,⟨(R u56 Z2846 56),(R Z7289 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z466,(R Z4400 u106 106),Z466,Z466⟩,⟨(R u56 Z1211 56),(R Z5115 u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2017,(R Z5761 u102 102),Z2017,Z2017⟩,⟨(R Z3235 u64 64),Z7553,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R Z7787 u30 30),(R u65 Z30 65)⟩,⟨Z906,Z4785,Z906,Z906⟩,⟨(R u92 Z1391 92),Z5267,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u113 Z2506 113),Z6871,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z185,Z3831,Z185,Z185⟩,⟨(R u92 Z1035 92),(R Z4920 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1586,Z5430,Z1586,Z1586⟩,⟨(R Z2678 u124 124),Z7079,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z350,(R Z4143 u78 78),Z350,Z350⟩,⟨Z1155,(R Z5029 u102 102),Z1155,Z1155⟩,⟨(R u107 Z1818 107),(R Z5590 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2928 113),Z7428,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4524 u102 102),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1235,(R Z5139 u78 78),Z1235,Z1235⟩,⟨(R u56 Z2055 56),(R Z6577 u30 30),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z3320,(R Z7600 u30 30),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,Z7809,(R u65 Z63 65)⟩,⟨Z941,(R Z4807 u106 106),Z941,Z941⟩,⟨(R u92 Z1450 92),Z5318,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u49 Z2523 49),Z6905,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z261,Z3877,Z261,Z261⟩,⟨Z1090,Z4941,Z1090,Z1090⟩,⟨Z1607,(R Z5465 u102 102),Z1607,Z1607⟩,⟨(R u56 Z2747 56),(R Z7140 u30 30),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z366,(R (R Z4167 u78 78) u106 106),Z366,Z366⟩,⟨Z1177,(R (R Z5067 u78 78) u106 106),Z1177,Z1177⟩,⟨Z1869,(R Z5631 u102 102),Z1869,Z1869⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7474,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z576 16),Z4596,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1275,(R (R Z5171 u78 78) u102 102),Z1275,Z1275⟩,⟨(R Z2177 u46 46),Z6736,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z3378,(R Z7653 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3682,(R Z7836 u64 64),(R u65 Z117 65)⟩,⟨Z988,Z4839,Z988,Z988⟩,⟨Z1494,Z5345,Z1494,Z1494⟩,⟨(R u113 Z2555 113),Z6966,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4004,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1123,Z4967,Z1123,Z1123⟩,⟨(R u16 Z1633 16),Z5511,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u56 Z2796 56),Z7195,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z392,Z4274,Z392,Z392⟩,⟨Z1193,(R Z5091 u78 78),Z1193,Z1193⟩,⟨Z1888,(R Z5687 u106 106),Z1888,Z1888⟩,⟨(R u60 (R Z3076 u28 28) 60),Z7507,(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R u16 Z727 16),Z4737,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1306,Z5209,Z1306,Z1306⟩,⟨(R u107 Z2239 107),(R Z6797 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3491,Z7676,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3546,(R (R Z7775 u30 30) u64 64),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4767 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 Z1349 92),(R Z5239 u102 102),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6850 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z172,Z3765,Z172,Z172⟩,⟨(R u92 Z1023 92),(R Z4904 u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1574,(R Z5382 u102 102),Z1574,Z1574⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7024,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z332,Z4117,Z332,Z332⟩,⟨Z1143,(R Z5004 u102 102),Z1143,Z1143⟩,⟨Z1755,(R Z5545 u106 106),Z1755,Z1755⟩,⟨(R u56 Z2853 56),Z7399,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z475,Z4444,Z475,Z475⟩,⟨Z1215,(R (R Z5119 u78 78) u102 102),Z1215,Z1215⟩,⟨Z2028,Z5773,Z2028,Z2028⟩,⟨Z3244,Z7558,Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R Z7791 u30 30),Z35⟩,⟨Z922,Z4789,Z922,Z922⟩,⟨(R u92 Z1395 92),(R Z5271 u106 106),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u113 Z2510 113),Z6876,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z190,Z3859,Z190,Z190⟩,⟨Z1063,Z4924,Z1063,Z1063⟩,⟨Z1590,(R Z5437 u106 106),Z1590,Z1590⟩,⟨(R u49 Z2682 49),(R Z7098 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z354,(R Z4152 u78 78),Z354,Z354⟩,⟨Z1160,Z5041,Z1160,Z1160⟩,⟨Z1837,(R Z5602 u106 106),Z1837,Z1837⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7432,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R u43 Z522 43),Z4552,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1244,(R Z5147 u78 78),Z1244,Z1244⟩,⟨(R u56 Z2065 56),(R Z6587 u30 30),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z3325,(R (R Z7604 u30 30) u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R Z7817 u64 64),(R u65 Z67 65)⟩,⟨Z959,Z4815,Z959,Z959⟩,⟨(R u92 Z1460 92),Z5326,(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨(R u49 Z2527 49),Z6933,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z267,Z3881,Z267,Z267⟩,⟨Z1095,Z4951,Z1095,Z1095⟩,⟨Z1611,(R Z5473 u102 102),Z1611,Z1611⟩,⟨(R u62 Z2754 62),Z7150,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u16 Z370 16),Z4208,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1181,(R Z5075 u78 78),Z1181,Z1181⟩,⟨Z1875,(R Z5655 u102 102),Z1875,Z1875⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7478 u64 64),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4626 u102 102) u106 106),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1280,Z5193,Z1280,Z1280⟩,⟨(R u43 Z2212 43),Z6758,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3388,(R Z7657 u30 30),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,(R Z7841 u64 64),(R u65 Z127 65)⟩,⟨Z993,Z4849,Z993,Z993⟩,⟨(R (R Z1515 u77 77) u125 125),Z5353,(R (R Z1515 u77 77) u125 125),(R (R Z1515 u77 77) u125 125)⟩,⟨Z2574,Z6976,Z2574,Z2574⟩⟩,⟨⟨Z309,(R Z4020 u102 102),Z309,Z309⟩,⟨Z1127,(R Z4973 u106 106),Z1127,Z1127⟩,⟨(R u92 Z1656 92),Z5521,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨Z2828,(R Z7239 u30 30),Z2828,Z2828⟩⟩,⟨⟨(R Z401 u80 80),Z4332,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1197,(R Z5095 u78 78),Z1197,Z1197⟩,⟨(R u45 Z1899 45),Z5710,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7531 u30 30),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),Z4741,(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨Z1317,Z5213,Z1317,Z1317⟩,⟨(R u43 Z2244 43),(R Z6805 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3498,(R Z7681 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3557,(R Z7779 u30 30),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4772,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1371,Z5247,Z1371,Z1371⟩,⟨(R u49 Z2490 49),(R Z6854 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z177,Z3773,Z177,Z177⟩,⟨Z1027,(R Z4908 u78 78),Z1027,Z1027⟩,⟨Z1578,(R Z5397 u106 106),Z1578,Z1578⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7031,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z340,(R Z4126 u78 78),Z340,Z340⟩,⟨Z1147,(R Z5013 u102 102),Z1147,Z1147⟩,⟨(R (R Z1779 u102 102) u106 106),(R Z5553 u106 106),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨(R (R u56 Z2862 56) u64 64),Z7408,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z483,Z4476,Z483,Z483⟩,⟨(R u56 Z1219 56),(R Z5127 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R Z2044 u101 101) u111 111),(R Z5795 u102 102),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7565 u64 64),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R (R Z7795 u30 30) u64 64),(R u1 Z39 1)⟩,⟨Z927,Z4799,Z927,Z927⟩,⟨Z1404,(R (R Z5286 u102 102) u106 106),Z1404,Z1404⟩,⟨(R u113 Z2514 113),(R Z6883 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z194,Z3863,Z194,Z194⟩,⟨Z1068,Z4928,Z1068,Z1068⟩,⟨Z1596,(R Z5446 u102 102),Z1596,Z1596⟩,⟨(R u49 Z2700 49),(R Z7109 u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4157 u78 78) u102 102),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1164,(R Z5059 u78 78),Z1164,Z1164⟩,⟨Z1856,Z5610,Z1856,Z1856⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z7454 u30 30),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R u107 Z547 107),Z4563,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1252 u120 120),(R (R Z5151 u78 78) u106 106),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u112 Z2084 112),(R Z6697 u64 64),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z3351,Z7620,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,Z7825,(R u65 Z71 65)⟩,⟨Z968,Z4825,Z968,Z968⟩,⟨(R (R u92 Z1464 92) u124 124),Z5331,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u49 Z2531 49),Z6940,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z272,Z3885,Z272,Z272⟩,⟨Z1101,Z4955,Z1101,Z1101⟩,⟨Z1615,(R Z5481 u102 102),Z1615,Z1615⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z7161,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z376,Z4216,Z376,Z376⟩,⟨Z1185,(R Z5079 u78 78),Z1185,Z1185⟩,⟨Z1880,Z5663,Z1880,Z1880⟩,⟨(R u107 Z3041 107),Z7484,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z622 45),Z4672,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1287,Z5197,Z1287,Z1287⟩,⟨(R u43 Z2217 43),Z6781,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3436,Z7665,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,Z3713,(R Z7847 u64 64),Z141⟩,⟨Z1001,Z4859,Z1001,Z1001⟩,⟨Z1546,Z5362,Z1546,Z1546⟩,⟨(R u49 Z2588 49),Z6980,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z317,(R Z4049 u78 78),Z317,Z317⟩,⟨Z1131,Z4981,Z1131,Z1131⟩,⟨(R u92 Z1664 92),Z5525,(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨(R Z2834 u120 120),(R Z7261 u30 30),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4340 u102 102),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1201,(R Z5103 u78 78),Z1201,Z1201⟩,⟨Z1956,(R (R Z5726 u102 102) u106 106),Z1956,Z1956⟩,⟨(R (R u62 (R Z3179 u46 46) 62) u64 64),(R Z7536 u30 30),(R (R u62 (R Z3179 u46 46) 62) u64 64),(R (R u62 (R Z3179 u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R Z4751 u78 78),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨(R (R Z1333 u28 28) u30 30),Z5221,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u43 Z2251 43),(R Z6820 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3505,Z7685,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,(R Z7703 u30 30),(R u1 Z4 1)⟩,⟨(R u16 Z783 16),(R Z4756 u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1338,(R Z5227 u102 102),Z1338,Z1338⟩,⟨(R u45 Z2306 45),Z6826,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z161,Z3722,(R Z7852 u64 64),Z161⟩,⟨Z1016,Z4869,Z1016,Z1016⟩,⟨(R Z1567 u126 126),(R Z5367 u106 106),(R Z1567 u126 126),(R Z1567 u126 126)⟩,⟨(R u113 Z2605 113),(R Z7004 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z323,Z4082,Z323,Z323⟩,⟨Z1136,Z4992,Z1136,Z1136⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5534 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u56 Z2841 56),Z7281,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z455 u77 77) u105 105),Z4384,(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,⟨(R u56 Z1208 56),(R Z5108 u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z1969 u46 46),Z5754,(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z3211,(R Z7545 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3570,(R Z7784 u30 30),(R u65 Z25 65)⟩,⟨Z898,(R Z4778 u106 106),Z898,Z898⟩,⟨(R u92 Z1388 92),Z5258,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u49 Z2499 49),Z6863,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z182,Z3828,Z182,Z182⟩,⟨(R u92 Z1032 92),(R (R Z4913 u78 78) u102 102),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1583,Z5422,Z1583,Z1583⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7073 u30 30),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z347,(R Z4139 u78 78),Z347,Z347⟩,⟨Z1152,Z5022,Z1152,Z1152⟩,⟨(R u43 Z1789 43),(R Z5576 u106 106),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2902 49),Z7419,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4512,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1229,(R (R Z5132 u78 78) u106 106),Z1229,Z1229⟩,⟨Z2050,(R Z5842 u106 106),Z2050,Z2050⟩,⟨Z3317,(R Z7577 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,Z7804,(R u1 Z44 1)⟩,⟨Z933,Z4804,Z933,Z933⟩,⟨(R u92 Z1444 92),Z5315,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u113 Z2519 113),Z6897,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1077,Z4938,Z1077,Z1077⟩,⟨Z1604,Z5457,Z1604,Z1604⟩,⟨Z2734,Z7116,Z2734,Z2734⟩⟩,⟨⟨Z363,(R Z4164 u78 78),Z363,Z363⟩,⟨Z1173,(R Z5064 u78 78),Z1173,Z1173⟩,⟨Z1863,Z5624,Z1863,Z1863⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7460 u30 30) u64 64),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4568 u106 106),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1260,(R Z5164 u78 78),Z1260,Z1260⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6726,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3372,Z7641,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3675,Z7833,(R u1 Z104 1)⟩,⟨Z984,(R Z4832 u106 106),Z984,Z984⟩,⟨(R Z1490 u30 30),Z5342,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2552 113),Z6954,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z296 u102 102),(R Z3980 u78 78),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1111,(R Z4960 u106 106),Z1111,Z1111⟩,⟨Z1620,(R Z5498 u106 106),Z1620,Z1620⟩,⟨(R u56 Z2793 56),Z7170,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z386,Z4249,Z386,Z386⟩,⟨Z1190,(R Z5088 u78 78),Z1190,Z1190⟩,⟨Z1885,Z5679,Z1885,Z1885⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7503 u30 30),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u16 Z682 16),Z4734,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1302,(R Z5202 u106 106),Z1302,Z1302⟩,⟨(R u107 Z2229 107),(R Z6792 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3465,Z7673,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3536,(R Z7771 u30 30),(R u1 Z9 1)⟩,⟨(R u16 Z791 16),(R (R Z4760 u78 78) u102 102),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u92 Z1346 92),Z5236,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R (R u45 Z2312 45) u46 46),Z6833,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩⟩,⟨⟨Z165,Z3739,Z165,Z165⟩,⟨(R u92 Z1020 92),(R Z4883 u106 106),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R (R Z1571 u78 78) u126 126),Z5375,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u113 Z2616 113),Z7018,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z329,Z4096,Z329,Z329⟩,⟨Z1140,Z5001,Z1140,Z1140⟩,⟨Z1743,Z5542,Z1743,Z1743⟩,⟨(R u56 Z2847 56),(R Z7291 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z471,Z4420,Z471,Z471⟩,⟨Z1212,(R Z5116 u78 78),Z1212,Z1212⟩,⟨Z2018,(R (R Z5762 u102 102) u106 106),Z2018,Z2018⟩,⟨(R Z3236 u64 64),Z7554,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3578,(R Z7788 u30 30),(R u65 Z31 65)⟩,⟨Z907,Z4786,Z907,Z907⟩,⟨(R u92 Z1392 92),Z5268,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u113 Z2507 113),Z6872,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z186,Z3833,Z186,Z186⟩,⟨Z1038,Z4921,Z1038,Z1038⟩,⟨Z1587,Z5432,Z1587,Z1587⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7086 u30 30),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z351,(R Z4144 u78 78),Z351,Z351⟩,⟨Z1156,(R (R Z5030 u102 102) u106 106),Z1156,Z1156⟩,⟨(R u107 Z1819 107),(R Z5592 u106 106),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2934 113),Z7429,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4528,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1238,(R (R Z5140 u78 78) u102 102),Z1238,Z1238⟩,⟨(R u56 Z2059 56),(R Z6581 u30 30),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3321,(R Z7601 u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,Z7810,(R u65 Z64 65)⟩,⟨Z945,Z4812,Z945,Z945⟩,⟨(R u92 Z1451 92),(R Z5319 u102 102),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u49 Z2524 49),(R Z6908 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z262,Z3878,Z262,Z262⟩,⟨Z1091,Z4942,Z1091,Z1091⟩,⟨Z1608,Z5466,Z1608,Z1608⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z7141 u30 30),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4168 u78 78) u106 106),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1178,(R Z5072 u78 78),Z1178,Z1178⟩,⟨Z1870,(R Z5632 u106 106),Z1870,Z1870⟩,⟨Z2999,Z7475,Z2999,Z2999⟩⟩,⟨⟨(R Z589 u28 28),(R Z4600 u106 106),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1276,(R (R Z5172 u78 78) u106 106),Z1276,Z1276⟩,⟨(R Z2178 u46 46),(R Z6739 u30 30),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z3382,(R Z7654 u30 30),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3683,Z7837,(R u65 Z118 65)⟩,⟨Z989,(R Z4841 u102 102),Z989,Z989⟩,⟨Z1497,(R Z5346 u106 106),Z1497,Z1497⟩,⟨(R u113 Z2556 113),Z6967,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z4011,Z300,Z300⟩,⟨Z1124,Z4968,Z1124,Z1124⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z5513 u102 102),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2797 56),(R Z7206 u30 30),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z395,Z4276,Z395,Z395⟩,⟨Z1194,(R Z5092 u78 78),Z1194,Z1194⟩,⟨Z1889,(R Z5697 u106 106),Z1889,Z1889⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7509,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u16 Z732 16),Z4738,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1307,Z5210,Z1307,Z1307⟩,⟨(R u107 Z2240 107),Z6800,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3493,Z7678,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,(R Z7776 u30 30),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4768,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1353,Z5240,Z1353,Z1353⟩,⟨(R u112 (R u110 Z2475 110) 112),(R Z6851 u30 30),(R u112 (R u110 Z2475 110) 112),(R u112 (R u110 Z2475 110) 112)⟩⟩,⟨⟨Z173,Z3767,Z173,Z173⟩,⟨(R u92 Z1024 92),(R Z4905 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1575,(R Z5384 u106 106),Z1575,Z1575⟩,⟨(R u60 Z2637 60),(R Z7026 u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z334,Z4119,Z334,Z334⟩,⟨Z1144,(R Z5006 u106 106),Z1144,Z1144⟩,⟨Z1756,Z5550,Z1756,Z1756⟩,⟨(R u56 Z2856 56),(R Z7402 u30 30),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z477,Z4470,Z477,Z477⟩,⟨(R u56 Z1216 56),(R Z5120 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2032,(R Z5778 u106 106),Z2032,Z2032⟩,⟨Z3246,(R Z7560 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R Z7792 u30 30),(R u1 Z36 1)⟩,⟨Z924,Z4792,Z924,Z924⟩,⟨Z1397,Z5276,Z1397,Z1397⟩,⟨(R u113 Z2511 113),(R Z6877 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z191,Z3860,Z191,Z191⟩,⟨Z1064,Z4925,Z1064,Z1064⟩,⟨Z1591,Z5443,Z1591,Z1591⟩,⟨(R u49 Z2688 49),Z7101,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4153 u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1161,(R Z5046 u106 106),Z1161,Z1161⟩,⟨Z1849,Z5607,Z1849,Z1849⟩,⟨(R u60 Z2950 60),(R Z7435 u30 30),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u43 Z531 43),Z4556,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1249 u120 120),(R Z5148 u78 78),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u56 Z2068 56),(R (R Z6597 u30 30) u64 64),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z3327,Z7610,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3652,Z7820,(R u65 Z68 65)⟩,⟨Z960,Z4816,Z960,Z960⟩,⟨(R (R u92 Z1461 92) u124 124),Z5327,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u49 Z2528 49),Z6934,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z268,Z3882,Z268,Z268⟩,⟨Z1096,Z4952,Z1096,Z1096⟩,⟨Z1612,Z5474,Z1612,Z1612⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z7152,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z371 16),Z4212,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1182,(R Z5076 u78 78),Z1182,Z1182⟩,⟨Z1876,Z5656,Z1876,Z1876⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7480,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z4628 u102 102) u106 106),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1281,Z5194,Z1281,Z1281⟩,⟨(R u43 Z2213 43),Z6762,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3397,(R Z7658 u30 30),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,Z7843,(R u65 Z128 65)⟩,⟨Z995,(R Z4851 u102 102),Z995,Z995⟩,⟨(R (R Z1516 u77 77) u125 125),Z5354,(R (R Z1516 u77 77) u125 125),(R (R Z1516 u77 77) u125 125)⟩,⟨Z2575,Z6977,Z2575,Z2575⟩⟩,⟨⟨Z310,Z4024,Z310,Z310⟩,⟨Z1128,Z4978,Z1128,Z1128⟩,⟨(R u92 Z1658 92),Z5522,(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨Z2830,(R Z7257 u30 30),Z2830,Z2830⟩⟩,⟨⟨Z402,(R Z4337 u102 102),Z402,Z402⟩,⟨Z1198,(R (R Z5096 u78 78) u106 106),Z1198,Z1198⟩,⟨Z1944,(R Z5711 u106 106),Z1944,Z1944⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7533 u30 30),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R Z4743 u102 102),(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨Z1327,(R Z5214 u102 102),Z1327,Z1327⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6809 u30 30),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3500,Z7682,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R Z7780 u30 30),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4773,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1383 u28 28),Z5248,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u49 Z2491 49),(R (R Z6855 u30 30) u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z178,Z3774,Z178,Z178⟩,⟨Z1028,(R Z4909 u78 78),Z1028,Z1028⟩,⟨Z1579,(R Z5407 u106 106),Z1579,Z1579⟩,⟨(R u56 Z2647 56),Z7032,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z341,(R Z4134 u78 78),Z341,Z341⟩,⟨Z1148,Z5014,Z1148,Z1148⟩,⟨(R Z1780 u102 102),(R Z5559 u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7410 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z484,Z4480,Z484,Z484⟩,⟨(R u56 Z1220 56),(R Z5128 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R (R Z2046 u101 101) u111 111),(R Z5796 u106 106),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7566 u64 64),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R (R Z7796 u30 30) u64 64),(R u1 Z40 1)⟩,⟨Z929,Z4800,Z929,Z929⟩,⟨Z1412,(R Z5291 u102 102),Z1412,Z1412⟩,⟨(R u113 Z2515 113),Z6889,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3864,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1070,(R Z4929 u102 102),Z1070,Z1070⟩,⟨Z1599,(R Z5448 u106 106),Z1599,Z1599⟩,⟨(R u113 Z2708 113),Z7110,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z359,(R (R Z4158 u78 78) u102 102),Z359,Z359⟩,⟨Z1165,(R Z5060 u78 78),Z1165,Z1165⟩,⟨Z1858,(R Z5611 u106 106),Z1858,Z1858⟩,⟨(R u60 Z2962 60),(R Z7455 u30 30),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u107 Z548 107),Z4564,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1253 u120 120),(R Z5156 u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u112 Z2093 112),Z6713,(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z3352,Z7621,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3658,(R Z7826 u64 64),Z88⟩,⟨Z971,Z4826,Z971,Z971⟩,⟨(R (R u92 Z1465 92) u124 124),(R Z5334 u106 106),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨(R u49 Z2532 49),Z6942,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z276,Z3886,Z276,Z276⟩,⟨Z1102,Z4956,Z1102,Z1102⟩,⟨Z1616,(R (R Z5482 u102 102) u106 106),Z1616,Z1616⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7162 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z380,Z4220,Z380,Z380⟩,⟨Z1186,(R (R Z5080 u78 78) u102 102),Z1186,Z1186⟩,⟨Z1881,(R Z5664 u102 102),Z1881,Z1881⟩,⟨(R u107 Z3042 107),(R Z7485 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4689 u106 106),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1292,Z5198,Z1292,Z1292⟩,⟨(R u43 Z2222 43),(R Z6784 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3455,Z7667,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z147,Z3715,(R Z7848 u64 64),Z147⟩,⟨Z1002,(R Z4860 u102 102),Z1002,Z1002⟩,⟨Z1547,Z5363,Z1547,Z1547⟩,⟨(R u49 Z2591 49),(R Z6981 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z318,(R Z4051 u78 78),Z318,Z318⟩,⟨Z1132,(R Z4983 u102 102),Z1132,Z1132⟩,⟨Z1666,(R Z5526 u106 106),Z1666,Z1666⟩,⟨(R Z2835 u120 120),(R Z7263 u30 30),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z406,Z4344,Z406,Z406⟩,⟨Z1203,(R Z5104 u78 78),Z1203,Z1203⟩,⟨Z1962,(R Z5731 u102 102),Z1962,Z1962⟩,⟨(R (R u62 (R (R Z3181 u30 30) u46 46) 62) u64 64),(R Z7537 u30 30),(R (R u62 (R (R Z3181 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4752 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u92 Z1334 92),Z5222,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6821,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3506,(R Z7686 u64 64),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R (R Z7704 u30 30) u64 64),(R u1 Z5 1)⟩,⟨(R u16 Z785 16),(R Z4757 u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1342,(R Z5229 u106 106),Z1342,Z1342⟩,⟨(R u45 Z2307 45),Z6827,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z162,Z3724,Z162,Z162⟩,⟨(R u92 Z1017 92),(R Z4876 u102 102),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R (R Z1568 u78 78) u126 126),Z5372,(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u113 Z2612 113),(R Z7005 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z324,Z4084,Z324,Z324⟩,⟨Z1137,(R Z4994 u102 102),Z1137,Z1137⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5535,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u56 Z2843 56),Z7285,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z459,(R Z4390 u102 102),Z459,Z459⟩,⟨Z1209,(R (R Z5109 u78 78) u106 106),Z1209,Z1209⟩,⟨Z1996,(R Z5755 u106 106),Z1996,Z1996⟩,⟨(R Z3232 u64 64),Z7546,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,(R Z7785 u30 30),(R u65 Z27 65)⟩,⟨Z904,Z4783,Z904,Z904⟩,⟨(R u92 Z1389 92),(R Z5260 u102 102),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u49 Z2500 49),Z6869,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z183,Z3829,Z183,Z183⟩,⟨(R u92 Z1033 92),(R Z4914 u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1584,(R Z5423 u102 102),Z1584,Z1584⟩,⟨(R (R Z2676 u120 120) u124 124),Z7076,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z348,(R Z4141 u78 78),Z348,Z348⟩,⟨Z1153,(R Z5023 u106 106),Z1153,Z1153⟩,⟨Z1807,Z5587,Z1807,Z1807⟩,⟨Z2916,(R Z7425 u30 30),Z2916,Z2916⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4514,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1230,(R Z5137 u78 78),Z1230,Z1230⟩,⟨(R u56 Z2052 56),Z6089,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z3318,(R Z7597 u30 30),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,Z7806,(R u1 Z45 1)⟩,⟨Z934,(R Z4805 u102 102),Z934,Z934⟩,⟨(R u92 Z1445 92),Z5316,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u113 Z2521 113),Z6898,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1083,Z4939,Z1083,Z1083⟩,⟨Z1605,Z5463,Z1605,Z1605⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7137 u30 30),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4165 u78 78) u106 106),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1175,(R (R Z5065 u78 78) u102 102),Z1175,Z1175⟩,⟨Z1864,(R Z5625 u102 102),Z1864,Z1864⟩,⟨(R (R Z2996 u106 106) u124 124),Z7468,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u107 Z558 107),Z4588,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1261,(R (R Z5165 u78 78) u102 102),Z1261,Z1261⟩,⟨Z2175,Z6727,Z2175,Z2175⟩,⟨Z3373,(R Z7642 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,Z7834,(R u65 Z115 65)⟩,⟨Z985,Z4837,Z985,Z985⟩,⟨(R Z1491 u30 30),Z5343,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2553 113),Z6959,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3984,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1114,Z4965,Z1114,Z1114⟩,⟨Z1621,Z5509,Z1621,Z1621⟩,⟨(R u56 Z2794 56),(R Z7172 u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z389,Z4251,Z389,Z389⟩,⟨Z1191,(R Z5089 u78 78),Z1191,Z1191⟩,⟨Z1886,(R (R Z5681 u102 102) u106 106),Z1886,Z1886⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),Z7504,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z4735,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z1304,Z5207,Z1304,Z1304⟩,⟨(R u107 Z2230 107),Z6793,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3488,Z7674,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3540,(R Z7772 u30 30),(R u1 Z11 1)⟩,⟨(R u16 Z794 16),(R Z4761 u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u92 Z1347 92),Z5237,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6848 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z166,Z3756,Z166,Z166⟩,⟨Z1021,Z4888,Z1021,Z1021⟩,⟨Z1572,(R Z5376 u106 106),Z1572,Z1572⟩,⟨(R u113 Z2617 113),Z7022,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z330,(R Z4098 u106 106),Z330,Z330⟩,⟨Z1141,Z5002,Z1141,Z1141⟩,⟨Z1748,(R Z5543 u102 102),Z1748,Z1748⟩,⟨(R u56 Z2850 56),(R Z7292 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z472,Z4426,Z472,Z472⟩,⟨Z1213,(R Z5117 u78 78),Z1213,Z1213⟩,⟨Z2020,(R Z5767 u102 102),Z2020,Z2020⟩,⟨Z3237,Z7555,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R Z7789 u30 30),(R u65 Z32 65)⟩,⟨Z908,Z4787,Z908,Z908⟩,⟨(R u92 Z1393 92),(R Z5269 u102 102),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u113 Z2508 113),(R Z6873 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z187,Z3854,Z187,Z187⟩,⟨Z1042,Z4922,Z1042,Z1042⟩,⟨Z1588,Z5433,Z1588,Z1588⟩,⟨(R (R Z2680 u120 120) u124 124),Z7089,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z352,(R Z4146 u78 78),Z352,Z352⟩,⟨Z1158,(R Z5035 u102 102),Z1158,Z1158⟩,⟨(R u107 Z1827 107),Z5597,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R Z2942 u105 105) u125 125),Z7430,(R (R Z2942 u105 105) u125 125),(R (R Z2942 u105 105) u125 125)⟩⟩,⟨⟨Z512,(R Z4532 u106 106),Z512,Z512⟩,⟨Z1239,(R Z5141 u78 78),Z1239,Z1239⟩,⟨(R u56 Z2061 56),(R Z6583 u30 30),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z3322,(R Z7602 u30 30),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,Z7813,(R u65 Z65 65)⟩,⟨Z957,Z4813,Z957,Z957⟩,⟨(R u92 Z1453 92),Z5320,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u49 Z2525 49),Z6910,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z263,Z3879,Z263,Z263⟩,⟨Z1093,Z4943,Z1093,Z1093⟩,⟨Z1609,(R Z5467 u106 106),Z1609,Z1609⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7142 u30 30),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4188 u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1179,(R Z5073 u78 78),Z1179,Z1179⟩,⟨Z1873,(R Z5642 u106 106),Z1873,Z1873⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7476,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u92 Z594 92),Z4620,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1278,(R Z5177 u78 78),Z1278,Z1278⟩,⟨(R u43 Z2210 43),Z6742,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3384,(R Z7655 u30 30),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3684,Z7838,(R u65 Z125 65)⟩,⟨Z990,(R Z4843 u106 106),Z990,Z990⟩,⟨Z1503,Z5351,Z1503,Z1503⟩,⟨(R u113 Z2557 113),(R Z6973 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z305,Z4012,Z305,Z305⟩,⟨Z1125,Z4969,Z1125,Z1125⟩,⟨(R u92 Z1652 92),(R Z5515 u106 106),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨Z2807,(R Z7229 u30 30),Z2807,Z2807⟩⟩,⟨⟨Z398,Z4280,Z398,Z398⟩,⟨Z1195,(R Z5093 u78 78),Z1195,Z1195⟩,⟨(R u45 Z1892 45),Z5708,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7511 u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨Z750,Z4739,Z750,Z750⟩,⟨Z1315,Z5211,Z1315,Z1315⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z6801,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨Z3495,Z7679,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3553,(R Z7777 u30 30),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4769,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1358,(R Z5241 u106 106),Z1358,Z1358⟩,⟨(R u112 Z2478 112),(R Z6852 u30 30),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z174,Z3769,Z174,Z174⟩,⟨Z1025,(R Z4906 u78 78),Z1025,Z1025⟩,⟨Z1576,(R (R Z5391 u102 102) u106 106),Z1576,Z1576⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7028,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z335,Z4120,Z335,Z335⟩,⟨Z1145,Z5011,Z1145,Z1145⟩,⟨Z1773,(R Z5551 u102 102),Z1773,Z1773⟩,⟨(R u56 Z2859 56),Z7405,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z478,Z4472,Z478,Z478⟩,⟨(R u56 Z1217 56),(R (R Z5121 u78 78) u106 106),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2041,(R Z5789 u102 102),Z2041,Z2041⟩,⟨Z3255,Z7561,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3606,(R (R Z7793 u30 30) u64 64),(R u1 Z37 1)⟩,⟨Z925,(R Z4793 u106 106),Z925,Z925⟩,⟨Z1398,(R Z5279 u106 106),Z1398,Z1398⟩,⟨(R u113 Z2512 113),Z6878,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z192,Z3861,Z192,Z192⟩,⟨Z1065,Z4926,Z1065,Z1065⟩,⟨Z1592,Z5444,Z1592,Z1592⟩,⟨(R u49 Z2694 49),Z7102,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z356,(R Z4155 u78 78),Z356,Z356⟩,⟨Z1162,(R Z5057 u78 78),Z1162,Z1162⟩,⟨Z1850,Z5608,Z1850,Z1850⟩,⟨(R u62 (R u60 Z2957 60) 62),Z7442,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4560 u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1250 u120 120),(R (R Z5149 u78 78) u102 102),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u112 Z2080 112),Z6677,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z3328,Z7618,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,Z7821,(R u65 Z69 65)⟩,⟨Z962,Z4819,Z962,Z962⟩,⟨(R (R u92 Z1462 92) u124 124),Z5328,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u49 Z2529 49),(R Z6937 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z269,Z3883,Z269,Z269⟩,⟨Z1098,Z4953,Z1098,Z1098⟩,⟨Z1613,(R Z5475 u106 106),Z1613,Z1613⟩,⟨(R (R Z2782 u120 120) u126 126),Z7158,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z372,Z4213,Z372,Z372⟩,⟨Z1183,(R Z5077 u78 78),Z1183,Z1183⟩,⟨Z1877,(R Z5657 u106 106),Z1877,Z1877⟩,⟨(R u43 Z3018 43),(R Z7482 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4648 u102 102),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1283,Z5195,Z1283,Z1283⟩,⟨(R u43 Z2214 43),Z6779,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3412,(R (R Z7659 u30 30) u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,Z7844,(R u65 Z130 65)⟩,⟨Z996,(R Z4853 u106 106),Z996,Z996⟩,⟨(R (R Z1517 u77 77) u125 125),(R Z5355 u102 102),(R (R Z1517 u77 77) u125 125),(R (R Z1517 u77 77) u125 125)⟩,⟨(R u49 Z2576 49),Z6978,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z314,(R Z4028 u106 106),Z314,Z314⟩,⟨Z1129,Z4979,Z1129,Z1129⟩,⟨Z1660,Z5523,Z1660,Z1660⟩,⟨Z2831,(R Z7258 u30 30),Z2831,Z2831⟩⟩,⟨⟨(R Z403 u80 80),(R Z4338 u102 102),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1199,(R Z5101 u78 78),Z1199,Z1199⟩,⟨Z1947,Z5716,Z1947,Z1947⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7534 u30 30),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R Z4745 u106 106),(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨(R (R Z1329 u28 28) u30 30),Z5215,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R u43 Z2246 43),Z6812,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3501,Z7683,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3560,(R (R Z7781 u30 30) u64 64),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4774,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1384 u28 28),(R Z5250 u102 102),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u49 Z2492 49),Z6856,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z179,Z3823,Z179,Z179⟩,⟨(R u92 Z1029 92),(R Z4910 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1580,Z5418,Z1580,Z1580⟩,⟨(R u60 Z2648 60),(R Z7033 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z343,(R Z4135 u78 78),Z343,Z343⟩,⟨Z1149,(R Z5015 u106 106),Z1149,Z1149⟩,⟨(R Z1781 u106 106),(R (R Z5560 u102 102) u106 106),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7411,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z488,Z4488,Z488,Z488⟩,⟨(R u56 Z1221 56),(R Z5129 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z2047 u111 111),(R Z5806 u106 106),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7569 u30 30),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,Z7797,(R u1 Z41 1)⟩,⟨Z930,Z4801,Z930,Z930⟩,⟨(R u92 Z1440 92),(R Z5292 u106 106),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u113 Z2516 113),(R Z6892 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3866,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1071,(R Z4931 u106 106),Z1071,Z1071⟩,⟨Z1600,Z5453,Z1600,Z1600⟩,⟨(R u113 Z2714 113),Z7112,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z360,(R (R Z4159 u78 78) u102 102),Z360,Z360⟩,⟨Z1167,(R Z5061 u78 78),Z1167,Z1167⟩,⟨Z1859,Z5616,Z1859,Z1859⟩,⟨(R u62 Z2965 62),(R Z7456 u30 30),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4565 u106 106),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1254,(R (R Z5157 u78 78) u102 102),Z1254,Z1254⟩,⟨(R (R Z2098 u102 102) u120 120),Z6719,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨Z3353,Z7624,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3671,Z7828,(R u1 Z89 1)⟩,⟨Z979,Z4827,Z979,Z979⟩,⟨Z1466,Z5339,Z1466,Z1466⟩,⟨(R u113 Z2549 113),Z6943,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z285,Z3976,Z285,Z285⟩,⟨Z1105,Z4957,Z1105,Z1105⟩,⟨Z1617,(R Z5487 u102 102),Z1617,Z1617⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z7165,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z382,(R Z4224 u102 102),Z382,Z382⟩,⟨Z1187,(R Z5081 u78 78),Z1187,Z1187⟩,⟨Z1882,Z5665,Z1882,Z1882⟩,⟨(R u107 Z3044 107),(R Z7488 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4691 u106 106),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1293,Z5199,Z1293,Z1293⟩,⟨(R u43 Z2224 43),Z6787,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3458,Z7668,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z158,Z3716,Z7849,Z158⟩,⟨Z1005,(R Z4862 u106 106),Z1005,Z1005⟩,⟨Z1550,Z5364,Z1550,Z1550⟩,⟨(R u113 Z2602 113),(R Z7001 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z320,(R Z4052 u78 78),Z320,Z320⟩,⟨Z1133,(R Z4985 u106 106),Z1133,Z1133⟩,⟨(R u92 Z1669 92),Z5531,(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R Z2836 u120 120),(R (R Z7264 u30 30) u64 64),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4379,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1204,(R Z5105 u78 78),Z1204,Z1204⟩,⟨(R Z1964 u46 46),(R Z5732 u106 106),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R (R u62 (R (R Z3182 u30 30) u46 46) 62) u64 64),(R (R Z7538 u30 30) u64 64),(R (R u62 (R (R Z3182 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u16 Z779 16),(R Z4753 u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u92 Z1335 92),Z5223,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6822,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3512,(R Z7687 u64 64),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3524,Z7728,(R u1 Z7 1)⟩,⟨(R u16 Z788 16),(R Z4758 u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u92 Z1344 92),Z5234,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 Z2309 45),(R Z6828 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z163,Z3733,Z163,Z163⟩,⟨Z1018,(R (R Z4877 u102 102) u106 106),Z1018,Z1018⟩,⟨(R (R Z1569 u78 78) u126 126),Z5373,(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u113 Z2613 113),(R Z7007 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z325,Z4088,Z325,Z325⟩,⟨Z1138,Z4995,Z1138,Z1138⟩,⟨Z1731,(R Z5536 u106 106),Z1731,Z1731⟩,⟨(R u56 Z2844 56),Z7288,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z465,Z4396,Z465,Z465⟩,⟨(R u56 Z1210 56),(R Z5114 u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2006,Z5760,Z2006,Z2006⟩,⟨(R Z3234 u64 64),Z7552,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3574,(R (R Z7786 u30 30) u64 64),(R u65 Z28 65)⟩,⟨Z905,Z4784,Z905,Z905⟩,⟨(R u92 Z1390 92),(R Z5262 u106 106),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u49 Z2505 49),Z6870,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z184,Z3830,Z184,Z184⟩,⟨Z1034,(R (R Z4915 u78 78) u106 106),Z1034,Z1034⟩,⟨Z1585,(R Z5425 u106 106),Z1585,Z1585⟩,⟨(R Z2677 u120 120),Z7078,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z349,(R Z4142 u78 78),Z349,Z349⟩,⟨Z1154,Z5028,Z1154,Z1154⟩,⟨(R u107 Z1815 107),Z5588,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2921 113),Z7426,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z509 u106 106),Z4516,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1233,(R Z5138 u78 78),Z1233,Z1233⟩,⟨Z2053,(R Z6489 u64 64),Z2053,Z2053⟩,⟨Z3319,(R Z7599 u30 30),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,Z7808,(R u65 Z62 65)⟩,⟨Z936,Z4806,Z936,Z936⟩,⟨(R u92 Z1447 92),Z5317,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨Z2522,Z6902,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3876,Z247,Z247⟩,⟨Z1089,Z4940,Z1089,Z1089⟩,⟨Z1606,Z5464,Z1606,Z1606⟩,⟨(R u56 Z2746 56),(R Z7139 u30 30),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z365,(R (R Z4166 u78 78) u106 106),Z365,Z365⟩,⟨Z1176,(R Z5066 u78 78),Z1176,Z1176⟩,⟨Z1866,(R (R Z5626 u102 102) u106 106),Z1866,Z1866⟩,⟨(R (R Z2997 u106 106) u126 126),Z7471,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z565,(R Z4592 u102 102),Z565,Z565⟩,⟨Z1267,(R (R (R Z5166 u78 78) u102 102) u106 106),Z1267,Z1267⟩,⟨(R Z2176 u46 46),Z6729,(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨Z3375,(R Z7652 u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,Z7835,(R u65 Z116 65)⟩,⟨Z986,Z4838,Z986,Z986⟩,⟨Z1493,(R Z5344 u102 102),Z1493,Z1493⟩,⟨(R u113 Z2554 113),(R Z6962 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3996,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1122,Z4966,Z1122,Z1122⟩,⟨Z1625,Z5510,Z1625,Z1625⟩,⟨(R u56 Z2795 56),(R Z7193 u30 30),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z391,Z4252,Z391,Z391⟩,⟨Z1192,(R Z5090 u78 78),Z1192,Z1192⟩,⟨Z1887,(R Z5686 u102 102),Z1887,Z1887⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),Z7506,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨Z724,Z4736,Z724,Z724⟩,⟨Z1305,Z5208,Z1305,Z1305⟩,⟨(R u107 Z2238 107),Z6794,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3489,Z7675,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,(R Z7774 u30 30),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4762 u78 78) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u92 Z1348 92),Z5238,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6849 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z167,Z3763,Z167,Z167⟩,⟨Z1022,(R Z4893 u106 106),Z1022,Z1022⟩,⟨Z1573,Z5381,Z1573,Z1573⟩,⟨Z2628,Z7023,Z2628,Z2628⟩⟩,⟨⟨Z331,(R Z4100 u106 106),Z331,Z331⟩,⟨Z1142,Z5003,Z1142,Z1142⟩,⟨Z1754,Z5544,Z1754,Z1754⟩,⟨(R u56 Z2852 56),Z7398,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z474,Z4430,Z474,Z474⟩,⟨(R u56 Z1214 56),(R Z5118 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2021,(R Z5768 u106 106),Z2021,Z2021⟩,⟨Z3242,(R Z7556 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R (R Z7790 u30 30) u64 64),(R u65 Z34 65)⟩,⟨Z920,Z4788,Z920,Z920⟩,⟨(R u92 Z1394 92),Z5270,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u113 Z2509 113),Z6875,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z188,Z3858,Z188,Z188⟩,⟨Z1044,Z4923,Z1044,Z1044⟩,⟨Z1589,(R Z5435 u102 102),Z1589,Z1589⟩,⟨Z2681,Z7091,Z2681,Z2681⟩⟩,⟨⟨Z353,(R Z4148 u78 78),Z353,Z353⟩,⟨Z1159,(R Z5036 u106 106),Z1159,Z1159⟩,⟨Z1833,Z5598,Z1833,Z1833⟩,⟨Z2946,Z7431,Z2946,Z2946⟩⟩,⟨⟨(R u43 Z519 43),Z4550,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1241,(R (R Z5142 u78 78) u106 106),Z1241,Z1241⟩,⟨Z2062,(R Z6585 u30 30),Z2062,Z2062⟩,⟨Z3324,(R Z7603 u30 30),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R Z7816 u64 64),(R u65 Z66 65)⟩,⟨Z958,Z4814,Z958,Z958⟩,⟨(R u92 Z1456 92),(R Z5321 u106 106),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u49 Z2526 49),Z6913,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z265,Z3880,Z265,Z265⟩,⟨Z1094,(R Z4944 u102 102),Z1094,Z1094⟩,⟨Z1610,Z5472,Z1610,Z1610⟩,⟨(R u56 Z2750 56),(R Z7143 u30 30),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z369,Z4206,Z369,Z369⟩,⟨Z1180,(R Z5074 u78 78),Z1180,Z1180⟩,⟨Z1874,Z5653,Z1874,Z1874⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7477,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4624 u102 102),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1279,(R (R Z5182 u78 78) u106 106),Z1279,Z1279⟩,⟨(R u43 Z2211 43),Z6744,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3385,(R Z7656 u30 30),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R Z7839 u64 64),(R u65 Z126 65)⟩,⟨Z992,Z4848,Z992,Z992⟩,⟨(R Z1514 u125 125),Z5352,(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R u113 Z2558 113),Z6975,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z308,(R Z4019 u102 102),Z308,Z308⟩,⟨Z1126,(R Z4971 u102 102),Z1126,Z1126⟩,⟨Z1653,Z5520,Z1653,Z1653⟩,⟨Z2827,Z7236,Z2827,Z2827⟩⟩,⟨⟨(R Z400 u80 80),Z4288,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1196,(R (R Z5094 u78 78) u102 102),Z1196,Z1196⟩,⟨(R u45 Z1898 45),(R Z5709 u102 102),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7520,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z767,Z4740,Z767,Z767⟩,⟨Z1316,Z5212,Z1316,Z1316⟩,⟨Z2242,Z6804,Z2242,Z2242⟩,⟨Z3496,Z7680,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3555,(R Z7778 u30 30),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4771,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1360,Z5246,Z1360,Z1360⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R Z6853 u30 30),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨Z176,Z3771,Z176,Z176⟩,⟨(R u92 Z1026 92),(R Z4907 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1577,(R Z5396 u102 102),Z1577,Z1577⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7029,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z336,(R Z4124 u78 78),Z336,Z336⟩,⟨Z1146,Z5012,Z1146,Z1146⟩,⟨(R (R Z1778 u102 102) u106 106),Z5552,(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7406,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z480,Z4474,Z480,Z480⟩,⟨Z1218,(R Z5126 u78 78),Z1218,Z1218⟩,⟨(R (R Z2043 u101 101) u111 111),(R (R Z5790 u102 102) u106 106),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨(R (R Z3258 u111 111) u125 125),Z7562,(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3608,(R Z7794 u30 30),(R u1 Z38 1)⟩,⟨Z926,Z4798,Z926,Z926⟩,⟨Z1401,Z5284,Z1401,Z1401⟩,⟨(R u113 Z2513 113),Z6879,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z193,Z3862,Z193,Z193⟩,⟨Z1067,Z4927,Z1067,Z1067⟩,⟨Z1593,Z5445,Z1593,Z1593⟩,⟨(R u49 Z2699 49),Z7104,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z357,(R Z4156 u78 78),Z357,Z357⟩,⟨Z1163,(R Z5058 u78 78),Z1163,Z1163⟩,⟨Z1853,(R Z5609 u102 102),Z1853,Z1853⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7453 u30 30),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R u107 Z545 107),Z4562,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1251 u120 120),(R Z5150 u78 78),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2082,(R Z6685 u64 64),Z2082,Z2082⟩,⟨Z3337,Z7619,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,Z7823,(R u65 Z70 65)⟩,⟨Z967,(R Z4820 u106 106),Z967,Z967⟩,⟨(R (R u92 Z1463 92) u124 124),Z5330,(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u49 Z2530 49),Z6939,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z270,Z3884,Z270,Z270⟩,⟨Z1099,Z4954,Z1099,Z1099⟩,⟨Z1614,Z5480,Z1614,Z1614⟩,⟨(R (R Z2783 u102 102) u120 120),Z7159,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u16 Z373 16),Z4215,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1184,(R Z5078 u78 78),Z1184,Z1184⟩,⟨Z1879,Z5662,Z1879,Z1879⟩,⟨(R u107 Z3037 107),Z7483,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4652 u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1286,Z5196,Z1286,Z1286⟩,⟨(R u43 Z2216 43),Z6780,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3415,Z7664,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z139,Z3712,(R Z7845 u64 64),Z139⟩,⟨Z999,Z4858,Z999,Z999⟩,⟨(R (R Z1518 u77 77) u125 125),(R Z5357 u106 106),(R (R Z1518 u77 77) u125 125),(R (R Z1518 u77 77) u125 125)⟩,⟨(R u49 Z2579 49),Z6979,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z315,Z4048,Z315,Z315⟩,⟨Z1130,Z4980,Z1130,Z1130⟩,⟨(R u92 Z1662 92),(R Z5524 u102 102),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨Z2833,(R Z7260 u30 30),Z2833,Z2833⟩⟩,⟨⟨(R Z404 u80 80),(R Z4339 u102 102),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1200,(R Z5102 u78 78),Z1200,Z1200⟩,⟨Z1949,(R Z5719 u106 106),Z1949,Z1949⟩,⟨(R u45 Z3121 45),(R Z7535 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4750,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5216 u106 106),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6813,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3503,(R Z7684 u64 64),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R Z7782 u30 30),(R u65 Z23 65)⟩,⟨Z883,Z4775,Z883,Z883⟩,⟨(R Z1385 u28 28),(R Z5252 u106 106),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u49 Z2493 49),Z6857,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z180,Z3826,Z180,Z180⟩,⟨(R u92 Z1030 92),(R Z4911 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1581,Z5419,Z1581,Z1581⟩,⟨Z2664,(R Z7036 u64 64),Z2664,Z2664⟩⟩,⟨⟨Z344,(R Z4137 u78 78),Z344,Z344⟩,⟨Z1150,Z5020,Z1150,Z1150⟩,⟨(R (R Z1782 u102 102) u106 106),(R Z5565 u102 102),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7414 u30 30),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z499,(R Z4492 u106 106),Z499,Z499⟩,⟨Z1222,(R (R Z5130 u78 78) u102 102),Z1222,Z1222⟩,⟨(R (R Z2048 u101 101) u111 111),(R (R Z5817 u102 102) u106 106),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨(R u112 Z3300 112),Z7570,(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,Z7798,(R u1 Z42 1)⟩,⟨Z931,Z4802,Z931,Z931⟩,⟨(R u92 Z1441 92),(R Z5302 u106 106),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u113 Z2517 113),Z6895,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3868,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1072,Z4936,Z1072,Z1072⟩,⟨Z1601,Z5455,Z1601,Z1601⟩,⟨(R u113 Z2720 113),Z7113,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4160 u78 78) u102 102),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1168,(R Z5062 u78 78),Z1168,Z1168⟩,⟨Z1860,(R Z5617 u102 102),Z1860,Z1860⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7457 u30 30),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4566 u106 106),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1255,(R Z5158 u78 78),Z1255,Z1255⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6722 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3357,Z7628,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,(R Z7829 u64 64),(R u1 Z91 1)⟩,⟨Z980,Z4828,Z980,Z980⟩,⟨Z1477,Z5340,Z1477,Z1477⟩,⟨(R u113 Z2550 113),(R Z6950 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z3977 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1107,(R Z4958 u102 102),Z1107,Z1107⟩,⟨Z1618,(R Z5488 u106 106),Z1618,Z1618⟩,⟨Z2787,(R Z7166 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z383,Z4228,Z383,Z383⟩,⟨Z1188,(R (R Z5082 u78 78) u106 106),Z1188,Z1188⟩,⟨Z1883,(R Z5666 u106 106),Z1883,Z1883⟩,⟨(R u107 Z3045 107),(R Z7492 u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z672 16),(R Z4692 u106 106),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1299,(R Z5200 u102 102),Z1299,Z1299⟩,⟨(R u43 Z2225 43),Z6788,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3460,Z7671,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z159,Z3718,(R Z7850 u64 64),Z159⟩,⟨Z1008,Z4867,Z1008,Z1008⟩,⟨Z1556,(R Z5365 u102 102),Z1556,Z1556⟩,⟨(R u113 Z2603 113),(R Z7002 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z321,Z4056,Z321,Z321⟩,⟨Z1134,Z4990,Z1134,Z1134⟩,⟨(R Z1675 u80 80),Z5532,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R Z2837 u120 120),Z7270,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4382,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 Z1205 56),(R Z5106 u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z1965 u46 46),(R Z5742 u106 106),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R u62 (R (R Z3183 u30 30) u46 46) 62),Z7541,(R u62 (R (R Z3183 u30 30) u46 46) 62),(R u62 (R (R Z3183 u30 30) u46 46) 62)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4754 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u92 Z1336 92),Z5224,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6823,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3517,(R Z7700 u30 30),Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37950 ok37950)
