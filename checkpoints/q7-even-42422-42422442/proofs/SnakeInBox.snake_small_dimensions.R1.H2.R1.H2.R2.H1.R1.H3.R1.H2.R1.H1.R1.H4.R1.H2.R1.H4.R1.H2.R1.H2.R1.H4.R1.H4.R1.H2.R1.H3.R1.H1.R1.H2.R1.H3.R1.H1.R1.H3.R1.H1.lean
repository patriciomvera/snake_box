import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s33351 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260675) (lf 130857453863016) (lf 57349)) (node (lf 15369281669) (lf 13423370312) (lf 15369281669) (lf 15369281669)) (node (lf 1126004372998078618) (lf 100067101294636) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214430691536) (lf 747672308961034248) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 92918464454791) (lf 3359031) (lf 8560081975002093977638) (lf 92918464454791)) (node (lf 90068884532267570048622626) (lf 1008906381753581622) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8412670170696942895236) (lf 864793388137316410) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129453998121) (lf 17181016076) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 927828394321764486) (lf 3244397) (lf 882802288551755824) (lf 927828394321764486)) (node (lf 35737416622125) (lf 7600878297068635340824) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644900102929432590) (lf 131955623329876) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 17181032462) (lf 16040911055) (lf 16040911055))) (node (node (lf 84122774184073) (lf 1008913529518686238) (lf 7674728344649111994430) (lf 84122774184073)) (node (lf 93696104730989123407855654) (lf 9150449838557864919070) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728711) (lf 1044951123972915250) (lf 1728711) (lf 1728711)) (node (lf 16712130791) (lf 96768432144426) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1204363) (lf 3244301) (lf 6494019616045590200356) (lf 1204363)) (node (lf 26940786663461) (lf 15033172035) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638576148511) (lf 1008906378532012078) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925351) (lf 8560081958509419560968) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793297612932) (lf 3178821) (lf 7674701309857208188966) (lf 7379454317793297612932)) (node (lf 59926672416811) (lf 1117002668415320136) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874309) (lf 109964048269376) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899593) (lf 6789167508031340363788) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 936845489248256136) (lf 3277173) (lf 8781587024572645507120) (lf 936845489248256136)) (node (lf 132503030833321) (lf 1008889885857775640) (lf 132503030833321) (lf 132503030833321)) (node (lf 53331750395977) (lf 950360685840629772) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107241) (lf 882783596854083598) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269907) (lf 13087637548) (lf 8707908152260916215888) (lf 1269907)) (node (lf 9076653868811560468630) (lf 94569274638376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 140751649882174) (lf 5973286937) (lf 5973286937)) (node (lf 136905775456441) (lf 107763951239216) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 10000343173) (lf 3408159) (lf 1153018272636338212) (lf 10000343173)) (node (lf 31339370061833) (lf 756691608480841758) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356260913) (lf 113254932774958) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315693637) (lf 1153025967338799112) (lf 7315693637) (lf 7315693637))) (node (node (lf 7453250302387237781643) (lf 3490127) (lf 8707664936990316838954) (lf 7453250302387237781643)) (node (lf 59927477723149) (lf 16107307120) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107668906181) (lf 927851479636213832) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960491) (lf 7674674273965792755724) (lf 7449960491) (lf 7449960491))) (node (node (lf 14295408787) (lf 107212988088350) (lf 1062950674377441336) (lf 14295408787)) (node (lf 11289920815357227327522) (lf 7379454321087469649950) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1008921229322158224) (lf 12348710968) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303419314385) (lf 104463537258516) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1302559) (lf 900819991971561526) (lf 1302559) (lf 1302559)) (node (lf 12416639129) (lf 7822257249148155150376) (lf 12416639129) (lf 12416639129)) (node (lf 761883) (lf 639585917903945736) (lf 761883) (lf 761883)) (node (lf 2056427) (lf 104465953177656) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 8707745998485074772004) (lf 11208302727)) (node (lf 128104984289445) (lf 11275468840) (lf 128104984289445) (lf 128104984289445)) (node (lf 140750441873584) (lf 7822284278442500816950) (lf 140750441873584) (lf 140750441873584)) (node (lf 7449944167) (lf 6493893502061884063756) (lf 7449944167) (lf 7449944167))) (node (node (lf 774698310208405636) (lf 3408225) (lf 8707800044979138199594) (lf 774698310208405636)) (node (lf 1062946280693858444) (lf 756688305382555672) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1053955576127045770) (lf 1080977167783411788) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507057873069) (lf 8707908114877520871436) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12282175639) (lf 900809545872900120) (lf 1153051259327840312) (lf 12282175639)) (node (lf 16443138197) (lf 6863008537417445982238) (lf 16443138197) (lf 16443138197)) (node (lf 134704470204565) (lf 950367284655325222) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306045013) (lf 129753378816036) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1351843) (lf 13087752250) (lf 1351843) (lf 1351843)) (node (lf 136901614182553) (lf 1080956277062467624) (lf 136901614182553) (lf 136901614182553)) (node (lf 6510321749) (lf 134149546344456) (lf 6510321749) (lf 6510321749)) (node (lf 17249018097) (lf 114361960628286) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 155655) (lf 3326211) (lf 134156257230956) (lf 155655)) (node (lf 88859811084653856798556166) (lf 131954482479180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1423172670715281452) (lf 900814488574951468) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 140752589619408) (lf 1153012773199069192) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 84122371432581) (lf 3359035) (lf 7231952430489609371686) (lf 84122371432581)) (node (lf 102815948431499) (lf 900822189719748666) (lf 102815948431499) (lf 102815948431499)) (node (lf 6912860231) (lf 105565599039546) (lf 6912860231) (lf 6912860231)) (node (lf 108807751456828358694338600) (lf 6789140486433576091660) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 114908697059469) (lf 3162479) (lf 140749300006960) (lf 114908697059469)) (node (lf 62126769446959) (lf 100065759117336) (lf 62126769446959) (lf 62126769446959)) (node (lf 1071971074416656582) (lf 136354475212896) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856946257) (lf 8560027918612425900046) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 119309428007061) (lf 900827139132686376) (lf 1153049060707205182) (lf 119309428007061)) (node (lf 101717107957927) (lf 9150485867354883948574) (lf 101717107957927) (lf 101717107957927)) (node (lf 1630359) (lf 950367285863284792) (lf 1630359) (lf 1630359)) (node (lf 2023607) (lf 104465013653546) (lf 2023607) (lf 2023607)))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 8560054952304818077732) (lf 7158066364012550996100)) (node (lf 31339370061863) (lf 16107462768) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691405471) (lf 102259682132014) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990891) (lf 828737102253850632) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3293509) (lf 8560226090190170095654) (lf 1006739467)) (node (lf 33538124898317) (lf 131951059927116) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135754527527676485877828) (lf 7822347334334842257472) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803241) (lf 8707628891700623392780) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403094675) (lf 3408249) (lf 8781695110963702595632) (lf 10403094675)) (node (lf 106114751733905) (lf 9150512885654113337368) (lf 106114751733905) (lf 106114751733905)) (node (lf 12396716465226540220488) (lf 1044951121422778380) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 141303419363561) (lf 140747018305550) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671579275) (lf 107215269134382) (lf 1153051260938453072) (lf 10671579275)) (node (lf 66524816023607) (lf 1008898681950552104) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885013) (lf 1062965524495695952) (lf 16711885013) (lf 16711885013)) (node (lf 136905641238713) (lf 130853695766576) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 11074117765) (lf 3522847) (lf 8707691955289546227748) (lf 11074117765)) (node (lf 97318121824421) (lf 1008893187614048286) (lf 97318121824421) (lf 97318121824421)) (node (lf 1441187619047702584) (lf 14227767342) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 1153029265873731592) (lf 6778560549) (lf 6778560549))) (node (node (lf 1207006482449645572) (lf 3391829) (lf 1153022671085568042) (lf 1207006482449645572)) (node (lf 130304007577771) (lf 711652307095502872) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906121) (lf 8265069196502723313736) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726059) (lf 1153022669072302092) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268876933) (lf 107215269789760) (lf 1153025970560024632) (lf 10268876933)) (node (lf 12282388627) (lf 9150341752166807830558) (lf 12282388627) (lf 12282388627)) (node (lf 1080987069898621072) (lf 14161576004) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9445818464107210014928) (lf 1153035863748902932) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10551960982613777367054) (lf 1008913531129298998) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 101717107875993) (lf 864783492532666408) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810643) (lf 91268592222216) (lf 1810643) (lf 1810643)) (node (lf 17249034479) (lf 129754720993336) (lf 17249034479) (lf 17249034479)))) (node (node (node (lf 13355835527) (lf 3260715) (lf 8707908128071660404772) (lf 13355835527)) (node (lf 101716705222793) (lf 927836090902626348) (lf 101716705222793) (lf 101716705222793)) (node (lf 1614019) (lf 7822320307239519846454) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 1152999579327774732) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961448981879698046982) (lf 3514795) (lf 1153051258388316202) (lf 9961448981879698046982)) (node (lf 26941189316623) (lf 92369177608216) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 1117015860944044108) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218402152620) (lf 1153051256375050252) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12282224791) (lf 13087473688) (lf 1044942872669356092) (lf 12282224791)) (node (lf 16443023509) (lf 7822239229252087496734) (lf 16443023509) (lf 16443023509)) (node (lf 9003002017000365523092) (lf 950360688256548912) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114419) (lf 96768163708966) (lf 16712114419) (lf 16712114419))) (node (node (lf 1351717) (lf 1008913531800387648) (lf 1351717) (lf 1351717)) (node (lf 34638710399019) (lf 113260972589096) (lf 34638710399019) (lf 34638710399019)) (node (lf 1843421) (lf 6493992579054663139336) (lf 1843421) (lf 1843421)) (node (lf 17248952513) (lf 17181425726) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 6494001601647080685604) (lf 1138821)) (node (lf 127005875314855) (lf 1008922875703066708) (lf 127005875314855) (lf 127005875314855)) (node (lf 1564735) (lf 113261241024556) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 7231889363602151653384) (lf 942183) (lf 942183))) (node (node (lf 110511187370117) (lf 3309885) (lf 8781478932684030279718) (lf 110511187370117)) (node (lf 1053944578930204834) (lf 105562780565568) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15503794375) (lf 12482871354) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404873) (lf 8707601870102859120652) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 97316510998665) (lf 3408241) (lf 9002866888664269963312) (lf 97316510998665)) (node (lf 62126769446953) (lf 864774696439644184) (lf 62126769446953) (lf 62126769446953)) (node (lf 1071970524325265550) (lf 950357387037261832) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129856716849) (lf 765690006005432334) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7969822186296669536392) (lf 1116985077504344104) (lf 8707800059272789360708) (lf 7969822186296669536392)) (node (lf 101717107859607) (lf 10603823134) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 1098994319904112696) (lf 6510288981) (lf 6510288981)) (node (lf 13872496543863466164312) (lf 129753781469226) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 6789194542823244169252) (lf 4630585349)) (node (lf 57728185999399) (lf 819738704729260056) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575583) (lf 105558217064494) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 882780298319200264) (lf 1990819) (lf 1990819))) (node (node (lf 10403029131) (lf 3408201) (lf 1153051258119880742) (lf 10403029131)) (node (lf 26941055082509) (lf 1080977169931173966) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485861384) (lf 8855392024062220468288) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150666052579048063144) (lf 7231916387398939181068) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1220629) (lf 3506553) (lf 1062947375842558002) (lf 1220629)) (node (lf 864788446778294416) (lf 116558433779736) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 132506252353743) (lf 950357387439915022) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363505) (lf 8781695092272004923406) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403094669) (lf 123158389325870) (lf 1153055660864077932) (lf 10403094669)) (node (lf 35737953443865) (lf 6863008542915004121128) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272217) (lf 6051162634893771505672) (lf 15101272217) (lf 15101272217)) (node (lf 136904835801273) (lf 11945869362) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 13221798021) (lf 3260709) (lf 1044925280483246116) (lf 13221798021)) (node (lf 101716705222823) (lf 92368640786472) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115691389105) (lf 16107044910) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241445) (lf 8707908112678497615880) (lf 15638241445) (lf 15638241445))) (node (node (lf 1207006484530044932) (lf 3408215) (lf 1062942977796046890) (lf 1207006484530044932)) (node (lf 97318390243469) (lf 7379409281792660979736) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262138234951729288) (lf 9150539933640156676168) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 1044912086343712780) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295408773) (lf 131954482741360) (lf 1153029269094957112) (lf 14295408773)) (node (lf 102816619585683) (lf 94568603549726) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990867) (lf 2097363) (lf 1990867) (lf 1990867)) (node (lf 9445818463007429755056) (lf 93469494558756) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 104464276209814) (lf 900827140340645946) (lf 104464276209814) (lf 104464276209814)) (node (lf 12953526425) (lf 8855301938875533361192) (lf 12953526425) (lf 12953526425)) (node (lf 1728715) (lf 101164197019656) (lf 1728715) (lf 1728715)) (node (lf 17248936127) (lf 13153894460) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1122313) (lf 3178801) (lf 8781713118765142343716) (lf 1122313)) (node (lf 8560118009301034123428) (lf 102264245534766) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 46734412161093) (lf 1116992771199696950) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 96766418878476) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365063) (lf 3178857) (lf 8560090987698906873904) (lf 87420906365063)) (node (lf 25841409253391) (lf 864774695634190360) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947084) (lf 116562057658446) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 96766553096206) (lf 1957999) (lf 1957999))) (node (node (lf 31337759301641) (lf 819744752982736926) (lf 1062963868517138492) (lf 31337759301641)) (node (lf 134152365310100) (lf 7084387480700872769566) (lf 134152365310100) (lf 134152365310100)) (node (lf 974919) (lf 1062965522348212272) (lf 974919) (lf 974919)) (node (lf 16443547861) (lf 104464745218086) (lf 16443547861) (lf 16443547861))) (node (node (lf 10773348921001831055364) (lf 109962102145096) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 34638576115755) (lf 8855446054063609479208) (lf 34638576115755) (lf 34638576115755)) (node (lf 778271) (lf 8560027915313891016712) (lf 778271) (lf 778271)) (node (lf 141303956119745) (lf 130855037943876) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 8560036937906308562980) (lf 1138823)) (node (lf 1035920284480454790) (lf 1080987068958376032) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 35738356211759) (lf 136350985551916) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925349) (lf 6789194527430081380360) (lf 1925349) (lf 1925349))) (node (node (lf 110512261243017) (lf 3473729) (lf 1044926379994873894) (lf 110512261243017)) (node (lf 1417261) (lf 109960827076680) (lf 1417261) (lf 1417261)) (node (lf 15503777927) (lf 123157785346106) (lf 15503777927) (lf 15503777927)) (node (lf 128108608430249) (lf 747674507984289804) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 792713258540826760) (lf 3506545) (lf 8707746005082144538672) (lf 792713258540826760)) (node (lf 11216124835161333678120) (lf 8265042148516679974936) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 62127843434573) (lf 1062965519663857672) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 7231916388498450808846) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2080595987) (lf 1008913530458210348) (lf 9003056050843736145988) (lf 2080595987)) (node (lf 9076653869361651925158) (lf 123155906297886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 129756532932668) (lf 6510288969) (lf 6510288969)) (node (lf 13872496542763149099064) (lf 97868346441776) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 2483200005) (lf 3424537) (lf 7674638258362913259556) (lf 2483200005)) (node (lf 57727649128485) (lf 1008889889079164952) (lf 57727649128485) (lf 57727649128485)) (node (lf 12819292319) (lf 12885426222) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 1071931485487333384) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3457357) (lf 7674638261661448142890) (lf 11476787339)) (node (lf 59926672416781) (lf 1080987065535823968) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147913) (lf 123158187999296) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052578913616040) (lf 8781442889593360089100) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1243039678052057092) (lf 3416479) (lf 1153035865762168882) (lf 1243039678052057092)) (node (lf 1080969475564830864) (lf 136349643374616) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 123709085524113) (lf 1062965520469164052) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507057856689) (lf 91269397528596) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14765211796) (lf 837769597188259894) (lf 14765211796) (lf 14765211796)) (node (lf 11511308769138242404392) (lf 100066832859176) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 9150593986187708924056) (lf 7231754255613330292744) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 9187586568371679461560) (lf 129754318340146) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 8707718976887310499876) (lf 4764803079)) (node (lf 128105521160359) (lf 92368641032232) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115624272048) (lf 102266795671606) (lf 106115624272048) (lf 106115624272048)) (node (lf 16443547845) (lf 1153051256106614792) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731940485) (lf 3539287) (lf 7674728333653995716650) (lf 9731940485)) (node (lf 792728653582860428) (lf 6715371531134182948888) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302231115) (lf 9150666034429723279432) (lf 5302231115) (lf 5302231115)) (node (lf 62129722466349) (lf 1153025967607234572) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3691241495) (lf 1179715) (lf 8707908139066776682552) (lf 3691241495)) (node (lf 12416606357) (lf 900806791724908574) (lf 12416606357) (lf 12416606357)) (node (lf 102762974726248130400632900) (lf 950356289538883622) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846315699) (lf 104464611000356) (lf 16846315699) (lf 16846315699))) (node (node (lf 303139) (lf 1116994973108994106) (lf 303139) (lf 303139)) (node (lf 16711622809) (lf 9150485872852442087464) (lf 16711622809) (lf 16711622809)) (node (lf 1663131) (lf 114358336749576) (lf 1663131) (lf 1663131)) (node (lf 140754267586750) (lf 15972810812) (lf 140754267586750) (lf 140754267586750)))) (node (node (node (lf 79791760605869319544422404) (lf 3195187) (lf 8560054953404329705510) (lf 79791760605869319544422404)) (node (lf 8560118009301034107016) (lf 136349106503726) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 117111478853765) (lf 116560447045686) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266164902) (lf 114358605185036) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955783) (lf 3309929) (lf 8707691961886615994416) (lf 113810124955783)) (node (lf 34637770711055) (lf 10200924184) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028197523471) (lf 131955220676686) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175194347) (lf 107761669537806) (lf 16175194347) (lf 16175194347))) (node (node (lf 10330573028832560988180) (lf 864780749256523806) (lf 140753058463804) (lf 10330573028832560988180)) (node (lf 31339772796967) (lf 102265185058846) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777875) (lf 950360688390766642) (lf 1777875) (lf 1777875)) (node (lf 7986896951) (lf 129753513033766) (lf 7986896951) (lf 7986896951))) (node (node (lf 125905692598437) (lf 1008916280780783688) (lf 125905692598437) (lf 125905692598437)) (node (lf 138001528610987) (lf 131952670539816) (lf 138001528610987) (lf 138001528610987)) (node (lf 1585320401457348696) (lf 6272640657369000624136) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3187075) (lf 130855843250256) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 134155988795496) (lf 90117)) (node (lf 8412490009117514285188) (lf 113262784528460) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1126004372998013082) (lf 8264979109117012951084) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709823844560) (lf 8560036922513145774088) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 110510650499207) (lf 3424567) (lf 1153018272770555942) (lf 110510650499207)) (node (lf 90068884478223274941366282) (lf 1116992772810670134) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1026937276495052932) (lf 7822284280641524072506) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500509225) (lf 6125057699778824273932) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927828394254614662) (lf 3260781) (lf 936845484885508144) (lf 927828394254614662)) (node (lf 62125695688749) (lf 7822239225953552613400) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405666967755) (lf 136353669906516) (lf 131405666967755) (lf 131405666967755)) (node (lf 1080995317913796814) (lf 6272631653468280750094) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 101715094462613) (lf 1080971123556745246) (lf 8560172060188781084734) (lf 101715094462613)) (node (lf 93696104730989123407855638) (lf 105563719991326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023635) (lf 1062965522482430002) (lf 2023635) (lf 2023635)) (node (lf 16712130743) (lf 97867943788586) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1335435) (lf 3293453) (lf 6789167521225479897124) (lf 1335435)) (node (lf 31338833174565) (lf 15033983072) (lf 31338833174565) (lf 31338833174565)) (node (lf 34638576082975) (lf 12214255662) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990887) (lf 8707655911099364409352) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793767399558) (lf 3195205) (lf 1153025969352065062) (lf 7379454317793767399558)) (node (lf 33538124898341) (lf 13422952520) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535120437257) (lf 1008911876090331200) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899561) (lf 765688906493804556) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 936845489248239752) (lf 3309941) (lf 9002947953457562779696) (lf 936845489248239752)) (node (lf 106114751766673) (lf 1080947480969445400) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843418185) (lf 116007872462860) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363565) (lf 1044913185855340558) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1269899) (lf 100066497314862) (lf 8781695128555888640080) (lf 1269899)) (node (lf 1515577) (lf 864783491727212584) (lf 1515577) (lf 1515577)) (node (lf 8120901657) (lf 950373883738456132) (lf 8120901657) (lf 8120901657)) (node (lf 141303956283625) (lf 114361021104176) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 11074084997) (lf 3440927) (lf 8560090981101837107236) (lf 11074084997)) (node (lf 57728186064937) (lf 819742003264143390) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738356228145) (lf 123151745384494) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315693605) (lf 7674728314962298044424) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3539279) (lf 828755793951522858) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 16644178040) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595131529) (lf 1008916274136842312) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 8560117989505461846028) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268876933) (lf 107213659177000) (lf 140749836877880) (lf 10268876933)) (node (lf 11289920813158002606098) (lf 7600815249972386922526) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1080978823360086160) (lf 14161477688) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419314353) (lf 127553281785876) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10551960965571011592206) (lf 100066497495094) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16711622839) (lf 8264979106917989695528) (lf 16711622839) (lf 16711622839)) (node (lf 679963) (lf 1152999579059339272) (lf 679963) (lf 679963)) (node (lf 2056379) (lf 107764488110136) (lf 2056379) (lf 2056379)))) (node (node (node (lf 13355786375) (lf 3162411) (lf 8560226089090658467876) (lf 13355786375)) (node (lf 101716168319113) (lf 94567664042028) (lf 101716168319113) (lf 101716168319113)) (node (lf 1597507) (lf 8265006136212335362102) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 6789041407241773760524) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3440993) (lf 1153035865225297962) (lf 1171471)) (node (lf 26941189349415) (lf 7822176175558769311768) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162629) (lf 13825065036) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823917) (lf 8781695091172493295628) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671546515) (lf 1008913529116033048) (lf 882809985133166652) (lf 10671546515)) (node (lf 12416491669) (lf 7084369466302363254814) (lf 12416491669) (lf 12416491669)) (node (lf 9003002018649834406084) (lf 950373881725190182) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1675405039932162148) (lf 130852890460196) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1368227) (lf 900827140743299136) (lf 1368227) (lf 1368227)) (node (lf 9150449853405433495704) (lf 1116985074618302504) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 6510321741) (lf 17180983304) (lf 6510321741) (lf 6510321741)) (node (lf 17249018081) (lf 127556100358206) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 17181802604) (lf 155659)) (node (lf 88859811120682653817520134) (lf 1597516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1423172670715281452) (lf 9150485875051465343020) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 843877) (lf 6494019600652427411464) (lf 843877) (lf 843877))) (node (node (lf 92918464454789) (lf 3178813) (lf 7674674288259443916838) (lf 92918464454789)) (node (lf 129205167038635) (lf 1008908580776837178) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302181895) (lf 8265042167208377647162) (lf 5302181895) (lf 5302181895)) (node (lf 108807751488355205487591464) (lf 738667308729532428) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 97316511015049) (lf 3285391) (lf 7231979457584931782704) (lf 97316511015049)) (node (lf 35737416605737) (lf 7379535382582227583000) (lf 35737416605737) (lf 35737416605737)) (node (lf 936862535504150670) (lf 136355548954736) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129856946225) (lf 8707601871202370748430) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 828746454143238280) (lf 107213658619944) (lf 1153051259730493502) (lf 828746454143238280)) (node (lf 105015777091751) (lf 109961766567966) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023575) (lf 1044951124375568440) (lf 2023575) (lf 2023575)) (node (lf 16577781943) (lf 107763548586026) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 872488965) (lf 3293455) (lf 8707628904894762926116) (lf 872488965)) (node (lf 26940786663433) (lf 16107724912) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575611) (lf 954865381221548078) (lf 12953575611) (lf 12953575611)) (node (lf 1925315) (lf 7674674271766769500168) (lf 1925315) (lf 1925315))) (node (node (lf 2885787659) (lf 3342661) (lf 8707908129171172032550) (lf 2885787659)) (node (lf 59927477723179) (lf 136349106503756) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135164195684672269221896) (lf 8265069192104676802624) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789159081) (lf 1153014972490792972) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12013707411) (lf 3424633) (lf 1153049059767681072) (lf 12013707411)) (node (lf 132504104607913) (lf 113259898847256) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709085573321) (lf 1062965519932293132) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074449) (lf 1153025967741452302) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12550660251) (lf 109962102112302) (lf 8781713156148537688168) (lf 12550660251)) (node (lf 31339772715033) (lf 1080956277062221864) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564368537) (lf 1062977069569114216) (lf 14564368537) (lf 14564368537)) (node (lf 141303956185305) (lf 134152230699056) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 13221601413) (lf 3178789) (lf 1153022670682914852) (lf 13221601413)) (node (lf 101716168335525) (lf 1080950781652107294) (lf 101716168335525) (lf 101716168335525)) (node (lf 1441187619047702576) (lf 1080987063388209198) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906709733) (lf 8560226073697495678984) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797121270128132100) (lf 3473749) (lf 882798990016872490) (lf 9887797121270128132100)) (node (lf 95119232770189) (lf 6715326495137909162008) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443769540) (lf 8855365006862502707272) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846282987) (lf 855760899175579660) (lf 16846282987) (lf 16846282987))) (node (node (lf 1220741) (lf 109964250185800) (lf 7674728341350577111096) (lf 1220741)) (node (lf 16308953267) (lf 92369580261406) (lf 16308953267) (lf 16308953267)) (node (lf 696403) (lf 14161674320) (lf 696403) (lf 696403)) (node (lf 8892402629997261095088) (lf 1153049057888632852) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 86441664369572064459407374) (lf 12215148598) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 136901614297257) (lf 7600923341861002149928) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810635) (lf 93467615510536) (lf 1810635) (lf 1810635)) (node (lf 17249034431) (lf 130854232637496) (lf 17249034431) (lf 17249034431)))) (node (node (node (lf 11208417415) (lf 3309867) (lf 8781695104366632828964) (lf 11208417415)) (node (lf 128105521225897) (lf 1080958478233501740) (lf 128105521225897) (lf 128105521225897)) (node (lf 1630403) (lf 9150485880549023481910) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 90169349013516) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961593105863866925062) (lf 3539297) (lf 7010564485504485965872) (lf 9961593105863866925062)) (node (lf 61026184060967) (lf 94568200896536) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947140) (lf 15033172044) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957302050988) (lf 1153052355886694412) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 12282159239) (lf 756694358199435294) (lf 1071964470836232252) (lf 12282159239)) (node (lf 101167016476820) (lf 8264961087021922041886) (lf 101167016476820) (lf 101167016476820)) (node (lf 729159) (lf 116010288382000) (lf 729159) (lf 729159)) (node (lf 16443662549) (lf 97867675353126) (lf 16443662549) (lf 16443662549))) (node (node (lf 10773096719422698307588) (lf 1080971125838446656) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 33539064487979) (lf 8265096200508301541416) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810645) (lf 6789140484234552836104) (lf 1810645) (lf 1810645)) (node (lf 17248821441) (lf 114362363281476) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 6789149506826970382372) (lf 1204357)) (node (lf 127005875298439) (lf 1008922877850550356) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356244535) (lf 116559775957036) (lf 35738356244535) (lf 35738356244535)) (node (lf 942187) (lf 7674611221371986198536) (lf 942187) (lf 942187))) (node (node (lf 92919001391241) (lf 3350935) (lf 1153022670817132582) (lf 92919001391241)) (node (lf 1053936882281627786) (lf 1080969473349779520) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13490512007) (lf 113262180548666) (lf 13490512007) (lf 13490512007)) (node (lf 132506789404841) (lf 1153011673955860492) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 114908697043081) (lf 3441009) (lf 1153025970023153712) (lf 114908697043081)) (node (lf 11215908654132681343016) (lf 7822284261949826400280) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1712209) (lf 950360685572194312) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 8560054940210190172174) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 972878684850667656) (lf 1116999921246863400) (lf 1153035866970128452) (lf 972878684850667656)) (node (lf 135802102669479) (lf 9150512888952648220702) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 116011630624828) (lf 5973385289) (lf 5973385289)) (node (lf 13872496543863466164280) (lf 130853293113386) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1409392645) (lf 3293461) (lf 792723698397610020) (lf 1409392645)) (node (lf 57727112241161) (lf 837753103238774808) (lf 57727112241161) (lf 57727112241161)) (node (lf 105015911309471) (lf 954868679756480558) (lf 105015911309471) (lf 105015911309471)) (node (lf 8929278100447367282850) (lf 936823494652952584) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 3424585) (lf 6789194546121779052586) (lf 11476770955)) (node (lf 59926672416805) (lf 1117005966950203470) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614661) (lf 116561118134336) (lf 114912455614661) (lf 114912455614661)) (node (lf 8855486620552901755048) (lf 7674638245168773726220) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 46730922074131) (lf 3539321) (lf 8707718984583891894322) (lf 46730922074131)) (node (lf 1080969475564863656) (lf 9150593950447406153752) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709085573265) (lf 116008006680590) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507191877809) (lf 1153049057485979662) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14832279693) (lf 131954482479150) (lf 1153055660998295662) (lf 14832279693)) (node (lf 66524816023593) (lf 7084369471799921393704) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885001) (lf 6493884492663606050824) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302812360920) (lf 104465550524466) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1105927) (lf 3309861) (lf 1062939679261163556) (lf 1105927)) (node (lf 97318121824393) (lf 837761899331797032) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197744825) (lf 16643981358) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443613413) (lf 8781695088973470040072) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731940491) (lf 3424599) (lf 1071950177185005610) (lf 9731940491)) (node (lf 130304007577765) (lf 9150296712871999160344) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443769480) (lf 116561655005256) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 1062926485121630220) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237015) (lf 136352529252472) (lf 8560226100085774745656) (lf 1237015)) (node (lf 133603213631667) (lf 819741997224280094) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728659) (lf 950356289404665892) (lf 1728659) (lf 1728659)) (node (lf 7852679219) (lf 96768029491236) (lf 7852679219) (lf 7852679219))) (node (node (lf 104464276209806) (lf 107214866579514) (lf 104464276209806) (lf 104464276209806)) (node (lf 16711688377) (lf 9150449844055423057960) (lf 16711688377) (lf 16711688377)) (node (lf 2056403) (lf 9127297032) (lf 2056403) (lf 2056403)) (node (lf 16846282943) (lf 13959299132) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 40134926082057) (lf 3211569) (lf 1153051257985663012) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 109960827043886) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 97926681079912863791333380) (lf 12214435894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 101164465455116) (lf 16040911015) (lf 16040911015))) (node (node (lf 113809185431687) (lf 3211625) (lf 828759092486406192) (lf 113809185431687)) (node (lf 61026049810471) (lf 83567984361496) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114897932) (lf 8855446074954330406990) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856700463) (lf 97866064740366) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 31337759285257) (lf 878301993499017246) (lf 140751447654460) (lf 31337759285257)) (node (lf 134152767963284) (lf 7379535385880762466334) (lf 134152767963284) (lf 134152767963284)) (node (lf 581655) (lf 1071972721602969648) (lf 581655) (lf 581655)) (node (lf 1117027414004498644) (lf 107763280150566) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10773348923200854310916) (lf 109964249628744) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 94905178124558541550600218) (lf 9150593959243499175976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 8707601867903835865096) (lf 1843297) (lf 1843297)) (node (lf 141303419248833) (lf 17181474884) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 8707610890496253411364) (lf 1204359)) (node (lf 8486322021408760414342) (lf 1117015865977405536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356211743) (lf 837769590141796398) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990885) (lf 792708305234821128) (lf 1990885) (lf 1990885))) (node (node (lf 6198790635083801870468) (lf 3506497) (lf 1062940778772791334) (lf 6198790635083801870468)) (node (lf 26941055131685) (lf 927851484065415240) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 131953878499386) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 8707610877302113878028) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 936828446616682632) (lf 3178869) (lf 1153029268558086192) (lf 936828446616682632)) (node (lf 11216124835161333661736) (lf 9150485864056349065240) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 53331750412361) (lf 950350790235832332) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510795824) (lf 8707655914397899292686) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2080595979) (lf 11543085091) (lf 1153049061109858372) (lf 2080595979)) (node (lf 9076653869361651925142) (lf 9150666011339979096094) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967257) (lf 130856044576828) (lf 8120967257) (lf 8120967257)) (node (lf 136905775554745) (lf 101166881374256) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 4630683653) (lf 3490073) (lf 8560081973902582349860) (lf 4630683653)) (node (lf 31338833158153) (lf 1080947483117223960) (lf 31338833158153) (lf 31338833158153)) (node (lf 864796144299327646) (lf 954873077803057198) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7047258181) (lf 140746615652360) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 3359055) (lf 8560081977201117233194) (lf 13624270987)) (node (lf 33538124849165) (lf 1117015862554853472) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311039013061) (lf 9150666030031676768320) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925227) (lf 1153018271025725452) (lf 1925227) (lf 1925227))) (node (node (lf 10268876947) (lf 3383707) (lf 8781695112063214223410) (lf 10268876947)) (node (lf 8855301943827363070096) (lf 756691601904173086) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 132505178546321) (lf 14161330214) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347153) (lf 93468420816916) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14765211788) (lf 878304194132918326) (lf 14765211788) (lf 14765211788)) (node (lf 11511308769138242289688) (lf 7084387486198430908456) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 761939) (lf 8707493781512778776584) (lf 761939) (lf 761939)) (node (lf 9445854497302006923448) (lf 130853829984306) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 2617368583) (lf 3227943) (lf 1153025969217847332) (lf 2617368583)) (node (lf 128104447402121) (lf 1008898685172187176) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153027620231119024) (lf 7379562420672666271798) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547813) (lf 1153055654153191432) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743109) (lf 3359067) (lf 8560172049193664806954) (lf 95117487743109)) (node (lf 1062946280693907620) (lf 6862945483724127797272) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302214667) (lf 131954818023496) (lf 5302214667) (lf 5302214667)) (node (lf 13429734148749317144620) (lf 8707745985290935238668) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10268893331) (lf 1597584) (lf 8781695115361749106744) (lf 10268893331)) (node (lf 16443187379) (lf 1008893184392413214) (lf 16443187379) (lf 16443187379)) (node (lf 102762089264516544363790356) (lf 950357389050527782) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 107763145932836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 319523) (lf 12482723875) (lf 319523) (lf 319523)) (node (lf 106115288604825) (lf 109962437656616) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056347) (lf 127552476479496) (lf 2056347) (lf 2056347)) (node (lf 140754267521214) (lf 16375513148) (lf 140754267521214) (lf 140754267521214)))) (node (node (node (lf 9740205152083657170950) (lf 3227955) (lf 6789194543922755797030) (lf 9740205152083657170950)) (node (lf 1400875) (lf 1179694) (lf 1400875) (lf 1400875)) (node (lf 1026937276696404162) (lf 123157516910646) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1908841) (lf 127552744914956) (lf 1908841) (lf 1908841))) (node (node (lf 711647915559436422) (lf 3342697) (lf 8781478938181588418608) (lf 711647915559436422)) (node (lf 61026049777679) (lf 6863008534118911098904) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465414) (lf 136353267253326) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194343) (lf 114358739402766) (lf 16175194343) (lf 16175194343))) (node (node (lf 84628054252196339615170568) (lf 878307491057238046) (lf 1071986461069115452) (lf 84628054252196339615170568)) (node (lf 34638441930791) (lf 7822284265248361283614) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777863) (lf 116010422599730) (lf 1777863) (lf 1777863)) (node (lf 7986798647) (lf 130853024677926) (lf 7986798647) (lf 7986798647))) (node (node (lf 11342749829) (lf 1080973874818842696) (lf 11342749829) (lf 11342749829)) (node (lf 138001260109995) (lf 136350717116456) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585320401457348688) (lf 6494001586253917896712) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195139) (lf 134154378182736) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 17181769832) (lf 155653)) (node (lf 1368103) (lf 116561319460940) (lf 1368103) (lf 1368103)) (node (lf 1126002723126591642) (lf 102266124582956) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140752589652184) (lf 8707610875103090622472) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 92919001325703) (lf 3506487) (lf 8560090982201348735014) (lf 92919001325703)) (node (lf 90068884532266470469812234) (lf 12214992950) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630279) (lf 8265006138411358617658) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820840) (lf 6272631652368769122316) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 79724190736521) (lf 3309933) (lf 1044931877553012784) (lf 79724190736521)) (node (lf 35737416622121) (lf 8264961083723387158552) (lf 35737416622121) (lf 35737416622121)) (node (lf 131405666967695) (lf 9150666047623862812768) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 6493992582353198022670) (lf 1974385) (lf 1974385))) (node (node (lf 101715094462601) (lf 10940039198) (lf 1153029269497610302) (lf 101715094462601)) (node (lf 93696104703966975552176150) (lf 900806791993557022) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728663) (lf 1071972721737187378) (lf 1728663) (lf 1728663)) (node (lf 2023667) (lf 101166478721066) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1597579) (lf 3326221) (lf 765702100633337892) (lf 1597579)) (node (lf 22542605918217) (lf 1117024659922944112) (lf 22542605918217) (lf 22542605918217)) (node (lf 34638307647519) (lf 864793387331960878) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892547) (lf 1153018270757289992) (lf 1892547) (lf 1892547))) (node (node (lf 7379454317793767399556) (lf 3227973) (lf 7674728331454972461094) (lf 7379454317793767399556)) (node (lf 24741897609229) (lf 113259361976396) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 1080969471202000960) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 7674611223571009454092) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3422724115) (lf 3252619) (lf 1153035865627951152) (lf 3422724115)) (node (lf 132504104607917) (lf 10201169944) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192781) (lf 950367282910494732) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107217) (lf 1062927584633257998) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1532059) (lf 107214597963822) (lf 1153049061915164752) (lf 1532059)) (node (lf 35737953558569) (lf 900812289283047464) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272277) (lf 1044951125180874820) (lf 15101272277) (lf 15101272277)) (node (lf 141303956283609) (lf 127555160834096) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 13221568645) (lf 3473695) (lf 828752495416639524) (lf 13221568645)) (node (lf 57727649128457) (lf 864777999537930270) (lf 57727649128457) (lf 57727649128457)) (node (lf 35738222010417) (lf 622638) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564549) (lf 8560172030501967134728) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217674763) (lf 3244369) (lf 8560118005998136262698) (lf 42334217674763)) (node (lf 97318390292645) (lf 6198817661073102192664) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311039013001) (lf 1080973869248512072) (lf 119311039013001) (lf 119311039013001)) (node (lf 16846266603) (lf 8707691942095406694412) (lf 16846266603) (lf 16846266603))) (node (node (lf 1253525) (lf 13087408174) (lf 8560145035292481929272) (lf 1253525)) (node (lf 11289920815357025861650) (lf 8264898036627138740254) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1080987069898670224) (lf 12348809272) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132506789224625) (lf 129752305074196) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10551960982613777399830) (lf 107214598144054) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115288719513) (lf 9150422822457658785832) (lf 106115288719513) (lf 106115288719513)) (node (lf 614427) (lf 1153002877594271752) (lf 614427) (lf 614427)) (node (lf 16846315707) (lf 114361557975096) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10134610055) (lf 3195179) (lf 8707800041680603316260) (lf 10134610055)) (node (lf 128105521160357) (lf 819749699845537836) (lf 128105521160357) (lf 128105521160357)) (node (lf 565315) (lf 9150449851752004452406) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 639588116927201292) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603750407) (lf 3473761) (lf 8781695107665167712298) (lf 25840603750407)) (node (lf 26941189349391) (lf 8264898033328603856920) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 14227767372) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957302051044) (lf 1153049057351761932) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 12282159251) (lf 1116999920173121560) (lf 1062953972912341052) (lf 12282159251)) (node (lf 16443187365) (lf 7379517371482252951582) (lf 16443187365) (lf 16443187365)) (node (lf 8117540287063797563540) (lf 1062965521677123622) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1675403390463279188) (lf 17181212708) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1400995) (lf 107215269232704) (lf 1400995) (lf 1400995)) (node (lf 1531963) (lf 11274911784) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 6125057697579801018376) (lf 6241820749) (lf 6241820749)) (node (lf 17249018049) (lf 129755123646526) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 17181818990) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 1008919579315667022) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 173726931304492) (lf 109962706092076) (lf 173726931304492) (lf 173726931304492)) (node (lf 876645) (lf 6789167505832317108232) (lf 876645) (lf 876645))) (node (node (lf 110510650499205) (lf 3244349) (lf 8560118003799113007142) (lf 110510650499205)) (node (lf 129204227498123) (lf 1116994971833925690) (lf 129204227498123) (lf 129204227498123)) (node (lf 98531217785703672605851654) (lf 109963645616186) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205353373736) (lf 7674584201973245181964) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 114908697059465) (lf 3342703) (lf 8560145030894435418160) (lf 114908697059465)) (node (lf 62125695672361) (lf 9150422813661565763608) (lf 62125695672361) (lf 62125695672361)) (node (lf 1071971074416656526) (lf 950336496316022792) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129856913489) (lf 6789149494732342476814) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 972861642219094152) (lf 1008913530189774888) (lf 1153052359242137662) (lf 972861642219094152)) (node (lf 105015777091735) (lf 1080950779504328734) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108004269683425430) (lf 1062965522885083192) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2039929) (lf 114360618450986) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1409359877) (lf 3326223) (lf 8781415881189735350308) (lf 1409359877)) (node (lf 57727649128487) (lf 16644595832) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691372703) (lf 1008908577555300398) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925283) (lf 8560117987306438590472) (lf 1925283) (lf 1925283))) (node (node (lf 2885804043) (lf 3342663) (lf 8781695105466144456742) (lf 2885804043)) (node (lf 59926403964941) (lf 1179724) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527523827993837576) (lf 113262583201856) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835670185) (lf 792710504258076684) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12013723795) (lf 3449251) (lf 8781713125362212110384) (lf 12013723795)) (node (lf 132503030800529) (lf 8265096191712208519192) (lf 132503030800529) (lf 132503030800529)) (node (lf 132505178595529) (lf 140751649472524) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074417) (lf 8707745986390446866446) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12550627475) (lf 109964249595950) (lf 1153051262549065832) (lf 12550627475)) (node (lf 66524279136297) (lf 1116985074618056744) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272265) (lf 1099008065611399276) (lf 15101272265) (lf 15101272265)) (node (lf 141303956185273) (lf 17181311024) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 855774093315112996) (lf 11074183301)) (node (lf 92919941079177) (lf 1116979578671136798) (lf 92919941079177) (lf 92919941079177)) (node (lf 1441187619047669808) (lf 1117015860944044078) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443580645) (lf 8707800026287440527368) (lf 16443580645) (lf 16443580645))) (node (node (lf 1207006484530044938) (lf 3539285) (lf 936842186350624810) (lf 1207006484530044938)) (node (lf 130303739125925) (lf 6862900447727854010392) (lf 130303739125925) (lf 130303739125925)) (node (lf 7969930299079227113608) (lf 113263120072776) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 882782497342455820) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295408773) (lf 123156242235488) (lf 8560172056890246201400) (lf 14295408773)) (node (lf 12550824083) (lf 6862963501421172195358) (lf 12550824083) (lf 12550824083)) (node (lf 1745107) (lf 15839420524) (lf 1745107) (lf 1745107)) (node (lf 9445818464107209818288) (lf 1153051256911921172) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 105014031999119) (lf 13087719478) (lf 105014031999119) (lf 105014031999119)) (node (lf 136901614297241) (lf 7822284270745919422504) (lf 136901614297241) (lf 136901614297241)) (node (lf 2056413) (lf 96766150443016) (lf 2056413) (lf 2056413)) (node (lf 17249001711) (lf 17181376568) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 13356032135) (lf 3326251) (lf 9003056033251550101540) (lf 13356032135)) (node (lf 128105521160329) (lf 11543904300) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663171) (lf 109963377180726) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 91268860657676) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365067) (lf 3162467) (lf 7231925414389403238448) (lf 87420906365067)) (node (lf 61026184060943) (lf 819738698689396760) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344237589254090412032012) (lf 16107044940) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307833233580) (lf 90169483231246) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 6715326495144419672198) (lf 878294296917508126) (lf 140750642249788) (lf 6715326495144419672198)) (node (lf 134152768077988) (lf 9150404802561591132190) (lf 134152768077988) (lf 134152768077988)) (node (lf 974937) (lf 950367285326413872) (lf 974937) (lf 974937)) (node (lf 16712114405) (lf 101166210285606) (lf 16712114405) (lf 16712114405))) (node (node (lf 10773348923201055662114) (lf 12886237248) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 33539064487963) (lf 9150539916047970631720) (lf 33539064487963) (lf 33539064487963)) (node (lf 794719) (lf 738665109706276872) (lf 794719) (lf 794719)) (node (lf 141303956250849) (lf 127556503011396) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 747687702123823140) (lf 1335429)) (node (lf 819747502366670982) (lf 1080980471888609364) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 35738356244527) (lf 123156845821996) (lf 35738356244527) (lf 35738356244527)) (node (lf 106994141370981130044981282) (lf 8560054936911655288840) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187435657) (lf 3375425) (lf 882796790993616934) (lf 110511187435657)) (node (lf 8633913990596238000266) (lf 1116998270368809024) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503843527) (lf 116560715481146) (lf 15503843527) (lf 15503843527)) (node (lf 136904835915977) (lf 6494001588452941152268) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 114910844559501) (lf 3457393) (lf 7674728336952530599984) (lf 114910844559501)) (node (lf 11216124826914795126824) (lf 9150449835259330035736) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 44535523156041) (lf 116007604027400) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722695729) (lf 8707628892800135020558) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 972878684850651272) (lf 11275624488) (lf 8707908145663846449220) (lf 972878684850651272)) (node (lf 105015642841255) (lf 113260301500446) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901717) (lf 116012436029500) (lf 8120901717) (lf 8120901717)) (node (lf 13872496543863466033208) (lf 134151828045866) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 2483134469) (lf 3375385) (lf 7010555471708161441828) (lf 2483134469)) (node (lf 31339370061861) (lf 900803498022076440) (lf 31339370061861) (lf 31339370061861)) (node (lf 12819325111) (lf 1008911876090232878) (lf 12819325111) (lf 12819325111)) (node (lf 1876069) (lf 1044909887320457224) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3457353) (lf 792726996932493354) (lf 13624254603)) (node (lf 33538393350157) (lf 13825605710) (lf 33538393350157) (lf 33538393350157)) (node (lf 128106595147973) (lf 8855446067257749012544) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150634525732254580904) (lf 8560081960708442816524) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46730922074117) (lf 3187075) (lf 8560226096787239862322) (lf 46730922074117)) (node (lf 1080961228892078224) (lf 123155503644696) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595473) (lf 140751649488910) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419347177) (lf 8781713106670514438158) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10335977612) (lf 1335342) (lf 10335977612) (lf 10335977612)) (node (lf 66524816023577) (lf 7822239234749645635624) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564270233) (lf 6789032397843495747592) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812360888) (lf 114361155321906) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1006706695) (lf 3326245) (lf 1071946878650122276) (lf 1006706695)) (node (lf 128104984289447) (lf 864783497096069160) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197744817) (lf 7084387493895012302902) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676933) (lf 1153049057083326472) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743115) (lf 3473751) (lf 140748897353770) (lf 95117487743115)) (node (lf 130304007577741) (lf 86871619387416) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443753096) (lf 8855446071655795523656) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 1071933684510588940) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080579607) (lf 1179683) (lf 8707800052675719594040) (lf 2080579607)) (node (lf 8929061901273685835922) (lf 837756396002197534) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1744981) (lf 116009483075620) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 101166076067876) (lf 16577896691) (lf 16577896691))) (node (node (lf 104464276177038) (lf 1008913531397734458) (lf 104464276177038) (lf 104464276177038)) (node (lf 12416524441) (lf 105564391079976) (lf 12416524441) (lf 12416524441)) (node (lf 1728667) (lf 104462731952136) (lf 1728667) (lf 1728667)) (node (lf 16577847487) (lf 15570108476) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 9740061028098481635332) (lf 3244337) (lf 1153052357497307172) (lf 9740061028098481635332)) (node (lf 8560118005452542083208) (lf 116557896908846) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 97926681115941660810297348) (lf 113261912113206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 9395732492) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124972175) (lf 3228009) (lf 7010591507102250238000) (lf 113810124972175)) (node (lf 34637770743823) (lf 954846689523777560) (lf 34637770743823) (lf 34637770743823)) (node (lf 1695823) (lf 9150593980134220103758) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666995246) (lf 101164599672846) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10330428896601853558792) (lf 837759151492251678) (lf 1062977062656868412) (lf 10330428896601853558792)) (node (lf 1499191) (lf 837756397210255390) (lf 1499191) (lf 1499191)) (node (lf 974871) (lf 1098994319367241776) (lf 974871) (lf 974871)) (node (lf 2023543) (lf 114360350015526) (lf 2023543) (lf 2023543))) (node (node (lf 11611218085) (lf 927851487487967304) (lf 11611218085) (lf 11611218085)) (node (lf 105015911276715) (lf 123156577386536) (lf 105015911276715) (lf 105015911276715)) (node (lf 12986944728738600517712) (lf 8781388844198808289288) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1157561459784024256) (lf 127557308317776) (lf 1157561459784024256) (lf 1157561459784024256))))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 8781397866791225835556) (lf 1335431)) (node (lf 1035927981061849222) (lf 15033172003) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738356146207) (lf 864791188308672558) (lf 35738356146207) (lf 35738356146207)) (node (lf 1876163) (lf 7231916385199915925512) (lf 1876163) (lf 1876163))) (node (node (lf 7379382255801213173892) (lf 3522881) (lf 1071947978161750054) (lf 7379382255801213173892)) (node (lf 33538393350187) (lf 1008916277358231624) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729796874311) (lf 136351925076026) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789388489) (lf 1153012773467504652) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7674638247921714299016) (lf 3195253) (lf 8560226095687728234544) (lf 7674638247921714299016)) (node (lf 106114751766697) (lf 109961363914776) (lf 106114751766697) (lf 106114751766697)) (node (lf 62127843434569) (lf 950356287794053132) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488242360368) (lf 8560090969007209201678) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3959676955) (lf 11544059948) (lf 8781713136357328388164) (lf 3959676955)) (node (lf 9076626847213796245654) (lf 131951999451166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288921) (lf 134154579509308) (lf 6510288921) (lf 6510288921)) (node (lf 141303956300009) (lf 11811651632) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 4630814725) (lf 3522841) (lf 8707655926492527198244) (lf 4630814725)) (node (lf 57728185999397) (lf 1116976280136253464) (lf 57728185999397) (lf 57728185999397)) (node (lf 1581121) (lf 1117002666804314158) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 7231979435594699227144) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476885643) (lf 3440975) (lf 8707655929791062081578) (lf 11476885643)) (node (lf 59927477723173) (lf 15033565280) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035269) (lf 131954281152576) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 828739301277106188) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268876947) (lf 89620399390744) (lf 1153051258925187122) (lf 10268876947)) (node (lf 1466419) (lf 6862945487022662680606) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 14161362986) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419347121) (lf 96766955749396) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 120956615032972) (lf 864791194952532022) (lf 120956615032972) (lf 120956615032972)) (node (lf 12953526455) (lf 7379535391378320605224) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 1152998479547695112) (lf 761931) (lf 761931)) (node (lf 9445854496202495295672) (lf 17181327410) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 9597689991) (lf 3260711) (lf 7674728330355460833316) (lf 9597689991)) (node (lf 101716705222821) (lf 1080956279210246184) (lf 101716705222821) (lf 101716705222821)) (node (lf 140750441922744) (lf 864791189114060854) (lf 140750441922744) (lf 140750441922744)) (node (lf 15369543845) (lf 78074720927756) (lf 15369543845) (lf 15369543845))) (node (node (lf 11611021453) (lf 3318163) (lf 1153029268155433002) (lf 11611021453)) (node (lf 1062946280693907596) (lf 7084306412609045069848) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15772278987) (lf 136352864600136) (lf 15772278987) (lf 15772278987)) (node (lf 110016382146554406048989228) (lf 1153029266142167052) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671562903) (lf 878288798956634136) (lf 1153049060304551992) (lf 10671562903)) (node (lf 12013838485) (lf 1116979577059917854) (lf 12013838485) (lf 12013838485)) (node (lf 102762974726248130400632852) (lf 950360687585460262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 114360215797796) (lf 2007157) (lf 2007157))) (node (node (lf 352291) (lf 12483584058) (lf 352291) (lf 352291)) (node (lf 136902151184553) (lf 927833887450169384) (lf 136902151184553) (lf 136902151184553)) (node (lf 1126020867216195738) (lf 129751499767816) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 140753999085758) (lf 2097212) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 9740205152083657170948) (lf 3277107) (lf 7010555472807673069606) (lf 9740205152083657170948)) (node (lf 32438747504683) (lf 837769595913191478) (lf 32438747504683) (lf 32438747504683)) (node (lf 954873085387358340) (lf 131953610063926) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66528037642313) (lf 129751768203276) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927820697673220230) (lf 3178861) (lf 1153022671488221232) (lf 927820697673220230)) (node (lf 1450033) (lf 7084369463003828371480) (lf 1450033) (lf 1450033)) (node (lf 100948774286038799349235726) (lf 9150593983432754987092) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194319) (lf 127552879132686) (lf 16175194319) (lf 16175194319))) (node (node (lf 10330573028832560988168) (lf 900827138461597726) (lf 140753326932028) (lf 10330573028832560988168)) (node (lf 34638307680295) (lf 8265006123018195828766) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023641) (lf 950367285460631602) (lf 2023641) (lf 2023641)) (node (lf 16712130803) (lf 134151559610406) (lf 16712130803) (lf 16712130803))) (node (node (lf 15369314469) (lf 1117002669690388552) (lf 15369314469) (lf 15369314469)) (node (lf 855786745484361882) (lf 11543101484) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401457315920) (lf 6567788562548890320904) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227907) (lf 17181573200) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 130857722298476) (lf 90119)) (node (lf 30239724216359) (lf 123158389325900) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738222026797) (lf 105564659515436) (lf 35738222026797) (lf 35738222026797)) (node (lf 140752589652176) (lf 8781397851398063046664) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 110511187370119) (lf 3277113) (lf 7010591501604692099110) (lf 110511187370119)) (node (lf 90068884532267569981440010) (lf 864793392700719162) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302198343) (lf 9150449853951027707962) (lf 5302198343) (lf 5302198343)) (node (lf 108807456308923179341512744) (lf 6493992581253686394892) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 97316511015053) (lf 3342701) (lf 1062946276330930224) (lf 97316511015053)) (node (lf 62125695688745) (lf 9150404799263056248856) (lf 62125695688745) (lf 62125695688745)) (node (lf 113813078204559) (lf 131956428636256) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946281) (lf 738668408241160206) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715094446217) (lf 13087522846) (lf 8560226103384309628990) (lf 101715094446217)) (node (lf 93696104730989123407757334) (lf 8855337962174994251806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023623) (lf 116010825252920) (lf 2023623) (lf 2023623)) (node (lf 2023655) (lf 11408998442) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597587) (lf 3162383) (lf 7674611236765148987428) (lf 1597587)) (node (lf 57727112241189) (lf 1117024662070427760) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691405495) (lf 900822184887795758) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892515) (lf 8560090965708674318344) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 3260741) (lf 8707745999584586399782) (lf 1138699)) (node (lf 59926403964965) (lf 123154966773836) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 12885524544) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803273) (lf 8560054939110678544396) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10134659219) (lf 3375481) (lf 8707908134668730171440) (lf 10134659219)) (node (lf 132503030833297) (lf 8855364980474223640600) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192777) (lf 950373879980359692) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107185) (lf 1071934784022216718) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671579283) (lf 107214866432046) (lf 8781713142954398154832) (lf 10671579283)) (node (lf 35737953558553) (lf 92364077383720) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564368585) (lf 1062965523690389572) (lf 14564368585) (lf 14564368585)) (node (lf 141303956283577) (lf 129754184122416) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 8560118002699601379364) (lf 10000375941)) (node (lf 57728185999369) (lf 900806796556959774) (lf 57728185999369) (lf 57728185999369)) (node (lf 11806208975238779568176) (lf 13825065006) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564517) (lf 8707745983091911983112) (lf 7852564517) (lf 7852564517))) (node (node (lf 1206988890263601156) (lf 3375445) (lf 8707691958588081111082) (lf 1206988890263601156)) (node (lf 97318390292621) (lf 6346391613663047041048) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035209) (lf 13422395464) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 8781478918390379118604) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295441557) (lf 107214598701110) (lf 8707718987882426777656) (lf 14295441557)) (node (lf 12550856883) (lf 8855193846986918133790) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609906933904) (lf 1728572) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419117745) (lf 7674638249566820237332) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10551960982613777399822) (lf 1008906383028650038) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 136902151184567) (lf 102265856147496) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608356753915930) (lf 90169080578056) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16846250171) (lf 127555697705016) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11208351879) (lf 3244331) (lf 8781587017975575740452) (lf 11208351879)) (node (lf 128104447385737) (lf 94567664287788) (lf 128104447385737) (lf 128104447385737)) (node (lf 581699) (lf 105565330604086) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 8707502790911056789516) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863667727) (lf 3490145) (lf 8781713122063677227050) (lf 43433863667727)) (node (lf 61026184060971) (lf 9150341748868272947224) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162573) (lf 1080987063388209228) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080994218402152620) (lf 8781713105571002810380) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10671546503) (lf 10939990040) (lf 936856480001851452) (lf 10671546503)) (node (lf 16443187349) (lf 819741998700740638) (lf 16443187349) (lf 16443187349)) (node (lf 9003002018649834406036) (lf 950357389721616432) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1675405039932047444) (lf 93469628776486) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 1466531) (lf 954870336271843392) (lf 1466531) (lf 1466531)) (node (lf 34638710399027) (lf 9150512894450206359592) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101305045) (lf 6272631650169745866760) (lf 15101305045) (lf 15101305045)) (node (lf 17248952545) (lf 134153170223166) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 17181868148) (lf 1106053)) (node (lf 100616656707719) (lf 13826023502) (lf 100616656707719) (lf 100616656707719)) (node (lf 173727132655660) (lf 11543347244) (lf 173727132655660) (lf 173727132655660)) (node (lf 876647) (lf 765686707470549000) (lf 876647) (lf 876647))) (node (node (lf 92919001325701) (lf 3277117) (lf 8707691956389057855526) (lf 92919001325701)) (node (lf 837764100167843978) (lf 12483428410) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893181639) (lf 1008908577555447866) (lf 13893181639) (lf 13893181639)) (node (lf 136905372803303) (lf 8560027917512914272268) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 114910844559503) (lf 3375473) (lf 8707718983484380266544) (lf 114910844559503)) (node (lf 62126769446957) (lf 102264782405656) (lf 62126769446957) (lf 62126769446957)) (node (lf 1071971074416623758) (lf 950350789967396872) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129856913457) (lf 747675607495917582) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 972878684850667668) (lf 1080971124227833896) (lf 8560226106682844512324) (lf 972878684850667668)) (node (lf 135802505339063) (lf 1116979577060163614) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 1071972722139840568) (lf 1777753) (lf 1777753)) (node (lf 66528306077753) (lf 127554758180906) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2483101701) (lf 3178773) (lf 1153014974101405732) (lf 2483101701)) (node (lf 31338833174537) (lf 711652313672171544) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575607) (lf 12482723886) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 1153022668803866632) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3375433) (lf 1153049059096592422) (lf 9597722763)) (node (lf 33538393350181) (lf 1008919575893114958) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135754527527676485877768) (lf 8265096213702441074752) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579048063176) (lf 7010555458514021908492) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7748434236364146507923) (lf 3473785) (lf 1153051258790969392) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 9150539907251877609496) (lf 132504104607889) (lf 132504104607889)) (node (lf 114912858284177) (lf 950356287928270862) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419363537) (lf 8707908115977032499214) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12550627467) (lf 13086851118) (lf 1153055660595642472) (lf 12550627467)) (node (lf 66524279136281) (lf 11274666024) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711950553) (lf 76974940848136) (lf 16711950553) (lf 16711950553)) (node (lf 141303956054201) (lf 101167015591986) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 13221666949) (lf 3227941) (lf 936838887815741476) (lf 13221666949)) (node (lf 128104447402149) (lf 10604380190) (lf 128104447402149) (lf 128104447402149)) (node (lf 1441187618913452080) (lf 15033172014) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638241477) (lf 1153035862943596552) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797121270128132100) (lf 3359063) (lf 1044928579018129450) (lf 9887797121270128132100)) (node (lf 130303739125901) (lf 7084261376612771282968) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560226109437932765320) (lf 8265096218100487585864) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 936825693676208140) (lf 16040943787) (lf 16040943787))) (node (node (lf 1745045) (lf 123158389719136) (lf 8707746009480191049784) (lf 1745045)) (node (lf 16308986035) (lf 7379472335485979164702) (lf 16308986035) (lf 16308986035)) (node (lf 1728707) (lf 2097235) (lf 1728707) (lf 1728707)) (node (lf 9445818464106941382832) (lf 91270471270436) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 87421510402190) (lf 900822190994817082) (lf 87421510402190) (lf 87421510402190)) (node (lf 12953526441) (lf 8265006128515753967656) (lf 12953526441) (lf 12953526441)) (node (lf 1810587) (lf 97865662087176) (lf 1810587) (lf 1810587)) (node (lf 17249001663) (lf 12751192124) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 7305658333200028598407) (lf 3391789) (lf 1153049058962374692) (lf 7305658333200028598407)) (node (lf 6789194545579406164104) (lf 100065222246446) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1613893) (lf 1008906378532192310) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 93467883945996) (lf 15638257863) (lf 15638257863))) (node (node (lf 113809185431691) (lf 3342691) (lf 7674647272159237783600) (lf 113809185431691)) (node (lf 34637770743847) (lf 837753097467314200) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827885064449117683724) (lf 16643981388) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131957302001836) (lf 93468018163726) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 1253401) (lf 107212987285534) (lf 1044949469739221052) (lf 1253401)) (node (lf 134152768077972) (lf 100066161770526) (lf 134152768077972) (lf 134152768077972)) (node (lf 729111) (lf 950373882396278832) (lf 729111) (lf 729111)) (node (lf 16712114389) (lf 11140562982) (lf 16712114389) (lf 16712114389))) (node (node (lf 88255274378863047984037892) (lf 13087801408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 67624059232307) (lf 116559507521576) (lf 67624059232307) (lf 67624059232307)) (node (lf 778319) (lf 7231862342004387381256) (lf 778319) (lf 778319)) (node (lf 141303956250817) (lf 129755526299716) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 7674593222366639472676) (lf 1597573)) (node (lf 1035927981128999074) (lf 14228676692) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 35738356244511) (lf 131952938975276) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892581) (lf 8707628889501600137224) (lf 1892581) (lf 1892581))) (node (node (lf 110512261177481) (lf 3440961) (lf 936839987327369254) (lf 110512261177481)) (node (lf 1053944578863022218) (lf 12886081600) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893165191) (lf 9150593969139103825978) (lf 13893165191) (lf 13893165191)) (node (lf 136904835915945) (lf 6789149493632830849036) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 114910844559497) (lf 3482023) (lf 8560172052492199690288) (lf 114910844559497)) (node (lf 11216124835161333678124) (lf 105563317338136) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53331750412365) (lf 950367282642059272) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722499121) (lf 1153014972625010702) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269787) (lf 13087604776) (lf 8781695121958818873412) (lf 1269787)) (node (lf 7010591510958326464662) (lf 116558836432926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385241) (lf 127557509644348) (lf 5973385241) (lf 5973385241)) (node (lf 13872496543862660726840) (lf 17181261866) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 4630618117) (lf 3408153) (lf 7231916400593078714404) (lf 4630618117)) (node (lf 26940786647049) (lf 83572548010008) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819325087) (lf 1080969471201902638) (lf 12819325087) (lf 12819325087)) (node (lf 7315726437) (lf 1062924286098374664) (lf 7315726437) (lf 7315726437))) (node (node (lf 10403045515) (lf 3391821) (lf 7231916403891613597738) (lf 10403045515)) (node (lf 59927477755949) (lf 14228258900) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912455614601) (lf 9150593972437638709312) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052579047833768) (lf 8707655913298387664908) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1243006692703223812) (lf 3219847) (lf 8707800049377184710706) (lf 1243006692703223812)) (node (lf 1080969475564863632) (lf 131951596797976) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132506252353737) (lf 116008409333780) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 1153052356020912142) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 120956615032972) (lf 1597486) (lf 120956615032972) (lf 120956615032972)) (node (lf 66524279021593) (lf 9150404808059149271080) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711884953) (lf 630578718649188360) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812229816) (lf 127555295051826) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 140748494700580) (lf 2617319431)) (node (lf 101716168335497) (lf 900812294115098664) (lf 101716168335497) (lf 101716168335497)) (node (lf 141300197695665) (lf 7822257256844736544822) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676901) (lf 8781713103371979554824) (lf 15906676901) (lf 15906676901))) (node (node (lf 11610988683) (lf 3490135) (lf 8707718980185845383210) (lf 11610988683)) (node (lf 130303739076749) (lf 756688303369289752) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 123158724870216) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 140746884087820) (lf 1941613) (lf 1941613))) (node (node (lf 3691192343) (lf 1335440) (lf 1153035866164822072) (lf 3691192343)) (node (lf 12416606373) (lf 864777994169073694) (lf 12416606373) (lf 12416606373)) (node (lf 64327135043605) (lf 1062965521542905892) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 11006345252) (lf 16443662515) (lf 16443662515))) (node (node (lf 855771350710796430) (lf 1080971125435793466) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16711622825) (lf 900812289551695912) (lf 16711622825) (lf 16711622825)) (node (lf 2056395) (lf 107761266884616) (lf 2056395) (lf 2056395)) (node (lf 140754267586798) (lf 15838576700) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 9740205152082650513412) (lf 3162419) (lf 765703200144965670) (lf 9740205152082650513412)) (node (lf 8560118009301034123400) (lf 123154966773806) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 97926681115943859833552900) (lf 9150539923744552026166) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 104463000387596) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124955787) (lf 3260777) (lf 8560118009296671146032) (lf 113810124955787)) (node (lf 61026049810447) (lf 1116976278525034520) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028331806735) (lf 123159127523406) (lf 61028331806735) (lf 61028331806735)) (node (lf 110620845065368920025317422) (lf 9529950222) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10330573011789929414664) (lf 878304192522305566) (lf 1071984262045827132) (lf 10330573011789929414664)) (node (lf 34638441930803) (lf 7822257243650597011486) (lf 34638441930803) (lf 34638441930803)) (node (lf 103367511432038938879508502) (lf 140751649767472) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121147447) (lf 127554489745446) (lf 8121147447) (lf 8121147447))) (node (node (lf 95119098552453) (lf 954873085252239432) (lf 95119098552453) (lf 95119098552453)) (node (lf 105015911211163) (lf 9150666016837537234984) (lf 105015911211163) (lf 105015911211163)) (node (lf 12986944728738600517712) (lf 1153011673687425032) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162371) (lf 129756331606096) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 1153012775078117412) (lf 1597575)) (node (lf 1384489) (lf 15033720928) (lf 1384489) (lf 1384489)) (node (lf 34638576148527) (lf 954863182198259758) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876131) (lf 7674638242969750470664) (lf 1876131) (lf 1876131))) (node (node (lf 7379454313395251101828) (lf 3547567) (lf 140748628918310) (lf 7379454313395251101828)) (node (lf 26941055131661) (lf 1080973871396290632) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259986953) (lf 7822320312737077985344) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388457) (lf 6494019602851450667020) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 936845489248256140) (lf 3228021) (lf 8707800048277673082928) (lf 936845489248256140)) (node (lf 97318390276241) (lf 927825091357147160) (lf 97318390276241) (lf 97318390276241)) (node (lf 62128917192783) (lf 950357387305697292) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312604388730732592) (lf 1153022669206519822) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1302683) (lf 11543273516) (lf 1153051260133146692) (lf 1302683)) (node (lf 9076653869361651826838) (lf 136350046027806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 17181597756) (lf 8120901705) (lf 8120901705)) (node (lf 141303956299961) (lf 104465416306736) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 9463472261) (lf 3359007) (lf 8781442902787499622436) (lf 9463472261)) (node (lf 57727112224777) (lf 10201727000) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738356260921) (lf 13422362670) (lf 35738356260921) (lf 35738356260921)) (node (lf 7852630117) (lf 8560145008904202862600) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624500363) (lf 3457359) (lf 1153018273038991402) (lf 13624500363)) (node (lf 59926403915789) (lf 1117024658647875696) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 136352327729216) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 7231952416195958210572) (lf 7315742763) (lf 7315742763))) (node (node (lf 1220755) (lf 107212585435160) (lf 1044936275599523896) (lf 1220755)) (node (lf 11289668611578869858322) (lf 7084306415907579953182) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1080987069898670280) (lf 14161412144) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057660081) (lf 9932603412) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14765162636) (lf 878307492667850806) (lf 14765162636) (lf 14765162636)) (node (lf 12416639145) (lf 837761894768394280) (lf 12416639145) (lf 12416639145)) (node (lf 1007709) (lf 6493893499862860808200) (lf 1007709) (lf 1007709)) (node (lf 2056435) (lf 12348522552) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 8560172045895129923620) (lf 10134560903)) (node (lf 97318121808009) (lf 1116985076229275688) (lf 97318121808009) (lf 97318121808009)) (node (lf 140750441922736) (lf 7600923349557583544374) (lf 140750441922736) (lf 140750441922736)) (node (lf 9003074085041038983332) (lf 6051171644292049518604) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11610988677) (lf 3375457) (lf 8560226092389193351210) (lf 11610988677)) (node (lf 1062944631225090188) (lf 7379454317788934766616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893197963) (lf 1008919572671742028) (lf 13893197963) (lf 13893197963)) (node (lf 13429720636300764741676) (lf 8707800028486463782924) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10268893319) (lf 819744752580083736) (lf 9003074058645175894072) (lf 10268893319)) (node (lf 16443138213) (lf 10603577374) (lf 16443138213) (lf 16443138213)) (node (lf 121510330671253) (lf 116009617293350) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528306159701) (lf 127554355527716) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 417827) (lf 12482797626) (lf 417827) (lf 417827)) (node (lf 136902151184537) (lf 1008898681950797864) (lf 136902151184537) (lf 136902151184537)) (node (lf 1810525) (lf 130851011411976) (lf 1810525) (lf 1810525)) (node (lf 137455464202430) (lf 107764890763326) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 84122371432583) (lf 3309875) (lf 7231916401692590342182) (lf 84122371432583)) (node (lf 90067113590792198824411146) (lf 900819990696493110) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1026930679425286276) (lf 136351656640566) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642281) (lf 130851279847436) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 927828394321764490) (lf 3195245) (lf 855780690384879664) (lf 927828394321764490)) (node (lf 26941189365801) (lf 7379517368183718068248) (lf 26941189365801) (lf 26941189365801)) (node (lf 100949364644900102929465358) (lf 123159530176596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 129751902421006) (lf 16040943823) (lf 16040943823))) (node (node (lf 10330573028832560971784) (lf 107212987531294) (lf 140753461166140) (lf 10330573028832560971784)) (node (lf 93694038668630720082395158) (lf 8855301933377975222302) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777815) (lf 950373882530496562) (lf 1777815) (lf 1777815)) (node (lf 2040055) (lf 17181229094) (lf 2040055) (lf 2040055))) (node (node (lf 15369347237) (lf 13423108168) (lf 15369347237) (lf 15369347237)) (node (lf 1126004372998078634) (lf 6863008545114027376684) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 141302345441489) (lf 6789149491433807593480) (lf 141302345441489) (lf 141302345441489)) (node (lf 3252619) (lf 129757942218856) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p33351 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17b40ce85f711be24ec0aa842325bd4c4621891baa5c34b8441f530f8b3a17b40ce92f503894c362828702a6171f043df8632a61315443df875aa60f192c35953058f8610dc3ef530381ea142a980c54d0acd4bfe7d48f8105e63da297ec64b0dcd4bee7e084451f3d4be6038817c8ac715342b152f791d2239a97ac3ff02f11a6e0aa92be814b124c2c640a38146003c052468f8d361a3a979c3a708994bc62b785f8a5df1da43b68632a5db0c2422652eb8b5e1f8c96152e9868e0ff2973c34708014b9637c86fb0c654b8e2db818ea5c324ec46f52df907e0712216c42d02d2074296ec5b7256147e60b391f8835306a407681cea5b717a40dc52d9906a4b340bc52d7a37a112496ac8e711d2226a969c5b30d4e1eea968c15b02be00a23f8c5af0fe14b3e3c18169068e0f0c1cd52cd826206e2965c0ed01b200a2964c14503714b1e0a381b8828710cc0b491c68277050c09d8028a58b05a48dd52c38bd21812960c48f09a54afe2f88417033a07123f8c5e90fe2181295ec4b11193232449c88b0a57747748de52b9919224e441b52b78f861dfc3f2842b0fb14ad60ae818e8d1f1dfc34786330f824ace37c87d6a56305840c7484791d2211a957c8e711d224c2956c83f12762252955c1610f120e6a0f7c03d03dd4aa62d385eb0ac94a9e1da85a302f94a960599212a54701dc42bc857126a2042950c6770cea163294fc7c30f121f628f2c1e30cee479294ec931107723a441d529b90ee212a94cc64b0d614a5e32686b083e7076419f800503e54a5636480b3059e0a52923d247109949963389264a52702f42ee52918b661632947c6c905214a3639c864b0ce20954358528b8efe1ee293fc6c105ee02b414148658ce20954924460b80b60bc40ec88650412182c30781ed24fe4a22432c1d910ae216449a8937109621940f6860d2511223e485888ea51302b41788282a50f1cc422a833885030dec14052858f064a0e2d986ad0f7147b60f3839506aa47b4311801904394a0605c8292a4ff218c42548a991ba22a293ec1d903e549ee3328688a4f30b1c059828e85030bbc1f4828104fe183c003820ca4ef1afc36f5275858e0a52929c70724a549ce2498028819f02ac067527188ca155c23a526f83b2191c0f6526d8152031a204c4410811213e4278925111a1022935c7050dc949a62d3858ca3cb01b410d47bd809e47923dac7b50afa1ef247ac92511e9499e36186e6835f06bc0d68028a4cb019c10e52639276249a930c88b08111fde3fb800ca4bf019c1498621043949760ed8379068121c642b893510e20c4a3fdc7fb0019496e0e680fa920324944805259923a24dc4794319a47a0c6243bc93510ed20f60be880f901e20f292bc7650272201c491525590f6249443352538d7a198436d861511fa24d447652518066031a241c4690905493e33586b0a49b229c490c90b1241492e917840a91ff491c47f524980ce086240fc81f248f24dc4395245842a085c00c8621052d241e22284089017202c483485b926a215a3ffc7ff10b5490e92086bf10da23be30a880b11dd490635f8280a47f1b1436385dca47b215c49a8870a47718cc01482130c6600a43c5816b073d48e64388314a46f216491ac93710c948a612481e12466080c30b8619245148ce007801104321884149523190ee24d448d487d8d920a4a401c80310f948be431888aa45b218c40e522b88d2014432e847e906711a4028865d0901201e403883290c724d443148798d921ba226ac859126e21e2004c1df04620de426a8009068548a610c80190525489e8f081bc920b2414411c8dd104548962d392238bd6159a3fcc7f910c548864109215924a22923fcc7f92429487e05582ad019d48760f080510cba080a90dc9012433249442752178da602fc14a5215903a033a909c6cf05251bbe2f385a50c051bae37586190ddd483e0ee805b05e20822080c93b107d03fe07f801902012a6e54d920f0a4614545584a9ba41e2a7c28c8a9a95b30ecc1d483b515b148461d683b715f946ce8d991aea41f2a94554851d1531483602b8665041146ce8d887072365482e05f85dca4131d5c3268772a40f0f3c230520581721b2414b5203889a24ac4968896a4030c9c06e811ea3ef47dc5a08b890cfe2e1a8ffc57302f547f649788b5922e22d28fdc5ad0a72180a8fcc0f123e147de8fb8b490cfa2d1a8fbc6810d062e6a35cc7410d6f1ae430b86b6a3eb1d1c19c51f3845a08846f851f1833e073a260c4c1096a16328f7c6cf0e0547b61fa83550c520a5a8f5c6d1052547a620287c78f8e1f1431951cba396075c8f3c1a900511356332820a899f13542bd84cea3cb11a42b0865909051b36234865d029e120a365c6cd0d9617728f1c5b5032147860d081a30051477e2da8192a3bb2384346c93911911a2e346860b0d15476e0d480c0a3b3136427651d789be1442460c1e103c609d2406c80d11814756247850ea3a71f0c3ed51d19bf638641188e20a39f1b3c14b43ff907e24ec41a4195851e0a4c0d286d10da617720c5c1950afe062a1fec3ff0bb60ff28e6c6610d821bda8e5c163034e075a8e4c64d0d5d471e0d581d0a38b1194293852508e5470e2d183af0f29470620d91b8a37f0f540c851bd8bda16442f085f8a377067c0e851b982b207128dbc0b1016a17728dac1d903dd) (ReplayFast.packedGroup 6 0x1b32496c52d270121f6185887c83df19240f7492b87ea47b2492c1e5248924760f2925e922f0794947490d83ca49d2485c1db251124261d9921091f708ac8f948ed84664832474c1dd248123760f29232838f17c40e345fd8bda17f21a1c1df06850d060ef8340868b077c1a2433f83be0cfa104c1db041108360ed820c85070774141427f83ba09fa142c1dd05090a1e0ee828688e71194239447588ca11d223bc46508ed07b60ec81ec89fb17bc27e455d8a9615722acc54b0ab117ee2f685fa839717c40e541c38be2070a0e4c5f1039114062f7850089f717bc27d44ff8bde13fa0f8c1d903e107ae0ec81ea915b23a445647fd924a1ff240ac92510291fee49b87fa91b724dc48e48a3926e228a426c937109922e648b88b891a324b446848b7925a24aa449c939116d21be49c886e8b8f24ec2e3488992762222246c89309192366449890c91af224c47d48ab912622aa415c8dd1055206646e8818910f242c4434831921620c230ac9350c291fde49a87f691ab24d44844827926a209a30ac8ed0c29171e46d85c68aef23542bb48d391b215da468c8d30aed22b646b8576901323442bb448d915a1232006c80900192006400800c8ffb1ff400653f58cca082e0ed820a8beb17b42fa53f382b207162f881c4a7e316742fbc5ed0bed4fbe0cf815d03a1470e3bb91c2a38317c48e053ad8b6a4eb296ec3cd25b94aa62a692a8a4cb078c932527f83ba49fa940c1e525014a161e59284a493078c92452a583ca4a92902c1e5240947ae0f291eaa39f07948e7447b88d211ea240c46909011d6e2a8875a825f154c097420383c2080a10dc1e3043508760f1821c851f0794147421983c6086210bc1e3042d08560f182148ad315342b445658a9a1592270c46d09c111f6234847c88ff11a423f429783ca0a5a148c1e505210a560f2829485270794149435583ce0d529b2c43326c94c263c29308a52b079494a486583c6219290bc1e5242d48a61629228a7db036406993eb805204ec0ad818ca7d317a429e87e70c0d4f9e2d986a70f714f9609881b6a7730c1c9dc50fb860e1bcc87d45678b5217ac2a6814f0acd4f8e01493e182c647c22b3c76f0acd20f62ce91bd107a23aa9efc1a900514f7621c92c4a7b700fc04d53d98c9a1dcc31186b0a7af055c1c353d58bd603640a681b6a7a717ac0dc81bb029a05049c853d18d6e45729c8c0d30051240625c858c914b240445248b38e3a4e4445953cf8aae12a29e6c6510d654f2e3db87bb0ed21a3a9e4c8c909514f1e07680f100514ebe2d183b700e61a0c9d753c582ba4cc22fcc5ed0bf14f0e29d8095031a1624269529d8b460edc039868302fa4a743cb53c187824d729dfc5f102aa07129dec5270e394eee0989300907f15bc41f53b9840e41ea9dbc897276b24b445953b3a63e05d29d8c5a102f94ebe9cc817ca75b057404a818c90f7249443d53aba55e1e5a9d4c6fd0fae1f6c9d3c78908754c0e247852f26054e961d693a38eee1e5a9d0c2071ed14c9e37e80f50fae161c993539f89b2145c2cd85ed0d0611c424384a909fa22ec457455b8a96156a9cec5b10c094d4e2f89352a73717442c6483f8be2113444a8897127624b441f892b038a4e662ba8796a72f11c48cd5395890e12ba9c9c71f12564e464968912a71f20fc49d89270f2d4e361d2831108994e2e0f0836ca7131dfc3db532586da4c941b74805801a237440252ab886a4aaa909c1e524254e1e0aa8178a70b08847cd53838a9604c42ae51b98be210948dc5381891e4c4a9bfc589031937d67298df5044e381a45dc93b117539060398e4090fb0c44535417f83ca21f20bac17f0ade05d29bec7b326121a3a9bdd34511294de641c8896889f23ac44e844e922b245c48a53778afe162c3db52ab868e4aaa9bac77f0fb14dce7f484411fb94dc6103907c91030e1c440893b112a11329b7c15d039e064c0c780ed26dd4746840824723a14dbe09e934ca6db2274226536b840e0e1a9b4c52d23a94d9e0ab8385046605f2955c3c125554ab620b815508924ab495f5319a69e1e520a8c15126314d960b493638356075a9b0c67d095d4b9e3e181a525cd4ce626b85dca53f15342f593388733109c3f5929e872f0e5c2c58398a6bf1fa422e535d828e05842d5818ea6b717342e78400a6b310d494f53578b624c8a9aac1a503714c8e0b083c126454d4e0e29351a55a1132999c7f326654d3e3468928a69b022403f8028a44b1534912534b8bd24c443f5857f0c094d262a584710ab14d1e01f80e0a68b24ec44052c78bd64b1a9a1c3670371498e9318880919f24ec4678576a6831e143c38632a67f4c44218858b0fb14cf690e8372a6774b5422652238a9a488a99cc1470b56159a99bc75d0f29180629b85ad0c01227e0d292c8913b227c44e48bf922e22fa99ac3d103154cce29e8606a66310dc8e3532f8b3e19f43cb532d884e1162216c19f085917d62cc85270be94cae33886b2a65346dc01453278a6a143a992c14b04054c8e0a2818ea643162c978c429238d239e44a889b127623a441f88e725e20712424c89f1091220e4968882a63f238c41cc92d10714c763c0877d0c654c6e2f49300a63305040145317912a226c49d88e9107e239c0e285c10bf14c562d792c2923f1d8c4468925123d4c4e37e8508a61f055c210930ea5bf)) (q (ReplayFast.packedGroup 6 0x16943024a3b9476149451b555389fe55462de85f6aa9f1f6c3ee8787261555362f185f6aa9710c48f340f98bc614942fb40f781f203dc01455498c4a18ac38155478c321c0aaa2c5eb0ac54e0601693bf0392170c0cd819900aa234409c846727014eee45b88392775077e0ed81df070953a6a7488e0aa8717ac9aa5541906204e2a9fc5a302f154f60d281baa777168c8e193bb02f14cde2e685cf08054bd63bb85a32896067442192f5116e04c499b553b8a761aac26955398b4e134aa9bc2930d9e1b243a655358fd254ce218845eaa63011c0258564a81717ac0a6940aa7a7067c0dd51e7aa2a479a9e3d1e127a5479e9e381d5aa2a07540e9816723cd54be9a087dc837f022c0408028836b06d42e781beaa5b02bc07e52cb833e47e4a8a81d3259606d2a95c52d0dfa1d3aa94c59d0bf1549e343952591ae2152a91cf991f3a0fac7c055218356074aa8fc57f0b1213429f9d4b527e5547624b80f30a1553e604b94f8aa37238c2fc539181b24e42a4cd49908e554661028386aa2f14ec09153c3834e4f0aa8ac1632375544e0cf81b8aa23198c02c950f8d0e543603b950b903223e2a84c5050a89541e26c84fea813059ca0455058a66181a456c8ad0f2d540e06e82e0a5eb056497a93f2aa031f043ef54ff851e53caa7ed219104153ee16c920505c153e6355853b099d53cea7994fb29f242d415d8e9ea9f70a6c15882af1d4553e615182a51d5953cea7990331d0e0aa481054f3a9e63a1415a9024a9ef0a6c15982af21a153d615182a7220d53ce14f829d1d1553c6093816c965b166c59654ef82aa4bd49df54ed809e120aa75c15902ae2b4a596c5950b462cb267ec66f0cda1632597cb2f0b3a33f2a74c89309e1539e15182af217d53960ab8178a9c711c42ad54e18f2a4abe95785f6a9bf168c45b88390f2e15d40bc54dd80220a4aa6dc5310c0d5366167817ea9af0c7417054d5851618caa69c5ad0c0948d691a8872a9a3123c29684d2a99f106c0ac94cd92721122a65c1a5294511e623c814d2551532697094b6a98f20e4a62c8e32379530e2d986a709955306338821ca97f02e4014491d81722472a5ec0b305254f6e03093daa97711b42ee54b98cb61dcaa5bc5e10bed52d697091bca9671a8c3da54b1878e1f643ee94a70f761f043df866b0c9a18caa57d30b0fad52b60ce88df02024fcaa55c6d3017e0a4a352c6190525123634c86a50c650036246800ca9531b0c31954a78fca4e22a52c39706da48a41fe54a38f861002a50d22108e5527e35687baa93b238c41c88df268a055c0bc817d026201c41b78277067a08141c2549b8406003c10c549991562152a4bc6a90f69525638086ff0c65524e32a847ea9231bcc38d48ad915a24c2a47c8491265523697b85f8a9170f540c5548982be027aa27c5ab028e513ca00c1470b565002a27c5eb289e1592a43c7c30fbd52162478508a90702140af818ca90322dc9da8790a8ff02540c5547d88e23f0aa3dc77d0eb551e62be858b031951de025847ca8eb162c0c75473890e13eaa38c5e10b2214842389410a8df03cc014546d8f1e3f22a35c683274951a68f081b8a8cf16dc1ec91f2a8cb1f843bf87baa3e71dfc8f954638126062aa30c15d035247e409d545f8efe1f5aa2ec6a30c65516e2389190a8b3197424154579fea3dd41138f5ca8ab0dac9048372a8a722fc47254518a2e13eaa27c04b037d511e0a29446a89b0d2c984544b884206749f953eb82be4faaa24c48f0a89511e1ec818aa88b01841385443916a211295ec4710bca4af42ad5319a6321572a20c04b08fd4f96449868d09e6156c06193e4a87f02bc070543d91c64ed4258543b8bd206eaa1cc4110fb950de29b85e90b5a180aa1ac88f10011e2e108878b0cf150ce3c484390fbd4cde99b9300a8631ab4351847ea85f10dca15542d8ede0f5c3db542b8f861f62a14c7d90fae104437881c909fe509e45f8844814b019405253838eba4e0aa12c5750f29508e8db80e0a807188c3b948c9896223242ac416582ca500aa10c0b92425507e9a087d6a7771d749dd53a3875e4e8aa0ec48f0a15506e0ab83af02f9506624384fca82f011423e47ed8b5e1fb430454158bd247ea908c16b242147768ee8558a827156c34688e10bf122e6238855b09d622e446553e3a3f2042406980d927c550462ad868d281f23842fb53c98bca11c49e4855a901b203448c540d829e1dcaa05c0d9037d489e2f49226a813058c01454078b3a17f2a02c57f23e1500e1a4812ea80317ac2b2930127ff196423f53fd887207429a7d34f0ab14fee2d792478bd2180a18dd1b5248e0c6a9fcc4d909f94fde31e91b4a79717dc8ee855ca787058c09752438ce608722e3d2430ad10fbe1f785c6a753127c46753678c9e11fa3c8d3670f214c9e33e84b0a5bf22dc96f932708de1d742b453818fee20ba9b3c57109514c9e33e8798a62f040446f85fca5bf4ed445b867d095215c43cb44fb89b213ea947c35d049e0e72944c67b0f3149d61a38396a4bf193c23d524583fa07ec2415243a4560dca3fdc02d026601dc3fd8812a48301040228564a467018c2c6521182ca00a2906c3ab26cd47ce3f093caa3db0774921493ba64e4ea249cc5ed262d239e2f688e685030774140419583ca065249bc5b5278524d62ce92de8d1f1f8434746cd8092) (q (ReplayFast.packedGroup 6 0x338626c8ce0937f153c23585b70efe16324d4c3232cdd26964d289a9083e26fa4d2c41508262692220d2fb087e11047cd566f81ba0b72b36c11f0232025c29f564388d211ac312861d0b4e590a326c4692af2005c31786250c3a05140da818b28fe518cac98111040611841b9864d07021dcaa81c3232a0559ae4d08a0b0db228aab34c6250c3a1ad46fd86b0accf030c0da55458b525512b32c1a50856528ab31c3d108b159860a292dcaaf317acabc565f88d211ac312861d0b5a14e4b21c4cb099a025c3584df5ac8637d4119823f20390e061ef877f0fca0e02b2ec4692af1596e04c9652acb305140da5657a342447438591a2acab097c10156439ca642b4112906a9bf714ecb2448fb9bf6590c47d9019046e380ab29c46908d616d4268565186461182b27c3cf06561182b26c1e913760af4ab643f787ee1772b25c54f08d658ee3c4963a9407144ca6189f59406145c29089f49407280c28d89f2aaf316acabc54e98bc6145c26c94e9296d5926234846b012a16d426656478a6a11b42359312ac8b14ec04d56439bf6388481d82252101530e234846b298559061309324ac7f0984b05563d8b6e153c23587832c7705842c654c9a9920712b1cc169073d58de16486e893cf4adc217835493cb279423889e6921b02cc4865635876a54fab19c0ef09be142aa2ec7e128bd4296ac886e50d8a1f5a721d115214a08ac1108e432bf641729cec5e70ac91a5e34b945c94d317a49ce4a6394d2039c53156318b461ddc0ab93a3075e249c9a283848c9b19343d186b4ac5f003c00c80e0ac5b012cb15c655090558a600780110205589e4da89b70c65526e33882490ca2526ab12c35d0801588e147829100225842b10c13f0051587e0f381e50809536605994d8ac3b1d6c31948ed83b623b2b0dc125005a495e3a99256a7b704449ed561980c2026ab0bc6210525585649c844cac270124ab256118c32080ab07d5f703e15836059828eac171944b04c0490405113e22791bcac0f19c410b56058ea60d12b01c0352bdd580600c8292abff19c41c58216abfb06749df55fb8ca2099caf6c0430405096e12d95ecabf301dcafbc81910a5565614f9594abeb19c4af9c735253157c601a80a92bdf574493e55ed8ce257ae030821aa5370cfc94d927cabd300d493e522f87d60a14917840cabcf19cc10b55e581ba06eaaf1c0670429578635e86dca39b13dc8e655df86d60b2c0de55cf8066573aaeec0610431576e0308214abb30184aebc6710431575602a807687df126c29f43ed87da0fba64fc599193d574e3a98762aba3214cae7c823018d573602b95b4ab97094c03095c98ce608621bbc3f106ee0d02ae3c2f5015a0a0aae2c0570415570e3608282aa4f18f438786612a4e07b2ae0c70f2b7f198434355bd80b60becada55bb80c200a2adcc7ff041156de1e08192ab6b199c10455b38e0a5642ad8c0b9239d52de2c894b6ab5f1a1c91ac8d710c10c4e05682e5246a0c4aad6c1452b2556ae3399248ab5300d40f555a78172019c08155a58cfe0c1c1d690f6870316dc3dd437f870215d41bf55a38b6616dc0505221830253c22b0c36d0ac20daa064c03708e6488406455a1805e46d2acfc657059a1bb2acec6c905924a02acdc6432b32486c36e559581565652986c6c30ce61c949865599806a46d2acbc4bf2455565636082e7062a48d691a8282a47b016c91e481f862a207c065523d8cca0ba418a923d0411564e06e81b499c3121c28d84fc9997332c662851b19c1563eac78ceb0a4a148c66b4cc18a4a3302661c5190a3a330a660c51f0a4e3302665c5170a42332aac8c6c30dc9563e2928527198d563602f81812ae9562e32586530f6504a62cc851b0bed02de09480b700514f562cc85fca4a718dc92941b7828e17ac2d58565260219649ea81b701a611fc04a93eb031956267569033057e441aac3c291052e02cc17055858d461ee292ec75324b9560e022864f098611faac0c6c90cae0b34374557fa00e3ea438a9000aafb286450d89c9131a26c433f83ad040e4232abdc35506e155e60a38564aaef55dc8239019045e37c2abbd577044608ec70155779c5a08948465557922a2392867c32f08bd37ee6fd8239045a09146f24dfbaaae08fc1138dfaa17742ec8679108aaaf555c6f450cfa0820aec75d50bba176415c1588ed6a1770abc15a8e92a10b4214867905105364412842d085053a0abc8145085a0760a8c85d4e279bb63ddc1128f5e9bfb389c11f82271bf9389e84282251c4d55d602080a0aabf557c8178eab05764352aafd55f05520a8c749555faabe415aab9c3732ae304ac1aa556f9d020aec7b249bbaade26ec75182a71d1526ee15689baaadf3b4c82982a521a155b6ab682a9057640aaab6cea905463a42ab5c107022a142aab4c787042d559e3909298931319ec00f801708d2263c4c9809b09a219f44c450599f9e0a8c7c4504daace55a482c82b7209955a615782b322c9559e81a910f057a43faab2c6570405558e1e7831d08b52836506956113f614944f955618a4e14845044a0d943227e428e8a0ca79716449e554c98b2253229d5c3ad2755557e76b82a521a9557673782a31cd5556e8278ecf0562440a4ddc2bf204926e64dc89bb25c94abe9578796aab31b3c1485557846640429d5c59b0cfe4eac2fc55558bce) (ReplayFast.packedGroup 6 0x1dac3b8893f127a1fa43c492e50fb926e621796d711be04041de95371372148454495fd084629ca4dcd6770656028c3f487890fba1ccc8ab8f4902e6393a4d1c6e10c651dd6a22809c88b7116c2f1970f146229f449a8a6e88b717ac2a681a50fd210ac3e191d32dde177437c86fd09c1071658185a7244a4aa4b3787710ed6116c0e241658342059222dc3bd085e116a0e2cb03255248943b587710b4e59bc2f5854d0bc6166c2fc88e3116e237c080875d183e1fa463483a30f2a1dd42ba89a315f6257c0ce92e5287207124d1c7e918ae1f744dc92e52bfa108c4d14c6988b6315c518445b8fd259e422d8325243a0dac0f392e50f0a1f7262bc4112bfa29f260fc1a50856532c1ad87e908561f0cb8396ef23a6100c192921296072c0c5ffd5df16dd2c0e5ff97132e22577c2f18c6918ae2c0c2908935183d5c4e5ff9713077a51dc3f48ff32e2f11c46365713ae260cbcb8ac7e908c15c4e9af8a84ae234d540da85cd0fd210ac3ed845f266e0c94952570f8a4229fa5ffcbff2bbf0ef49afc42f26bd2006aa08800aa6f0ef421395df077a109ca9b55df834a0d1c9ad95df07f954de0d2834726b60ff41b581bd016601240704bff97fe2a123a6c69d0e9a13743764bff96de2c242f1859b0bf2237c08081b501a6564c29d832f0fd2117c7d68fdd082210acafe8bff2a6e0a747cb570d879e1162b85c42b28555c26b3c8bb8ae0f1fa4215845aae0b0574988535da8c24eb2965d35d259632f2b81c14f0bd6544a965d2cb029628ac514954b15815c060cf970123754b2e5158a29158210c4965570183a602bc09356ff81ea074a9aed35d197951262689449099d5b662f185212db15bf604a9335828a4cd2b7dc789085e05841e281b50316063c129c5b504a55be632a94ecadef123cb1956f5891e5a9a129c03f08b20e7c088825300c2027ab79c1452de54776290847123ba17dab79c5ab289e4b1cb4e91e0ade31434288848f0a915bbe3e1920b08054c0698085a70b8d5bae030821ca6bb341c5ce96eb166e4d74b7756df8d0612c29aec3c526ba34046838145264606d40c585b519b651dc29084712dbe3faab77c5e318fa166c2fc88df0202512c64d96ed885606943e18403028a0f440da947508b202cca4382c724255bae68396d711be04049a296eb18fa4b9c64d95fd08463142b75c1550eee0ebca258c9b0856532c19e8383084a3142b74d22b0ad15b9e0da96e5ad3a4fb2b71c1e106d55b862908a9eadbf044c2a456dd8b4605f43cb80710cf609da1f9c27d07e55b6e04184d2adb3129427956d78bc654a2b6ad31f2a515b4e038813125795b460a3940124820632b67c30914f55b361888a60a8d35ae4a3455e5834a57929f2c5230cfa4f942b893c8a8ef51dc8b2847cad9719f433f8a56ad931bcc960880d0e354b063799506a5130ed42d192a702f201c4098836b06e60e543ae928904e914ae2d6852b258120fe0ce8417107e5b0a9c9d3930f2d5b1e188830f17414dee9bd8382ad0b07d40ab8777116e220cb4291c3070604c43ae833d06e15b1620392acad87067420b935287ff105c0aa95fd07fe4a9ab60c6d919354bee2f485a525f55afe2d183b50f2d5af60f29227016600a2349c6930d3e4c2ab5dd03d29ea42f2b4dc1452d355ae606f9165829606d278acf251e160a8c78a51338346035c0dd5131877e435e0fa826ea183430486b913307d64592860d13121a20f9c860513187e20fa489856b788d6153c2c640db8db21c6a06ac0d501b600a2b5ad24504f14fae2bf93eaad6745448b084e91d915ac61a696b0a31f15e42c2818c9c87463c12d8e42ad63056c09754758afa51d2b57c15f00dd5ab6238868323355aae0f381e307395aa62ed81baa6ff15ec9bf5669812a59a4b2956a789a61334b52c64f09055a8e02e803f013d25ce0d181a1028a0f540c5803f12e544e6871913907d645caadbc1a103ce0d5431791e08f3316d4abc8147097e063203ec5250a322aba03dc07b000201f23c9c1612b6d15b63c9856d0f314af6291867d25794d3e2f285950cfa11c49a78798ad430f54a31497381c207d43abc37306d61d5c1aa497192e225cc014569f882e106c53e4985930a261c014569d82be021c0c6569b8132522ab4cc14724455a5e0a283d5031d5a562f581a52d27053c0dc541d8a5e5072223c407061e111ab48c5ad0a56180a9f2c5e5265e11c49f28928ad1b17a4b46568fa6024e743ae846f0f3247f4254568d8b4a053c980568b880e111ab44c5330c0615ec2bf850b0bb2073ab43c5e529c5049e0b3812700515a160ab87770b4622dc41c8883274605ec1c3867b00e208140fa8272aa4f08e4a93559b857e566a91ec22d24794eae3bb93aaa57b164c95e53c98b264f22b1bc6c92c6d332e6608ccaaad31e24ab44cc38a3e330a9e5c5e12795567e364959ea9eb0a6ca7a4b2f965a2cba9d1c5a32745506e2d1941aa85b16a4a1655058bd254129edc25327b5559e3359566a443017c910568381720a3a973c43525cd4ff60b493fc83df07640f7527983ca49e2b40c2c9122d59fe0ae92f0a73b16949ce567d869e4c22b3dc5f50a4e239448a871eacf30cacb3bc7e908b51e163c3878526164b943ed52698a9a49a2b3ac37306d61d5c3b956738356073ab38c15d032606a49a6566f88d217ac97dc14f0ac9)))) (q (q (ReplayFast.packedGroup 6 0x457c9ec9158ae1f02bc07d53198bca137463d8777075e5b740989318a3171c1419186eb182a313c36c918b084a108c63d935919315b7638295930dd65b7460a44ed98d213b2b85c215042e01ac9505709a82a502c0a7939d8b4a4c6c9ff939cae0f0454b77c14f0369490625f924108fd06c60d885dc89db053c276523b817e0a5a49ec2af20e516f60f081e505b113b62f5935509d90d460f38351247513b627683bd079e2cd464c893d18f513ce36c900a89df13bc2de84f289db10f40e0800d166a5bbc2768abca91f470ca47944a89db564c0da8c150db2483408884dd09da31eab77c7050dd6564c55e56e983ea0b62b6ec6d91f9159e62be857f0739472613c826f0ce24722b3bc42b08b14d9e25e936685ff19fc3cb82ff1261535e0fa94d6abbf06943e18402aaf744cc14b55658d921b92a9bc64b0d5e54ae31086e4a94b1fcc1928460a65b109c9968347294954662be857f07355276039817aa8df2d0416b957aa88b017404d520da41a3f22a1cc2d70dd5507e30c86290ee54be622887d8a553196c1689608a48b10bc3f5845ca41b3d140b98ddca2af1fac23050cfacea51541b582710c360e541aa50c985a61baa6a7cd4f05b53d2613896eb04f1353e30c9586999f1964025848294672d045194c698fd6555262bc5eb06ca290260fc7890fb9300e16a86ea97ff485c05985dd16e71f0414a4b418c3618a437244ed875e3f2226ec42f08b107162ca859f199d070eb55934c801b003409892cb038a13b454481c3158a28fa0e1d2cb001a071427684dd02622a240e144dd82622a242cd81590eee053c19781310fd2433c230841107460f3c574896912ce2cc457c820728e20e1c58e888509ba4bdc5958ac78a2e5532544c1592dae0ebc98f953e89db2cd4965800d038a0ebc27687e90856532c1ac8c4f084a4522276c1c5001a04c41d781592a7e20d4080944b1931071600692cb038a13b45448b08958b1fa421590ce9513577c9654a7581660382537c513024503be077946e89db166c09896d711c620e49c383a3076e13b4537842b2e111d46144840289db166c09896d711c620e49c388df020213b43a884112bfa31623a8c3b707465c22276d6d70b3604c44718839270e0e8c9af41c5966a4b2c0e287e914de10ac8678a80838b13b454083bd038913b619789b918f50bfe41d9386801b00345cc82ff001a4b2c276875094e314d428644ed8fd210ac27690cf0dfa03fc53b84251e56039c5574a478bd6290691296e89467194c3b94751966a32643a8893d88420ebc2d181590eee512c42188b71072220c9d1817d070e08cc5fa475188420ebc0ac877706560f3ca258843116e20e444195192db9137637e84dc8e9b435485f82af205d1a7624b851088cf4d6c9aa43858bd6177217fc00d05fe2c1496583bd127a0cbc51c42ff801a4b2c63d83bd05fe0cbc49e42ff877a54dc0e2c1c5076e0ef4217967917e9071621787e90f1224f48a487dd22860c94aac8727219245841f482ab180500360e292cb001a0bfc1c28ad488bf186c1aa43858b36178c3f48385065e564c22f8461036a10ac1e780d3051e2a2429085f711c622dc9d1868316950e162cd83852a9a1484523438591c622dc8e1875d274619ec1d787770b362d04523868314810bfe17f87e9070a0cbcac9845f036a10ac06984668ad317ac2b44385947e0bfe2cd87772dae238c45b91c30eba0ebc9d1867b1682056441c817d11be0404a2585ed0fd20bfc1978d4f1f5a117c46882450856127c5de42ffadae238c45b91c30eba166c3bb83af274619ec5a08159107205f446f810128964d142f682ff0a962a3c468842b2996127c19e920d17b50bfe3f496d711c622dc8e1875d075e05642cd883902fa4e1c3bb88df268a077c080944b0bda4e0453a8425244615f4b858a70801b0714965800d070a28bc1979593036a034c56387e908c2117c1e7842b158a2b34564828f05fd1376496952b0bae137434e941e89db10ac8e94385949e06d406c853b2b260cbc2cd87e908c2117c1e7841109da553428b8385172913b60ab83af0eee237c4719345116e0e0c9d191c3067a19ec3ae83712aca1d421c2c7e90dfa24b43a6952a801b00341c2832f2b2606d4069971108cf1fa42308aeb161e0f3c574828f05fe2be21c2c00d147d070e2cd85e30bf2237c080944b146500360ac849b0eee166c2f185ed2dae0ebc46f88e111c64d1444988b71072077c9d191c328364e1c33d875d00e200b49128385065e14ec09181c3099e030c2e185c50332066c23784ed119e145c233866300b200321c2c59b0eee238c41c88df0202512c9a281590bda29d42a588cf090a2a3ca0d8071075e1ddc1c24b4186562c0a1c2c67b02b21fa421594cb23a65c2c19e857d07060e1490684d309a210941028baf0e6649141394a758b360ebc4718839270e506c3bb815911be4d140ef81010bda4e042128a7496070f3ca4e4a8996e62d645a78b4105ff09f417f90be8eeb1dd413c4a7d884657f2537c7e926b107160e28bff259526e61de893d885e59da2e3c6ab03ea0dac22dc39504e107169658b030bd6071419781b9032e116cb6b88df02024efc20887e908bd116eaef8b0883870554b6b88df11c6040441c93bf03861044071845902420e8c97c41c5a5962c0c0e2845b137210bc2f583bd0b8e) (ReplayFast.packedGroup 6 0x304a9ffc77708360ffc44b844ca703121cb47520b8b46482c953ca9719661794a0a93e9194232f423885230cfa497c2998cad09b2121c9e484a9026222c4ac98893180e4a8e36c84eaa4bf3fac92f8ff4a4175c2454b51b98fce536a898d4950fad312e97287e70fad30b63c487d6984314cca8e4bf1860630ca5d4c7e70c01288629986ee943b0a6c82b405980b22cd2495d20b032922063bb83a90f291dd633e93928d27192c35743ff876a22dc41c88832746470cb1a92a707060e1c3a9812507fd171e47680572545137626e8c4b06222ea226ec30506122fc21ffc34509aa23b2072d2e71931016655e922307fe30841da815500b231ec6278bf50eee0c14103888080b313741f2922307fe30841da815500b20a64b4a831f1442287463d8c4f19fe1ddcb4295731086225cb1a91b903921124099813503360394a1a840c8b870dcc329967480b3087c91183ff18420ed40aa85a30be2288450e8c7b189e30543bb83012ae64d4c2269635254e170c0cd8895112e040446788b7270201649d1849f0ff5137691183ff18420ed400681c10f1a10ec89885c71f823fa41f187f50642137454545c7838210ec61083b50f1a171c1f1892b1786452461683050fea0c9c87a45c798420c7c64c84dd876a055495f8c7b2d0a210a1ffd2e707fe488c1da800d0f1a137434985c712562a2a2e3c3bf1f9a3f043fa913103ea5ae419085c706e61dd49ff87410e6a3f0c7e284e31f9144c664c96c518290ffe9739223076a003426e869307fe3264495c1552d86313c1828bf48d270554098953f106a0404afe8c9887ff32640b283bf0f120ed40aa96c507fe5b0c5118a1f189e305403882fd061207d406e82d9226209e4683836b05c224ac34987350fb1083e1078028a447003465c47718ee2488aad2ca710fe9563e0a79592aae7106c41a883902024d1444b81c9070e0ba42264c21883a106c61055718a5e4752a95c67d0a461c72960c51901ce4b02107d211041e0204079849700dd509e28c80e70396509c960543981ba0c7c16c4a718dfa29c2642c1230a0a046226ec4dd083a105c61644dd990a108c61a400d8f1a003426e85e90b62180c9ab814507a24cd444f818f25b606d4089803f02be25cc04f95b7097e0dbc1b5957903c2196c8f0862f0ee5505e10e84950ce614429cbd2a104354be630e86250d61499630b952aa40f187431286aea2af09bc932827892e70514b5089729193134439b84cc8c4f187c31386b08ac3187c31381e303c21abc13844dd801a13740a283d1266a06d423081111579137626e800d087a1e340a283d1266a06d403896ed0fd25bec965856118f611643e88c4f11920dcca1c915717ea0c1c1d695a5040e096c83d5157828a5a84b4d826719ae563c2a4867d2cad232667f878d0eba2324b4d93d92b4a2fd2464c5e50b2a335cac784710cfa2322276c0af09d9158601f91570ac2097c16889250406117c1b75157822200fc00d802102b603840c7831d222316d404f492584be4aa22b0d67508be0daa276c05d01f5137600681472a8617acb2e85ab2af21374a27800c89bb11e4b4e92c707a24f04b7995b703c21582006c4ed001a137449285e9166216543f5860729a6144c58e867d22222caca828a3ea29b0f3c18e8460a22311c424384a9115e2be445d86f301ce140226ec4dd124a1c142f4878d229a1faca699157079e44428abc7050f1a455c35b8a610cfe40128abc705063a1bac22e842f1f9a402c1d786d91801453626e89250e0a17a43c687eb29a6481c888c0a30d6e4442895c05128b1137649284dd0e0a505419483230bd21baca3b87eb0c0e181408a857d0376176c97c878d0e0a1adcb5983b717de45345ed44dd924a5054382878d09ba1adca3b87eb282e4e5c5ed867f22ae44aa9cbc67d272d505e3c687050d6e2fbc33f912b060e31228abc307187d453633e903588e23fb2492d035124a28fc1978b36924b40d48ab8925158217a43f994370c0e028c3a2911194c2444455149258f1a0cbca0a89251a022fe435b8cdb076e1a0c0398471229a505c7165157a06a0cac1948ac0a06b40d48ab8a3ea3171c943eb51578bd24ccc59b5035a06a455c3f585e9079e534c0518a6128ee2adc551847100e63922888c68300e6395281ad157124b1e341e785e92666505435b8d0117f2336ca3b87eb2d5913763f59206801b2cd455e84dd124a114422b843d0382462c0064925957a1374492843d038200340d283cf17ea313c33f842b0f8610041de833d18f6081cb184eaf8c321884358492589da13741e7843d038200343828bf51932313c33f8307084655c414c959301ba3abc229842f18f60d8c10382d9124a420a757ccff0f1a443487f8eaf27b244443b0840f06c6223481a92192bd155c638286eb182a1b648978453221d535e3299636a7731b6438f5159898e1ada26ec43d0382003459a91590eba137455e531983ea0dca8afd57306d9137638284dd06460ca43758c1517ea313c36c83b722c211548a38423084a32649968c7a89bb59dc26e846118f60ebcb6e8c4f22be037498c94d713522fd449293b8a63331ec382878d168255c41b681f517ea081c18395a52bea41ea8afc7050dd6305436c830321f1456655e84ed19fe2cd421e81c1001a1c14596878d26320c8c19486eb182a2fd436c867f076e)) (q (ReplayFast.packedGroup 6 0x2f5e33f867d17ad4a9e1da94eea4bf0bb40e35241860a1a0c41f52038eee0564901523d81ca112463c8939253e055458452038706221497b884724051e6622488970f3224e2911c881124e24c408092f7240747042e085f89a6b166ca704571a6b215c43fa4cf9883a106c6114bb58e06521a508c41d185d24be3bb83a9083605641c38797089a48f40e447998ade34d2304c53d0fce18223bac3a9076a2c223b8c411089912c628b93f8888f1c8ca4340e58b360ea4a6740598dfa13e2006c05901ca111c256800d289e16c40a395790bd2180c98d8659248206340af818b08d211e49a189ed23c1111e0068447196612b602c80e50b6217a4301814526ae12b4abc931b289e597423c87990ee212fc8fd94372d3a054c0ad818b2d7a0e8c62b9343032e068c8f081b501c218b437282db05fa272c20d9352895b016407285e926ae051422385b10c06144c25885390a7a564cb5087751a025b1c60986d909591dd61d983a9176912c62238ab6895b334c63c87770b3e1dd2242d5792802051c022818a888f039422385950aaa0034953444780b228440a2844707460ecc1d4818b1772024c542444780b203942f485b10c0629a43f38a11113e05142ca854b0a2617c42568cf9090a14ccac996a12d8e111c3bb841b02b212c433e9393115a1b642438c108963480c64644478b2a31b463a8c59180211c433e8487082e111c9db84a8890b016407285b10bd2180c53487e7142205142568cf9113e16542a585130be22a8cb4f895712b62a1454784710cfa1ddc0ac819d115a1e5c2428927125e24cc0809345116a22740e583870962111c071820500e229b4b57946899f316542a585f118fa2b0466d877702b214ccb508cf917f2121c34188ac895b016407285e90b6229a43f38a11113e05142ca854b23f65a44b4e922315825a7c4ab895b151e2ad4a34877702b212b45365223a3f62a12901cccd095a30328e4c3d52631287e2f4889e942303949ab805891330b2c53a47918cfe4b2a2b8c72f09f31e2421a948681cb039455e447b8caa11ea256c19d0a3217c4223830f112a226408088cf122a072c27c80da836f16d40a384792d3a55e423481b6838b10ec3ec40e580b2488c07281c507460514a3f41c580b205143c68059038a02542da969d031a058425685952b265a84b34879117ea31ec64c8c15061615c444b88b7274a19ec33f89371a0d1e462da969d012a06943e181b52c3e4fb2256ca1114261e420e2c5eb2cba11e450f96f281cb488c02c944f01ca0e8c1d98bf5028a518a072c059028a071402c8cff2d42335c5fa84710d06564c60a830b095a225c2b880e518f61ddc20d8159274a249c9a283872373081c6274571882e5a2a256c683116e4ed49d2879718f615c41e084ad00e2062a78fc48f0a5e5a9a0dbd1e1036d28860a296e68f234fb40da4059801a01641908791147d24a609883729227067420b9351038d1e461909415163a4fa459b87910eba5a3459884710a4619f42cf89131656121c25488af15f222ec9604913a82a2c745988471166e148c299925e8f230c84a0a8b1d0b3e13ac9f48b370cfa148c51083b315d2244c59885e508e21564465868d116a24a43c84913966e28841d19415163a148c33e859f0bd21e342d286ef2d1a4bec0a7877108de48ac920959329024724575891305fa4ee2510d415163a148c33e859f0bd24d3c59885a51442053c9c08b2a8f2b480c3ca4f178da6138269ac8b728492fc633e8ffe917311bc97d48b18bd246e2275cb17064322e42758321034a2fc445892cd14f522c60d292e717e20f946118bfd061e22c25f8c3b502aa17a420e830917e21132532c67d27450c8627592e711720ed42f48d35083a29949668ac102aa07043c687e7237203fc55a80e703923c7c42183e306425a145424d3598a24fa453d4a65876a06940aa85e914ca0ed40aa81b9026258d463e87772ae5299620e87c3034a17a40e087e723724fa407f92f5039234d442181011256220c44a84051e2e11345d4833d05c60dfc53252f581ce2ad2966c5e92bc94a8e36c8a6ca4e711349bc9634a4a707d41f1520b88d649ca5f8c89710724b34b1a4ba9883a0c0422648b99172505454b48b9a41613ac54b87c325ce06945d485e92bca51dc0dc8c0702621b645f883af18c222e462d4bf199421b642d185e90cfa148c9f28c610eee2fc2905ca9727d232f26a4c5e50cfa538c9e4868d0ae224a499748b98bca168c29184711172352499c4bf197e24e4a5d4c14f1751312e4958404975317a40de89598b4a54c49ce4955866e3e9a2b6c6550c96132a275c5a324160ed4275856d151d22c61da815527fd21062388c948adb50549f48c8d193619f4291856d192a1794238925f0a66324c26c8487279212a409888b12b26224c9518c048adb505464685e90b4a053c377968f0a66121c64944eb876a05542d184172d8a4afcb61884110862114449868d116e4ed441c88bf2a7e15b4275876bad9e2b023afd6cd17f113ae2d1856d026217a45d491b90ed62adc2f28c4b0ebe155c551895912aa2ad426c84870a2a13ec27592530951312e2f285a30ab211c4551476b8bd22ea4b4692fb0b4a4bd43b8939d0ed611a45429441002a1e240de85db189515b6098941527d2564c0da8c17181a0364291867d265e4e742b68571279e) (q (ReplayFast.packedGroup 6 0x148c6a4483f80ba00a23bac59f28d5137e0db944e895b05540ac8b08889332341ffc841192106b60d696b0864311147ee420f86420ffc10785f3089212b426f83a9001a31ca26fc3d5082e0f9421e81c108763f02256c321095a0ecc1d48bb8895b12b419083ff033a083c41f8933177219fc3418c7d286e31b2256c44906420ffc1f2820f095a051496d8973036912b610784490be600340a28a690fce1e64ac996cd19d9112619083ff082e083c2f9877509be210c0808895089a112417e8407095a00346398b252d0a303a256c3ff06421dd420b84df02022254226819d041e10f43c683e3095a1f9c7e64321841e4d5c190452b860229ea190c321076a083c2f9800d16490c86107935707fe0f94107843d064220fcb6189130cf605540718af901ce28fc595893b166e19fc33e8ae9163a025c295493b8fce29c42eb893a86430ffc20b820f06420efc7e68fc10fce287c4b381f517522cdc1848af897530efc20b81552bfa210c45b88392511287eb62830f166d259e5fe8309182d0c8621e896715d20c845f24967887a0c1457c832118891d7e182830b17f912b63cc896715d212b43af496786222cdc56084ad8b46259ca7743ff841e0ffc1d484ad0eea287c62c414981260c7c0c9827904de057ca60408f811e05240c54933883605649a948d391a60c241888bae91a731441828bf88f335b1c5fc830b182d19a664d8309185d0ffe10784ad07fe287c2f9800d19210ffe1ff8cf90be617a498c800d02622c940d281550b464e1c96c8839101e04049a28897126611346228ba9061224bc63944ad841e4b9c9ab83ff887a2c3c1908c90841f083c2568cea841f083c1ff866911a6105c2cd85f10f32101c5f4877702b2512c90192232d86210c0808753116e220c46f8797070e46f42fe85f90c7208b433287650e3216ec49088d111ee12743434be9980205144244799882e06742cd84490f32239c3ae85e1247919a61ff8cf90cd2234e1d983a917720514b508a848cd3166c33487c311a6480c911833d0eba05140d281b506de0dc420283d51423012405982cb2c220a4a469cc23028a5a5463c91bd11d622745d48c011093564c54246698b3631640ac92032446051449c833d0eba0dbc22683d5178e0c2c9ce43ff8b3617c43ba83ff082e137c4218101109222dc441889511be11348de85fd0bf216ec2f18c730eee056490192230f2e0e1c46987530c721c641168669093a15d63b292590d0d137e20b819d238257f458443ff8eea166c67c83ff09be15d4080889511be2ea48de85f90bbe5a540d281bb1826037455b45758b3615d43ba88df11c623ac9a288b7107222742268ba9061224bc5848a8518024e1c4b3c1312b2515d62fc85c1277e470458444df8eea166c62c8b0f0eee0564ab98939270e2ea4547813127250ffe57c8c2f18465a541ff94c51891083e10781450aea0ecc4b38417033a0f040b087892d564f042cd92b1031615ec2da807114225a840478085156e46f446f88e302024ed495f81c70ae6038c53d80e7156a256c55181650052475c26f86fd0a162b04289936094234ac42bd83c1031605843c496ab25564f044cb8bef175e05948de88df0202071c07180e717d22984ac9934d01a6068c8eb84df2ab203024b3d2ab178e0514b508a8e8aeb0f047e68575082e3f043e88fcb028a105c0ce93c1256216d44b396a114f6433c55b4967882e06744b38a11219f17848de88e711be1134080925e9423334c9208bee92cf166c6248c3f175e46f434188df11c6040445b9399257d15d695593c1192a05148de88eb113a4ee2107d2e7041d116e1858770841f166c21e878d255a2844098845b07460ecc1da8ae912d2259c5878b31027e052c0ce84170bc246f447388df11c2040434681c70aba038c3ae8575080e11145758af901ce28fc595831f041e137cad28fac8aeb112c9e781f51fba3f3c1b687d1072a3f6457c82fb1edd116e098859b219e067420b94ef166217848de88e711be23844718449089a040434688b7080e0bf495f855d15d615d43ae87970cf64edc57483bf03ea3f0422d836ca76f0c1457c50cf961e3254a63938694234ab43c68a1107460ecc1da8ae9161e2cc40ce84170bc2239c9db816508960bf486793cf95d60c0457c50cf83ea433c7e74a11a55a284420b819d279e2cc42f088e7276e11229e7c4172bfa040446f91bd2dae3392508c59b14214e4eac98c04a55b053c9569393076a2c3c9dbc407276d4e4e956859b2726284420393b7077e105c7e081552bfa210c08088b71072237c94496d703ea303a508cb0f02aa284449c93b9985e2ea49cecc052b262a3a9c9d2ad2726101c9ce93b795d6564c51f539d882e0554afe96c30202237cb6b8be5060a31129c9cb0f178e05542f581b9032e28449a98305185d4ab62a6878d255a0ecc1da8ae90bd63f745878417087a1fd457c8a3f2b260cb4575830104fa3e7c7c087cb051e02f449552ad8b364e4c0ce8417255a112447385e316494e4e5878155142253329c0c00d154d13561a284d504114d462f59692a69f107460d43ff82aa1ddc20d83fea67304c4a6f487d90fa5b1c52e52b187824ac251bc00d146d4c6e324927ca63317a49aa4959829e17a44ac81b4a5f7019c07d52f58a2a51ca662c59f0cfa121c2a588ac97af2f5c662868317c1) (ReplayFast.packedGroup 6 0x3e9411e8f9a8da31b441485699887a06dab49c41925d9433e3bb83ad219d5a463c487dead1303d4b4485cb0b9e142c2c481cead1f192c35a568d8f861f5a125c38b04955a2e15588e8ace30fd48e7424b84960852999c5e926651fb629e87eca6df0f649b781a72ce15a1e36492808be317c41b75685828a5bea0b5c16b073558d60ce8417038d58ce0b08783079a5aaaa39c6a10d2a4c2aa35c1c9038e15bca394501908a51ac45f856b0a014c5e98b95fcab6f0694adb45598b221562b18c5932d0d586e08296a2a47716d4b4e46d38da648eaabed2f92af94eee1d793ba931311ac4c453c7a8164f1a947c265251d4bee05c92faac23039c53c44ff81ce13faafac6812cf53a2e15c8e8aabd31a5c13c531fa63e05da1a8c35306a156e63548278ab4b0e9422647b787861edaab9c7e126b1554e1d393bca973039ca5c532b8b3a0e9ca674835906a20e408088e326555546a2984fcaa3b147c07386f328d60722a88c5e11a054efe97b8847265754a42e093be8f6f1e0c1b687b50f6e19442bf85b3073a4a3c99555078d4e133aa77c155039145468a884a522b902661ea8098a97714bcb7b532788e24c9a44cc049113152e620e81c8a71f0efc997c1f506d5488e2118c5492571f0c0d2840312564a942c1948687670ecc997520380a212028e0c3b525bd198e2038662a317153ca5d492f855242fa468c155076a5b0a2ddc5bb1569220e59580e715f1198e180844a8be352e41b545bb81ce29ea2bac3c106d5135639d918a893f079cb71449d893a0ea42cd8159083624e422680e50eee127c188830f09aa17e42fe85c10e324e3c8e044d58eee056446f88e302024d1445b944b03920e1c3cb840d00b61994adc888c893b166c91183a90836480c3a98159127211343bb85f109aa17e48de85fd0b8216ec8e08843116e220c4688797070e127431c8663045a15d226ac3a9083611343bb815911be238c0809345116e512c8e081c9125e0e1c3cb819900b60ba4185866509a9538e8de961aa9c30554b1a54cd9062229a2acc5e10ab1531620b933ca3c7154c2a88354813302648f153398d56132a96fc59b0cfa4f2429388e326724b7aa60c58700dd523645188f2a903109453d547f884629ea0b2c13f02c951d64228101117e237caa884fc89ff1f5c3ec86f1082251ac0e385c10b8a17dca2984fea8e717042fb546b908a040445f88df2aa54c4e29a93128d231a4426741c3878a1934b2c814501a6070a17fc59b076e0bfa854cbb90cfe31f2725ce4b20c6089485454698cfa59ea047c3d5011d4ca62c2815f2651514698492e4a87b0f040a2818aa84b0fac7c754018cfe4e929ffc15b027a06329a7c0c3269d320e641842118c11e163c287d8a7f30694b0f53ed854e3e1a9f2cf6504423dfa190c3211f994f3e203830f08954f2629385fc86430c847d653bda9de4e1c2e096d4920710344478902a773236443053b78cfa4ef29cec48727aa237c45d9450a73300345ef5393a91a226a9b5cde31eca08947bf41ad827a06b20a4c3d502914d860ac841b03910e860f381e307414d3e08c812301c6144c27e533d88364d3a997c30508994c66aab871ca55b1c447e252898456573221fc43f08863e728fecffd0fa23f828b2c0d922c9288633f83110e3924de2208fce8f27079c0f283fc8c131bc406d449f883a4bb20dbc20f093e27bc4f68b17036e32cc3c98cbd126e328433e86090b62329c2918a2117aa024c1ea96a1011e064c098813d0b12057c9e48029090e32b429996328c13083c3c98cbd126e328433e860918ce1ddc0db8cb30b2a127c58b8cb90bc217d447188b7276a1e5c1d19289194d28863c9820f197a18246338777036e32cc2ca83ad0cfe47f249bc20f093e2c5c2da809513da27bc5104793841e1824633849f162e24dc650879317aa497e0a296a08f271ddc3ba83ad0f2524de24f820f162e18246338777036e32cc2ca81452d3651fc49b8bd5074619ec8fed3a50f27249c9a290cf1871182610781b71966127c58b925f0b62329c3048cbd23fa32843c996d32561497e24f820f162e06dc92f52898b2a51c4290847102625a840c58bd500e25b7a92fccb3197247f465085e10b2a05141e096a103162f5465380710d061484238943d0bed47f604a85b50f2506de10781b70be600346534ba9895212168fe932e836f127c1078b17197216ac4f685eb2d3206dcb688ca70eba328424281610bc614841d18ba918cd49060388131031518262d88608829307d40a4523d890e145425551c38be60032867c159084a4daa275c6550ca6158a24fc20f093e32e40b784eb194d2a2606e896783ea0c7c17048ad8b460ebc3bb88ac89e72eec2118ba2893f083c2f9878d194e433c644849f197a1fd49ac8c67151204c4ac98c070dd613ca24fc20f194e433c64496d711c620e445b88df0b4605540b7878d0be21c1491e8c6723864e8c544941b075e1ddc3ae867b0c7204c401680712b2649046a088cf093e328429d84cf244a259c99e524187c65a5410f8cb30a96233c24f9510a47b083c65390cf25ce3222867d6d711be040410795fd084630e26a4c51701ce541a5f4c6210dcd070e0b283c102c2062ca3a81c297531ddc69a4a718bb206ea50fc62d0dcd259e04b86ab29f20cb4b5a493b8e861fd2499d20b2db5244e19184589083))))) (q (q (q (ReplayFast.packedGroup 6 0x544c0d084e1299a25ac4b6802889c30c4455f820f1495103e0a285f3081e301cb5c92db12f22a440068a9488bf2f4c0068bc8826f034c06b81372d3621f4603840f94aa0c345494137815e034c0d180250046008400881450a86117c8eb87c9026e4ca4207918e88bf05142c4937f081f5a5c4dd40878bd2021cb2c889f26ae05144b981b887e318bc1aa85f086fb29140068a90817702ec07e4091828a522a043c145036a021c0a285e914d202449ab87eb113e16c4365818c86b718a41aa41f1a98a07c45b0841516a507c6209841916a904de3e491b709c21772048c0870b6205140c6815d26fe51e49ff93570bd2227c53487eb0fce1f8cb9781b90bb6068c3ef80912a62037c025804901b21bac0f884d10a861c0410b91cf11f62e848269085026e33e48fb41f1a7b219ac1b8845f0d6104de26885430e02085c47d84f3167d0246043814528f217a40dc85db0fbe068c2d8818d02ba057c8c793ff26ae227c53487eb0fce1f8cb9795b70a0602443ae929f06e207849f5861d0c4a11a4b29820304360a64ac9907f0596150c2828ef107e23e9432291f71f0204dc4f289e2826f118c7cc8753026e269499e4137a1fe41f488783eb0cca0bc48f64091a6ae16c40a2818d02be17a40dc95b7031605bc7cc8f3d1f4a3eac6e6812506ca00b409b8f53106208fc42881f0810f43b409885e90372068c0d090ed026206d4b97835b01224d5c2f4889f097e021ca0a8a690fd616c40b781b92b6e038414c90b706fa25c42078f9d1f320f9c543440fa1fe442c875803b2d5a201c448840e92e35a7c7cf437dab6e067c2ea897112f211047cc8f9f030a0df49cb8f6892f3067c4bd897923c12d363408aa094c7057c919435ba1da04c40da90ed02625cbc3f18a690fce45642d885e9007e044cb0d809f29123bc400e801f02be018c8f8889f26ae489cabc8c831f56507c9a1836506b617542ec858d0f9e1f349a085110ca6561c16d8b4d1f02298ca7a8f52969b47dc882908521e244341f38b4c99071fac3f38d3f1f4a3e842c691f70aae1f3c7cf94c51905513e22087cf0b1943b60a28f3ca16f05142f4951326ae227c53487eb087541fe519946e87e342dc876910b07e241fa913c4bf289e11f25f4c2bf0c8657ba313c61717d1140e97c86270bd2057c2819226984b30945ab842118390fc61f882ef06fa306a365c15d0875140e0ad932889c31b2c28184e0a59f1d1c19b443388664b3aba1d3590da255643eb44c18cda33f426084810b521ada948c6b30d621e0c9485741820e073a819d03329ee53d485a5033a066414c150902484a705841e89323266a59642be8252ae7f1cb4b98573d8b56051cabc92c70bd6062c0c781b5008a5b12b9dc01306a91d4601481af0ea152363959730a53718cc35887c70ed20d3ca3d43bb8e1e111434283bb110e23da23ac02d0c7212942ab8475291a1a220f9c1f310ce0a14001800b253507ce90c887b03e55ce60c3804104d2042ca2257018c860afcacc41d185d61bda093c1ab03a25a8c0a59701024e06ec05c9336ae6f14942fd573584aa575a9c9c14b2e0136866d0970b2145112e9c9844aae6701b410c57318d1e1efca2e52d1acb25cacb5c80d725a11f8e3f18a68ae5f16c4923572d82ba5cae0a2972987b24b8a8efc15f010e477ab93c157075e05e2b92d17d20ae0a9c86a51bf8b0a15e48df49378eda192c3da4441926e110421f8fbea49b191492655c78d7e571ab91c4e3094611ca474c86311d15c8614c86e8a49b155c938924d0ecd14a638484f70a510e462bf839104355c7eaf08fcf07ce0fc47c357098c421acaaf0c3e707d63e22ab6c6bf0509086e8f2821b00d6163294cc7392531486e90d927c9d0b130cb8449bb8032004404f48018032004404d4477937655b416082ab1d09076638495e0818b155c0ec864508ca5c7c93e8801018a11dc09c571f8aae550442843438ea60d0aafbc0312bee01dab8ec0ad24fe5c6e075882b10d507c631e81f08c230de430857198412001c14154e5874e5392b89c0e72e2305640e457098c9e1ad2a96c05d2a59069e0d381ceadf7155423894771bad5a262999688a913063ca44818aadef051caa154cd8be6297c0068a5888ef533423b56ad824a04daa24d6ad28921522b79ce3b094a45b2b73c025002e0382b71c65928815ab62d985af0a9105261e8809523be056cb56815f029259a4b714149812a477c0b085b502915b8e06a9658ad5b0c8c0f081e501ba0b62afbd5f703dd4abe2cd92aea84f0674a13569dad3a5ab2ae2c437035650ac8e9858b2842075a308c85b10ee57143088342adbf00940118019278d072e0ce81590842072ab6ec0552db700ac03b56d38c6e199425387130d0d216631d88ed08e6228c42c55899eae0a6c7c34e8b81720a5a2b7d5891d1512be2b78573095d5b460d587c3260a508420156cf8bd2544ab66c19f23155b1e2cd85fcad8b176c0d09328a96310bc3c487e50b5252c2b5ec19f27a650fc0e744978a12143424b80faad6b484c00c8218ad67016c1748208ad63018412680a0ad5f40c4823822d20255ab67a98f5504863d7ab51c19f03a55626b519589055e0ac47695589ad463adc15d9588ad470af415f82b31d593a2eb518e8b1d0e0b04ac44e8b856e3a2ab51d03d1d220ad4829569dad3a08e411a8fc6ad3b) (ReplayFast.packedGroup 6 0x1687586d705323d444dd849b11b63e2c0028f8519763e1c15b8f8104ba1d9c1b18f3a800b1b5c8758f511376126c46d8f8b0c8211d44798f95053232ec7c380492c160adc1018f8f1f02185c3c787671e760d747c187530ec6246c491885b10ee22a40048f6711ee11cc00280310686372c1ba95ea91ef1b5c8758f511376126c46d8f8b0c8211d44798f95053232ecb058f8f0f1e3e1c02482b71f021d9c79d835d1f061d4c3b1892111ee138c36c8f8d0d16045412380e11b9605144004767ac163e3c01d876691e70a6432d8203009232ea23ac8db1f1626ec24d90eb1ea2087c7c382b71f02097c1248dcb1ece00c402b88f321d63d447c382b71f0209847c782491ece199446d8f8b04be372c10f84751f29417601d927091b743ac7a882990cba236c6e590b721fd236e8868f8521d63d4414c921d043e26ec24d905d1f2a0da41af8f3b1f0e3e0c0168173056e04947c082491ece015c46d510da1d63d4414c921d04ba43fa82ed0eb1ea20a6490e905d1ece092487f505d8c7e43ac7a88299243a087c4dd849b00ae417479d802d02e601e440d88d71f0e0adc7c082611f1e1e3c93d510b824a184282ec63f21d63d4414c921d043e26ec24d835d1f0e3e0c15b83791f0209847c7878f0cca41749fa49bba1d63d444dd922b1f1526ee87f90eb1ea2442c1308f8f04923d9c33289bb1b96015c12e8f85043e00c425284751f2a23ce1b4835f1e763e0c0b9812511b701e4308881088eb129431b878f08ea1a2479d88f306ba236cae98f82a21743ac7a886d70532442c7c7960b1975442e4dd8dcb21d63d4414c921d1f16129488583631f0a091c5ed510b9376372c8758f51053248747c584a5006243fc36b8f3b19761d9e90e8f8b0c824aa47ca855724e2229c49087670eca1e3c3a98f8506ae3e0a4ddc9bb21ff3e0415b8f86937743ac7a8829900861b5c12f8cbb022226ec07050f180be061404d48a3822a0cda409c1252c091a1e03c88131036228c46b84730db21a1a65dccbb1cea39bc1558e7ca1db3d447b082ab1ead436686c90eb857a4fb286ccf9105463f5a85bc0432ca941fe83f8f5105763e1a83fc2a9054a3d5a83ec3630369417691a8688a09b3ffc80bc4a51fdd392e7c782a91fa9384e804946d1ffd32ee65d8f9105523f5a65dc2c1055a3e1a3e4d00f200a1e3c7e643bb87761f2447a82b5148f0a7c7c348f59cea0a7473747c987761f247c047f78c521bb23e4ce7105523e721ddc3bb0fee1f2414e95888fef0eec7c08f51055e3e1a1ddc2991906012432b80e103461fdc1dd8f8b26a2120a1ddc7f70532320c024865701c23e1c3758705015e3bbc7c081a32c26087c47a836906ca3cec0dc8f850dda17ac361941f1f261e343548f8f0c76198434283bb11e205cc42d8dcb2b7a09347b348f58fee3e5414c804901c2320c47a8f8306ba3cec5238cba96ff1cec7cb48f59f2a191469e80b50346195c14c80490dda1b142ee81b316fd1fde14c804901c2320c32b87f70366384c14e8d3f11e9384e32b82991a8e23d68db86c50dd91fde0ee82990092038405781a3014e320cb09821f0cae1bac37687050d761b0c709835f037217ac667941f0f1a1aa4725846511ea3cfc77b8fd91f623f5401d81250c76198434288f110b61fdcade80551ede09346e948f5853a3bc47d48f991f4a0bdc1f5863b0cc20a1c34288f510cd384e64182990cae012407086ed0d86291ca2c8e131c973e8414e8fd09c2702bc7098ef11e7a3ea47d582f70aae31225aac64516a9384e14e8f3f19763f6a641cb6119063e4414e8fd69977155c55b4c83856e0a847c34b7f9e76291c7ca8b5528b23e2a5b0cf811f4e0aac7ce4b558aae00ec5a9c12524ad2a4e8fc93c6952347e49c84a8782ae4eea1f9c40707e529a67b48f53044a3732531d3fd0bb650ca52ad4090b190f161e2839f8f120e7a525c48709b24d3c8ec4a458efe4df2521c5eb028e544a4f2d1f1003e009407e49e39ad2359c1bc8d58934b1dfca154175a6f205d24bdc77f250525e62db83d9032123362db936e919705141ec813b036922d61e985b30efe529c3dd876d0ed251cc898480fa2ca479a0c9d659027716dc06980d9032601fc9a6813b02b64b8a0c9d3eb032512ae23885212c62232c46688b5101e47fc25549738b66134a4b8d3372a7925ae0f381e3072d242e0d587c3086e100a448c6670d820bccb8c460f90b6218c907860f121521f643e90170466392a43ec1e9047e392a3f1d0d9094a384a3e6c4a520b91f267c08f9d05463d4a3ccc64b0dc91b2eb9887488cc7056c09e97288777090c1dd4561882a198a2a1d3b30bf1140e90b86c925260a52279c3d7292d117e09881b4810f021cb97845f022a5962270c15d23e1117e043972f14d21fac2f4889f26ae051496d81b512e647d2207c15d039d0fc61078a42810f051404381b4826f2fdc1078b46811f32945bf800d1975021e0a28a690fce16c4b9780872476520c0af818d0226586c03192db0a8617542ec85110f9a298a043ca690fce021c0a2808f2d4203743cc8a690fce051404796a10fc6036406e87eb010e17cc60392db12f2117c0db830d1975023e2d88a692e5e17a43f387eb010e04dc0a29357113e1f8c20783d52d365a5c04780910ac2056c91380292af20fc2207c1450bd2103c43e96b925b6)) (q (ReplayFast.packedGroup 6 0x64c60081990ebe301c21783990fd630142118fe88ebf022460a92eb183210f43af4089811206663c58b5081130224575819917fa064c60092e70ace301460994b514f9066660c878b03322d423c5c19327ba30020ccc1990ebf06dc53641998332301404485f303263004216880d256e30620ccc08915d6064c600842d16a216742178199181a1d7c3f48c1714da1f64608851f0f1617f23ecc52f17fa108c7f08525181d1e2e46f810114fa2ff23afc193180210bc3af8fe8878f10bc3c483c70fca23cc3ec4199832630042168b5103321d7e2118bfc8333064c600842f01122bac2ce95fd1fd204043f488df2792305a0c9c19316a202245758157133e266c3af8c150b3a1e2c60c880f106a159c60991bd27e6237c0ce81990336040460281c9256e301c1d3932b29ca05f4206813514d5203e3c58c1903262d44210841b180a4adc603478b81122bac3af8c150b3a064c5a883af101a30140ce944b0842523c9878843020220d49f9875d026222dc46f941b182648949d185fd094e30323afc19316a20224575815725d629b44aa8c19036e1ddc1d7929d17420f3c3f58fcc8387055c3bb93a32752506a0c9ca6d134226745498c130326070c60341938f163014209808915d6203c60a859d03260e8c53691f9033e055c4d0899d237a237c47188eb268a20e444e916502f2113409881b50ebe034c9c88ba128120f5c0978c19067a1ddc1c1480f94da0224575815725d65a244aa93e91832304460b97030bde121c33e8c130a9622b23c5ca6d13422674407419394da26844ce81930f16232c466880f886e203a466c08915d630641d78fcd0fea301c3bb8157180a104c7e087d117fa3f2c466844d1f36225444b893b065a4d1441c8fc717420e1c119941a919b0bb41738ef52d063e12465c19318321ddc536808915d60ebc6a08d450b46067c0ab96890bd225546088487119e4b623c5ca6d134226740e1419394da26844ce92eb0ace305460991bd11d622740c981c3a2ca552a0c9c08915d6301c1d3878b182e5a4c5fe408994da232c603808903863002044c8cb180e022460c83df133a26840c9408986ea233460688cb180e021c60a89a1133a4cd4b2c925f00fe0224089811117424f1c607847d0d06304c29084711c85233646596fd180d232e466843d278a2d440db88cb183116c62d887f3258520365758b5114da30540db85a32d2a4b9c5628c131802303c60b85e1237a1ddc1d793ab0a4a34d49578ba10eba19ec1948b0289f7121c28a83090de654ac40684fa919726844ce88ca919b26844ce84df1826021c60a8a6716a205749ae84e111da497c4668c0d01c630446078ba1273e3062533cb4f180205145334b4f980a067420b899d27e6137c6094a67887a06dc96e8c188f174bac60a877f0fc2299c3c591bd0ace304a533c4112856301420a8bfc8f1723ac44e88e310721f843bf8a6725d630542ce844d05fa1e2c600815702fa1d7c5d080710d520f5ca4b942d04f24b4c3b6920322a230323c5c9a1133a1d7c5d083cb0f1529ae02a943494cf26744d083a3074e30041d8878b174123b607a91f08f171aa43f091f3292e15ec3b4876d11da4b943c54955981a29ac5a794150e0a1bac5338c0712aa0c245fe4955a5461c144aa4a6ba86e50545354b4f969e302e2d687eb258530261de932c969f17cc3f88c0b26962d3c0068c08949748f40388a4a97db078c0f0827093773ddc11e8f4e924738646ff82211bd524860989666923759041b648f7803e009c0b696b691e71dfc2d994730f7523c6846823920f523b63b6876926164b94a2f48db843a09da42cc4252e2520b60a2849e8ecf01cc9d84763abce5c2c2e9945e8d9b3d3c11c8f768d1708dc7a746158716579a0c4c04f08f9060e0c481830b19184610b95e3042a189400781d488eb067c9e996bd008e06e21c9c4711c890a1e95c817a8417139cacd40b18c961c843734005a1d6001436b90ec801302b417b84f72e360a1a002c3930012001415082ab0dae0a6465d8fd11f3a3efc32e921d216e087c13082491ba63f547b7866500ae02c47e984a72da623c447c885b1032082c1bc8fb106ba3cfc0b9802d00f102c6024811528b2038436685eb016206e21c9c009000a0a8415590eb0dae0a648768fd11f3a097490e43778b1a0e4c9cb433b8e12199c27b80eb0dee236441641dd845e184201dc2330075002600282a1055643ac36b829921da32ec7ce80490012087c12f82610492374c7ea8f6f00760bc477b80af020e038201dc665094a00c4320885911da1b64ad740098dae43ac8768cbb0092001415582a11f3a0a64b0592a91faa3f6c0048f3f03ba3efc1ab8fb1024a3efc01d85570c820a647ee845706764174aa088a6867712942508dd31fa604443a3833a83bb3f6c2ab878f0686126c2528dd3022207721a1c03b249907767ed878f013e028c02f80612e564a7c7b7823117d9002615582a11f3a4aa47ed82990092080c30b960b1faa0d8c1ae8fbf1f62002424d84a51ba604440a280a280131d4c3c782ab05423e7432082990012374c08881dd06861c1419d87631fba115448d8fcf10ee0dda1a1c68b046257747b741dd8ea6190423286bf03ba23c443b861506ee19847e78fd9250e3f72004c78f0c8200c4123800908e61b643b192590d15002645389210ec5) (q (ReplayFast.packedGroup 6 0x4e52254c77f0fc250ba0efc73d1ff904a609481df1459122ea008996870323ec4a141df8702122c0ef87e907ca009c31783550c56009414b847689170e040ef87e907ca18ac012842f052e3fa47cb83e91fb90e065158a0f0952147c1c0848b2d8e237c080896914fa18ac31786250c3a589a254c4a90aee0e02254c1df070204a42f9800d0fd6279c317861d0ee617a4a6992070f9240141e78bd68917077c09483e50c5e009cb42835513450e064c3838103be009400f9535065e2512231c4312d450f9e86690b9055e409a1c0c1df07024d2c4c34381930e077c012801f070210c4b5183e7079e116419480fc87cf04a430e86250d62077c218931108c60f94013862f085a0d5421e8469002e007c245809b2a3e151c54d84a9230e44d41f3916e89532f5c3c889888917077c461843107ca009c317842d06aa18ac012829703be26a4b3590c088c7077c2bf93108703077c1c083ed87a219320efc1df0a6e12a4094895b2cbe288a0efc537131a12a44f78a0f0b3624fc1f6895103be0e042fe88df12820404a25894683bf25442cd81df0bf90fb649f898d0b3627bc29b84a90252283c4b681df2d8e2b1c28f8a0883bf126c0ef8a03142d077e2318969139a0ed42f0854b11d622744718839116e237c9a2859b0bde1ddc20993a302ae506ca7288cf25ae11340ef8383048a122c1f684db0ff525b604a80912cd124fe254893f0b6a592a49fc96d127e26342cd89ef141e14dc4a885fd11be04041da869b12dd254628f895092df14dc515898d0b3627bc4b78a0e92db25a450789ef131a0ed40db859b0a6e25b44b7c51f0bfa23ac44e93dd12de1054976496da7ba260a29bca0f13de12a44c689e50a6e256c2348dfb29f24f740db895d12fe166c5638b4f11d6227446f8101076a1a6c226896d060a25ba29bc9e5131a12a45028537140e4f740068980940b283425449e5895227945028a0da86e37ec4a74a05944614dea0a853693cb263425489ef141e27944e6895b0a76166c5028ac7141528161d4877708d2238c45b88390f2e19ec2678071283625a24f2c4a91bf6256a4ccd1bd156d14de234801708d6007c2d689e50a6e28124c6c1291459258e2098b02917b26042bbc00d140d12a60948a2d0aee288c317861d0aee283c09489ef09521fd445e8a2b0ee6481c234851f1402285c33e94b7233646bc47185571e9605144b483b529bd22f65158129145a17ac45e965d12d122f62f583b514464b7c50048a79006229a2bbc12912b622f42bb8a2c918718ac30e86e4917b17a40cf96cd117a258c3e588c30c0d258e2f4819f237615fc92388c3821206ea45ed1f12d4615fc3e592c2895312a49f4895a895328042548a0b141e04a44ad8a2d0b322b1c46f88bb19c2038c4718839116e17bc2bb91f109c215fc0b4966f0b3225a44e681c30a96285a2bbc1b7130d15a686a9109054245f227ec14f0ad112a62548a0687e710541f944a98252283c4f7894f0c4a187446186b5131a286c34185150b3e121c2a7846b09fa22f445b93b510724e9425493af139211c44b18999142513f650d86830a2a136424384fd01c600344c091f1200a3fd43a38576933316acb1d48c3865a145426c8a1b090e0f943158025001a26042bb91f101c613f414b89b1118622742b0899901ba5ba22bbca1b0b3e17bc2bf815302d227243bb85772cde284a502c09b0999280e2d3966e93cf1694b3749e588d211ac2d6853726710f762d983dd293d267e2c891dc8a373f3caf08fb2832728545a889f6825304a41e98129133e4bac0c9893f141e009400f851b1282251621880fd2d45146e4a7859d0a36254428f85fd11be040453e89448a371dfc3f2859d25a625144a58a7d01ce121c28d9474933f04a43f2899f07a659424cfc62b07ca009414b83d30c561874376877f0fca064c975862f004e11844cf845d065e10bc4f3966b11ee16cc506853f21c245c41f59136825304a44f7499b91be2b1a23bcfdd1f2e0fac7de43dfac9a11da1c0c15d13c9064e0c9899b070205141ef83e5004e18bc1ba8355036a062c1b5836f124a1e8c23043818702064a4dfd3f3156d064e0c981291291266e0c9963d128d064e094899b13dd04a60c98969010e288c501898717fa26fc0a992bf0202237c8de812908d2178cabc8a0497fb064c4b44a0383262ff44b44129941e04a450085fb0a26147c501964915812ff60ae89be96a314eca614b4f882a25ba581c19d27e5064e0c9898702aa4afc08088df0ace285c8de8aeba5d6288a0c9c19327ba27320c9c413074e055c9758a0f15d6152c2f78a23107a17848de92d700e2237c4758407268a22740c9844d05fa282c26c83ed06fe0814115899707ae435a575ca170b5259ba536c7c30bd206948c54a6b88e23922533c77f285e4c143f0954894974d64a1788f6934711a431783d12af205142f849a1a1b243b24cfc7e5133b10c422e499b87be19324aac5d30b1923ce37189a291df2364436433b8d7a0cea466c639094a4172465c04d040522be7258e7a915b15fc96148438bd2181a404cdcb1b9e0fac6e945778a2a121c2a585e508e220244678577112622bc45f8a4a901f4e2c992480d87a220b20edc1db0cce23ba3eccfbf1e7e05cc6e9478b8eee19fc28f92ae8ebf0ca4b864399874e5a4a0ccc22321ed02265fe8089182a) (ReplayFast.packedGroup 6 0x5c7c6fd83e91f053afe1ac81b495c32b842388ae29d5b0f441e780a29d3f1ddcb5f4e61869e1d6a726c15d03191656920859493a704c44e948a58c82392c45286de93cb1c243888fa683e307c44f28e4d083e10945b84e4da4462d8a56ccae715b20ec41d28b0693eb10dc4fa4e4b8c8200dc2394bb3817203f2573cbb315ba2b645734bb39c962ecc1d78bd29c970e9c56c8bb69c8b18f411f91b485071b0417982829c8702ac11282a507f1171e01585c69c5b0794b38961c871b0e342c64e1980ca496a701c5b3099924fe49f8e78965f10c4b7f4b2d965e2cb42c88597166537eeb8f8fb09b5b1efc3e092e52a5d28ee51d8e009b5311ac09489a9141e1bf42884da3a4c6433a6a4c0731079351600d8013031e44440c54d418b3616446814d358026027a51dd099047e405250cca19147636a2670c64324361b7262bc3d72b0930966d58dad0f1e363235cc4c70d71306638586bd09d21b72443c22d18012176443885c88f715342c085792c5611ec02284d29433139450c4c178c8e49f260ac24d2bb923663608c0f0e1e198443688d90de909fe409925504fd304e433887b102530469169250981f0b9cae147f985ce1b043fc8282981b22ac41280d090e32f5c175822b10e130262ea85c90375301e11483791765301639d86e498031994b594bfd808a58aa5f4c5d50b9206e25ebc2eb2511153e335854e976b17242bc81150c052d461c595da969f1eb449d41bd8baa17240de454f8aa2153c32594a896071c9c562c6c30e052ac62a6847c907f00fc2a78553015e20fa54dcd3702e6345242bc2250ded14a627185288def199cade93b90ded01d642b807494db13dcade882b90be20ac0754a69853a3b4a533ca6714d23a7c1558eac94d30b0415690b494cf3adc85e82a9220d28ee2748da29433139c6d34a1383fe0b7a1c2c54d0709283e00f802501f5164e2c99348941b148455d47d58b0e1f5428445078b02141c2ee4a07817203ea501cec114063b12502cc2d0875280e2718ebe93f3183414248c58936524a0f5c02f03d50fe636082f32b9a48dc14143f787f20fda294c9c909464854462852893eb06aca5149eb894a39321c8c58b072127a617b971c93cb07c461240c5807203124ebc03517d1275621b96d08b2b148c2ca4951807a25424e9c5a32e4d0f160b083c493a31e24ba149c98c825c8a4cfc5e3133d02c636180b089db041427649c58c8a41724d9c0432d6126c612c95fe935f0b44b1f49ad85ae584a05fc0bf1e2d26a6b238128934f492431092808b2b165499349a58b464a9a420c5951081268e28c96c8933716749de498d8b324f224c4c59d270d261e04b953a9303053c62b497f8e3a555ca5b49779f9a3eb4120896f04b6378a4b7cfad1f9a08a47bf496d8bd6120a4a8c649293207ba4a4c04b2c5a54e4a494947a08e08cc809492394d2248c4a38f4e924708ac1148922928f08d47b648f191e2251c8e882430482380a4a3c8f11bfe41ec122908c91e323c44a3822b045a38b24a3c8f11c3208cc87b48f1845208c41178e20833323c40cc96af045208c481d48f1928e23c411a823d2101251e8099011048640620ccc221044e06624a2ce2f044a412a4a1c5171561250651d8a3883ab079400880250172075249fcff709d23faa413c6432b411feeabf87fb0e161c3c7ff47fb9f4e1c1c7d247c99d2a3ae417d8e608c5f404481f82fb1e0903a602d80c701d2209c40e45778aee3dec1738f668aef0bac1718f9289ff3dbc7ce82eb1fb1122e8068ffd0e12402a1f6d3310b164c120e3c0e7083a071a0c9c1f528a904a63e484ff2d2a064c09483ed09fe283c4ad862f0f1a18743b98c090b36285c5058969139a178428b93f111c622dc2158ac50ebe122c51541298ff604a42bb819287db0fb44ad47fb94da13fa3e4c7c90252083c0c947c9832604a40db89488acb16b49614129825227842b28a6d144515964c387c902521fec4f045638ac60da42b247fba64250bc21493210fd218ac3128bb48f9304a44c389e103261e342f98a0f08d211ac5058517266215fc2c5942f260a1fd4378872f0e524e742658a008327064c9758a2c83271f240c98a2d0252283c4ea87fb086a26c44c089c902b2039c95b89e90f861dfc50384d92972211445f92c114321f84a1485130a2a530c4fc47fb832604a44ea8a2d0efe18ac31289a5290e1f8438147c9832628b409487c925d627523e4ca671459064e516819314ce13fa2fdc59d07324b5407c44ff825227820c9ca2d0326261c27f89af141e282428f812913a61bccaa480e70efe13e4a4389c508221f2227fca2d0326261c0948a0f0bc6145c27f87fb0bf6237c45d92c1134d1fee516819309fe261c3bf8a0f0a2e552427c9487082226dc4e680e70de61f26280971289ff283c28b85e3130e04a44eb92b713d617ec46f81012a9226cc27c80e726c231f20c9c95b145a04a40c984ff0c9a25da27fca0f025228b44ad81930c9a2d444e989d10b322b1c46f88bb19c2039c4d3419396a227d40948a0f0de21f240c9897f273a25f20c9cb51032627cc2cc89f5141e1dfc3e189af0fc213fa0c9cb5113ea283c2b387050ff622ec46f8ac7296e16640c947fb8de22d4497a8d4913591f264e989d10f23166497a88bb133519363bf87e12d19151e2d984d08a6f106497944db8d02)))) (q (q (ReplayFast.packedGroup 6 0x6dc5c15235800a3f5a158c2b11ead48b675e9045054a430a8e8cfd723a23d5a19bc299066d489e75e9045057e4502275c29909d51fde30d87f690f32cdc36c8b248f8f32f436c8ca689d715bca7984eb10f116562ca963088071f1c20152258eee055c20c8382a41f1ad43a55207a40e2dba1a4c16903520d22730c77707521e52430c1db10c11b2e907884488075354201433b85f60cea333c7e10d95074633381d098af1db462b4ad9887a2b62294c0310a512d3e22b8b4e85ef1c3417b43918b0a0e42722c02f1c89392e2748e4a8f8b1f1473049c980622722125c0670495488e0259366a4371bec37c86fd025218ca0e1c5a30385130630b84c0824f1e4c09351cd89365bea137c26f2bd10cee02d833a916b1f9445a46cb9f661b2a255c591095529163f08a44a21708bc885461183c6184217bc2f7239921f6038887c8def13dc17d86f6a41f22fc8f9520788322d7a901c34d278547fe3798df4a3e713648f9505988d611b482c4e2d85c20b740ff8289051638b28fbc0ef2ae1455e0fa9156a3eb16642fc51f38a2a50628f6c07307623742846d08d0111477697784f2a3b71bf4a2e51d98f060f0c3dc4c6f80a2133a621cc4318de081c5ef519b8a1604a24cfd19b06d91e063ae899e8efb1e043be88f296c30c045b051d1857e39d2843c207210d46be2bf858b0f65069e08c91db011606fca0481a6a3374e0c1b549558b1a4a84b99426f83c607841374677835e05841a381ad073a00a4aee82890cee2554202444b8612112a8c7c6fd26d1462e01e8ce08743106418295a487374dcc7d6434987420efc1cd834904f145d60859520a26f1e2421c9638a2633cfc7e885571fb527167e88f3f138a3f6a887c7890872443a3edc7db22231f04745510f8fea1f72886cf691f4a08cc6e650ffa54a15ba6d4c46d1b51230600e81e3002a07844608271065a0272876c62321d943de1bc8f98a1db18a438144db8a3a136a875c3090a4a1c7286cc3a92d25435e8fe8ff8a1a31b6404450bd8e2a3fd2846c6d91a0142063bf958b214941eeb78854486930d240df4dad8fd238923c2cdad0f094176328865b0f711d3685d94d90e9941662888128a097028c717503f8efe1f7a712d3310b1650ba570d11b094a3892242c51d076e121426d4adf95c22b7a6fdcdfb17f540f636c8be4a07740ec81e905105823a3a81ec2bd057e3b4281dcee120d20aec8ba4dff844e37fa819c2e105b213acab24b47a456158a283c00d168d136e2d0807309b502ee03485810bba141c05d4ba1a9e60b645d050318a424f52815ced722fa0ab486a5021808e010408d4fe9894657da7f1c4e71405150e2ce85429803173c20243e78eee4aba14dc3e718020a8c14d4c019fc6413a1edc3db28c50c6611682e906323002705c0570cca543a534ce1b0546382a497ca69221224bc75d4dd588da37527f3c5cb0b9e0302534ca6921aa0ad47554fe387ce0a7481c429ba19a0a6c8814a1d943a3f8c15182af1f013f8e7a9829d1ea128767ab8f8705363e723a6c74d1fc628748844fe3a9ce0a748204fb388d611b428481289f3f40cc7cf8fb3053a0adc8154fb3a07a0aac8104f9fa06653dc15e96ba84cb0994b054f9181660a527c4c509284252ac2854ea9a9ba080a2c9c5e50b253a8e751904521860a6c8794ea39d4642cc15790229d470a8c14e903080131b040044dd588d637540944a69853e0a7476b4a6794ce3a8c754829f14d13aa675190d1056a3aa2751c2b705720a847514f59a7ca3eb27a0c019002214ec0504dd58a6a142a5fcc0051f9125c6291847109dd22360028f90817b0a3cb4180bd039d21ee2cd85f6909f3ffc7f784a11fed102e30b940283db10ac0f6840b1eb11e1e0fa80888ebf0de47d941ed885607b47e746b19dea11620f6c42b0f0e3f9432186b1043e1d7c0f646b188561e1c7f2840b1eb222347cf887b20761fa43588fe30e2a2fe2358c75f0856102c7ac888d1f3e21ec81d87e91f9e10f41f286b10c9e3f7c42781ee90f7088411c823710f52236215840b1eb21d7c81d84571f82223477a8ba0911b08f4111823b10f73f8c7b895d91ba9102e21587871fca1d7c21e83e508163f3c43d82c505a23e2473b80ab249655b243dc75f0111102e215845908563f3c3af843d07ca102c1b28fe68817102c446887b06c60d5c7a088131f651e1e2158fe90f0e3d6416682d712e11e1e7f4903b0fd210ac95b903f1fc6192c8258459079e1ac695b842b0d62493c3c39486a0973bd422b928d1f82088c7b8503f88563fa47e7875f207e115c7cf82390c7a07b621e83e503d940fe7e08459047a3bd27f4c42b1fd21fa4375475f88561f0c14c875f1fca40fc0f086572096560436487e90f0a0094149504b88560a647c4904b1cee0aa47e7504b88564cdc495503f88563d6482c842b1eb21d7c7f294d91cee0aec7e7475f88561d7c7ac82bd1f9d1d7e215800505323f3c1608e77009202cc149861904061d7c070503b88563fa21e2c42f078926ee81d89bb1ed940ee81d8fc704463d7a81dc22704623d5280cc18f02b61d5a7cac7071cf507b642781ec82d705ac1cb4f4ba4ea13e41a3816b8ce605aa79dc5d32d213c5e9658be09deb0c8c18e8a609bf72fe433e8bda94bb0dac3ab81b9003656da52cca5d0a4a29620b5c21704321e240b5451b8a36) (ReplayFast.packedGroup 6 0x16740aa931f2a514ece3418521255d4ec615c91029a6b006c69a5319a63217e29d7cb9d16de2e7ca008b4a933f079c0f0899ea7171db41b953878a7e048a9b8c1e7271524063ce8900a67b17d429386812631421e20f9086a5ff3f347de83791efd15de2bb92fe969b5b2c5a651218e0e4482593cdbd1d92091c772477383ce187c0f086310ee60db2591c6230816457a58fcb1f0a4a2c9a58fcb230a3e2c7a929c37124a60dba84dc3b7075e2ee2494c75d12513316183841f26e10fb61f68cc512151a16ae2909a84b3089c342409f84ae027a10dc25904351fe614f87f8968f0ebc9c349098762242228accc10a29179e2f38b468a13042428452b186524cf2936c02b24d90dde1228376a51b18dc946410380ca040a068c24d01a14936082924c9563044c0828ab101b2034c9794a5da6aa297280cd2b12031382e1198e0a90af0bec42b45c78466171a452c4e91149236617388d8a7531f1434b87b8964f145c5935363abc608540b39362a74b00147f252d3aa7e538ca0d521b84320e5a3e9c3d70eda52ca3e0c5a129390efea3387e10efe0f5c1df85c10d5207143b694650f0a1f4c3e043bf8d520efa225c41d0895327e2c88c9e9e97155c7d0497f886a3d2a3b4c51f0de625fa1dfc3bf0f121f8427992d3118251943b4876d1b52486c9d2476f8ede16a48ec53a58f82517a444c19d0a4e53222e0c7e109e516fe21c93ee87e717042df888907e52d4e31c8b52a747083c524509baab202f42c5909aa73f001480552d5805a4b529cec2271c114b963c18161079a0e723e0c7c125c94dceb5595bb0199451e9b98b38a1eb43d48a3871522894e6603080a0a72f0384a1180af0b0a47c2484c16f12120eac6324bd397a606dc59f4acf959e06dc58a48b38d0222cc26d539582e6373254acdcd1f4a08fc7a9437d86fa2a52662d4212a4117be2f78cc4a70f1ddc9eb53838f4609d29bfd04d1bb94df63d18276871b0e3c1c65379973a00346765373964a003456a536f81c653ba9b4cdcd1f4212947d2534792122b9a722c5e9280a180a51ec0051bb928de5508073147928be51b8a2e9c1f00bc11f84a72bf2391235ac49b0d69330e7078cc2a337185c8cd494392862ae2506caa1141a2aaa8cdc6210dd933ce36482cd0cae3aa2673c0dd0dd5151e2a3853e99ab15ec2c3958a99970414a96451599963354673851519e5330e8b78e33094a459a660ccc11985306614f8ece956311ac236919a91ff1b240f293412d1a4812260c4c3008a1acc558958d09810a4621382908fab02cc9a3450985ae50fa24ac5090faa1254a5741918b0a064218bd07f1ce90bb632082ed0e160ae460c88ff062d0afe15f8ed6a6cf093c3289291a522581a9aec4f713d14a4633895d700da4a429abc6732d6923be30b86192c02086217bc8ef05ed32d614c82928e571cac65a534f8b165302413c82700ae57e265ac66b196948ce02f9232a69b0004104534980ae5b6a618cc31040e3172948c06b25214cf6328832322ca080a82ad53d20a94cb61b487b4a3a719ccaf3821900324d648e75171a6b654f282ad133239d2a6e54d8d86a08b430c8a082a72089413e19980dd067138d682a82a721a5383e7078e349c6f1da490d4e35a2d2129c7184e0f8942128c71a4ded9bda38dc1538e0e9e4b4cb48b84e299c5241446f68247208938a6714823b047a38d2714d13f047e38a2342c6650c7a1a14a9295989477413c51d47dba3a61f6a783cf251cca0afc7835339842a085c00c9616a66318644b6509b8fae5a343685077a0ee426a827d04f044e08cc6f652ed9e0e0a9c788504fa0a238d41129098983f4bb460f87dd0afa5c2a07dd4ab2d0602e407d806500d2142497880fe976745c482782bf1d9d03ee5d980fb0a121624978532da19a0a9c8275077a02a0a9c83b508da11a33925a3c5a5168d4ca636791ef29760a5a993c01900220282992c29905214bd6328924ea5e750248f8410381720734081475984e219cc7a443fb87f61d641aa40d180865862066d2110739000e066800301a14bb62c185d30fad1f063e187c1261654bc108843a9303260489552e58af615f433c94ae9c3302e470c52e38af6144296ec6bd0ded4b6e3ff92d69a6f36746c985571a6d22464318890843719c43d8821a813f018401f8113013d4b661598fd6a5af0bacada447f893611fa1bbc4a506ed4b560b996aca57f1b3c95c40cf819e53f4acc40cf806a033a95cc2c729791fe605587f8a543131c95052a7805e574472252a3897a48aa950c72b250d4a76b078076a1e31c949334377806218ecaea950b2b81027e878809f096e13141bb494392862aa2946c7072b7d4a2632b82d3216d496e054925a981b00dc27294a101a1221e01b82b909d23034725482b8152221c02d882aa50f19ac13393cca4b3496429296e094e3172c5385271830e06d292dc4a124b5498e08b8548a4b7139431d80c8a4b32aa42938a98a4af1954a20421b8f42086a92acc63186a081c5e74e2d8c9a1bec37c87c325de59f44798e2c996b14148f744dd89ba2f3c65a8307186948e642d9238a4a30a64070524d807e511266fd6f322f133268b296209987330c664852319bd492e2918aa6a4834e645f94a37946e28f291ec6c90da64a4c14b50d19a0e43446754c878c3618a43734b71990e06dc5b85237997e)) (q (ReplayFast.packedGroup 6 0x7b60b3842f05fe072c22c831d085a184451f83b71f82293c973892682cf059c1c087f1150617640e58167294a0e0463e81cb294a1fc43f5856503da45341db867f27a117660b38381010e28c21c0c16726960e022c9c971124258c21c0c1670fe217cc2c98a2f039652943f887eb0aca07b41d5914d0d6e072c1c0915d15425b2c54f4593810e059a276c0a314d504d609a81330ff9107e51c894f129a4b421dec3bd258d0f762c9892928e10eb651f895712b64b4217fc1cb0d61059e1d68a8102ce0eb40e587e5133a292420f92b703961f944ce82ff07ba0e0454e43dd94ee25344a787e50efe16cc1ee88b50ec6296c07f8aaf0756081c0738f0c883f4adc3f282ff14710eb65428167256e1f942b381cb133a396a1c0c1cb03da45341d5807320950bfe0e585b72cb2051423082d1203107b60e58ef508c1064e8498e090476407a0b3cac302ce5c0c0c98a492702064e5428193149e0ebc0b385eb03963f343f4814f2d2a5ae452e930103ea1d742ec948f14a5064e0c98a3e82cf07b455d81ed03961dcc0c982ff08620e0498896b92d461164a8a857f0b0a16240b3831d1dea5c2c04d957d01ee1514b5386b70a2a22148459153046638aa17fc2ff03db072c3b9819303da10c41c0931108b215fc2c2831d2e160eb420f81cb08b23bd4541895314f236b447f8a8c883f072c22c8ef5033e074cb5c9515160e25944a08af7040e36b407b8a8d083e151485041ed949e2a144df81ed151d064e99a880d028a59640e596ed2e0a13b4498966308c21f4482c973d2cb2051499a96ed1262064a349cb230d2524c60e5831d05a240643ab85b51a69064e0e581452dda11843f4893103ea064c5918f4892632b0c1d6ca8514c22b0433f83ad12611a4e7a486af0d26353a351cf490d464ee24c8c46b08d2132a493d47f151d23fe1d590868f7f1efc89b4885876e0eb45824847844637da3dfc4f92b564d923bac1cb2ced18461e291df0b6a572479d93ba8b77178c2f08ce487a74b2c5c642ffa70229220e5c1cb05fe0e06192953483970f4c17f81cb079e0c94ac980dd07a23afc1b183672a060e045d043d3879e29840e5c1cb2b26037417f821f064a0f4475f836306ce540c16c83818dc21b8c19280dd0b7a0e044d487e928a223fc90081191e820a5a0e5c3d3039511e63f995548397293c561838105fe0c944dc8a8f1c4a2a144429345108e249c0e5877501c616ec8c78aa288c70d8c17043bd828e11e472442ff87a60bfc9a5846305fe10b41c083cf2d7218445f18bf317ee2f144c88993176e14945d6841f0862552c7f09515077a5a8a308c2ff2d72118c3088a25144e552c55f461185fe5ae41e883cf2e06118c30887bf064654ca3dfc43107025a8ca228a8d2376162c2c4857f2d465454216933f0fba1efc888950906aa5a9c50691388c230bfc1e78463085a0e0422984572d46184406e959306c653ea308ca8d150629e43088cc488c70bfc9a582ff08c60f3cb5c8995132e552c5304463887a17f417f838108c619fcb81842d074624c65428ab7157a2ab43bb85e10a4a4aba231c32301ba564c1b194fb08c5230e9658aa8877b03dc2a242ff877a0bfa2fed2cb19d90e4e5cc800d19d50bfe17f958f15860bfcac78a8505fe31a41c98a4927020e4e1c982ff149e0e0421e83cf0b4617ac1d185d91e2e296496f85fd11be238c0808a872896169c5de45d995824eac242c5e315590e4e1e88a3e85ff0e0417f848507260c8cac983632a06037416c8d090d9229ba1c9c485157e0f3c2428a5f07a2121417f8abb156e0f3c6058ead146e1adca3b8aab15422d341c9448585fe0f441e789312b2604c42428c7d177231ec5848c79282a31b4639807325791216498959302620bfc1d18485001a4de45cc8b97282a21045c544858eee24c41e8959306c6540c06e83230b7a0bfc1e78b2d0bd2505446191330376331c8a3937917ca33242ec84851842338a596c2ff19d529be2f4957a92630bfc1f3ca4f001a2ab217fc3d107020e8c17f83e706460374ac983632a060b643648c7f026232741f380dd0be62cb4a75893115a629bc471883902f601c4745811894df2e6c07c8b8e926304c49878b3887cf54442f98b2d0bf2237c0808a8d1506512c52642ff87a20f3c1c083a31e860c8c06e959302620d8ca8182d90be62cb417f8b09215231e4a6f85e12a350bfe2f98b2d05fe433c0ab930f172e4ebc5a58b9d0bc224c433f883b07ce29bc0bd50cf95d22cdc598867f0bc20f9c2899205023d0bfe5bc8777178e326c17f8b0e9e872a1472dca8f149e26fe0ce8421137d392691d91e0926b149449a4e2594f62a148678ac2952b2a549de8dc7048a3d7a046c08d0232048c297962894830d8c5204dc59e7208b47a14b459cb639242ab8dc490932e64675800d1a1110a69208b448703212421483cf085a4d8c1c04dadad724bc42c485850afe4c842148793024e295406b81b487034bc421495210f2659fc1e787c3256e59946d68e2500420d5cb5c8ebf2812037492692f9070121261de93c92cca0d644244989adaa26229e4d66506b2564c52781eda90207b2537c07114dd008601280208ea308b46e44021803200440108750a77b2a5411c82371bb5389622b8e249b47368ca0053bb82c21e244aa83c48ea31e4c3a853b985b20b8414586e4a63f) (q (ReplayFast.packedGroup 6 0x4a407c80272a0a256a013c32512b603740134325864a03e430e812908da18ac23580890dda0f7c2988f891f661cc45b089b687bf187431586ed01120c9407c812908da11acb3587790a663ecc4db87d10602009cab585e912562014883402781f217cc06d8017004e009400f8a2d141600342318984864b03e44f787eb01f204a4a8289ef011a022407c8129002e11b4315846b0c3a0c942988f890dda5b9c3b183df0656080a192c9ef011a18ac30e86e72cd65b9c37440f9864a27bc4db8325111203e44ad88bd1ba903e642f86f1144622242cd8a2b141603e4292830911d6239444e891514421c749db89970cf62804b2d89690bf60ed44e6844d25ce10544f0485f944622242cd885f01b60c947d990590a2617dc475889d145622f4507910f21b2273245ec129002e009c012801f01ea06dc4c2488981b628b242fc5e1142d0c96094832510be0b740cf8b2e90bf0c944a747798c5618743738025002e0384044829319751ba604680890c560094774917d05520a4c87446098a42516a192ca170bc2036c6a0808d0112217c4ad8a2b01b628b44db966b14160c0ca3480f90a4a28044728325122a18222ccd31312b5118e0cf943a85bb036c45e8a1a81b7159c575846305ba217c6728a1513ee166406d42dd85ba256c094846908da11ac297941d0216380a231c8891446155423188c30de2256c16e82fd10be178437489f3141255842fa933d11ca262c48a831f2cd61c6a374c5910aaa118c236895b08d604a416e956b10be036c4fd845f28e1118e16e895b0252005c236877881b71ba446186f105ba0bf44ad80f90a4a239448a80db0e3a022418f89b708c62804340899691870b744ad8fb3021e41623bcc5b3283a042c78f446392b604a42d9852f064a2644378867b21d50b7630e885f0c561b944ad877901ba59644ad877901ba0b7423186e90882230c42f8129002e189430e801f12ce086435980a1190a23c43fd898e9187217c4ad81290c4a16cc2979649064a4ca43bf87d114951ba637489ee88c7256c3bc80dd08c606d23bcc62b004a0a4c64180888dd3217c4ad862b0c3a02343748129002e11b423588c32ad60ca410187789187217c315861d011a1ba4044802505261f9424448b5894a4462444c95b025214cc9fd485f9352256a414c4a11c7d201620389e08ef70af482047798c56009414982de8ec7299c2b4c2dd011112263b18569217e0aac897435586aa0dba16fc2df07be02221c3c5b5012a5b92104c76d20ba0dca09ac7c3034a312a099d6e3036903ae02a8133005a4d142a58157026a2014414887f01d60ba4444838681d7217c02a934501d61de44678387091208223bcc87f10be1de43bd834506fe0826115820891130dfc3bc8344910b14eca83487da256333c1b945ab829e17ac2d5957907a25964406953108d2063cb6293508ffb07f49c547d3876235223c5d16523f205a40b293de89e71f84279864d0fa638da3bac93927191dce1eb93a887db10dc1f6441f85fa107c21747638ad20a7415b90e88d635c943589073055640ba358c2a3057a43a2349ce55044a42ba308c0ad067517f62ec911d224e1c2489445d98bb21c4c386912c8bb3448488f442facae1c4438b91aa883f1c3c38c91a687a721f46ec43c784663a0a1d6cdbd1d2608fc772438185563c0a1a8c3511cbe0b047854351857a0aec733432386460af415d8e7c864739ac1608f60863b0c7415782bd1f4d0c767a982b71ec10c5e160912e85ff39c473a82af1cd507d67cd82451ba1072e05c94ab23d617720a4d0ff1f3d028e83f955d062d02360e580a306465c5405181cb011a10c4489408d81460c8c0e5808d0fca1182052c59d106a54a40aa817711be01c4080936f023102360518323039611843f580a32b26053c18e808d01460c8c0e5845908c21f3c3e8842f06a20bfc208959301ba16f42dc9165027e05240fa80a482930eb45cf40a591ee0f1a046c0a30646072c22c84610fa210bc1a882ff2b2603740a4808d0702025c8ab8118811b028c19181cb08b2037404684610f9e10bc2de95930a9a5b7c052438181ba16f40468411027e0e041d68b9b15a62db45ae8b4917260eac87d43ad875a54446858b39193a314c49a8cee875b31345998d05192e33a467a8155284d0d460518323039611843f582ff01460c8c0e584590822564c09880dd0b7a118421e842f0fa21f3c18e9165027e053c1d6835103eb07d434943518b7223dc0988351078f03bc08c95752442018c9cd8510875b03742de838106a207d404b94fb02310d461a883d315aa2e5c1c98b6f172a2d2c84d85e10f150e0619291f686a312b41c985fd06a22be45878b25284e2caa1a8d09b13350c96094852f1f6502960a085a7241659bc93481512442029408c431dab5a028a17fc0a306461dd20fcc52f2c8507de92c8a9d24962ae20f6c1f903ee0d420b3c68119b9028e0b380a303964912051c0a302ce10b452740a3863a05bc17f894f129a07b455d8167085e4adc3f283c7151629dcab18a9d0846296c0518e40863b0bfc0f6841f15750bfe0f68ac3075a05544ad895702ce0bfc95b83c729622b0454789271546222455b42ff864a26e20f6c1ed02ce072c21e935f118507b60b3842d07261c140e5878d085e116417f831d0cfe07b42a492590d6e454c1db9685147d) (ReplayFast.packedGroup 6 0x38614c80e095174e3c044480585322012451c2991145009e14c802695130a648464a8785324e5a3fbc2990fed233e14c88ce91970a644654135853204d2423c299108d072e14c81ca95070a64a7f41ed83da02221f6c29907d9052614c81488d471a8c0444a81a9f60222010c02101110236046808894ef494c0444a758532466a537c299287d259e4b380888d0b0a6434246278532189a535c29926ad23be14c88ee94cf0a64b17429185320a423eac2990fa9299614c95ec94bf0a64b044a5b85324ce207dc29901f5296682a808894ab0a648684a538532321a525c29921e125a64b480888807100c0444a49a3920222522d32f011119de33b80888efb1df4044417f853205fa51cc2991d51099614c8264817b0a6405e45038532140a51bc29925f928c614c960c9427284c04449a78532269a479c8f3011128be14c9686945b0a6493340b1853202c2515c299216d246e14c891a88eb0a6423a4a27951202224e8c29913a1289614c92ce93ab0a644ea4a23ab5a0222510c29916e51b4614c86d0943f0a64a554a1ba59a022248bc299122d285e14c8a74942b0a645ff4a0fabca0222506d6b90111035606a808894170a64a4d4a09853257ea500c2992c1527ee14c962293ef0a64aac49f3853250824f7c2992425279e14c9682923b0a6448e49e185324a024ecc299254927369008088937f0a6490e49b98532485a46ec29911b926de14c91ea85af0b5c04442d385a60222165c2cb01110b46168808885ab0b5404442cf859e022206fc0df01110b361668088858b0b1404442c985920222163c2c701110a2e1458088851b0a3404440d781ae0222101c29904050cc614c833086670a64199433585320cd2147c299051d1b863708088864f0c9c04446eb85321baa376c2990dd90a5614c829485c30b8404446e38dc602220ffc1ff01110b6616c8088832b0a640ca431f863e0222144c289011113ae27590330111079e0f381e1028a0f641b545c3a586210c2bf85c308c504eeb2c83d9027526a604387f4933b0adc770499785723f5a4c9ce71056e39f24c8ca3714bd094e04680891f222fe44469235000a4e947ff8e1307d22f141238231147a3de4af5825327b50386089880101c111a604684689123216c448498f805e4a720d8c1b303610c7618e8fd71eae0acc7ce43878d9e18ca00bc017070d1e2e00b878a9317005c5484985802e2a4a1dec017077907b600b81ec81ef005c07b43bf802e0efa3b9c0170ee5260e00b9372892b005c24a497d802e553a066c017019925d600b8a5492e3005c9794969802e38b24b2c01723b90d2600b83488807005c2014677802e19da3bec0170ef9069e00b81a692bb005ca28495b802e4c723c2c0170f0923ce00b88f2837f005c0df40ef802e03ba4a9c017281104ee00b813a929f005c522494d802e5cfa4a5c0172919251600b929a824f005c0934943802e4e42137c01704dd250600b939281ab005c06a4939802e484234bc0170d2d02de00b80b6835f005c0d74935802e4f1a498c01723cd123600b848c9257005c9f14929802e5182493c0172929248600b94669227005c9774151802e0542347c0170d1d23fe00b93409187005c985480d802e4782352c01723951a0e00b91e88c67005c3194029802e00a22c9c8930d1a164a2e1c10923e1141e2838be08b57148c36c91a082cf059c685868319b5059e33f816687b70d741fe43d187a205140c588c3002e0f6c04680892cb216ac406813b0b861a9447bc9ad1905170e046808906e6170ca0f88891f3d1a9604680b30d4a497cb0448cf8c3e287a465d05d119500268148f0920d6002483145bd8b7a2eca461c1112cb116f62de82bd05823a3245ec29d1bcd222604694bc90bf449c88282c11d69211e8cd968e904f317c3b48c1c901f0af41608e88900b484c16f477989361aca108c397042205aa3bac017281246ea374c67316051b9e16882492c111abe0178225104d064e0c98945045e211a30ec08d0c56022215fc2bf20ae3a4c1609072857f187415f917c8c3b0af430e46258c4a0c8a315cfdd1eca0a8c7cb4625ad02028a30ec2bb1dd116f683282bb1dbd0c8e19191d08b333f4c1608e788a9312942e3453198fa1b64639446dad823242235c08d2c1901f64a1807d08d6147c553446b80fa2a92234d39f011110b60028ff687bf25d410789d8875f1f0c9fc432588c6041c08a8e4485bb17a492381152a790b6e0f281e10b7a53cc044429385b63e7c04441f9a266022206ec0dd0111066e30b954681d74fcc46f819b020203ac9b04129802e0794a5f40f99c0e424411d901c81b7056420d85910ee90276ac98088804f457c407973b040500962ce815508360e9c41a817c803f055c1d792d2802f256c4d4802513de005c00f80251112009c09484692af259bc2f589e70afe23b416e81b712ba25f48e08982803f009c06d81f90251005e01384692af2009c4f38025004e036c3fa966f004e036c23480170c4a187400f85a7013a07dc3578549234a464c72784a512950096012802713ce0b74b818026804b009cb3785a7140200948188a0a804b009c06d966f0b4e28040468089111218ac01286250c3a238c45b80f9139a10b41498da9000a28ac37386af17e103e6013966f0b4e2804234957912d22224094846d08d629942cc8a2a804f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fac194832f041a115404687e507b60cd475792b9146e0c8a19ac32f011a0cd43758322866b287c0888115020e4afca6c8a210a1a0dec2be858709a6145203ec20d011a0cd403e87e9078903ee34b827480fb1fac19a820d08aa115c04681e5143e02cc95f8a31257226dc0d28619070a01f4b51894101f61f5443e83732cea1d1c3d1944880fb023419a80b300fa287c95f87eb092e1d1cb788a672e1d01f604687e90fd60cd410683db29b201f21edc08d066a1fa410683c59806268203ec54500fa2882051c0a301190ee65c68ebc866b0ee404683350dd50ee6046820d06450dee3ef94870da10cd6106808d05eb1cf4191425397c240ec11e82471b6238a41608df2841b115422b820d06561cf43a187ef05ea023419a8a5f25520f6c30b861904a50bd6046832b19890bbe8a082ad1d790a3e2538ad32295083686482f50492097c130821f051e115422b808d078a16ac1b4808d087a00147e493a5147a3de44468fff1c260dec02b866505de0ee442e820c8b57001490643c5851e11541e283dba66e0f6a1e2c2f50652023460085ab14de0924147845508ae00147e49235274a3bfc7bc888d07d20dec17c8aef078a306a2d5c28f066b32ec04642f5851e115422b808d066a26fc1e887eb2562325c643865b09fa32ec4df833505fa044408a84cf15be16ac58c82f5207a48341ae83fd21822ef45df860917810bd619a8bab000a0bd258ccb1919b601cc51e4b1996322eb4906835d07fa430417a8c269633149c0398dd88b5726fc2678a551a0e48341ae83fd21822f0c64585ab191d2b7e59b887915be2c8458c8ae50b571a042d54adf8b762c7429395f515be464217ad3a5111a32ec17a81071dfd0a3e22a808d051e0ca4662ca1113f606d41ae9170851f567c22a808d11320a3c0da8a1f06ba45c44fb89e720f633142cc828f13ce287c4fb8cc520f63fda147c5e9051e50ea663cfe5058239da0ead1c703aa254a147d53d03460a3a662c51300fa47540fb4c978cae321e600820298d33e347e982a31eb9313680982bb1d2d0f6e1ed93549817302c7e44027852a1864314802698973e5473f4c0b9f7e0b047394c01809a01240da475f86f61d7a5ffd063057a4682510cf5d1fee0af47e945dd944217725a6c5850b02154c5a64bf78af615fc03743819e2a4bb415e838097e73c945f982ab057a409a5f9d0e1054641925f8cde7055637ca1c0c3811e292f9e32b804d04052f8e862913f05520a8c76189ad208d2f86407922697bb408c75082bb21852ede873917b054641c25d9cee722f60aec8384bad8db2331a5d0c9412d9d0fde50f83f716e511d699984750be60f9a5cdc6c91727195c376480f901e3b1415d9048971f0aac7744b8d9d420a8c7444b73943e1b44949828e8f2f1b24573435186a23c1a18bd109062e3aea3a2c73d0c550e0e3a2873705c1007e0ab844d1cc2225444b889b268a22dc41c92f707061e5c31c801e96db3f7480582bd1ec92d8603885428ecf0ec43b347c5874e4cea37ec6c92e41199e2ce9552892b476c2eb87e10dfa14d4989866719aa125226cc4d90a2e107407384b1039251ac2b995508c63178cb9b417582ea1132152c6310f89033e15280ce91970d8c465416782ce37ea5a1d58705252a763889594905700c454e42e985d220aa58ac03d26350e1e0f2838685230a4404647fd87ae1ff2284c0490a112b9e65a808c95b353cc16c498783c2012416b925724a258b42d389ad0dd6261c24985eb0cae1bb4363854d0d8a20342ee497d925205748f8818d020a596233bc3c10ced03ee07d808c877f13cc1df48b38a3a22ca24ac49512f9100e3c9840292374dc448d46cb8d9653ba2b7cb4317ce00345ee42e18ade0b82463cab32c222932456c5cd18011fce30f81e10c5a1bb47cf46058fce555455b943715462ab42f486050afe47c407196cf29b604c4b1888c7117647cc55a44758bd202343f988ad08e929a65348de892134d1c56c890915cd0a8669e82a1053a0aac6b842a19ad60a846cc490992122c525aec78705c12d3603780288eab1d54a064b49a08a2d2481182bd218d2d2615182ab20912cce54b8407151d0ace1598d531aae0adc6aa42b385660abc15e8d70856736641598d6a965f01740944497943e27bc24b47c592261f12596c4e323152c8e7d18fa709c63e8257bc14b027e00a2309c613059a483a17fc34707c50ac657b82ff056a0ac257bc2ff1f3a0aec7a94aa9827e052c0944a8b9b9237341108dc6917f3b7c15b8eb28c27195c554433f90c621dc19f83410016184c1424845835e10120c8c57903210e1e33583868f0b0d1c5454575868e15d2260c64f098115ae7e98e7905763d72258c10111be211445f8ac70ad612c2102c2051b41111e47f84470f09096682d825923112bae24d80a095a712942508e2a84b3428c12c8ed8957f57448da456180825914aba43f3833a105c2b0889507e6239a55dd23f0caa1bb255cc7e126e92abe06e8327024525d62ce9316825f04bc014414d829a15340a8897100d225d2528c0dd14a117f632b8a2c885f190493b441f8bfa107c38a842e955319443a54aa786d20d7c9e14aa586c60d5c9e14a9d8c7612947054a9381da3f9a2acd2bb0ab12a46098809c8d4703749738a270f0e49943514a8da0ba1db41b64089a872022214cc2991f21) (ReplayFast.packedGroup 6 0x2f9c1ae8c0903b61014364833e83b70b4c05186eb0e7a0cb45998d9e832306441ae8be8832335342a680d1106606442ea85d3054248a469e840503b60d04055842f0d7e364c9178d7c885f48a42178d3c86831534068883306810a862a680d1106606442ea85d308ca0b1469e840505420d066928d231a3e0fac22442a18ba6175416284051a7a160c2c28341073a15340688833085e364c1508d88885f00dc274842e88cb160c2c28341073a1534068883303221194246850906f2153c1608d9309d231ca2a7c54d01a220cc692971718e510be90f8825101610ba284cd210582361a246cd7b0582347a232cd5f0582346a0c8c19108bb0b4402481e10baa174c2a985810b0a101419f9229016618640148a2b00de041c537419185a20fe469e819106d20ee41558d468773160c2bc8341135e1ee41fc8d3d1b0630946cc83eb193906461fc8d3d135e0d042a680d1106611740c884651b4e363469c8d831b563464252817307720fac585446585a20aac1dc445d924a0dba1fcc2d10092078491480b3121a279c30c8a2b16990ee64d783410a9a034441985830b0a361c69b8d931af6365c32d92a9124a1b9c8df8d1515360e746af84a506f22bfa1a0c5c90baa0d8c0dc433f8baa174c95c840483b71b446cc82ad1a4503462a6912b01a103863b58a9681a3126c2ea85d317d20d8c1ae80e1011a1e1c22e80d10682076c6b68d6b1ace0c4c2748d1d059634f420283eb19122f1c20683a5067e222a189cca717ca0ec40a28b2483b7126c5f4836306ba03843c3845d01a20d0404683b9059634f40ed83f917a9076e046824304820fe4653831303b635f46c08d1109c6131c6bf43139b260c4c68a84e3098e36521fcc4451a8d0ee624d83b9088a364c4438d2287731b5c6538bd5048609041dc8d251b4a345c2638a188773138c2748d271a52131c68643419b0e35a46c48d7903b634f416588871a41076e04685d50ba609ec1f5840519122f1c206830511d2222a068c45d01c21e1c0468be906ba0d8c2c1858501a20e740ed8d3d059a36646b88d8d088a2f5412182411b56576468c41db97d20d8c1ae80d106ea117407081ff06d2126c1a081db1a850d066ba8d6d1ad6359c6b887530c8a0fac16b833f068234744508803015600dc239886909ca0a146bb8d6f0d7630120edcbe906ba0d8c06880e10f0e076c6a343138772365a0edc375011a01340f0844503b6360c16b83131b020ee61218bd4862709ec2c18585073a17542e885530a9e19c46c292490d8203044c1831283b711141f5833f24c1034622e80e1011a2fa41ae83630baa174c0ed8d3d080a034416b8d991ae236346c1844507d632220edc45d01c21e1c0468be906ba0d8c1668d991ae236346c1844503b6301c6b241db8b0215e4b0395db09a103460f08be9009a0d8c1b4835d01c21e1c22e81db04f616042bc960701a10c4e6888d3104820c4a068c4d109960ee40a280d083b702342c1857903b61ee41fc814512110fe62e985d504f610146c38d691b1635e46ae83eb045a2f1a0edc27b0ad202342a783f9098e12346908d691b1236446bc8d5d1b1e02ac23286450ea61b040ed886d181d1236284848d0aa21ea468d448d8ba6175413d84051ace278c1f5848c8f53174c2ea827b080a11142a88d5b1ac2358c1f584e51901154622282e304522e8a284cd6b1b0e348c6af8d9b1b2a08a454e43f98aa214246b58d231abe34541fc8d9a8aa334846b48d5d1a26363c1fcc0ab04560fe2284c08d0a12174c2ea827b080a0fac2a8844513c612322a8cbbb18aa278c1bc82411a1d14266b38d111ab636142228870891b2ec462a83b1028a2bea22ec0e105a23022150cd7d1ac20fac1bc8c5881c330245f4804d03c216042bc848d01c20a8444c80b308ba04240898b4d09a2093c50040e197d201342c08579135e1344265825f028a0382246cbe90b0215e45f3848d04c24a24268448d97d22f9c1ae836903c215442848d931b3a35ac6bd84650c8a1d4c3d48a090a9e12341278d151b361aec6af886117ad1ea65f483630a12361c1b48d9d0b062f9c9418657009a07842e985d10b0217242bc84d10996365c41f811314961e3c5438d330a22231a284c5810af2142426884cb022622641dd450997d22f9c1ae836303c217542e985810b0616142bc8a09251e153c355824f099a56042848d3d080a0a746b38d731ab2278c69783eb05f6306a368c2ab055234aa22ec1e10aa616042bc84cd0996282422e461d8a9a2ada06bc0d70051117604180d4877317542e8855301060434194c0c100510a7e69e82a91a59032632280c885230ee41548bdc8147028c364808d053e0ca422e87f70dda194c148445d8c3a01f422e83298146023448b861d0652114424bcebf22e10a4614884968c3b023419482b1053f028c3648b930119028e051808d0c3a1b44154829f1f391b4605183291ce20ca4046861d053a39d230ec3291cde028c0468f81056a3e1a051c08d0146195c643832b0dd50f1613583c481470ca405146098c5a1bb22a2d103057640e224bc36d07ea457a22bd0cd1832440a22ac08d079e080a1edc4cf2c5a25242498934878b1ea494c433594d20abc19a437ba37231ea19ac8bd1bd10ca604683290dd50cbe22c807d08b90ca63f494d90c3a593c4d6420d810616e4919407d80fa)) (q (ReplayFast.packedGroup 6 0x178c622417791a6065c3b5843d18a20c3c0048c4f05fa06fc5af81b718a607141e581550b3a26d42228443106a05dc3c38a2700e2022413c8fdd0d921a5c3d1944c838b33e43338c22837f10f40048c4f0b3a037404e93d30262177c2fc88e3107253949ee8c22832f234c3b582fd087a0c241808a290012037468387871446022459b8197173a02748fc93d30f1604c455485df18fa04641d38b60832f0c2421e876b060200246838a23166e234c17e81b71a160f5c2b38d01237a237c0808a7d0d4619a20b3c16705720ad48be41679dd20adc76b413798622f22067c135142903263d387f4811f1294332842f0d1101be7e88fd91ba63f547ce83771ded00262f480dd141e06ec2ea85db001201ac60085e901ba283c0dd85d50bb6002403587870bd2283c06e84630376175400482db101a023c037811900d2019c03292eb0246176c035809d23f60d741b186b711e204dc2ff944f17a501be975800901ba0b6c2f481bb101a017408f8a0f0baa176c035806f0ec6195c04e81f9034206fc1b1835d23f6021c4d9808f08c61b9436181370d6e17fc03692330f121f3c0e2408f8a7a2abc02e89cc80df17a406e8a0f037617542ed800900d60b6c0d081f923f60a5c52c862100de1fb429e8aaf037e184a037c5e903f2283c14b86210c3203740dd85d50bb6002403582cd23f601bc51386b280df4bac2f48a0f01ba118c0dd85db00120b6c40685d500d60b340fc8a59013a0d740d0878706c601b4037843b274e24e4066898300ce0462037c0870be65a44220890921ea023a036c4112d2207c2035c2d9247a0b82004c0dd064e4594004861f03c2079431686e505bd0026193831f05fa17a406e81bb0bb6027453891fb010e20340298c2112b201ac1d18ebf06c60d9c97583e300120b7c52c96910822033c2f491fb0d6e118c2f9806d0a0e4002036c5e90376065c23191fb010e17cc8a3923700da05549a9406d973a2e545af8b8b0de622ca004c31f010e4bac1f183750bd247ec19386b728ee03740dd85db0baa283c91e9265158a5a441c5806d00de042c0b38009042603247989197215a44ec8bb8ee32346439427282f107d630a2064c0c91d4e436c83c90df10063c4a064c6c1019207cc1f5916f26ba3c8a064cf1d26ba44d2004d043205200241f5905080df17a48fd831f064e1adc06e84630be601bc51d8df507a6059c24c8e8f1be2417c814906d0156128c27280c8893337f42c086c107d607cc109c6470c924662037c31f064e1adc28381671ca6465c8358fe9234501b62f491fb063e0c9c35b80dd08c617cc08b810f00da141c0b38f31215a41ac30590e480db17a48fd86b702ce389a035c5e9064e0c7c06e8a0f013a01b416982c506d207fc1ae85e9037620342ed8a7108c647ec04392eb26121adc037806b026e1f440b581f1038b24240b39144826f4b0c2be9679038901ae2f491fb25d606ec2ea80872ad256ac9cc806b12aa046c2ff85e923f61adc80280cf8bd247ec0b3406f8daa18cc47f84990cf2084c21d87de80db17a48fd895928ee037453881bb101a3084193831f0bb607e4507806f0c2e186430d863503360a5c16f93070ca60db48af8c2d25d65a441ca806d022e202c0b390ad22b63b8c83591972346439411184e5019d01b62f491fb00da1f52037c5e901ba29c40dd880d18420c7c2ed8463141e04dc96186070af615fc08b810f00de15bc5028c1e8adf474c37482de826f17a48fd80dd14e206ec4068c21064e0c7c23180870be61fa43f29399022e491c2d7856f011e26ec09b456fa48e16bc2f491fb02ce491c2d784630bd247ec2f989bb0ade2f6c28e8ff49017491c2d784630be626ec283480389ca1fde27b82fb18811f962f491fb063e0c9c3f287e9a5d61ada3f2c5e901ba06ec4068327063e1f94975806d94e230842f481bb0baa118c2f985071376019c036806b023617fc2c687892e15141e2b78bfb036e141c3798b3a8fcb03742f48327063e47ec3f482df14b21f923f4c5e9064e0c7c8fd95910fcb4bac3eac16720011eee0f081e50525151612695ea877b1514759414795ee480a099d29f028e55e41de81328f5306d40dc953110191e3e0218c6e852b186414a46e7976e153c15582bd205918462a79015204a184482942a39bda2fc415e82a31c2d1b463a3873d0b7919de1f18909052118768be917922da427c01d8e3a8ba7101c4ee45d19b6a0aa47064583a2c20b0476445818b0241e41128e148b0308fc1138df88aeb08fc1138e048ad338141138e508aa31eec1b387b28a9f38d45db45099d323b5496e8ed2891b331c7e74291852248b2232d06f203e08cc6fb445d8462091c6f24455a03641a41198df2855b0ab422a42ef80fa2892156c2ef055a0b0486142ef9d420aac1774455a18e3b141549140885f129447c881926910fe60248454879b0aa47cb43b9a3621e3c8d6434196860cfe36786c3052507565d08462824f242c21b812707da075406f81b48543159c4cc429f80ba00a2104c5d5246620320c8c5b7079a1e0c104816112f258cc1a3857525ca09340218a6500c219da00fc3b50b36106400f400598120b440c88be906d20d7422e83b907f200120c8c19105a6432439e8d9f054218741968cf3053d0a8686481910a9a26b41968ab683b70984199419197d2064416985d50ba6) (q (ReplayFast.packedGroup 6 0x16046807d08b20afc13d80050c1607f412f826103f63f7403c8b728c1711644fd82be80f325b403c42998532182c9d88ece8c170b0445f42999fae447c15a8ede8213042414c45b18b620aac14e90f88c030adc3bd445988b240aa2d8d0b3056e431a2b2c3b1074a2c0200fc777003d13b620883fd03e1117631e822724f510f633292190ffe4d349fb408f8ca60dc203cc08d00f248a422e4079a0fa02342c18079164e0b0421e8e5880f302342768565058239648cf91ad2162023c01884a500ae0da403c8f4d1022442c1af913c8acb3b747748ee51b7a3a7432084a50062015c332868689db023427682c11d0113b672c808f02e60da47a64479a2360a7486e4475a24a0a74871437d86fa1fac3f884750aca16c423c964f28ee2aac5508ab7132213b21bec7e70c0a17cc975837d155a181452780870bd218042f9860511624bac006860a8c275964484420ba02a427484b8e990d7a082a305c8c7147e2a845558a4d156629e420e86ca800349fc4358823015213dc063800113d1063e51c82c482b7056c0c7405b80b60bec536446180de1182303ca0105951516175881f062a001c96d8874849b010c2a2824d0c2e080a2ffc157061214dc20c937a877b556c1de82af056a3a322f8c6c703611776083811117ed170679e93951f35051e06991f9028e262a2cfc6b113b20afa2c0cfdb20120adc7d54141926a050400c89328adf079c09d435b87ea0d6c99245078b9e17540d28b72893326fc19144678e860afa22cc45908bb43a41608eaa88b30aa45c74453995e32a428b8ce4816302c4abb84531bfe37aa229c23f128d0ee674b908909d2423a047ce59233e46b477490b10772023a221d453206110f612391ac853f00fc057829e8867044419842f785ee49fa218c66b26521ada213c0a907f1100e38b8fac87f300d455f41db83b60b4a1e8c61f0c5a1b943dd43778db21bac7d3431783f205443d4416782ce0c5a1baca750dda230c95942598f9a3762102c20504b10d3e8b2893086930d246ec9181094a461a1a4c3491c7a129c8c14349894620a21a0c1e50fe5098e1318a6486333de415b8f68861b26e42ee42d9856a36ea13cc2b7058236ca084c61914bd01d685c82a91d6501be03e807500de34fc13c82d9016602340d9819480eb0b6413c807d00ea04241868458821309e416c80b3011a114c573862902121fbc51883f52a8617c2084c08d04f201d416c80b315ce186452f807d00de114c7cd94d91f4e04241268f6914620fd421390f70a61042616c827900fa01bc2298f9b29b23e9c79e808d272a4cd443c407580fa09e416c8271011901be18c827905b202cc03e808d0682028c18e8899061a116457386190c52297c037812113ce0fd4213954306de24749be85f080df09e404682d9146201f413c82d906320d04051808d063a0c3403a889902120124059845915ce1864367862907a24d541fa954312da0dbc2f887ef0f462cdc03782b724190c36046845307f2186414c935506ae4d6a03ac08d061a0c0c18e80b315ce18643678a5f0ff64a8c1278349200e3fbc6ee920d1ef25734018807486930adc3858fd8868309e40d982d9016602343cb8195067f353415b8d4686330b6413c807d011a09c416c827900fa023418c845307f20d5c1b1861908ce0a6218cd4d9011a2824059843d08b22b9c30c86cf14be1fec1268341056e3ffc7bc8431067e0c6477f4341811a02cc22c8ae70c32297c1268a0929b21b3c3fd843d1faa3dbc218833f06323bda19fc10500ba281a16cc07d011a028c64142b985720b6415a82a91f010b665238f9c857323d47384279811a01f4051827584ea3f5c7d382b51cf909d613a82c1132509d67ce82b91ce909c6a6c831c83e700b470541d7852e473ca8041ab982a492408c41499c4e37d438385751ec103ee50184e51fc6453a047c63b011d03c62e38df2816355dc11e845c80474f0c4c5401380261c4c386907080274194383906680234bac1eb801103c207ec3c3801313ee0b6407880ed01ea00a455385c112f61bac29f85150859004e3c381e10efe10dc0d589d513ea242c0eb835f0d9e15fc3b9401187ae004418f833f01120794009843313ea1d641a7869680273a2c1a0401187ae0524008862d0d9e1bfc485827103e6004c109401182920f5c008890b004609c400980fb01ea07ca009c00f0026022c921875704ea011c05882de84e31e2c011c32d07ae078c0119371119e20143588111270503ee109801182920f5c0f289e113de27dc00c8011086e27d48ba8279069e03ea0a4c3d7067e0dd40a48a530c4e28dc467826f158a09c4040808b01ea09e21a0c2d90efe0c7c19f834106920dd61eb87e10d521bec5f6896486930cfc1eb95910f32499449b87d106923d2216cc78703c207ec4fb821284f3490c21c81690d49084e8fc819f12e24f844a18fe7037507ce196831f020e066c51682de838b19f42cf8ba8837f190427486dd120a000a0cbcc85270d01d602b807482ef1dac0cb8c51061e05dc5118af882ef065c21e876b18a20c3c0048c4f11a606fc5af81b718a605dc09881c503e630bcafe810111be159c8de8c4883e704c40d28787144e0f5c52287fd011249945a083f508050716628830f11a6105c67c87850cd105de0cb876b18a20c3c21e8009037e2d7c62781771312) (ReplayFast.packedGroup 6 0x5641848a73095a12a41fb802500e2106c0ac830f06120c4438284d9174a289c1eb87871682008a26cc3f70ace30ec4b18c26895b0fdc254841b02b20c2424e8c3c8953335c97584a91542003454c44a9a5d60fdcb4c8cdc889311241fb4495882e25d209dc3f702764bac66e84952d322a8a24ad3dd171504ee09d93dd17162a8c234c00507ee335c0db8cdd25ce323434d810111be116e2b391bd19a504ee00289ff163a16fc5c58aa3036e04ec66e4449861229ca1fbc00519410a96ab982a4832305140c842a599ae12a41e983f71716159c22485bb075e1dfc32687e1092a1be437d8ccd12260a9434787b30b1e17e446f810110b230fa224c00508921aa41eb88c1077d112620d8a3f14ae05641828a7287ef2704279800f14fd0f4e0f3892081bf037c1d7812681bf083c5c54059800a4d6402c87f481af037c06b4337800a0cda1bbc0050fea3f721aac005036d05660ac859d074e585217fc00505fd0d3e184949085ff27d417f87be866b3eac7a58f3c86171cd439b817885bb38c42748db6855b00fc02182e085371cec37542918536421425383351985094e48987b482f345b471d84a322e504be406812e81132cc45cb869b1929008e18f8089051609ba007c0051772008c00783a307c6159c0bc8b0902aa319c63c859704a631f4188800518fa319cb618c59052216bc50d82dd06ee31ca148c00518ce31ec67c961484a700145dc8023001e0f8c0bc8b0918ce159c63c815507464fa463d883d0fa601c463685b30d4e14ec44294d112e631d48f28c732256145c1e9419385b6009a0bcc02316120014011800f07c62ee40bc819304a64fa45b54253800a008c00783e323f21fb44e3825306b20d9c57b81a90afe253a0c9c56718fa064c5b48b6b282a4c545b2947716ce1eb4340903483270a440c982528523271c19283d084a75b3c63d4193827e262c1294179800a008c00783e3177200142ce8567074605e463e8b6f0b7617e4475889d1396319c1a783110ee105e6002859d0ace0e8c5b785bb0bf2238c4758839113a051c4e58c6708b60d3a0a3d16523f2037404e8327026204fc16d81790052054c0d440278f861dfc4b48ab8801f051c0118bb9001e009c148819315950a46013800f00460a441078567160d0a46013800f1772064e1d8940b0bd6053cb4a96ef14ba02744d6810917f1009e002800f028e2d8c0db856718c9003e0028c67001e051c0118bb9004e2dbc0388c79161231ec1d8807318da00142f08989036e04c463f81b50b66459404e80c31e3e31cc43e8c75110a14c4a74402798f22ee40118147001e2dbc2568b0918f60ec441e401589b22bb2007c147004617a4a0a800f002a51dc00e92eb16de5a64002890918d631dca3e8c70803b001463340158dde16942f3853d022e044c275400fa82a008c0078959000a2ee462d8afd00e631748e68c60801f005400d85e9003a06d40dc809d034a003c52f861b0cb60d52007c01d002a003c2f48a5c803b005400c85e9003a50eca9e8c090bb604d40c980270522140c5f04135800a0022013c36917ce009c156401da82a2ee400a895901ba0c2c0c9801d135a0d741fb93e9248e15e4a0a94770bd214c47eb914f026a101c22443f78a7a045429890f88327008c0c9401d81ba00642f4801d079e2ed40ca8b48803b0c2c1fb40158046505400a801d22ca203200ed415004600542f4943b08d206e200ac0051772007400a89bd12be270405091ec828f272c0a341938b622ee20a3c00503262ac49e985df14e247e401181472aea4c0c23180411772151c48495a30b620014098898523f2318c62e8c6118be307457e859d158e2bdc47081a90d1a162c2ae875d27ce1ee463e867b060e18022a3c19315624f4c2ef814700e204c40118b090a862ac4129c46318f5064e0a3898523f2008c5dc846b08c629c42a396a323e2046c08c84110b12144c17e858304a631f410a80b1032619ec3e885110c0216c463c8c7b267652da300c00518c6209c63045b187622c22199c0050665094e19383830e7e094a2c1c0050a8e47c42c5857f028e11ac08c811b004630041098cf3058a0ccc465874712120caa2a3c147011b47e4046446ba3f211a60698af6828f2ee40da809d01b2034c55889712bc6041c4788a011245008e5dc846909c2008c4168929036a04140c54023a3f20854270972d14460514b2c93ad020e04141a081470046279c1ab8293108e23ea234c56f16de0014234969918fd0fde87984411ad20fdc7518c970b6111a60db8c6488c35434946445187022fcc27b86e68283169c0a043cf879e339a215c61f0c110f3ea6c8744865f001421d42a9a29645542748a0281471734b54408d81da2bda03ec5110a8d01be3a6807c800b01bc046800501462db20c7c6192e1101f603e818f25b2415a0c7c601127901f68848601225d0016154800500de11840c7807c855341f4002c3cf011a297c30c888905520014215832e800b11441ab83fd00090aa604683cf11ed063e0468e8105820aa4805818f1f2d0f3e1e7842b885600121e7c3cf065d0cae2c19142831f195cac086c90656063a13dc8ad2a7907ee15a899680fb01bc7ee4005814607ec002807d08d107ee0fd8460800b11ac00241fb80de023424483cf00de0014046810916d901e613c8e22800b0014046806f02cd)))) (q (q (ReplayFast.packedGroup 6 0x2b0c3bb83a901c2067c0a292c9012239342ef8a610b6a2ab49d9801e805b021454285db14f6106405d8abd0bda16741d38157029a237c47188eb268a22dc41c889d29ca05f41cc83a10a6e00b40388ac114c20bf429580bd156e152c3c3816115862d1c4408e9f03861d840f9416187ae56e205ec555017a159c56140bd8b3a220474f8b530179053605d81d51579026699d9406810b4f742ed80bb149e2af453d841d010a29841828099147e049e0aa859d0762585204cc085029a59845614085a7ba293c2ed8a7b083a02ec55e895705fe28fc04c8ac3024e0244b2c8165151e02141f980d681334f7452785db14f6107417f8a3f0792058405d8abd0322051404c856705422a3c00f8ab711c20fcc346878707ba2ab217fd3dd0176293c55e92e7151e57f408088df03ab5b5c55640bba5d602ea0e2c48f003d053653081c514f61e3405d8abd0bb60ecc44d814d25ee28fc8de93c1156d07163c685db14f6105420e8a8f149e4f1417f414d8b46226c97b84850bf1049e1d7878d25ce049c1f8814d01764e8a0a6c5f301c102ee1be895701762b02070ca4f093a2af205dc0bb03aa021c51f837d1586176c527814d01c22a3a0a6c087147e2b0ca65833d029a4b9c542414d8bb60ed43bb85ff14f502ee56185f301760f9a070c17711a102ee1be8ac1029a2adcb678131010e28fc56185db076a17a405d94d3003e210455640bbad9e2b0c2ed8087147e0ed421c8437151e29ec542813f02ae1ddc1be80e108c6011c3e887cb0f9e02ec2c291e323e203dc55a86f31ae6366c6c2927907d634f205dd6cf027e118c023819f0bd246dc4b8895301ee02ec55a858d038a14762d6801e829b5b3c23185e90a9a1694aaa87cb0f9e46dc0a641c58bde14742438ab71172071236dc63f12061b6a36ec24f2e6a0b82359c9130ee50aa6222822909b103ee07d82a886e30d341b844538e9627cc3b14005800a114a219c005086513b600284ec8c27001430941db800a076a09bc005026d01b6002806c862700141894677800a19da070c00501c1032600280c88d4b001448446a3800a26a2347c00511451a260028bd2877f00141df4687800a327a334c005159d199e002904e8ccb001491b464d800a2dc226ec00509b9191e00292548c5300143e341f1800a07c2313c0051409186e00293a68c17001449d4571800a15c2304c00513d918160028bce866300141984339800a0ce2300c005179117ee0028ca48bcf001465145db800a2a5a2e9c005195117160028bca8b7f001465545b7800a2c4a2d8c005195d16be00287f48b1f00146564583800a32f22bcc005197115d60028cb28ae7001465f455d800a329a2a3c00517a114c60028b3e8a3f00145e64517800a2f52281c005162114060028b1689e7001456e44eb800a2eea26fc005187113660028ba2895b001461944a9800a30d2235c005186d11a60028af088b700145c0444d800a2df2224c00516f510ee0028b5687ef00145c143e3800a0f8a1e8c005196d0f360028cb0878f0014644437384ce09b41b986a904da099c904836a86930f347404325800a174c4f64301a07628ec18082bd0ae90c0651d903b08aa0b041e38db0854b1cd43a64291a9b20ac213ed285003d035601481af01aa0a240604095812a007a0f3c591282105ae3e8816a838f0a440dbc4cf003d005e08489ad190600140848145009228044df81e1066210cc08a8107002e50f4109801f03e210ec1a4416fa00a3ff42508ff2828f1074073851f0de614040e481c728d615cc2e295508277521400f40df99be1cec66140bd876a489204ec76315b2008e32b86e4803f008c64683f7013a30fc20a801f27ba31b200fc3f702de027406f8cd7017a2c742ce89ff074e007c1808aa3130a051ca638cd2803f02f458e83f7074e05bc04e80df19ae113400f889b19ba4bdc22d40dfa7d2181204ec09d171502f604e8b8b004632341fb8023187e2a8cb2c815d033e288cba08407060209f405e90b4813b05bc5518023191a001409d809d033a0fdc20b8cd7036e337458e856708d2334c9f98c6c813b00140db809d03ce27f204ec005036e248466e4023813a008c09d8a9f000a04ec01180df07da2e1c97581b719b104ee9f4837c81bf04ec04ec16f07ee037c04e8cdc82df008c66d413b8046286c54f8a1b06f9027615283f6804712b453983f7064a008c66b84a9095a17ec54c4023800a12a41fb8325074e05bc23583d1095a1124011813b25d60274208843716b22e243bb85a321b21e542ff88970eba0cf441c89d314ed027697584a907ee0c941d3809d07a2008ca65833d03aa2d645c487770bfd0c96256832507a210dc9f78a34895b027423583d10046049c2568a2315a112b604e846b07a2286c66b8023024e2d6425483f70bf62e1204ec09d075e273a235c32507da0f4604e8c8c86ef1f14a03409d813a2a8a192c023171502760118b8b09521c141fb809d13e226ac0048cd70bf625842709659020e0f42004c005064a0d04004409d87ee12a44c2809d074e11ac66b85bb0b3a17e4475889d2d2630fa04ec09d08d6335a04ec70507ee17cc58e892912fa02742db840706ed12a609d8c6c88d75b3c2358462804704ec63683f70952127401184ad16362a844fe84df19a2036c92f8bd8895b008c58e856f1545008e1fb84a90836) (ReplayFast.packedGroup 6 0x14c40b884b10391019608c8a2f059a0192154c1b502320aa41bc836e855304640da82a906f32aa48fc802c855305ac08c81b507460de4154824103ee2a040ff876301ee56442bb8bae86f304640da801b00ce49240be8aa90c4207dc3b18ad901ee008a0b5cdcd0746006c08c816b02fa3da4117836f07ea3e641bc843517710dbe0da8ad906ba09ea0bec1b500ce0854554839504f505ae0da83a3023207dc0b5806724922aa43b180f724c905ae0da811903ee2a041ae8f99074637340a5801b05b63da40be8379045e2ee41b785772a4605ac19084ea86df02e4ad88a6301990aa608c8dcd1ba6372415482eb05c6377cad88dca819b0cbc30d80cc83ef279c3b18be715b107362bb81cd1b9a374c1548dc8839b05f412081770a2d05f67b4822f175d03de05181b500ca0d74166827b0036046409a82db02fa0e040a5813f0e761c9431381cd01ee15048fc81a915ed05f60da814f029658ac032835d06d20b6c0be875b11e61a440c9c53b005905f62be8587119101960da8c09028a053c00d8119026a2b64554806900ca48141fa836d0ca602ec0be87550b1a16e4a8b802c82fb2b6408c920507ea0db432981930175006e0fb876315b2195c1b7817d0036184c01195910d8a40fa00dc1b506de0464962801b15521d8c56c926506ba486a1b7c17d02320b6c0da81f70ec62b645f3835d0732184c962839706de56ac57b81f90b9a5a421ccc1ab0703048c01641f7836a052c220811905b602e4554877500ce0dbc1ae89230a2d06ae3b18ad90e761cdc996417d805a05f48fc81f7003505f60be9165005905f616d880d037617340168931024604640da8aa90ec62b640be81ab261a19d43ef417d836a2b640be8fc083ef00b40918119036a47e41b7835d05c22b6439d87250fb5006e1b78441181204640328067026a07dc016839f003616bc34490fd212608ac71741f786de11040da8c090232019c0fb835d24ea0df6170920515b107de309801b803606d40a7835d15b20fec17086d7026a0464032806900ce1dfc81f93750b1a1eac2d9819711f607dc0eec1dd0a8d0dbe016811900ce0e5c8b8800f03e23f043af8f7082330464016433f9dd63cdc213907486730664190868886170f8c8af4135a8760a5409a802c852b06940d181b5150630045f38203052a1d8a14dd0bb17ce059a132c26501ba0a6c18b830b03ca09c40898fd301ba034c06c89ad040626fc7eb865b1fa2075427e84e3003e33940418af722610c5e47b8a1c8537099406e829b143a26b491a429b84ca0c2c14d8a11062d0a6e0f280dd053605e41ed9256862f0c7406e430b81ba280450e831d0e6a192c37e42ff8e524bd2150d0cb0a523c42132c1150222036406980dd0cce351c39e8743246a06540bc93312571093e0a2818b03e7005c5088357115a227a0eec01f0c02181428f85930d0e16eca0741d59fa63f442508fd481bf0c2c06f407b836a30040598507037249442f5912b05420f9417f833f03aa3fbc03d85810aae07741fa83570882062c0f985b683bb0cfc895836f04ca0ce203dcddd22563fbc0188fd7067e0d941af818b03e63f247dc96ad088a090441885b70a06205c238807a83ab0bfc19f912b056e3f446e9803103aa0d941af865b031607cc7df8fb1190e21e4b56812529f220bc00f81dd094a3dbc1278fd483ab0adc19f912b0b020c5c1ab818b03a90cfe7a282b71e7d0ce618b8fef1bba3ffc7dc88cd114e204a18bc2b71fa22d547d842ffa2563e8479e82ff06ae0d947cc8b550b010bfe7d38dcd1e7a3e74895818b0b823e6c43c8b31066a0d7c32d8f99190e4b5409294f9105e007c0ee9369049e0c62150ca3103690a7e15b937e83e7483415b87d883ab3efc79f8dd3226205cc59841c39c7245ac25291768323380484a84a5213105f61ae8363072e13b20bcc4cf1986007a0b1c33f1a7d03d629d801e8013067c06c80dd07da28c407a81e303c200249a88325068210ac0b18fd720ee5d040888115020e2fcc15183810afe16240e996a70fa2143c2a7861108a2330435e885681eb03d406e83ed146247e449a892b1562034c06c8971020e05f44c5819f27fa2a940bc8c8282fb03741498ce70e6a58b40e3417981ba325c6738a750e6a236a07ac0d301b225c408380f51562262c49591f9126a03741f68a310b8612240378c9719ce58b457b8aa7154a53e4190801f02f211d423c800509462d120b1c1e103ca10ac35841618a5e23b4981857f02c629c406e80d913165bd4088834082bf1e8c2d7415782ae0cc44df8e7b022a0444267801f02be05842518fec82c3055c1988e7b022a3fd20afc157066239ec0888dda82af0b4473d414d894a007a070c78707c5035e97096d6817b5cac331815f005102ee170956515b100fe0a5803f036902162f585a9062d00b60428a8501762af42ed802d147e02f406b818724e2053456180e109c2544c1ea8ccb2c36172c2ef8a61125a4eac560414d817a00b451f80d714f6021454285db07a60f840bb8a612bb60ce49d040d7805a28fc0428a850bb602ec0a680e115860f4c05e895702ae00fc331972b02be035c50b83370775055e0169659147d053605e802d147e02ec55e895714862adc55684e102ba0514b2c92b5007e0a7c2da8a6f1a8a007c3c08a48817b00b451f9447010a2a1405d8abd0bb6)) (q (ReplayFast.packedGroup 6 0x7c0c881c301fe386c6db8e3105ba00dc2a240ff80ae03fc882882b220103fe175923925ad03de766882b1da103be036873b0e8e09d2074c11d145e114a036c06d005a048c132827704e626040bc40d186ca2902036c06d0059026e04d801f22f238ec2539172819b45e471d8233213d026e24d81790e0a00b4193832d137e45e482b8e3b0136427a052c0a5005902ee24d922b19bd02960328327065a02943a381150e7e14ec15f801f137e337a052c32d064e01943828179137e01b48bc8e3b213e45cc82b84a7013718f40178e0a80db0cb41938179137e1c1413287310e7a0b7c368903b0a0e01b44f081b503761864027896c80db3f5c105863700d60d4425385090056382a035ce011c7238cc96e8dc080cb1d0c7ee40639ba6372c4048ddb1bc2377435f87150db5009e17086530175006e01381b50036010416d813f028a018c02e8b2f288a2bdc0508ad906de03b41b4835d00ca0c8403585b3271101ae23b864c80cb06d400d804105b6018c02e880d0376177c09f8b2f0ec60514a228af701da0dbc051813500ca16bc391806d00d60d540da81311092029459c406b836a04c409a814500360104031944505b6017457b80ed00ca20340dd85df00e201ac56a884901362d2a035c6690d12113422d83b70a85019600d81b5008204fc0318b2f15b2053c02e912b028a511408680a10b6601942c3879d0995019600d81b5028a0104031805d014216cc16d880d0376177c09f8b2f0ec62b6432b80d106d2511457b80ed06de038c0a7802700e2028c09a81310f724f9c48093672b22054c036876315b2195cac8857700ca01ac5ad8ac91676026e1d8854280d7072408088df189e46f40528af480cb12a421d80a508d1018e016809b052a019409a80ef00c616bc013801b036a010416d880d00c2047c8ac833906ba05142ea81a50346173c051806b072e03a2035c06100820332031c0ef003606d402082db01362034030802700c601ac1b4835d0f6e4bfc007406b852a06942ea85cf014601aa031c09b052a06942ea85cf014601ac16d81b50036010404d80ef026a1dfc10487a5101a020c0318295023e028c538835d03fe51ec29f89270a2103be07787e1023e03bc04d8295034a17542e780a301fe01aa077c065004e03bc09a81b5028a026c2ea801b00820b6c406814f041a019401387cf0882199204dc11f00ca06d40a2814f004e006c0388135026206ec2e485df0136158407b820d020611043e78320820719a41fb8355263e0f4207bc01b036a047c0a2809b0ac2018c030802705b606ac07b829b01fe0b841c187250d921df433c825281ff06d401382db06d2252c3da40f78fc2026e08f8513036a05140a7802700360104051813514e203dc04d80ff0f6a1dfc3dc857b2b4616cc00c80610a7e144437f87d10882040c17081990dae0772081c0232c4a075c3b140ff898e063c050853f0f32018c288928705c103de0328027026a16bc077c3210cc903a619781f10d4a4522032c1b5028a053c013801b008201c409a813105b6067c4b881cf03762004993857f02a6162c0b485df023e131c289853b01d216bc352806521f903a63dc809b8eda0da405d4027836a0d8c1588026811b047c0164027803606d4020813f06c62b6459782db011a0064031805f00c20b843649271014604d414b953d0b92026c1f1877f004e16343cc80bb0f5e1f5c0cd84f501ab3c048028fad1d020ba47bf409baa7a17240da835922e2053c93883c3071e0834016408d803606d4020813f06c62b6459782e10d9249c4051813514e2026c050811f283a14ec9328703011a0f8c2d78c2c811b29c400d81b5008204fc1b18ad9165e49c4050809b283a047c29d82e10d920b6c37592650e06035440681bb0b92131c25b84c50f1a0f0c04691f10b1a0cbc0f8879f2312444c8c6870f04090236538801b036a010409f836315b22cbc93880a10136507408f853b05c21b2416d8af70dd649943818219017618d440681bb0bbe131c28980a7029e2ff41d18071026a04c40a992210382019404680e91d2a3a1c75a8227175d03a6b0190371e0a404401b80e8811b18bcb0187c880cb1374032808d0a862ba2046c305060e160a032c4dd18921644a5b88e3107205ec59b8ad7062211a200dc01b02320b6c0da808d0059006e00d811905b606d409f814b01de00b200dc01b01ee125c07b953d0b92006c08c80a3026a06d409f814506c6052c1b782b10252040c03480ff00ca4b9c1f140f7803604640da836306f9019616d877f0b1a1ebc2d98027032e1f5a00dc0f7023206d400d814f02d60dbc0be806505c244ac7e48dd11ce63db47cd8fc3045613a45f2416b836a052c08c80f7005a048c00d80a302e2186c3b18ad909aa195cac89265249237447b68f9b0aee08ac5d740cd85b601ac1ae80cc81ef05ac15481b50746052c09f801b02320b6c0e680ef03ee0cbc30d80f71c324bec540835d073907360b582a9036a0e8c0a5801b023205c407bcad90ec6195c15c83a3023203dcac89265249207320b8c2db01724814ad380cd06ba0b820b5c2a902d606d41d1814b028a04fc0a7801b023204d416d836f1552019c03282e1225600b4077811902e237746eb8daf09d20c4a0b8c41101c609040b884451fba3f5c73a8fd10fa213a427f8ba682e3181427986010b8a) (q (ReplayFast.packedGroup 6 0x1cf4193832d020e099407f812f03ca49e495c861901f904be02d873d064e0cb439887430e8e041c13280ff137e268207fc4330186133c00f8135025e284407f8156826b10cc267801f0186050450881570fc60aac09a4141899e007c5ff8135057a096209ac9eb232104be09784a7094237bc15e8e46825f048c15e905f20d637c42948f0882473944251919481ff129c2508e470556384207ec0d9034a5104241896d028206e2077cdb90582391a050d56f1fb9016e193805b03ca0ebc19280ee80b70cb4193805b13a24e7c64b862a80b70284196805b129a1dfc09195e70df21bec1298913235e1ecc07e835706c6257410080ff01a6177409740ff80b62534050877f02461be437d825320fa03f6050877f02461c9c2cf832680b70cb407e80ff2cb21a9402d40ff81fa03fc1934123ad1a0cbc3ee40ff879e2db202dc327065a59641f186772286203c7aa8a5b02fe1c9c39c873f145e0aec62680a71d863b047318ec7044e016a07ec32d064e03fc09186a501fa33cc508832a81fb0c9c19689bf01de03f439c873f135a4a245f184cf0ba20a3c00f4123864e0cb4b2c8433049d03fe193832d07c607ccb2c40fd97f20c9a077c03102221164944955e814347e400481b5014203b407780f783c22bda077c0ef014200240da91f915520b7a077c0a101da00240da91f901bf037c57b40a1864e0cb40508c9701dd028619691f102d2162c2bf8009036a0c9c0508747057e0d8c4658613065502861938009065a47c408d84e123f206d481080a1064616242bf89bf1412132a077c0090e7e046c08581110e7e1cf4193832d01de15fc2c4815d2abe1b240bf93270ada1bb2077d6730c49037e30f862d05b610ac19386e4819b29d421586ed0d921a0a05dcb79014b105420b8b5e81371784a09407782aa5b0a036c787003501ae8a88e2e80cb4454252911c808f07843d1869706ba1d6a01dcf9d1ba609147ea40318136037c018803b135e05e408a833701be00ec018809b135e05e408a80a5066100ee06f803100764afc023872d246a192c516404781be00c401d809b02f204543998336807700ec06f8031013601940bc8115066201dc12892b91462188450b8a67008e08741a3836a8077037c018809b00ca05e408a80fd066e037c018809b02f20454198821f007601b430e406581be01ac032833680d7037c0188107022a01dc066821f04aa53647eb80bb00d638e43848e32817701dc06f8031022a033495c86bb29b23f5c12a821f020e026c7ec80bb22ce3c8484a87090ded03361328fdc81773f5c08381151fa614a477b407780ee00ec06f83370076339c01840779eae00c406f8fd70a9e0a9c86a8077022a0bba03bcfd7054e037c04d8031054643540bc90cd0e860a840838336806300c403b86ea806300c419140778062037c01d80770e8e0afa03bc0310076037c04d846702f100ee04d807701bd00c604d80df007600c403bc73f0e7205e2018c03b0136037c09a803102f2098464b40318a26037c17e81e900761b5c05d82c310de24446e981231d32015c04d8ecd0062043c73280cd1da203dc252823300ee204442d95bd0e3502ee06f8dd3024600ec05d81db0136037c0bc8657066e043c7908f231e1e58dc52585491e220bcc79340bb9ba600ec32b8123013602ec077817901fe292c7b7817105f60bc486941718b8e22ba07fc09b01fd03be01d80cd83b6037a05dd5810077374c091809b01de037c7eb817901763f7407f803b1d9a42548b483370466015c015810f0b8e118479082f922d61f448b1403b866e043c01d8e4b1156206c0668f231e1e08cc9a440cd9c9622ac40d96dd043e0cca01dc0311cca3b4474c8055046600ec23082f91daa1f4476540bb813603bc0bc80df0e661d1c7eb81231ba6033405d916d22f23b5c84f917f085e4a32077c0df00ca03bc06f412381be48a491a80df0492026c1998a0b0e7e05e2077c2610665029610f8249014903a605989b6813700b404d80df01d20cb44df80ef009604541328d9f0b3e1ac43a480b30c9e25b40ca40ef81be03a419689bf01360b7c15f874302e2048c18080ee82e303a406f832d137e026c16f8a1f0a0e028c1c2412391ba23bc24140e981d2012c02781b481d303a423e80e901363f5c06f82fd282a3f742d785b30c52120c5448a552d4a113c32c83a302e103a606f97070dde048c7ee409b81d2026cb7741719fba4a2c2d74135866e037a074c09b2df206d204dc0df01361bac39f87391291026e92b80df0926124425a84b30dd61cf404d8219065a00b206fc13501d2037cb16854d24ae012c375834102e205f44a487350d562804037417d81d204d406f819324ad05c632a896d0926203455d416b89a2007a06fc13501d200b4673802d026a03a406f801f0a761a44a83816b29f205e4af9806e82d705e4a7c8a00826b03a46a38c83063a01ec28380cf83660d7406740e981d209d2091c5670b5d03a615c86eb024600b407481350a76007c037922b01bd04d608e89f30e9d03a6091802d0e7603a2091c64b0d9200b4517811d0e6e5c82081c0b30a0e0c3207ec2ef0d1e299c39f873319be427c8bf86b1003e0bec059852d01fa3ca2036c06d01de00b43a3853b04ca09cc915801f01ff374c7ea84a51fa103be036873b1fae1cbc3a382e101de00b4382853b2456) (ReplayFast.packedGroup 6 0x25e04b801e838f1a6400f41c38d2a007a0d5c4b9003d06a6264801e834f1a8400f419f8986007a0ccc4c7003d065e25d801e8107020c00f41958b4e007a0c9c493003d0646248801e82bf16cc00f4011973a057c68592eb1a0e064463e802d19da15bc59b96d711be040434d8011193506465ce815f03224bac6854191973a106c6838191166e05dc0ac4191973a057c0ae8d0a831f2a4401641899b7a57c46e1417f805e4a741d6823f2be23cca0bdc4650d2608fc9ce41798e0a16ba0b8c6ad003d058600f85390059024e049802c82bf0d54016415d8ade00b20a9ca230059047608e802c80eb115c03a82b5053a3a920a6d4d9038d052e3f184a1094e384209bd0df21b6128c70a4065899e007c09b814b00ca387a0a5c4a1094e387209bc4cf003e447471084a3222d01e603c8030823f0abc7ad40fb9ebe0abc7d240f989423e8207bcf5d055e3e8a06ac407006101f603e80d503f6440206fc85f03f62674768407980f209e416c40d580fa07ec160911881330cc402d833280fb3ac476d82b71d9901ae267814c809b2fdc9a787b880230f0c21a896b0f124d6427c834725d216bc36783c304225464359897e801f083c5944009806e13943fc4005801247e405181b5000a016c0ae82db15ee03b40d4811f0b16135413a8966800b00240da91f9000a03b407b8009000a06d48fc8aa923f2002400280ed00fa06d2002d3dd033e00240dd85eb287606d453891f127c2074c2bf85890b1600440bc80050dd60ccc026817105be16bc3e8835b07ae315c1b694ed0f46003c26585150b7901360088179000a0ccc8f8858b0afe00240da819f28760da40bf826104ba1ee42d74005802205e400481b5000a078402682c5042500160088179063e01ac0cf8009037606d48fc8005152601f606f82de80d7067c004943b014647c42c5806b0fae16bc00881790b1215fc20781b514e247e40af87bd001e046c2659574801f045c03e40058012067ca1d81b5037617ac9ee840f23e216242c581d3086e00440bc91f9063e085403580a30fae026416481e50b5e054c2bf81310bbe2bdc053828d01aa1ee41d18359261218cc32f846f000a003c68380f9022e2fd462791ff19ed03e608d807119fe2cd42cb82870ab5003e9ee800f002205e417e819f03a610442078009036a04c40dd85eb0bbe03e42898b1f16c2046a07cc37703ce2cc2002c06b27ba47e410a801102f2067c8f88153081e00240da8131037617ac2ef943b0a020014289811701f237d428f81e70c0903e607c81e7079a312437985d281f3341c2df86f30951001608d80710af216740bd883710721a34471855b000a17da06ac009036a052c05191f10b1600440bc831f00d61f5c9ee800f23f2085417e819f081e04c40dd85eb0bbe50ec33d8b4f2d4a0db419e80d500e2045c07c850101f60eac28f854709b2058430240fb81f604dc0c440f981f22ba41d280fb0312081c57940f9874e03ec0c48543188503560088179063e01ac9ee800f23f2085417e819f03a610442078009037617ac2ef943b0236144c06a80f90a022ba41d28189040e2be20c4ce972026275c84740f98b3a17dc46f934506ee03e423585fb0a8e081c1d583b881f30ddc07c851f09b205863b485c481f30eac1bf820709bd03566838b3501aa16fc25486470c0a1bcc07c40d5874e2fd4675837b077102663118679169e457a035c01102f2067c0e9843723e2162c2bf840f27ba00240dd85eb036a1f440cd90ed02fe564416f91ef070e1544205830a8023067c0e9843723e216242bf840f27ba00240dd85eb287606d453881610a16144400f81890fa21c0437f801124c605fc0b88099063e035416f81e5122601aa0bfc009036a078402682130d0a0b1204cc19f001250ec0e98a7123e2162428887d10a1606ec2f581610022498c17e87010de2144c0da8189003e10dc208858b02a615fc20793dd0262177c0b8831f01aa0b7c035855126ee19ec1d1817f01321c7448889190d1a4bdc41d85f5031e1f0459a418f97be58c45f54099966e0264683417f82fe2cdc68385fb079a151c03984aa82ff1c7448889190d1a4bdc2fa85e72c6216c2035c6a507c610c403540d5803e4204b4786a507c601aa008c19f03a6002453891f10b1214443e881bb0bd605849ee91f9282e13d40ae82db034e1a140088a272a6e03520bec06f1736059a0bcc19f001250ecb36815c82e31bac15f4169a9b20c5a0aec0090035055e2da801e8283095c5a841358ad21152097cff71ff21c2c7d141239ffa100c80540ff85260b8405982b30bd2065207ec1a50809016e193805b0e7a03f465d80fd00b61cf43a38731064e0cb4097922901fe00c47eb810b14ca186465a80a71fb216647b7833b1ded03fe19380fd00b61d1c39e80ff0b323fda07fc12f24520cb419380ff01fa016c3a387430e621cf4091801f0f1e133c101810b0c3232d40538141026a39f42728fee826b0b0409a414180b60cb4193812f01fa1cf40da83630626302a09ace6d1cba0cec73f4123825e48a41938a1f00b61cf407f87470e861cc4196813502ae0b048d59195024642ac272810b0a1a1fdc797413589360c9c196812f01fa016c39e80ff094e12840778a650c3232d4b2c9326825f0c9c07e82f500b503fe02d83270e7a03f4196849881fb016c3a387430e62))))) (q (q (q (ReplayFast.packedGroup 6 0x79c09c821f06c637140a3822d1ed63de438a82151ece0b2c00d421587d61afc36d41479ffe3ddc7db801b05963e3c17183eb18265a2a092c14706ca079c09c821f135a195c1b182631b8a0b34092822d1cf63e3c7db80ab05c60fac13f41259ed639b47b38753024a02ac1f583452b9e21fa0fac3570175079e7be822d2005051e0a382450ea1051e7bb822b1bb504e67b7822d1fa900ce05d8fa5028e44347b482271ea60d947d5821f03ce07d44d68e7106c60d5c79e8f992a460494019881310fe201c09c855517fa0cd20fac21f044e3d4c0f38f8104060d947d586391f3a3e9c35f83571f32548c3a986db081a19fc48f41479a7e02ec10f8173028e0e2c07281e7152a0184ae4809f05220b3c00d409f85c2027c05e41e79422006a0dfd5ab2b4e1fec05e81af846600420a3c1731f3a02ec10f95db2bce578c54a81191f52051c4d68a1106ca3e9c3fd95231f561af436d41738176087c1c483572bb62a520a3d1e5049a26fc9b4816b02be055c1f140bb843e5a7405d8145935a006a05dc0bb1f4a3e6c1238dcd043e08c47b480612b9202f4075c113003502eeb4e821f017603ac0a282b7048608b438a81f51eda0184ae480bd1f96044c35e8e732b2e06fc7e14145817603acb4e8fc7088a09041148ddb1eee018410c8673017a400408681131dfa39ecacb82ed1fd903ae7e482431ffd03060f182d702320184af58043108a06bc2eb80c1005206b4575808d01ea499205ec41f028902ee7df82431fa902b6af180bb004a02b477b83eb1ddd02b605d95e704060094a9180eb101204641208245046e04840568f8f1ea234f405e8f84815b0fac0568fbf1a8e3f547ec8f57181e19c410d92230ca20d8c1b288670d6a48544e240eb804a096c07594251fa903ae0128243047203ac7c283eb1f7d03ae12d95e704060094075814707d6351c7ec809f05ee3f4a0a3cf511a7a3e4c4d6809f0e1e05163a5801081d7080c3b180eb1f261c3c0088b7f011903ae01283eb015a23647ec40e58a360ff401240bd8ce2086c328836307220f8c35a8144817702ec7c18f99004a146c05e8ef305ca080c07295dd042e373c08c838b1f5e090452840e5815a19cc3388fbb11b23eda05ecfb100ce56ac9248fbb0ce208541738fb707163ebc222824309b102ee00d8109252a0c7406e4073838a074c0f34025804a039410f801b05fa0a6c002825101d64bac1e38c99076201cc5bb91bd11d602ec9b6407381d603941d88025036a04c410f801b05fa0a6c0938989083a1784615402581ca0944075802502be01cc0a383c71bc60ec43d78dd0804b0364069829b01ca0014012825101d60f1c97583b118b227745bc8c9519321e0c0b28939078605540148d430fa602f20a3c0dd01ca087c0888203252a042418e40e5978e051c06c80d304a20f5c012827d0262127c0b980e5010200a40b28c5881cb09442b380e5028e03640fb83ff1bad05ce128856701ca051c06c81f707ae03ac0b983ff1f8509f614a8c9901d603942d082510ace16ec2fc88e10d1a3254b188c90828f0a5464c80eb01ca168412885670b7617e4470868d11be04040da8131028e262498f8071078e09f402d820d002211b464a8593192109f608c80e3087e53ba0a3c00516ee58c45ba40e581ca0a3464c40e58be609440b88097000a159c1e380e504fa2de464a875d0ab211bc0db818d03a600446498147185d0a6e2b38250804b0a5401283c6852b4bac128cc9d078e083c128428f81ba06d2146c5e904a50a1e039898d0a4e1a0447193b5107212bc3b34279808a07da129c51d04a503ae0758b0e84ef0f044164265812e04620c6c0f5036d062e07a801081d7021cb2c80dd01a603640c5807f02220d04014816501d5062e043943d01d70f1c072c02518b102f60c9858c804b326407280252cb2037406980d9064a094424e80bd1939009664c85ed04a2106c0c58567161e277c4ed8c95074e16740128159133603ac8de418b9932127464e414582ae02540c640e5800a2de40a2818b19324cac0728b0c828b062c0a283df0265062e2b38145800a099464a83a507520e9c1d18c990bc2164413b91bd11c21a344cf827900220a1c1e98145178a024c0c5428795b60efc58642799932112c6174277959a2cf4049809084cb32640028c950b22533c5bc4261838a07a212ec3bf0021096602080810051094e0b0860284a300145bc424982e2007e0af81c5003d004600280110b05046e0e2850a805b046c0164121824200b20e9c1d3005903d607a802c812f025c0164083810600b204ac0950059037606e802c846714d401642138a6600b2087c10f0059045608a802c820f041c01642118a7a00b2086c10d0059045e08b802c822304440164113822600b2045c08b0059083618f802c810302040164105820a00b2079c0f3005903b6076802c81b3036401640d381a600b203fc07f0059042e085802c800b0014016405b80b600b2044c0890ae903ee07d8fd481ef03dc7e940ef81de38c2105c3491fb9056620d8158841317ac3d442078f26111a102c6dd2bad026e2c8809a84070c5c15c4201844e10f2084c109059507fe24d848083ef126c23e41f389361ada00fc4d3003d07a6265801e83cf133400f41dd897a007a0edc4bf003d074e297801e839f12cc00f41cd8d56007a0e4c6a7003d) (ReplayFast.packedGroup 6 0x3e341f58fb48013087c0308039040600240388063008600cc02f822b1ede3d9c7ba8381135a0d947bc83571efa1c5c10a8f6a80bf0024031804306c600e402f40338012018c0218363007200cc02fc05f004a0d5c456935480bf00e4021800900c60d5ca9140338012018c10f8061045600cc0a28f7880670184019800900c6010c1b18f3900723d9c7b786d70ec60d941ab92231efa3dac7b9863f0aae0fac3a987652462204a021c00900c2010c11582411ed9010e00480611ed208bc7cd40098072027c004876302260304021803300720024149865101660044030821f00be493c04a80bb0f463eb2060c043001201847bc8fa704523f2205dc033013e02cc10f803900120a4c328801100be19ac3bc819f249e1e34021820300c202547b48f811f363eac7d08b230d7e18fc1a186df1e7a23f41ae88772a4649747cc40958e2e3dd41148fc4808700e40048293013e02cc0088033043e010c3d682ff22b2017e09789e51f521c5c803404380720024149809f01660044019821f00864bd48ac848a8087002404f80330f62010c0cc80c0808700cc01c80090526027c10f8d5101750026004821f0072051a004c0431ce200e456c80330c96027c00480950332017c7d1409580723e0473880ab00c23da469f809f0166087c101803303e61de4092866b01c23ea479e8c110505017e01c8f81015600cc10f8203033e3e8427280370196208440e921510c611cc3068645050a3eac1af9522808700cc04f803915b2010c16d864b0166018410f800901ca017cab392a10cd61b0c092808d0ef2244c319895b00ba06ac04a858d027204b41a5802901da05b202fc06101ca02cc008805f024608a47bd87111ee9048e9568fca80bf00cc04f803915b2010c16d80b3043e45640868199024a1de4336866f00be48cc091802923ae4bac1f740e5827a34ea070c03300722b64021805f030233f2004c033013e00e456c80b3043e080c1b1836506ae06f4ac180e5027203843d8800901760662070c1f3035206ac04a838d01c1002601987ad001104e616d864b0cd61b0c9848632813f087c030809f028a056a059c21f0072080c0308705016604e46e5809f1ba637346e48381045226b46e88ddd06ca0d5c6f082151b9d04e601981390e6a056e01c8763043e051e10180dc828313e40124139816601847ac821f006604e44d687212b06002601c8fad1f2e3a047fe900d00123fca09cc705043e00e41018fdd1f2e402c09c836506ae403c10a8fbc816700e401987370e821d8c0898de280730184019821f0072027c30381190166374c6e68daf056a0b346ee83810e56377c38580110e82378a059c039043e00cc030809f0c0e04640598f691ede39b415a82cd07023de43958f7b0e1600443a08f7e8167087c01980610072027c3038651045e08ac7cd8381016609d439b86fc816700e410f803300c2027c303811907021cac7d48e71059a3e9c35e8fad0f5a1d040f981dd114a3e8204fca8b00c7018c112822b1ea5018e030868b1ed100e60308033043e027c0318141007206a40598f6d0f6207cc7ac8147006502ce01980390352027c031821f02b61ec40f980b3028f1cd4082c0dd05c100e604f80630066087c01c814702b61eb435c81051ea63e8c0b481f3033e3e8401e8649162a214c4548473164613940b9c2cf1ce105a610f80330f5a3d4c35c87050e6a1ca47d38fa90d7a05a4ac18b2282d300cc670803d2b063e82082c21f0066051c04f803902b61eb435c806304423d740b480110e6a1ca41708f611ec61af4ac18f5b0c82138c0ec88fd11aa074427b81051dd905a638887171ec6559c7b0415b82824e147aa4147813e02ce0308f588073027c0308f59013e05040308f6d0066087c3d680390d723dd201cc033013e05040308f6d0f5a3da410f80390e6a559c00887111ef500e6019809f028201847b687ad1e9e34ec7b481e500c6087c17082ad1ef202cc38b80110e523dec35e803907c624e467e8e85165a3dca01ccd3b030e061479c8cfd00723a1467084e31ee5050603081411ed208d47a741418452088c7a9413d8452350a09cc06112dd049603080330f5625ba02fc033043e2bac02f923319fa1ad43c1879d12ed048e09e815a818307243d68123002102ee02180bb030a017c57540bb8086194467e86b50f420f64056d23315d5027e019821f0c0e006a030c033013e00cc338821f249200cc08c8061043e194452f80dc813f19c410f95dc80c700cc18e86c9054a28da030c21f003601840b4831c80c3087c01dc0dd003500ce10f80bb006600ec54a80ad0d9a018c156806103c60a4c17080b30052154cae4809e80c7018c01d8a95006602b436680bb028200ec01980ad0d9a05cc07240ad845a08847af4063815a0b3c03140ad852200ee05d821f03ea049401d89ad0cae02b410189a704c60462056c21f059a03941c5824b018202b201dc12503ea02ec10f813900761fec33986152b56039416595dd023100ee09c812503ea02ec01d8063059605040724063843e006a01dc139024a07d401980bb043e00ec03187630232578c92481bf0c42050c745406385960d9403182451ffe400c7db82151f1d04e609280bb043e0d8c1018a6b04ea02f4089807a824b07d401980bb027204940a382b7063208b47ff4147817600cc0fa812506ca)) (q (ReplayFast.packedGroup 6 0x6d43de804f0262028c00281d301ea073c0cb846f01ee0b7c2d7877f0f720e8c09b85c90bd625b42c681830c6a066c28b809f23b21044a788053013605d409c898f01e3037409e811f1d223c2c80d82fb01e104f600887071ebd04e66ef898f1ec504de0f281f92a7a2d340eb838d065d03de06e80f6825f5bbcb7c412d84e6006a092c04f0abe07da091c0e101ba06d402788c505be04940fc953d052e186409141258bd607da091c0dd036a013cb7781fe823f3b8483495f11e5d03ee406832881db02041c040e5915a0092070d12b029e0a3a065c5af03e64012060c435004902be410881d2432218c4fc927c814306dc0a5813681372b8c04d8ae4813f40fc2d7406b8322071c0b5405f80923e7202dce570e26394a01ec3f7001a157201bc3e5150100ae3c38ad8800300047d6805f007a03740da80a314e20b6c1c0808d0082017404b880d070a09e40b7826715522b62000c05b0002378c01b806b1d0200b4015959d1f2e082c055820d05a6031c7b28821103a4a9c40a90050c9621947bf936b1122015cb6d900d0cd61de2035c05b180500de02d8011006e01ac06e40378066016c008900b0e2640140008de31fba3a040da82c109ce000c410921513923fcc02796ef2d49000602d801110863f7401981111d0206d4000900b0e260b042739005041a000c26088211fe648543208037238a33aa000c1111d02042c78080a925123d9405080350592031c7cb8821103a000490c900d182e572c8078f7f05e208043079005044619ac1e28fcc80d7122c95f939e8097025c1c0403d80923eb2019cffd013e00cc6348f8d015e002401e804b1096218c0358fc50182515cae580dd1ff206d493f97391df503060358fc5015e087c06087ad03e600e42d7406b8096212c431803d015e002404f803318d23d747c6823d04463fd47ba95cb10ca3fe493f8efa809700cc7ae804b1fd6027c6348b14807b02bc004821f018200cc7ae804b1fd600f404f8c691f1a3764035822501da08ec7ba8efb1f8a19c43d69299252e3fdc7fd8c171096218cae389b11fc102be04f8f8d1fa602bc0658fa321ae00cc7ae804b1fd6027c63481ef1096218c7c6889124fe3dd477d8865021601aa065c033013e0bf456c8c6901b903060198f5d00963fac04f8c691f1a1c1402d80091f460a4c0f7884b11aa03047fa8ffd0e463fe417386c10cc21bd2060c033013e016c14987351ff9012e060864f013e00cc6348f5d1a96560c6ec80cb05260b7c7fb804b08fe3ff43a180e525220382072c033013e032c14980c11eba560c6ec802f18d23fdc321927d1096218c42d8f8d1fa6087c13582551f8a3dd4140889121ad032e060864f0066027c06587391f462b6402f804b08fe0732065c0c12b063764327809f006631a47ae8f8d1fa603ec16a8e790156032c77d80ed10ca07ac7ba884b1c86218c7fc80e507d247f207dc0c1013e00cc7d18ad900be012cb1694310dde16bc7fe40c1813e00cc6348f5d1fea03047d1829315b21954025847f2a4e3ff47fc87232b210306019809f01820b7c07bc6552dde53b40da40e5850a1aec37240c180b6027c0198c6905aa3fdc0088ff50e0e3fe48fe809f1f1a3f4c057c41107d2577c0124033813e02bc019842d03be4322019c0af05a2027c7e981b506ba00cc05dc27b004901ae7fa8dd900d63faa057cfa300be01243c3409f817639e4057809f1eba15ac06082c900123e8c04683811502017c1f295a910a2223c0728ff50e1e3fe41f28fd3081247f2072cfd304da241c7e240c1815e027c7ae80bb1cf23fdc17080c11bb2032c77d80ed2e02214c4118851111e02bc04f80bb1cf215ac072800281db089411f8f7510ca3fd2072c0bb015e027c2b582e1041a03046ec80cb1df63fdc7ae8fd3127e06d4027840d07ca3a2c30c862108fe4924070c6af1ee9032e071802c818302bc04f80bb05c23fdc73c8f5d006a15ac0858efb01525744057809f1eba190c05d8e79006a15ac93e409f8e0a02ec06082c5059a3e8c1c08ff700be099c04f40c181761664ac08ff6815f0044057805b1f4502be05780bb05fa012402f878705fa004417087231ff902be05d82fd07020024024805f1cf23f4c7fc80c11eba0b8401a80af1fd607bc324884d10e60c5418d82eb088a3dd412b8fc481830b3413380bc817702ec7d1804901b902ee95f8ff9058e53647fb8a21135e3fd438380b380b60042057c65500be0e0404b808b08fd027e38b90bc812b287413882b080c7073400840498092017c04a806304ea320c0b180970242141c03d81b30395018e02f8049012a02ecacf80630572073404b8121031a02bc4c34095943a0ac418e86c90dd61bb40e68655012e0532024c05f0176012450e831d0d921bac376869f0129012605d805f016609d404f804903fa11fa059c0bb2b3e195c15c804908fe030414e80b281833e2c25084a31f1e28246e540bb9fa603dc15b829d1fee567c7c6409f813e0adc059c1d5141200c204fc84f1fde28242518ddc80c7195c00886fd0bfa1c447ec829d1f25017e02f803b143a0c7436486ed00be00ec07b831d00c6192c04ac65501f60754250811e80c7017c030c01b01ba034c06c8341143a0c7437592950d920a9437686530caa06dc041802915ee0dc202fc01b01ba010e5088202807317a428e86028067) (q (ReplayFast.packedGroup 6 0x3e02180370166084400280111092166c2f185f911c620e403380dd036a04641c0813101c606bc0c5801728e22e5467894e10266003a033c011016600ec06a813d26a2018403380fd1906058c067807a80cf004406a813d26a202cc01d831d0406059cb16811e80c302cc084806e808700dc00280111722212424e859b18e6010c06e80d50311010e00288491722004405981190702038c28981af0316338c24394752c6a06b201bc0b30012001401b809301d610a40218be4806f01840598009002200dc019806701ba034c02f8407009201a45f2406780e20844002801b036a02340458081026202dc0dd8067172100de0388211000a044c0758037036a022c0408131101a06ec033c849164a177c98f40618022083c0364043816600cc033852101ba025c021806080db02cc0048005002200dc019806701ba034c02f840700922d2c034c1970121019e002804b0a420e4a01bc0710422001408980eb036a022c0408131101a06ec56a88490bbe0ed42a14017888647ca008c03701660014108801101ba06d400b82e115b22834b77962b00c62bdc55480b1011a074403e816720b6461476c81371e55018e05982e1003603b40408147025a019c08c401780220374059806c802302cc066806900c60044acf96ef01a6261c07b401180c617ac03480f1019a005c0598011070203442b1807f032903462f5854d1302040c0cb401180d230040c581830316018c2f5854d00d2033400b80b30022065c0688103829e140408185aa80c701a406680b3225603f40848063031605a405ec031053e4da2031c0cd01e201a489580b30702034c05e8a0100fe018a084c0b3029103f689580b32b3e03de0fc814880d302cc03780cd042203dc53a8167028a0e04090811f01b258b423d8655129223140ca86ed118601a42f8820881ef02cc18e40cd819a03c607e816d1085037e0be892e819b02cc066811300750336059814d00fe025a048c0b30422025c078827901ed023e09e802915ee037c0dc80e5019a567c047407f8af2082c2ae4017816608440a9965901a6036400b8091012601fc014810903310246059821102665964b16809100de07d40b3811e8123024464b401782a6596406c80d3016608440b2809300fe00a418e8017033105960a9965901660244127831c829b002428b41499fba3eb414e82b71f2e567c805403d807a15ca050c00d07ed00de01b855c80eb02cc01dc2750572567c158403781660844002803702de09740f9803a806f02cc03a80dd00362d7406e80a30166006c3c48175029206fc0a6808d0f0e00da03ac005016607cc0b68215014205940b394d900e905960f980a1016609d40f38188814302cc641800502da08540598167028a01d450e80d9192e059405040758096148403a40a18422034c4c38029010202820f9c7890166084403789d10912195c0f9404b8096006a10ac193089908461a080dd05b5082e290803283e31094b88414d818207c208fc14d023d07e60b38145014102f605e80a081e303c40fc420383ea0c720c9c5e7001a0f4206bc50107ee035c53e41838cba11fa03ac075077a567c14c41098406060c084831c82d714740f44079832605aa008c0790021011e382804681971c1406542078e0a1de2100c70507dd027e382809e82070f94081418d831a004207ec2110021009607e802483ff0dbc01240278e0a009a0fec3e506f90276382809c819b0334012401787ca005a044c3e5011107e61b9801080471c14011405980b200920fac2a5002104261f2810882ef1c140bb41f386ea00420cdc7050335032638280c883e30044103802483db1c14a6b41eb8e0a1a8a0f3c3e51461078e3828ac483c31c1437541df875e00920eed6f70049076e0f680248043008401241d98e0a199a0ebc7050c510756a9e802483a30f940f841cf87ca189a0e6c3e52b61072e3828798839300943828944838f0f944f341bf89aa00420ded355004906b62b8802483571c1493241a9ac3e00920d2c3e50da5067e3828a32833306b40124197ad2a00920c8c705214906269738024830f4aac0124185a60a00920c1c3e5252906069ac802482ff1c148f7417b8f8600920bac6e1002105be3f0801082db1f9c00841698e8200420b3c73b00210586392801082b71aa4008414b87ca0a5a0a4c6e30021051e39b8010828b1cd400841438802009209ec1a5004904e61a9802481bf0d34012407d87ca0cba03cc07900fa059c252874101bd04de32495f0825f57f4a2184da808f19440f085af11fe011a093c0e104be26fa08fc11d145e028207cc28b004902f6a6c89ef017902860188065053a028207bc0f91f49026e04d8bee81eb57f4441963480ef2fd459a8b99076201da078c08115ed02c614480248137312467f8b970aea2cc418481268033048c0b0801880ab050c012402f9bc63c049368e80803300bc06e81b501c25bbca7696f90c2e186450982e1041a086410b801925ce0a5a017c12303ba03840ed809b02f603dc07a80dd036a1ef4096810f0022074cb7794ed0c6a066c19f91b301e249bc0c4885302fe00bc411800700aa031c734409b81ba06d4097812303b603840ee809b01620374096810f036a013c00280f50022074c0e7819705be16bc3bf813712da066c0a4409b81c2048c0ed81dd01ba04b4087820d05fa) (ReplayFast.packedGroup 6 0x159c6774057831231cc0ba815880a7015c0298ce5164a04cc13b89c280a7015c5c88053164a061c6394053882e17840ce88e700a5015e02b84131722512c080889500a703c406e805280af2e4459281dd19ca127406d8cef17ca0156049944680a7596459240518226045ca1d81b50036068c0d08258809f02c407d4045937e038201fc35901c900f60e9813a804f0d9401e8027012a037201ec03f06ca0d9c002805304d2083402285f30bd200f40de404580c2011201fc053007e0d9c02785f3010e5b3c1f18189051e00f601884070079013e029806106ca0d9c022c051036a0454000403f80a60d9c022803f009e05943c483e2809f0d94027404586ca0d9c027805306ce0d9406485a5036a036406e811101fd00fe1b28053008a0d9c01f8061009d00fe2f48253268600fc2ea80ac808b0d94029927102ca0112029c76d06ca1e9c3cd836700a20154069805305bd01560b381b500a72db406e4051804e01bc06e404f836a011606e811100dd010632980908027006c06f8b5c801700cc0058071000a045c108801b036a024c045808102622034a1d81bb0bbe004a01cc5b7263e1122009c50107ee4c7c2bc400b81ba044c0ad81212351001e0ad82cf2b3e0b2401c400382b60b24001959f1ea5000e0ad82c902e6056c36482c90cf6000c009815b0016029c0ad82c9000600640548041000e3e82020d59f0d92056c164867b043e08fc03388fb1b7e074caf195a702960152003c0a9000e19ec0ad82c9000601042528dcc8083056c167959f0592074cafb8dbf0073006c13980052b4d000eacf815b059e0b240138002801718f4b0140038c7a056caf8800302b60b24364818b007218f4778803502b60b3cacf82c903ca043405c9123182e580c4258007001621dc02e80c51e8e0104014812b21de1d4c0fe8344807344540868f188007020c02c800302b60b24364818b1f41004e0c580648007020c02c807f0006446402880e10209000e02c8051058e0b14009807f00063b6c830863d0072042cae58f2d214e02a411383f8807301fc289867b024e391a001c051041a0b1c162801300fe000c74880391b76383c02980572b923a6a01cc051058a0b1c0098513008a042c52c8a710bd625b40fb811b02dd000e0288003007218f4af8403980a20b1403f8f608007014416382c5002601fc289867b000641cc785810b039a37cc25381b503aa060c027896d00c2007c0b74003806a18f4028820d058e0b14009807f24fa580c4298855000e208c46b8e0f000602340368eff00fe144c33d810b2b5604d4702845d000a00e43c68428802701d403f85130cf63b9c009863d2be2580c79a80070216383c02d405180fe01d40288099257e401a04cc07f00ea016404c81c713e62ecc8ce819722550266028807f1fae0164289867b0132047476d82bb20c2097c0778127894e06da08ec513005a049c191405180b2020c03f8513029244644f989d905c2197402889bf023a11fc04b4059810601fc289805902c205ac0a489f31e36496c4ec8eb682d719ec2378513094206dc0b080970131058602c867b08de144c25081b70c7601d403f8c0d02c20b1c1628ee91dce3a44ae58e9b044e07bc42a88d708ba00e43c6806082c3016403f80830c76128460680dd1d6d0166250863b010601d40ad82c9059e303475c815b059e567c164867b08de144c25081b7010603b40c68161038a07a40b5815f00b20184b7590831d76410411384e512a1063607684a10a2607340b081a50235062e32a8090830717a4097c0dd03a900260978008808f011c004409b81360022065c0cb001105fe103800882fb08040044179850e002204fc09f0011016e02d8008804f009c004409d813a00220bbc34f0011008e01180088027004c004417582ee00220b7c19b00110326064800882db312c00441698c6200220b3c1ed001105960f5800882c3078c004415b83c2002206dc0db001105362c980088293176400441479b4600220a2c595001104de98c8008825b57d4004412983b20022090c1d70011047e27d80088213072c00441038392002207ed51d001103dea34800881e34f3c00440ed83560022075d2c1001103660cf800881af268c00440d5acf60022069c191001103463fd8008819f56cc00440cd82fe002205ec303001102de187800881671b6400440a58e0e0022048d26b0011023e28c8008811b148c00440838e32002203fc713001101d6386800880db149400440698e360022033c6810011018e33e800880c305e4004405f8de60022024c3090011010e38f8008807700242b38178806f035c26f4017814a0622008c1572645003e1b08024801303c400780b3006e002406e8016801301d406c80d30166084400880010066012402f8407027a4d44004962d028a023c7d08fa500ca12840414009802202cc02f8407027a4d44024803300120c748958b2317ca056c04880bd031900de00880b3031600dc03a80d90226035409e935103ee01840b48167017900de00780110166037400d878707ae0b840b38320801f02cc00780dd006e005e00b808c806f003c06e80a3036a02cc00d8211000a00443c38a0d027e018c1708ad90052059c0b080b1039e0e6a007c00f01663424677800900762fec03380970226082a00bc0dd036a02cc00d8787141a04fc031812915b1)))) (q (q (ReplayFast.packedGroup 6 0x374b2c8ad501022d2c1068b5c8037001c7d08fad009a00ec5cb400d810e17cc003803900ae006c006802d25d633ec59c80e700a5006e003803900ae2e5402e92eb173d005e00380390066014408b811305b5001e1468006801700d467b8b2b00fe31d2003c03d01ba596401e80dd000e022c01a8033021e045c00c800b1d023c047f9802f009e2074805886301da0b245818f9724fe4032005c03d011600d4002803300320374051800b013e05bc0678015002e016c04140159fca39dc0278fde801700f406e80a300c2002c09e81a901821f44208815f011600d400280330032001c08b810f14e206d410682fd005201e433d81c3034e2d3c08180f901761b541ae86d70046010c00a891917ea2ba49df8b4a801710440af8007011600d4002803d01ba06d4098820d05fa01f4b7783c30136012c03b801d0b224f2c46f875d02024a2c005867b172a2d7c02f8136800f00f4035800701ba00ac00d406b80d6099400d406b807a0372003c08b007a001cacf80e10596006c009809700c2057c0b8806b019a0342003c03d020a00f404586c9059e042400d8097000d00f6022803f02b63e9c045828d006a00f408a8032807b00fc0ad828d201601840af8031836a056c1918369006100d601a803d19ed022e0e98000801703d4005407780ee002a041d207001502060bc800a80ff0ddc0054017802e002a03dc495001501d60ac800a80df05dc005406d82ea002a029c6cb00a501960a6805280c71e44029405d80a6047c005405b99f2002a006c00d00a50166a388052809f13a4029404d88e2014a025c5e500a501262f18052808f101c0054045816e002a020c417001500fe0598052807b023c0294039811a014a01ac06d00a500b620e800a803f0124005400180a600dc1468005000200e45cc4001806e00f41468001003e00d40168107036a182c0af81a7029e0172016c01f007a0a3400080350c1605c4094802c803f000401b828d007a007c030403d806a04440858a71023500de0378052806b002c0298035006e03740ad80b70166447c046806d051a0034684831d02be01145008260806b014c01a8059051a00d6029800b006e070401a8097049200f442480dd00da02dc892403d812e092403040358016014c01b808d01ba056c05b8034806f014c037804a806b02cc88f402581e61a72011cf551ce6008c7c240158016014c1d883a50aca2b2c00a8b04804700d405580af018d003e22f931e8017002c975800f02ba002a007c579000a003a00ec16900a5003e0298037001e002c97585788023014c07380d6801f0624008815b025e007400880250212008c076815b036600f4164800e807b002c00d83d71e91003e008800b003a0094084800f036600f4076815b013a00fc1068117021e085c0268028807b014c01cc06d00650096029801101da00740ad817b00da186436180f90d8e00941ac8041036607fc10682170066014c008815b041a0bf400e800b0efe061400780ed0dae01b408b810f0052013433d817f008600f448788bb00710106008815b025d003e0bd815b008203e4007401d8022056c147401180a6007403694b711be22ec00280110066074c01cc05307ee137c075858e805304f405181a9036a29c4506813f009e00a2018c36306ba1dfc546891b251500760298005002201b40b4803311be074c45d801d01ba044c08a8c8302c60c7407480bf036201ea00ec05303aa17ac22485d301d612b2008c05300da178c005801100e200140bd81df0efe007401880330226045c0da801b0262024c01c403180a6178c8fa88e1029a51c4090818e803b04f4005854d0bd616a41c281d5037248cc05a81508023014c036803300a6178c8fa88e10d1a004408a81d5036a17ac09896310ae90046029817b0be6178c8fa88e5122a2384449806d027a004400e8121029a010c0fd80bd09e212b426b8384803b05ec0be80dd036a004c3b182e10036046407c8505008e0342008c5f302fa19ec00880dd02321414068401180a6178c8fa88e1112601b400581210062053400881fb017a0abc27796d9095a37cc23785eb0b52158a008c0530bc647d4472891511c2224c71180112db2030c0ea812503690046029806d1c4622d4021400b80a6002c03185f300da0184019805b201600647f984e901ba3a02005c0530ae6018c036859b2a9a237c08085f300ea00440ad80610302007426f814703e2145c07180dd0016083408c406380a615cc00680748023014c2b980752386014c0088075038200dc0c9401180ea0044043819300c607140ab816500ca3544b1d801c80c7014c2b9806300ea021c0c9806d0bc621ec47193b511c21a3430480cb026601942ba801d07920512008c053000a00442f980a10ae500460298005042a004400e858f07ee05a446f810110b2137a008c58f002201d40c9850100c215cc26f85a302aa03f4211818080eb00141fb4011802201ce029817d00df0234019406580a61084a56816880bb53b4039405b82b604848054059811a015e109803280a715740028b9100a6015c67580871649015e029815500ae04f402e85e9030606e405b813100b2016c20d818918e501760298cea80b70ed4939405799d6015c02cd2eb19dd015e34d8101112a067420b89a501e2063a029c0531722015c34d810111be46f40ba8ce511a2) (ReplayFast.packedGroup 4 0x44b2c400b8006056c01f801b005a007c00380390022003400587d1091900467fb81151f4d00360ad803f2015002e001815b007e402c0068003007e056c7eb80470036007c008802d00c20504005800114e23e9c018810f25c5000e00d802d001a007c00380dd00061b5c538801d004605f40a98015005201843e88025005601340278e7102da08343d19545013500ae36b801f1f423fc408780a51df23fb417d82051ee500a67f9804f1d01008e01b8006803b048c0034003803e001c001801d0092035433d801f007200cc00c8fa7209a045c6ee401d8006006c00f800d002203740038cf700020064b778cff009a3fba001c01f001a007400080190006037400380392dde33fc02680651222010c0338bf5041a3e82001c00d003e00740768007007201248fa80d501ee04b447088e50006245403486f1004603740038a7100ca009410e8577041a26545fd808517dd008e00f80070072003402491f511ca245403486f111be040406a867b11c2037405180652cb205043c487d701121dbc030401d80e6001a00dc00d000e00e45cc804923ea239448a8023003a006c36b806f1729008e0068b990092001c8fa88e1003e00fc07b8b9f0ace01945cb401b800200345cc8007003e006406e965915aa02045a5820d0035007600680071732)) (q (ReplayFast.packedGroup 3 0x2d7c0098071001d004e001800b001a00145af806d00ea308c0038081175e005409e800102fa004c030817b028203041e581430dfe008409c81db04dd004e0368001003203740068049000e004c57086d701a90056006800700160014001803900f62d7a000c003189e0004002800b0006001c01c806d188e2d7c031807500f61bc40a08c22801b000c627400b8006313c006800a8023001c01c803f008a056c7eb8011008e0752006c00d253e04cc013882c801b012400391f511c2003401f8045025a03dc0328bef00aa340a006c003000e03740da813100b23122005caf90007001400f80070072000c01f815b0016) (q (ReplayFast.packedGroup 2 0x21c001800715f2311c5af804100a5002600380390002015c0c18005010e000c1068af9188e2d7c5d7804100110006001800700160034040800f000208345d740018002003c08a81b5022e0bf40068049000e00fc0ad801101aa37740929016801f003c01f804502b63e9a007c00d00920014005800301ba) (ReplayFast.packedGroup 1 0x600042f48010800703740008183000a001c01c8057002e002408c80e30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33351 : (runProg 6 (evenMask 217) (s33351,get4 s33351 0) p33351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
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
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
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
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h62 h64 h78 h80 h87 h90 h94 h102 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s33351 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3323,(R (R Z7389 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u90 Z929 90),(R (R Z4616 u62 62) u126 126),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R Z1515 u94 94),(R (R Z5452 u62 62) u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R Z2482 u111 111),(R Z6797 u94 94),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z173,Z3572,Z7507,Z173⟩,⟨Z1064,(R Z4844 u8 8),Z1064,Z1064⟩,⟨Z1781,(R Z5709 u102 102),Z1781,Z1781⟩,⟨Z2647,(R (R (R Z6931 u16 16) u64 64) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R Z351 u87 87),Z3813,(R Z7653 u94 94),(R Z351 u87 87)⟩,⟨Z1203,Z4995,Z1203,Z1203⟩,⟨Z2021,(R (R Z5858 u62 62) u126 126),Z2021,Z2021⟩,⟨(R u127 Z2830 127),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z593,Z4236,Z7797,Z593⟩,⟨Z1382,Z5274,Z1382,Z1382⟩,⟨(R u107 Z2232 107),Z6514,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3033 107),(R (R Z7320 u16 16) u80 80),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3375,Z7411,(R u65 Z28 65)⟩,⟨Z990,(R (R Z4703 u62 62) u126 126),Z990,Z990⟩,⟨Z1584,(R Z5527 u87 87),Z1584,Z1584⟩,⟨(R u113 Z2511 113),Z6824,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z191,Z3632,Z7540,Z191⟩,⟨Z1099,(R Z4873 u8 8),Z1099,Z1099⟩,⟨Z1849,(R (R Z5759 u62 62) u126 126),Z1849,Z1849⟩,⟨Z2668,Z6961,Z2668,Z2668⟩⟩,⟨⟨(R Z404 u80 80),Z3847,Z7675,(R Z404 u80 80)⟩,⟨Z1240,(R Z5031 u102 102),Z1240,Z1240⟩,⟨Z2060,Z6062,Z2060,Z2060⟩,⟨Z2867,(R Z7138 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4364 u62 62) u126 126),Z7833,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1412,(R (R Z5325 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u43 Z2251 43),(R Z6626 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3087,(R (R Z7336 u16 16) u80 80),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3462,(R Z7433 u64 64),(R u65 Z63 65)⟩,⟨Z1006,(R Z4768 u8 8),Z1006,Z1006⟩,⟨Z1627,(R (R Z5559 u87 87) u102 102),Z1627,Z1627⟩,⟨(R u49 Z2528 49),(R Z6862 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z244,Z3686,Z7584,Z244⟩,⟨Z1115,(R (R (R Z4899 u8 8) u62 62) u126 126),Z1115,Z1115⟩,⟨Z1877,(R Z5789 u102 102),Z1877,Z1877⟩,⟨(R u49 Z2694 49),Z6995,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z492 78),(R Z3984 u8 8),(R Z7737 u94 94),(R u78 Z492 78)⟩,⟨(R Z1276 u26 26),Z5199,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2097 u102 102),(R (R Z6253 u16 16) u80 80),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2883,(R (R Z7180 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z724,Z4478,Z724,Z724⟩,⟨(R u90 Z1442 90),Z5367,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2301 45),(R Z6739 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R (R Z7354 u16 16) u80 80),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,Z7470,(R u65 Z117 65)⟩,⟨Z1028,(R (R (R Z4797 u8 8) u62 62) u126 126),Z1028,Z1028⟩,⟨(R (R Z1677 u80 80) u94 94),Z5666,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2576 49),Z6889,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3759,Z7619,(R Z296 u102 102)⟩,⟨(R Z1147 u94 94),(R Z4944 u102 102),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z1939 u102 102),(R Z5819 u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2764,Z7027,Z2764,Z2764⟩⟩,⟨⟨(R u107 Z548 107),Z4086,(R Z7765 u64 64),(R u107 Z548 107)⟩,⟨(R u90 Z1343 90),Z5247,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2201,Z6374,Z2201,Z2201⟩,⟨Z2960,(R (R Z7303 u16 16) u80 80),Z2960,Z2960⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4548 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1459,(R Z5393 u102 102),Z1459,Z1459⟩,⟨(R u45 Z2330 45),(R (R Z6777 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u127 Z3295 127),(R (R Z7371 u16 16) u80 80),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3327,(R (R Z7393 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z959,(R Z4636 u102 102),Z959,Z959⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5473 u102 102),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z6805 u64 64),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z178,Z3589,Z7524,Z178⟩,⟨Z1076,(R Z4850 u8 8),Z1076,Z1076⟩,⟨(R u43 Z1801 43),(R (R Z5715 u62 62) u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2652,Z6936,Z2652,Z2652⟩⟩,⟨⟨Z383,Z3818,(R (R Z7659 u64 64) u94 94),Z383⟩,⟨Z1210,(R (R Z5000 u62 62) u126 126),Z1210,Z1210⟩,⟨(R Z2043 u111 111),(R (R Z5866 u62 62) u126 126),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2843,Z7077,Z2843,Z2843⟩⟩,⟨⟨Z607,Z4280,(R Z7811 u64 64),Z607⟩,⟨Z1388,Z5282,Z1388,Z1388⟩,⟨(R u107 Z2239 107),Z6542,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R Z7324 u16 16) u80 80),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,Z7418,(R u65 Z34 65)⟩,⟨Z994,(R (R Z4714 u62 62) u126 126),Z994,Z994⟩,⟨Z1601,(R (R Z5534 u87 87) u102 102),Z1601,Z1601⟩,⟨(R u113 Z2515 113),(R Z6839 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,Z7552,(R u1 Z195 1)⟩,⟨Z1103,(R (R Z4879 u8 8) u102 102),Z1103,Z1103⟩,⟨Z1858,Z5768,Z1858,Z1858⟩,⟨Z2672,Z6967,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z437 65),Z3859,Z7679,(R u65 Z437 65)⟩,⟨Z1244,Z5039,Z1244,Z1244⟩,⟨(R Z2072 u8 8),Z6082,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2871,(R (R Z7144 u64 64) u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u109 Z659 109),(R Z4384 u87 87),(R Z7839 u64 64),(R u109 Z659 109)⟩,⟨Z1420,(R Z5335 u87 87),Z1420,Z1420⟩,⟨(R u107 Z2271 107),Z6658,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3093,(R (R Z7340 u16 16) u80 80),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,Z7449,(R u65 Z67 65)⟩,⟨Z1016,(R Z4779 u8 8),Z1016,Z1016⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z5575 u62 62) u87 87) u126 126),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R Z6868 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3708,(R Z7596 u64 64),(R (R Z269 u8 8) u14 14)⟩,⟨Z1125,(R Z4923 u87 87),Z1125,Z1125⟩,⟨Z1883,Z5797,Z1883,Z1883⟩,⟨(R u113 Z2714 113),(R Z7000 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4012 u8 8),(R Z7747 u64 64),(R u90 Z499 90)⟩,⟨(R u90 Z1283 90),Z5205,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2101 u102 102),(R (R Z6266 u16 16) u80 80),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2887,(R Z7282 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R Z749 u16 16),Z4496,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1447,(R Z5374 u102 102),Z1447,Z1447⟩,⟨(R u109 Z2314 109),(R (R Z6765 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u127 Z3239 127),(R (R Z7358 u16 16) u80 80),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3522,Z7479,(R u65 Z127 65)⟩,⟨Z1032,(R Z4806 u8 8),Z1032,Z1032⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5674,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6900 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3763,(R Z7629 u64 64),(R Z321 u8 8)⟩,⟨Z1154,(R (R Z4950 u62 62) u126 126),Z1154,Z1154⟩,⟨Z1962,(R Z5829 u102 102),Z1962,Z1962⟩,⟨(R Z2783 u102 102),(R Z7033 u64 64),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4116 u62 62) u126 126),(R Z7777 u94 94),(R u107 Z557 107)⟩,⟨(R u90 Z1353 90),Z5252,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2206,Z6454,Z2206,Z2206⟩,⟨(R u90 Z2976 90),(R (R Z7308 u16 16) u80 80),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z883,Z4572,Z883,Z883⟩,⟨Z1468,(R (R Z5401 u62 62) u126 126),Z1468,Z1468⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6781,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u127 Z3299 127),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,Z7399,(R u65 Z20 65)⟩,⟨Z971,Z4674,Z971,Z971⟩,⟨Z1572,(R (R Z5492 u62 62) u126 126),Z1572,Z1572⟩,⟨(R u49 Z2496 49),Z6811,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z182,Z3603,Z7528,Z182⟩,⟨(R Z1090 u87 87),(R (R Z4860 u8 8) u102 102),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1818 107),(R (R (R Z5730 u62 62) u102 102) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2660,Z6942,Z2660,Z2660⟩⟩,⟨⟨Z391,Z3827,Z7665,Z391⟩,⟨Z1219,(R Z5013 u102 102),Z1219,Z1219⟩,⟨(R Z2048 u111 111),Z5986,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2850,(R Z7098 u94 94),Z2850,Z2850⟩⟩,⟨⟨Z615,Z4302,Z7819,Z615⟩,⟨Z1394,(R (R (R Z5290 u62 62) u102 102) u126 126),Z1394,Z1394⟩,⟨(R u43 Z2243 43),Z6562,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3073 u64 64),(R (R Z7328 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,Z7424,(R u1 Z39 1)⟩,⟨Z998,(R Z4739 u8 8),Z998,Z998⟩,⟨(R u127 Z1608 127),(R (R Z5543 u87 87) u102 102),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2519 113),(R Z6849 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3653,(R Z7563 u64 64),(R u65 Z225 65)⟩,⟨Z1107,(R Z4885 u8 8),Z1107,Z1107⟩,⟨Z1863,Z5775,Z1863,Z1863⟩,⟨Z2676,Z6975,Z2676,Z2676⟩⟩,⟨⟨Z459,Z3863,(R Z7701 u94 94),Z459⟩,⟨(R Z1248 u87 87),(R (R Z5045 u62 62) u126 126),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2083,Z6126,Z2083,Z2083⟩,⟨Z2875,Z7164,Z2875,Z2875⟩⟩,⟨⟨(R u78 Z702 78),(R Z4404 u87 87),(R Z7851 u64 64),(R u78 Z702 78)⟩,⟨Z1430,Z5352,Z1430,Z1430⟩,⟨(R u107 Z2275 107),Z6716,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3098,(R (R (R Z7344 u16 16) u80 80) u94 94),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3493,(R Z7456 u94 94),(R u65 Z71 65)⟩,⟨Z1020,(R (R Z4785 u8 8) u87 87),Z1020,Z1020⟩,⟨Z1656,(R (R (R Z5582 u62 62) u87 87) u126 126),Z1656,Z1656⟩,⟨(R u113 Z2552 113),Z6874,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3718,(R Z7601 u94 94),(R (R Z273 u8 8) u14 14)⟩,⟨Z1133,Z4928,Z1133,Z1133⟩,⟨Z1887,Z5804,Z1887,Z1887⟩,⟨(R u113 Z2725 113),(R Z7004 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4036 u8 8),(R Z7753 u64 64),(R u90 Z505 90)⟩,⟨Z1292,(R (R Z5220 u62 62) u126 126),Z1292,Z1292⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2892,(R (R Z7294 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4520,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u90 Z1451 90),Z5378,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2322 109),(R (R Z6769 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u127 Z3246 127),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨Z141,Z3545,Z7483,Z141⟩,⟨Z1037,(R (R Z4815 u8 8) u87 87),Z1037,Z1037⟩,⟨Z1742,(R Z5684 u102 102),Z1742,Z1742⟩,⟨(R u113 Z2605 113),(R (R Z6920 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z331,Z3793,Z7638,Z331⟩,⟨Z1160,(R Z4969 u87 87),Z1160,Z1160⟩,⟨Z1967,(R (R Z5841 u62 62) u126 126),Z1967,Z1967⟩,⟨Z2787,(R (R Z7056 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z573,Z4206,(R Z7783 u94 94),Z573⟩,⟨(R (R u90 Z1358 90) u94 94),Z5258,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2222 43),Z6478,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u90 Z2992 90),(R (R Z7312 u16 16) u80 80),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4590 u102 102),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1477,Z5408,Z1477,Z1477⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6788,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3309,(R (R Z7380 u16 16) u80 80),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,Z7406,(R u65 Z24 65)⟩,⟨(R Z985 u87 87),Z4696,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1577,(R (R Z5506 u62 62) u126 126),Z1577,Z1577⟩,⟨(R u113 Z2507 113),Z6819,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z187,Z3617,(R Z7534 u94 94),Z187⟩,⟨Z1095,(R (R Z4868 u8 8) u102 102),Z1095,Z1095⟩,⟨(R u107 Z1830 107),(R (R Z5745 u62 62) u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2664,(R Z6950 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R Z400 u80 80),Z3831,Z7669,(R Z400 u80 80)⟩,⟨(R Z1226 u8 8),Z5024,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2052,Z6014,Z2052,Z2052⟩,⟨Z2859,Z7111,Z2859,Z2859⟩⟩,⟨⟨(R u45 Z631 45),Z4352,Z7825,(R u45 Z631 45)⟩,⟨Z1408,(R (R Z5305 u62 62) u126 126),Z1408,Z1408⟩,⟨(R u43 Z2247 43),(R Z6586 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3078 u64 64),(R (R Z7332 u16 16) u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3434,Z7428,(R u1 Z43 1)⟩,⟨Z1002,(R Z4746 u8 8),Z1002,Z1002⟩,⟨(R u127 Z1617 127),(R (R (R Z5549 u62 62) u87 87) u126 126),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2524 49),(R Z6853 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,Z7572,(R u65 Z232 65)⟩,⟨Z1111,(R Z4894 u8 8),Z1111,Z1111⟩,⟨Z1873,(R (R Z5781 u62 62) u126 126),Z1873,Z1873⟩,⟨Z2680,Z6979,Z2680,Z2680⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3875,(R Z7722 u64 64),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1252 u87 87),(R (R Z5054 u62 62) u126 126),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2093,Z6218,Z2093,Z2093⟩,⟨Z2879,(R (R Z7174 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4470,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R Z1435 u26 26),(R (R Z5361 u62 62) u126 126),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2294,Z6724,Z2294,Z2294⟩,⟨Z3102,(R (R Z7349 u16 16) u80 80),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,Z7464,(R u1 Z92 1)⟩,⟨Z1024,(R (R Z4791 u8 8) u102 102),Z1024,Z1024⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z5661 u62 62) u126 126),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2556 113),(R Z6880 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3724,Z7612,(R u78 Z284 78)⟩,⟨(R Z1142 u94 94),Z4940,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u45 Z1892 45),Z5811,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2750,(R Z7015 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4043 u8 8) u62 62) u126 126),Z7759,(R u43 Z531 43)⟩,⟨(R u90 Z1336 90),(R Z5226 u87 87),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2176,Z6354,Z2176,Z2176⟩,⟨(R u113 Z2937 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4542,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u90 Z1455 90),Z5387,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2326 109),(R (R Z6773 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 (R Z3260 u111 111) 127),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z165,Z3555,Z7496,Z165⟩,⟨Z1041,(R (R Z4823 u8 8) u87 87),Z1041,Z1041⟩,⟨Z1772,(R (R Z5696 u62 62) u126 126),Z1772,Z1772⟩,⟨Z2626,(R (R Z6926 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z344,Z3799,Z7648,Z344⟩,⟨Z1165,(R (R (R Z4977 u62 62) u87 87) u126 126),Z1165,Z1165⟩,⟨Z2015,(R (R Z5848 u62 62) u126 126),Z2015,Z2015⟩,⟨(R u127 Z2815 127),(R (R Z7061 u16 16) u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z588 u16 16),Z4214,(R (R Z7790 u64 64) u94 94),(R Z588 u16 16)⟩,⟨Z1362,(R (R Z5266 u62 62) u126 126),Z1362,Z1362⟩,⟨(R u107 Z2226 107),Z6494,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3015 43),(R (R Z7316 u16 16) u80 80),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z922,Z4604,Z922,Z922⟩,⟨Z1507,(R (R Z5413 u62 62) u126 126),Z1507,Z1507⟩,⟨(R (R Z2458 u16 16) u64 64),Z6793,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3318,(R (R Z7385 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3324,(R (R Z7390 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z932,(R Z4624 u102 102),Z932,Z932⟩,⟨(R Z1516 u94 94),Z5459,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R (R Z2483 u80 80) u111 111),Z6801,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z174,Z3575,(R Z7511 u64 64),Z174⟩,⟨Z1065,(R Z4846 u8 8),Z1065,Z1065⟩,⟨(R Z1782 u102 102),Z5711,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2648,Z6932,Z2648,Z2648⟩⟩,⟨⟨(R Z352 u87 87),Z3814,(R Z7654 u94 94),(R Z352 u87 87)⟩,⟨Z1205,Z4996,Z1205,Z1205⟩,⟨Z2025,(R (R Z5860 u62 62) u126 126),Z2025,Z2025⟩,⟨(R Z2836 u87 87),Z7069,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z594,Z4240,Z7798,Z594⟩,⟨Z1383,(R (R Z5275 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u107 Z2233 107),Z6518,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3035 107),(R (R Z7321 u16 16) u80 80),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3378,Z7413,(R u65 Z29 65)⟩,⟨Z991,(R (R Z4704 u62 62) u126 126),Z991,Z991⟩,⟨Z1586,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1586,Z1586⟩,⟨(R u113 Z2512 113),Z6825,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z192,Z3633,(R Z7545 u64 64),Z192⟩,⟨Z1100,(R (R (R Z4874 u8 8) u62 62) u126 126),Z1100,Z1100⟩,⟨Z1850,(R Z5763 u102 102),Z1850,Z1850⟩,⟨Z2669,(R Z6962 u94 94),Z2669,Z2669⟩⟩,⟨⟨(R Z405 u80 80),Z3848,Z7676,(R Z405 u80 80)⟩,⟨Z1241,(R Z5032 u102 102),Z1241,Z1241⟩,⟨Z2061,(R Z6066 u94 94),Z2061,Z2061⟩,⟨Z2868,(R Z7140 u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4374 u87 87),Z7834,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1413,(R Z5330 u87 87),Z1413,Z1413⟩,⟨(R u43 Z2252 43),Z6630,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3089,(R (R Z7337 u16 16) u80 80),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3463,Z7439,(R u65 Z64 65)⟩,⟨Z1007,(R Z4772 u8 8),Z1007,Z1007⟩,⟨Z1630,(R (R Z5561 u87 87) u102 102),Z1630,Z1630⟩,⟨(R u49 Z2529 49),Z6863,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z247,Z3688,(R Z7588 u94 94),Z247⟩,⟨Z1121,(R (R (R Z4901 u8 8) u62 62) u126 126),Z1121,Z1121⟩,⟨Z1879,(R Z5791 u102 102),Z1879,Z1879⟩,⟨(R u113 Z2708 113),Z6996,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z496 78),(R Z3988 u8 8),(R (R Z7740 u64 64) u94 94),(R u78 Z496 78)⟩,⟨(R Z1278 u26 26),Z5201,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2098 u102 102),(R (R Z6254 u16 16) u80 80),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2884,(R (R Z7183 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R Z746 u16 16),(R Z4482 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u90 Z1443 90),Z5368,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2308 45),(R Z6747 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R (R Z7355 u16 16) u80 80),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3517,Z7474,(R u65 Z118 65)⟩,⟨Z1029,(R (R Z4799 u8 8) u87 87),Z1029,Z1029⟩,⟨Z1678,Z5667,Z1678,Z1678⟩,⟨(R u49 Z2578 49),Z6891,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,Z3760,(R Z7622 u64 64),Z300⟩,⟨Z1149,Z4946,Z1149,Z1149⟩,⟨Z1955,(R (R (R Z5821 u62 62) u102 102) u126 126),Z1955,Z1955⟩,⟨Z2773,Z7028,Z2773,Z2773⟩⟩,⟨⟨(R u107 Z551 107),Z4104,(R Z7769 u94 94),(R u107 Z551 107)⟩,⟨(R u90 Z1347 90),Z5248,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2202,Z6378,Z2202,Z2202⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R Z7304 u16 16) u80 80),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4556,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1464,(R Z5394 u102 102),Z1464,Z1464⟩,⟨(R u45 Z2331 45),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u127 Z3296 127),(R (R Z7372 u16 16) u80 80),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3328,(R (R (R Z7394 u16 16) u64 64) u80 80),(R u1 Z12 1)⟩,⟨Z960,(R (R (R Z4644 u62 62) u102 102) u126 126),Z960,Z960⟩,⟨(R (R Z1541 u26 26) u62 62),Z5478,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u49 Z2490 49),Z6806,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z179,Z3598,Z7525,Z179⟩,⟨Z1077,(R Z4854 u8 8),Z1077,Z1077⟩,⟨(R u43 Z1802 43),Z5720,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2653,(R Z6937 u94 94),Z2653,Z2653⟩⟩,⟨⟨Z385,Z3823,Z7660,Z385⟩,⟨Z1212,Z5003,Z1212,Z1212⟩,⟨(R Z2044 u111 111),(R (R Z5869 u62 62) u126 126),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2844,Z7078,Z2844,Z2844⟩⟩,⟨⟨(R Z612 u80 80),(R Z4284 u102 102),(R Z7814 u64 64),(R Z612 u80 80)⟩,⟨Z1391,(R (R Z5283 u62 62) u126 126),Z1391,Z1391⟩,⟨(R u107 Z2240 107),Z6550,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3045 107),(R (R Z7325 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3388,Z7419,(R u1 Z36 1)⟩,⟨Z995,(R (R Z4716 u62 62) u126 126),Z995,Z995⟩,⟨(R u127 Z1602 127),(R Z5536 u87 87),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2516 113),Z6842,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3641,Z7557,(R u1 Z200 1)⟩,⟨Z1104,(R (R Z4880 u8 8) u102 102),Z1104,Z1104⟩,⟨Z1859,Z5769,Z1859,Z1859⟩,⟨Z2673,(R Z6970 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z440 65),Z3860,(R Z7681 u64 64),(R u65 Z440 65)⟩,⟨Z1245,(R (R Z5040 u62 62) u126 126),Z1245,Z1245⟩,⟨Z2080,Z6086,Z2080,Z2080⟩,⟨Z2872,(R Z7151 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u109 Z660 109),(R Z4386 u87 87),Z7843,(R u109 Z660 109)⟩,⟨Z1421,(R Z5336 u87 87),Z1421,Z1421⟩,⟨(R u107 Z2272 107),Z6674,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3095,(R (R Z7341 u16 16) u80 80),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,(R Z7452 u64 64),(R u65 Z68 65)⟩,⟨Z1017,(R Z4780 u8 8),Z1017,Z1017⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5577 u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),Z6869,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3712,(R Z7598 u94 94),(R Z270 u8 8)⟩,⟨Z1127,Z4925,Z1127,Z1127⟩,⟨Z1884,Z5798,Z1884,Z1884⟩,⟨(R u113 Z2718 113),(R Z7001 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4016 u8 8),Z7748,(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1284 90),(R (R Z5206 u62 62) u126 126),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6270 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2889,(R Z7286 u64 64),Z2889,Z2889⟩⟩,⟨⟨Z750,(R (R Z4506 u62 62) u126 126),Z750,Z750⟩,⟨Z1448,Z5375,Z1448,Z1448⟩,⟨(R u109 Z2315 109),(R (R Z6766 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u127 Z3241 127),(R (R Z7359 u16 16) u80 80),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3524,Z7480,(R u65 Z128 65)⟩,⟨Z1033,(R Z4809 u8 8),Z1033,Z1033⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5677,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3764,Z7635,(R Z323 u8 8)⟩,⟨Z1155,(R (R Z4964 u62 62) u126 126),Z1155,Z1155⟩,⟨Z1964,(R (R (R Z5830 u62 62) u102 102) u126 126),Z1964,Z1964⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z7035 u64 64),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4190,(R Z7779 u94 94),(R u107 Z558 107)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5253,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2212 43),(R Z6458 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2982 90),(R (R Z7309 u16 16) u80 80),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z904 u26 26),Z4576,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1471,Z5403,Z1471,Z1471⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6783,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u127 Z3300 127),(R (R Z7377 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,Z7401,(R u65 Z21 65)⟩,⟨Z982,Z4676,Z982,Z982⟩,⟨Z1573,(R (R Z5497 u62 62) u126 126),Z1573,Z1573⟩,⟨(R u49 Z2499 49),Z6812,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z184,Z3613,(R Z7530 u64 64),Z184⟩,⟨(R Z1091 u87 87),(R Z4864 u8 8),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1819 107),(R (R Z5736 u62 62) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2661,(R Z6945 u64 64),Z2661,Z2661⟩⟩,⟨⟨Z392,Z3828,(R Z7666 u64 64),Z392⟩,⟨(R Z1222 u8 8),Z5015,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2049,Z5990,Z2049,Z2049⟩,⟨Z2852,Z7102,Z2852,Z2852⟩⟩,⟨⟨(R Z616 u80 80),Z4304,(R Z7822 u64 64),(R Z616 u80 80)⟩,⟨Z1395,Z5295,Z1395,Z1395⟩,⟨(R u43 Z2244 43),(R Z6574 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3074 u64 64),(R (R Z7329 u16 16) u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3418,(R Z7425 u94 94),(R u1 Z40 1)⟩,⟨Z999,(R Z4740 u8 8),Z999,Z999⟩,⟨Z1610,(R Z5545 u87 87),Z1610,Z1610⟩,⟨(R u113 Z2521 113),(R Z6850 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3654,Z7568,(R u65 Z226 65)⟩,⟨Z1108,(R Z4886 u8 8),Z1108,Z1108⟩,⟨Z1864,(R (R Z5777 u62 62) u126 126),Z1864,Z1864⟩,⟨Z2677,Z6976,Z2677,Z2677⟩⟩,⟨⟨Z463,Z3864,Z7708,Z463⟩,⟨(R Z1249 u87 87),Z5048,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2084,(R Z6134 u94 94),Z2084,Z2084⟩,⟨Z2876,(R Z7166 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z715 78),(R Z4408 u87 87),(R Z7852 u64 64),(R u78 Z715 78)⟩,⟨Z1431,Z5353,Z1431,Z1431⟩,⟨(R u107 Z2276 107),Z6719,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3099,(R (R Z7345 u16 16) u80 80),Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z88,Z3495,(R Z7457 u94 94),Z88⟩,⟨Z1021,(R Z4788 u8 8),Z1021,Z1021⟩,⟨Z1658,(R (R (R Z5584 u62 62) u87 87) u126 126),Z1658,Z1658⟩,⟨(R u113 Z2553 113),Z6875,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3719,(R Z7602 u94 94),(R u78 Z275 78)⟩,⟨Z1134,Z4934,Z1134,Z1134⟩,⟨Z1888,(R (R Z5805 u62 62) u126 126),Z1888,Z1888⟩,⟨(R u113 Z2726 113),(R Z7005 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z512,(R Z4040 u8 8),Z7754,Z512⟩,⟨Z1293,(R Z5223 u87 87),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6302,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u49 Z2902 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4524 u102 102),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u90 Z1452 90),Z5379,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2323 109),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u127 Z3252 127),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z161,Z3546,(R Z7485 u64 64),Z161⟩,⟨Z1038,(R (R Z4817 u8 8) u87 87),Z1038,Z1038⟩,⟨Z1754,(R (R (R Z5685 u62 62) u102 102) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2614 113),(R (R Z6922 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z333,Z3794,(R Z7643 u94 94),Z333⟩,⟨Z1161,(R (R Z4971 u87 87) u102 102),Z1161,Z1161⟩,⟨Z1969,Z5843,Z1969,Z1969⟩,⟨Z2797,(R (R Z7057 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z579,Z4208,(R (R Z7786 u64 64) u94 94),Z579⟩,⟨(R (R u90 Z1359 90) u94 94),Z5259,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2223 43),Z6482,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2993 u126 126),(R (R Z7313 u16 16) u80 80),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z908 u26 26),(R Z4592 u102 102),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1490,Z5409,Z1490,Z1490⟩,⟨Z2435,Z6789,Z2435,Z2435⟩,⟨Z3310,(R (R (R Z7382 u16 16) u64 64) u80 80),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,Z7407,(R u65 Z25 65)⟩,⟨Z986,Z4700,Z986,Z986⟩,⟨Z1578,(R Z5521 u87 87),Z1578,Z1578⟩,⟨(R u113 Z2508 113),(R Z6820 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z188,Z3618,(R Z7535 u94 94),Z188⟩,⟨Z1096,(R Z4869 u8 8),Z1096,Z1096⟩,⟨Z1837,(R (R Z5748 u62 62) u126 126),Z1837,Z1837⟩,⟨Z2665,Z6955,Z2665,Z2665⟩⟩,⟨⟨(R Z401 u80 80),Z3842,(R Z7672 u64 64),(R Z401 u80 80)⟩,⟨(R Z1227 u8 8),Z5026,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2054,Z6046,Z2054,Z2054⟩,⟨(R Z2864 u64 64),Z7114,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4361 u62 62) u126 126),(R Z7826 u64 64),(R u45 Z633 45)⟩,⟨Z1409,Z5307,Z1409,Z1409⟩,⟨(R u43 Z2248 43),(R Z6590 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3082,(R (R Z7333 u16 16) u80 80),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3437,Z7429,(R u1 Z44 1)⟩,⟨Z1003,(R Z4747 u8 8),Z1003,Z1003⟩,⟨(R Z1619 u87 87),(R Z5553 u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2525 49),(R (R Z6855 u64 64) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3680,Z7573,(R u65 Z233 65)⟩,⟨Z1112,(R Z4895 u8 8),Z1112,Z1112⟩,⟨Z1874,Z5783,Z1874,Z1874⟩,⟨Z2681,(R Z6981 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z486 78),Z3881,Z7724,(R u78 Z486 78)⟩,⟨Z1253,(R Z5194 u87 87),Z1253,Z1253⟩,⟨Z2094,(R (R Z6238 u16 16) u80 80),Z2094,Z2094⟩,⟨Z2880,(R (R Z7175 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),Z4472,(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨(R Z1439 u26 26),Z5363,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u45 Z2298 45),Z6727,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3103,(R (R Z7350 u16 16) u80 80),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3501,(R Z7467 u64 64),(R u1 Z100 1)⟩,⟨Z1025,(R Z4794 u8 8),Z1025,Z1025⟩,⟨(R Z1673 u94 94),Z5663,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2557 113),(R Z6883 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z285,Z3733,Z7613,Z285⟩,⟨(R Z1143 u94 94),Z4941,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u45 Z1905 45),(R (R Z5812 u62 62) u126 126),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2756 u62 62),Z7018,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4044 u8 8) u62 62) u126 126),Z7760,(R u107 Z542 107)⟩,⟨(R u90 Z1337 90),(R Z5230 u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2177,Z6358,Z2177,Z2177⟩,⟨Z2942,(R (R Z7300 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4545 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1456,(R (R Z5388 u62 62) u126 126),Z1456,Z1456⟩,⟨(R u109 Z2327 109),(R (R Z6774 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u127 (R Z3261 u111 111) 127),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3557,Z7502,(R Z166 u8 8)⟩,⟨Z1042,(R (R (R (R Z4824 u8 8) u62 62) u87 87) u126 126),Z1042,Z1042⟩,⟨(R Z1778 u102 102),(R (R Z5700 u62 62) u126 126),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2628,(R (R Z6927 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z347 u87 87),Z3800,Z7649,(R Z347 u87 87)⟩,⟨Z1167,Z4991,Z1167,Z1167⟩,⟨Z2017,(R (R Z5850 u62 62) u126 126),Z2017,Z2017⟩,⟨(R u127 Z2818 127),(R (R Z7062 u16 16) u80 80),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z589,Z4216,(R Z7791 u94 94),Z589⟩,⟨Z1365,Z5271,Z1365,Z1365⟩,⟨(R u107 Z2228 107),(R Z6498 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3019 43),(R (R Z7317 u16 16) u80 80),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u90 Z923 90),Z4608,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1510,(R (R Z5415 u62 62) u126 126),Z1510,Z1510⟩,⟨(R (R Z2459 u16 16) u64 64),Z6794,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3319,(R (R Z7386 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,(R (R (R Z7391 u16 16) u64 64) u80 80),(R u1 Z5 1)⟩,⟨Z936,(R Z4628 u102 102),Z936,Z936⟩,⟨(R Z1517 u94 94),(R (R Z5462 u62 62) u126 126),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6802,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z175,Z3578,Z7517,Z175⟩,⟨Z1067,(R (R (R Z4847 u8 8) u62 62) u126 126),Z1067,Z1067⟩,⟨Z1784,Z5712,Z1784,Z1784⟩,⟨Z2650,Z6933,Z2650,Z2650⟩⟩,⟨⟨Z380,Z3816,(R Z7655 u94 94),Z380⟩,⟨Z1206,Z4997,Z1206,Z1206⟩,⟨Z2032,Z5863,Z2032,Z2032⟩,⟨Z2840,Z7070,Z2840,Z2840⟩⟩,⟨⟨Z599,(R (R Z4246 u62 62) u126 126),(R Z7802 u64 64),Z599⟩,⟨Z1384,(R Z5277 u102 102),Z1384,Z1384⟩,⟨(R u107 Z2234 107),Z6522,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R (R Z7322 u16 16) u80 80),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3380,(R Z7414 u94 94),(R u65 Z30 65)⟩,⟨Z992,Z4710,Z992,Z992⟩,⟨Z1589,(R Z5532 u87 87),Z1589,Z1589⟩,⟨(R u113 Z2513 113),(R Z6828 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z193,Z3635,Z7546,Z193⟩,⟨Z1101,(R (R Z4876 u8 8) u102 102),Z1101,Z1101⟩,⟨Z1853,(R Z5764 u102 102),Z1853,Z1853⟩,⟨Z2670,Z6965,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z414 1),Z3854,(R Z7677 u64 64),(R u1 Z414 1)⟩,⟨Z1242,(R (R (R Z5034 u62 62) u102 102) u126 126),Z1242,Z1242⟩,⟨Z2063,Z6074,Z2063,Z2063⟩,⟨Z2869,(R Z7141 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4376 u87 87),(R Z7836 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1418,(R Z5331 u87 87),Z1418,Z1418⟩,⟨(R u107 Z2269 107),Z6634,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3090,(R (R Z7338 u16 16) u80 80),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3464,(R Z7444 u94 94),(R u65 Z65 65)⟩,⟨Z1008,(R Z4774 u8 8),Z1008,Z1008⟩,⟨Z1636,(R (R (R (R Z5564 u62 62) u87 87) u102 102) u126 126),Z1636,Z1636⟩,⟨(R u49 Z2530 49),Z6864,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z257,Z3691,Z7592,Z257⟩,⟨Z1122,Z4921,Z1122,Z1122⟩,⟨Z1881,(R Z5792 u102 102),Z1881,Z1881⟩,⟨(R u113 Z2712 113),Z6997,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z3996 u8 8) u87 87),Z7743,(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1279 u26 26),Z5203,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2099 u102 102),(R (R Z6255 u16 16) u80 80),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2885,(R (R Z7184 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R Z747 u16 16),(R Z4484 u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1445,Z5370,Z1445,Z1445⟩,⟨(R u45 Z2310 45),(R Z6763 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3150 109),(R (R Z7356 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3519,Z7475,(R u65 Z125 65)⟩,⟨Z1030,(R Z4801 u8 8),Z1030,Z1030⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5669,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6892 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z317,Z3761,Z7624,Z317⟩,⟨Z1151,Z4947,Z1151,Z1151⟩,⟨Z1956,(R (R (R Z5826 u62 62) u102 102) u126 126),Z1956,Z1956⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7030 u64 64),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u107 Z554 107),Z4112,(R Z7772 u94 94),(R u107 Z554 107)⟩,⟨(R u90 Z1348 90),Z5249,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2203,Z6386,Z2203,Z2203⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4560 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1466,(R (R (R Z5395 u62 62) u102 102) u126 126),Z1466,Z1466⟩,⟨(R u45 Z2334 45),Z6779,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u127 Z3297 127),(R (R Z7373 u16 16) u80 80),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3337,(R (R (R Z7396 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨Z962,Z4656,Z962,Z962⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R Z5479 u62 62) u126 126),(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u49 Z2491 49),Z6808,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z180,Z3601,Z7526,Z180⟩,⟨Z1078,(R Z4856 u8 8),Z1078,Z1078⟩,⟨Z1807,(R (R Z5723 u62 62) u126 126),Z1807,Z1807⟩,⟨Z2654,Z6940,Z2654,Z2654⟩⟩,⟨⟨Z386,Z3825,Z7662,Z386⟩,⟨Z1214,Z5009,Z1214,Z1214⟩,⟨(R Z2046 u111 111),Z5954,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2846,Z7085,Z2846,Z2846⟩⟩,⟨⟨(R Z613 u80 80),Z4296,(R Z7816 u64 64),(R Z613 u80 80)⟩,⟨Z1392,(R Z5288 u102 102),Z1392,Z1392⟩,⟨(R (R u107 Z2241 107) u111 111),Z6554,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3052,(R (R Z7326 u16 16) u80 80),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3390,Z7420,(R u1 Z37 1)⟩,⟨Z996,(R (R Z4724 u62 62) u126 126),Z996,Z996⟩,⟨Z1604,(R Z5537 u87 87),Z1604,Z1604⟩,⟨(R u113 Z2517 113),Z6843,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3651,Z7558,(R u1 Z206 1)⟩,⟨Z1105,(R (R (R (R Z4881 u8 8) u62 62) u102 102) u126 126),Z1105,Z1105⟩,⟨Z1861,(R (R Z5772 u62 62) u126 126),Z1861,Z1861⟩,⟨Z2674,(R Z6973 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z446 65),Z3861,Z7682,(R u65 Z446 65)⟩,⟨Z1246,Z5042,Z1246,Z1246⟩,⟨Z2081,(R Z6098 u64 64),Z2081,Z2081⟩,⟨Z2873,Z7154,Z2873,Z2873⟩⟩,⟨⟨(R u109 Z663 109),(R Z4388 u87 87),(R Z7845 u64 64),(R u109 Z663 109)⟩,⟨Z1422,(R Z5337 u87 87),Z1422,Z1422⟩,⟨(R u107 Z2273 107),Z6694,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3096,(R (R (R Z7342 u16 16) u64 64) u80 80),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,(R Z7453 u94 94),(R u65 Z69 65)⟩,⟨Z1018,(R Z4781 u8 8),Z1018,Z1018⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5578 u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),Z6870,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3715,(R Z7599 u94 94),(R (R Z271 u8 8) u14 14)⟩,⟨Z1128,Z4926,Z1128,Z1128⟩,⟨Z1885,(R (R Z5800 u62 62) u126 126),Z1885,Z1885⟩,⟨(R u113 Z2719 113),(R Z7002 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4030 u8 8),Z7749,(R u78 Z503 78)⟩,⟨(R u90 Z1286 90),Z5211,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6278 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2890,(R Z7289 u64 64),Z2890,Z2890⟩⟩,⟨⟨Z767,(R (R Z4508 u62 62) u126 126),Z767,Z767⟩,⟨Z1449,Z5376,Z1449,Z1449⟩,⟨(R u109 Z2316 109),(R (R Z6767 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u127 Z3242 127),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3525,Z7481,(R u65 Z130 65)⟩,⟨Z1035,(R (R (R Z4811 u8 8) u62 62) u126 126),Z1035,Z1035⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5678 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z6918 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z328,Z3765,Z7636,Z328⟩,⟨Z1158,(R Z4967 u87 87),Z1158,Z1158⟩,⟨Z1965,(R (R (R Z5833 u62 62) u102 102) u126 126),Z1965,Z1965⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7053 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z559,Z4192,(R (R Z7781 u64 64) u94 94),Z559⟩,⟨(R (R u90 Z1355 90) u94 94),Z5255,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2213 43),Z6466,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u90 Z2987 90),(R (R Z7310 u16 16) u80 80),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z905 u26 26),(R (R Z4582 u62 62) u126 126),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1472,Z5405,Z1472,Z1472⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6784 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3307,(R (R Z7378 u16 16) u80 80),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R Z7402 u94 94),(R u65 Z22 65)⟩,⟨(R Z983 u87 87),Z4680,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1574,(R (R Z5501 u62 62) u126 126),Z1574,Z1574⟩,⟨(R u49 Z2505 49),Z6813,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z185,Z3614,(R Z7532 u94 94),Z185⟩,⟨Z1093,(R Z4865 u8 8),Z1093,Z1093⟩,⟨(R u107 Z1827 107),(R (R Z5741 u62 62) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2662,Z6947,Z2662,Z2662⟩⟩,⟨⟨Z395,Z3829,Z7667,Z395⟩,⟨(R Z1224 u8 8),Z5018,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2050,(R Z5994 u94 94),Z2050,Z2050⟩,⟨Z2853,Z7103,Z2853,Z2853⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4306 u62 62) u126 126),Z7823,(R Z617 u80 80)⟩,⟨Z1397,(R (R Z5296 u62 62) u126 126),Z1397,Z1397⟩,⟨(R u43 Z2245 43),(R Z6578 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3075 u64 64),(R (R Z7330 u16 16) u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3432,Z7426,(R u1 Z41 1)⟩,⟨Z1000,(R Z4742 u8 8),Z1000,Z1000⟩,⟨(R u127 Z1611 127),(R Z5546 u87 87),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨Z2522,(R Z6851 u94 94),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z227 65),Z3656,(R Z7569 u94 94),(R u65 Z227 65)⟩,⟨Z1109,(R (R (R Z4887 u8 8) u62 62) u126 126),Z1109,Z1109⟩,⟨Z1866,Z5779,Z1866,Z1866⟩,⟨Z2678,Z6977,Z2678,Z2678⟩⟩,⟨⟨Z474,Z3866,Z7718,Z474⟩,⟨(R Z1250 u87 87),(R (R Z5049 u62 62) u126 126),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2085,(R Z6166 u64 64),Z2085,Z2085⟩,⟨Z2877,Z7167,Z2877,Z2877⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R Z4414 u62 62) u87 87) u126 126),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨Z1432,Z5357,Z1432,Z1432⟩,⟨(R u107 Z2277 107),Z6721,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3100,(R (R Z7347 u16 16) u80 80),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3496,(R Z7458 u94 94),(R u1 Z89 1)⟩,⟨Z1022,(R Z4789 u8 8),Z1022,Z1022⟩,⟨Z1660,Z5653,Z1660,Z1660⟩,⟨(R u113 Z2554 113),(R Z6877 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z276,Z3721,(R (R Z7604 u64 64) u94 94),Z276⟩,⟨Z1137,(R (R Z4935 u62 62) u126 126),Z1137,Z1137⟩,⟨Z1889,Z5807,Z1889,Z1889⟩,⟨Z2731,(R Z7006 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4041 u8 8) u62 62) u126 126),Z7755,(R u43 Z519 43)⟩,⟨Z1306,(R Z5224 u87 87),Z1306,Z1306⟩,⟨Z2155,(R Z6314 u94 94),Z2155,Z2155⟩,⟨(R u113 Z2921 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4536,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u90 Z1453 90),(R (R Z5380 u62 62) u126 126),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 Z2324 109),(R (R Z6771 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u127 Z3255 127),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3547,(R Z7487 u64 64),(R Z162 u8 8)⟩,⟨Z1039,(R (R Z4820 u8 8) u87 87),Z1039,Z1039⟩,⟨Z1755,(R (R Z5691 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2616 113),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z335,Z3795,Z7644,Z335⟩,⟨Z1162,(R Z4973 u87 87),Z1162,Z1162⟩,⟨Z1996,Z5844,Z1996,Z1996⟩,⟨(R Z2809 u63 63),(R (R Z7058 u16 16) u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z586 u16 16),Z4210,(R Z7787 u94 94),(R Z586 u16 16)⟩,⟨Z1360,(R Z5260 u102 102),Z1360,Z1360⟩,⟨(R u43 Z2224 43),Z6486,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2999,(R (R Z7314 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u90 Z920 90),Z4596,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1503,(R (R Z5410 u62 62) u126 126),Z1503,Z1503⟩,⟨(R Z2456 u64 64),Z6790,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3316 u126 126),(R (R Z7383 u16 16) u80 80),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,Z7408,(R u65 Z26 65)⟩,⟨(R Z988 u87 87),(R (R Z4701 u62 62) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1580,(R Z5522 u87 87),Z1580,Z1580⟩,⟨(R u113 Z2509 113),Z6822,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z189,Z3619,(R Z7536 u94 94),Z189⟩,⟨Z1097,(R Z4871 u8 8),Z1097,Z1097⟩,⟨Z1843,(R (R Z5750 u62 62) u126 126),Z1843,Z1843⟩,⟨Z2666,(R Z6958 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z402,Z3843,Z7673,Z402⟩,⟨Z1238,(R (R Z5027 u62 62) u126 126),Z1238,Z1238⟩,⟨Z2055,Z6054,Z2055,Z2055⟩,⟨(R Z2865 u64 64),Z7123,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4362 u62 62) u126 126),Z7827,(R u45 Z634 45)⟩,⟨Z1410,(R (R Z5308 u62 62) u126 126),Z1410,Z1410⟩,⟨(R u43 Z2249 43),(R Z6594 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3083,(R (R (R Z7334 u16 16) u80 80) u94 94),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3439,Z7430,(R u1 Z45 1)⟩,⟨Z1004,(R Z4748 u8 8),Z1004,Z1004⟩,⟨Z1625,(R Z5556 u87 87),Z1625,Z1625⟩,⟨(R u49 Z2526 49),Z6856,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3683,Z7574,(R u65 Z237 65)⟩,⟨Z1113,(R (R (R Z4896 u8 8) u62 62) u126 126),Z1113,Z1113⟩,⟨Z1875,(R (R Z5784 u62 62) u126 126),Z1875,Z1875⟩,⟨(R u49 Z2682 49),(R Z6992 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u90 Z488 90),(R Z3974 u8 8),(R Z7729 u64 64),(R u90 Z488 90)⟩,⟨Z1254,Z5197,Z1254,Z1254⟩,⟨Z2095,(R (R Z6242 u16 16) u80 80),Z2095,Z2095⟩,⟨Z2881,(R (R Z7176 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4474,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R u90 Z1440 90),Z5364,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2299 45),(R Z6730 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3104,(R (R (R Z7352 u16 16) u64 64) u80 80),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,Z7468,(R u65 Z115 65)⟩,⟨Z1026,(R Z4795 u8 8),Z1026,Z1026⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5664 u102 102),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2558 113),(R (R Z6885 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3756,(R Z7617 u64 64),(R u78 Z287 78)⟩,⟨(R Z1145 u94 94),Z4942,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 Z1930 109),(R (R Z5814 u62 62) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2757,(R Z7021 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u107 Z545 107),Z4056,(R Z7762 u64 64),(R u107 Z545 107)⟩,⟨(R u90 Z1341 90),(R Z5232 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2178,Z6362,Z2178,Z2178⟩,⟨Z2946,(R (R Z7301 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4546 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1457,(R Z5390 u102 102),Z1457,Z1457⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z6775 u16 16) u80 80),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3559,Z7504,(R Z167 u8 8)⟩,⟨Z1044,(R Z4838 u8 8),Z1044,Z1044⟩,⟨(R Z1779 u102 102),(R (R Z5703 u62 62) u126 126),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2645,(R (R Z6928 u16 16) u80 80),Z2645,Z2645⟩⟩,⟨⟨(R Z349 u87 87),Z3810,(R Z7651 u64 64),(R Z349 u87 87)⟩,⟨Z1201,Z4992,Z1201,Z1201⟩,⟨Z2018,Z5854,Z2018,Z2018⟩,⟨(R u127 Z2821 127),(R (R Z7063 u16 16) u80 80),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R Z590 u16 16),Z4220,(R (R Z7793 u64 64) u94 94),(R Z590 u16 16)⟩,⟨Z1371,Z5272,Z1371,Z1371⟩,⟨(R u107 Z2229 107),Z6506,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3028 107),(R (R Z7318 u16 16) u80 80),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u90 Z924 90),Z4610,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R Z1513 u94 94),(R (R (R Z5429 u62 62) u87 87) u126 126),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6795,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3321,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3326,(R (R Z7392 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z941,(R Z4632 u102 102),Z941,Z941⟩,⟨Z1521,(R (R Z5471 u62 62) u126 126),Z1521,Z1521⟩,⟨(R (R Z2485 u80 80) u111 111),Z6803,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z176,Z3585,Z7523,Z176⟩,⟨Z1068,(R Z4849 u8 8),Z1068,Z1068⟩,⟨(R u43 Z1789 43),Z5714,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2651,Z6934,Z2651,Z2651⟩⟩,⟨⟨Z382,Z3817,(R Z7656 u94 94),Z382⟩,⟨Z1208,Z4999,Z1208,Z1208⟩,⟨Z2035,(R (R Z5864 u62 62) u126 126),Z2035,Z2035⟩,⟨Z2841,(R Z7073 u94 94),Z2841,Z2841⟩⟩,⟨⟨Z605,(R (R Z4248 u62 62) u126 126),Z7803,Z605⟩,⟨Z1385,Z5281,Z1385,Z1385⟩,⟨(R u107 Z2238 107),(R Z6534 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,Z7417,(R u65 Z32 65)⟩,⟨Z993,Z4712,Z993,Z993⟩,⟨Z1599,(R Z5533 u87 87),Z1599,Z1599⟩,⟨(R u113 Z2514 113),Z6834,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z194,Z3637,Z7548,Z194⟩,⟨Z1102,(R (R Z4878 u8 8) u102 102),Z1102,Z1102⟩,⟨Z1856,(R (R (R Z5766 u62 62) u102 102) u126 126),Z1856,Z1856⟩,⟨Z2671,Z6966,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z434 65),Z3858,Z7678,(R u65 Z434 65)⟩,⟨Z1243,Z5038,Z1243,Z1243⟩,⟨Z2066,Z6078,Z2066,Z2066⟩,⟨Z2870,(R Z7142 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u109 Z657 109),(R Z4380 u87 87),Z7837,(R u109 Z657 109)⟩,⟨Z1419,(R (R Z5332 u87 87) u102 102),Z1419,Z1419⟩,⟨(R u107 Z2270 107),Z6638,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3091,(R (R Z7339 u16 16) u80 80),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,Z7448,(R u65 Z66 65)⟩,⟨Z1009,(R Z4775 u8 8),Z1009,Z1009⟩,⟨(R Z1647 u64 64),(R (R (R Z5570 u62 62) u87 87) u126 126),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2531 49),Z6865,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3707,Z7593,(R (R Z268 u8 8) u14 14)⟩,⟨Z1124,Z4922,Z1124,Z1124⟩,⟨Z1882,(R (R (R Z5794 u62 62) u102 102) u126 126),Z1882,Z1882⟩,⟨(R u113 Z2713 113),Z6998,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4004 u8 8),Z7744,(R u78 Z498 78)⟩,⟨(R u90 Z1281 90),Z5204,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2100,(R (R (R Z6258 u16 16) u80 80) u94 94),Z2100,Z2100⟩,⟨Z2886,Z7232,Z2886,Z2886⟩⟩,⟨⟨(R Z748 u16 16),Z4494,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1446,(R (R Z5371 u62 62) u126 126),Z1446,Z1446⟩,⟨(R u45 Z2312 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3151 109),(R (R Z7357 u16 16) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,Z7476,(R u65 Z126 65)⟩,⟨Z1031,(R (R Z4805 u8 8) u102 102),Z1031,Z1031⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5670 u62 62) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2588 49),Z6897,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z320,Z3762,Z7627,Z320⟩,⟨Z1152,Z4949,Z1152,Z1152⟩,⟨Z1959,(R Z5828 u102 102),Z1959,Z1959⟩,⟨(R Z2782 u126 126),Z7031,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4114 u62 62) u126 126),(R Z7776 u94 94),(R u107 Z556 107)⟩,⟨(R u90 Z1349 90),(R Z5250 u102 102),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2204,Z6450,Z2204,Z2204⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R Z7307 u16 16) u80 80),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4568,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1467,Z5400,Z1467,Z1467⟩,⟨(R u109 Z2356 109),Z6780,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u127 Z3298 127),(R (R Z7375 u16 16) u80 80),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3339,(R (R (R Z7397 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨Z970,(R (R Z4668 u62 62) u126 126),Z970,Z970⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z5486 u62 62) u102 102) u126 126),(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u49 Z2495 49),(R Z6809 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z181,Z3602,Z7527,Z181⟩,⟨(R Z1089 u87 87),(R (R (R Z4857 u8 8) u62 62) u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1815 107),(R Z5727 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2659,Z6941,Z2659,Z2659⟩⟩,⟨⟨Z389,Z3826,Z7663,Z389⟩,⟨Z1216,(R (R Z5010 u62 62) u126 126),Z1216,Z1216⟩,⟨(R Z2047 u111 111),Z5974,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2847,(R Z7086 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R Z614 u80 80),Z4300,Z7818,(R Z614 u80 80)⟩,⟨Z1393,(R Z5289 u102 102),Z1393,Z1393⟩,⟨Z2242,Z6558,Z2242,Z2242⟩,⟨Z3067,(R (R Z7327 u16 16) u80 80),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3412,(R Z7422 u64 64),(R u1 Z38 1)⟩,⟨Z997,(R Z4734 u8 8),Z997,Z997⟩,⟨(R u127 Z1605 127),(R (R (R Z5540 u62 62) u87 87) u126 126),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2518 113),(R Z6847 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3652,(R Z7560 u64 64),(R u65 Z221 65)⟩,⟨Z1106,(R Z4884 u8 8),Z1106,Z1106⟩,⟨Z1862,Z5774,Z1862,Z1862⟩,⟨Z2675,Z6974,Z2675,Z2675⟩⟩,⟨⟨Z455,Z3862,(R Z7684 u64 64),Z455⟩,⟨Z1247,Z5044,Z1247,Z1247⟩,⟨Z2082,Z6122,Z2082,Z2082⟩,⟨Z2874,Z7163,Z2874,Z2874⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4392 u87 87) u102 102),(R Z7848 u64 64),(R u109 Z664 109)⟩,⟨Z1423,(R (R (R Z5338 u62 62) u87 87) u126 126),Z1423,Z1423⟩,⟨(R u107 Z2274 107),(R (R Z6715 u16 16) u80 80),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3097,(R (R Z7343 u16 16) u80 80),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R Z7455 u94 94),(R u65 Z70 65)⟩,⟨Z1019,(R (R (R Z4782 u8 8) u62 62) u126 126),Z1019,Z1019⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R (R Z5579 u62 62) u87 87) u126 126),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R Z6873 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3716,(R Z7600 u94 94),(R Z272 u14 14)⟩,⟨Z1131,Z4927,Z1131,Z1131⟩,⟨Z1886,Z5802,Z1886,Z1886⟩,⟨(R u113 Z2720 113),(R Z7003 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4032 u8 8),Z7750,(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1287 90),Z5213,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2891,(R (R Z7293 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4518,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u90 Z1450 90),Z5377,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2317 109),(R (R Z6768 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u127 Z3244 127),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨Z139,Z3528,(R Z7482 u64 64),Z139⟩,⟨Z1036,(R (R Z4814 u8 8) u87 87),Z1036,Z1036⟩,⟨Z1731,(R Z5682 u102 102),Z1731,Z1731⟩,⟨(R u113 Z2604 113),(R (R Z6919 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z330,Z3774,Z7637,Z330⟩,⟨Z1159,(R Z4968 u87 87),Z1159,Z1159⟩,⟨Z1966,(R (R (R Z5835 u62 62) u102 102) u126 126),Z1966,Z1966⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7055 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z565,(R Z4200 u87 87),(R Z7782 u94 94),Z565⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z5256 u62 62) u126 126),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2214 43),Z6470,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u90 Z2988 90),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z906,(R (R Z4584 u62 62) u126 126),Z906,Z906⟩,⟨Z1473,(R (R Z5406 u62 62) u126 126),Z1473,Z1473⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6786,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3308,(R (R Z7379 u16 16) u80 80),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,Z7405,(R u65 Z23 65)⟩,⟨(R Z984 u87 87),(R (R Z4688 u62 62) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1575,(R (R Z5504 u62 62) u126 126),Z1575,Z1575⟩,⟨(R u113 Z2506 113),Z6814,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z186,Z3616,(R Z7533 u94 94),Z186⟩,⟨(R Z1094 u87 87),(R (R (R Z4866 u8 8) u62 62) u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u107 Z1828 107),Z5744,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2663,Z6949,Z2663,Z2663⟩⟩,⟨⟨Z398,Z3830,Z7668,Z398⟩,⟨(R Z1225 u8 8),(R (R Z5019 u62 62) u126 126),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2051,Z6002,Z2051,Z2051⟩,⟨Z2856,(R Z7106 u64 64),Z2856,Z2856⟩⟩,⟨⟨Z618,(R (R Z4308 u62 62) u126 126),Z7824,Z618⟩,⟨Z1407,(R (R Z5301 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u43 Z2246 43),(R Z6582 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3077 u64 64),(R (R (R Z7331 u16 16) u64 64) u80 80),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,Z7427,(R u1 Z42 1)⟩,⟨Z1001,(R (R Z4743 u8 8) u102 102),Z1001,Z1001⟩,⟨(R u127 Z1614 127),(R Z5547 u87 87),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2523 49),(R Z6852 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3672,Z7571,(R u65 Z231 65)⟩,⟨Z1110,(R (R (R Z4892 u8 8) u62 62) u126 126),Z1110,Z1110⟩,⟨Z1870,Z5780,Z1870,Z1870⟩,⟨Z2679,Z6978,Z2679,Z2679⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3868,Z7719,(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1251 u87 87),(R (R Z5052 u62 62) u126 126),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2092,(R Z6198 u94 94),Z2092,Z2092⟩,⟨Z2878,(R Z7171 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R (R (R Z4416 u62 62) u87 87) u126 126),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1433,Z5360,Z1433,Z1433⟩,⟨(R u107 Z2278 107),(R Z6722 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3101,(R (R Z7348 u16 16) u80 80),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R (R Z7460 u64 64) u94 94),(R u1 Z91 1)⟩,⟨Z1023,(R Z4790 u8 8),Z1023,Z1023⟩,⟨Z1669,Z5657,Z1669,Z1669⟩,⟨(R u113 Z2555 113),Z6878,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3722,Z7608,(R u78 Z281 78)⟩,⟨Z1140,(R Z4938 u87 87),Z1140,Z1140⟩,⟨Z1890,(R (R Z5809 u62 62) u126 126),Z1890,Z1890⟩,⟨Z2734,(R (R Z7008 u64 64) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4042 u8 8) u62 62) u126 126),(R Z7758 u64 64),(R u43 Z522 43)⟩,⟨(R u90 Z1335 90),(R Z5225 u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2175,Z6334,Z2175,Z2175⟩,⟨(R u113 Z2928 113),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z776 u111 111),Z4540,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u90 Z1454 90),(R Z5382 u102 102),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2325 109),(R (R Z6772 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u127 (R Z3258 u111 111) 127),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3553,(R Z7492 u94 94),(R Z164 u8 8)⟩,⟨Z1040,(R (R Z4821 u8 8) u87 87),Z1040,Z1040⟩,⟨Z1756,Z5695,Z1756,Z1756⟩,⟨(R u113 Z2617 113),(R (R Z6924 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z341,Z3797,Z7647,Z341⟩,⟨Z1164,(R Z4976 u87 87),Z1164,Z1164⟩,⟨Z2006,(R (R Z5845 u62 62) u126 126),Z2006,Z2006⟩,⟨Z2810,(R (R (R Z7059 u16 16) u80 80) u94 94),Z2810,Z2810⟩⟩,⟨⟨(R Z587 u16 16),Z4212,(R Z7788 u94 94),(R Z587 u16 16)⟩,⟨Z1361,Z5262,Z1361,Z1361⟩,⟨(R u43 Z2225 43),(R Z6490 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3009 43),(R (R Z7315 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z921,Z4600,Z921,Z921⟩,⟨Z1506,Z5412,Z1506,Z1506⟩,⟨(R Z2457 u16 16),(R Z6792 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3317,(R (R Z7384 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,(R Z7410 u64 64),(R u65 Z27 65)⟩,⟨Z989,(R (R Z4702 u62 62) u126 126),Z989,Z989⟩,⟨Z1583,(R Z5526 u87 87),Z1583,Z1583⟩,⟨(R u113 Z2510 113),Z6823,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z190,Z3620,(R (R Z7538 u64 64) u94 94),Z190⟩,⟨Z1098,(R Z4872 u8 8),Z1098,Z1098⟩,⟨Z1847,Z5755,Z1847,Z1847⟩,⟨Z2667,Z6959,Z2667,Z2667⟩⟩,⟨⟨(R Z403 u80 80),Z3845,Z7674,(R Z403 u80 80)⟩,⟨Z1239,(R Z5029 u102 102),Z1239,Z1239⟩,⟨Z2057,Z6058,Z2057,Z2057⟩,⟨(R Z2866 u64 64),(R Z7136 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4363 u62 62) u126 126),(R Z7829 u64 64),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1411,(R (R Z5310 u62 62) u126 126),Z1411,Z1411⟩,⟨(R u43 Z2250 43),(R (R Z6598 u64 64) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3085,(R (R Z7335 u16 16) u80 80),Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,Z7431,(R u65 Z62 65)⟩,⟨Z1005,(R (R (R Z4749 u8 8) u62 62) u126 126),Z1005,Z1005⟩,⟨Z1626,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1626,Z1626⟩,⟨(R u49 Z2527 49),Z6858,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3684,(R Z7577 u64 64),(R u65 Z239 65)⟩,⟨Z1114,(R Z4898 u8 8),Z1114,Z1114⟩,⟨Z1876,(R (R Z5786 u62 62) u126 126),Z1876,Z1876⟩,⟨(R u49 Z2688 49),Z6994,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z3976 u8 8),(R Z7736 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1275 u26 26),Z5198,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2096 u102 102),(R (R Z6246 u16 16) u80 80),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2882,(R (R (R Z7179 u16 16) u80 80) u94 94),Z2882,Z2882⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),Z4476,(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨(R u90 Z1441 90),(R Z5365 u102 102),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u45 Z2300 45),Z6736,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,Z7469,(R u65 Z116 65)⟩,⟨Z1027,(R Z4796 u8 8),Z1027,Z1027⟩,⟨(R (R Z1675 u80 80) u94 94),Z5665,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2574,Z6886,Z2574,Z2574⟩⟩,⟨⟨(R u78 Z290 78),Z3758,Z7618,(R u78 Z290 78)⟩,⟨(R Z1146 u94 94),Z4943,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z1931 109),(R Z5818 u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2759 u62 62),Z7023,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u107 Z547 107),Z4074,Z7764,(R u107 Z547 107)⟩,⟨(R u90 Z1342 90),(R (R (R Z5233 u62 62) u87 87) u126 126),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2199,(R Z6366 u94 94),Z2199,Z2199⟩,⟨Z2949,(R (R Z7302 u16 16) u80 80),Z2949,Z2949⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4547 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1458,(R Z5392 u102 102),Z1458,Z1458⟩,⟨Z2329,(R (R Z6776 u16 16) u80 80),Z2329,Z2329⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7370 u16 16) u80 80),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z172,Z3560,Z7505,Z172⟩,⟨Z1063,(R Z4840 u8 8),Z1063,Z1063⟩,⟨(R Z1780 u102 102),(R (R Z5705 u62 62) u126 126),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2646,(R (R Z6929 u16 16) u80 80),Z2646,Z2646⟩⟩,⟨⟨(R Z350 u87 87),Z3811,(R Z7652 u94 94),(R Z350 u87 87)⟩,⟨Z1202,Z4993,Z1202,Z1202⟩,⟨Z2020,(R (R Z5855 u62 62) u126 126),Z2020,Z2020⟩,⟨(R u127 Z2827 127),(R (R Z7064 u16 16) u80 80),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4224 u102 102),(R (R Z7795 u64 64) u94 94),(R Z591 u16 16)⟩,⟨Z1381,Z5273,Z1381,Z1381⟩,⟨(R u107 Z2230 107),Z6510,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u90 Z927 90),(R (R Z4614 u62 62) u126 126),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1514 u94 94),Z5443,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2478,Z6796,Z2478,Z2478⟩,⟨Z3322,(R (R Z7388 u16 16) u80 80),Z3322,Z3322⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33351 ok33351)
