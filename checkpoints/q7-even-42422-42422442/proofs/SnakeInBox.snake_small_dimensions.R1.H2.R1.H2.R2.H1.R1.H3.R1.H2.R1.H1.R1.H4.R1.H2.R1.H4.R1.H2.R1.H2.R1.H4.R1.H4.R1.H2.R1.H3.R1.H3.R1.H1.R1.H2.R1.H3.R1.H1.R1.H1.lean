import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s37233 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 57349) (lf 57349)) (node (lf 88255274414891845003001860) (lf 12214255644) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140750441922748) (lf 6051162634893771505672) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925315) (lf 107764890763326) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370119) (lf 3424599) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315365901) (lf 100066832859176) (lf 7315365901) (lf 7315365901)) (node (lf 15772262603) (lf 97865930522636) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574827) (lf 9003074060844199149628) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 113811198697607) (lf 1597468) (lf 113811198697607) (lf 113811198697607)) (node (lf 103915996995733) (lf 900825486912454720) (lf 103915996995733) (lf 103915996995733)) (node (lf 132505178595529) (lf 140747421515796) (lf 132505178595529) (lf 132505178595529)) (lf 68727329169461)) (node (node (lf 10671546503) (lf 136349106503696) (lf 10671546503) (lf 10671546503)) (node (lf 12013887643) (lf 1098994317488193556) (lf 12013887643) (lf 12013887643)) (node (lf 8120901705) (lf 9445831934216913190948) (lf 8120901705) (lf 8120901705)) (lf 114852675792886373586534460))) (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 14227767324) (lf 127005338443943) (lf 127005338443943)) (node (lf 125907840344261) (lf 91268592222216) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 15972810856) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793767399556) (lf 3408241) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11142328850567594819598) (lf 9371873823335123632168) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130305886871749) (lf 855760899175546892) (lf 130305886871749) (lf 130305886871749)) (lf 140203773485263)) (node (node (lf 44531361882121) (lf 12885426211) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796967) (lf 116561655005256) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728659) (lf 9445579723841686962196) (lf 1728659) (lf 1728659)) (lf 8121147447)) (node (node (lf 118757524684936) (lf 95667712540696) (lf 118757524684936) (lf 118757524684936)) (node (lf 8389107765) (lf 14161428530) (lf 8389107765) (lf 8389107765)) (node (lf 1007699) (lf 8781496947082539794470) (lf 1007699) (lf 1007699)) (lf 9408965512754617893054))) (node (node (node (lf 13221601413) (lf 3408193) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174537) (lf 9371729702649489375262) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512007) (lf 1062924286098341896) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205487820840) (lf 8781496953679609561138) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 42333143965709) (lf 3375485) (lf 42333143965709) (lf 42333143965709)) (node (lf 11289920812058490978322) (lf 131953073193006) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8707854109071898132620) (lf 8781397854696597929998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129856946257)) (node (node (lf 12013707411) (lf 17046683683) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 131955623329876) (lf 35737953558569) (lf 35737953558569)) (node (lf 9002984002601856041108) (lf 11006312484) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 70926621024313)) (node (node (lf 1302559) (lf 10201563160) (lf 1302559) (lf 1302559)) (node (lf 11732417495893667069982) (lf 16376291444) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1728667) (lf 9445534699940041080874) (lf 1728667) (lf 1728667)) (lf 141304291852528))) (node (node (node (lf 11208417415) (lf 3391821) (lf 11208417415) (lf 11208417415)) (node (lf 11342741640) (lf 9150539910550412492830) (lf 11342741640) (lf 11342741640)) (node (lf 99135754527527676485877768) (lf 9002677717688710758412) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68727060930667) (lf 1153025966801928248) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 25840603750411) (lf 878294295977984016) (lf 25840603750411) (lf 25840603750411)) (node (lf 64325524299827) (lf 131953475846196) (lf 64325524299827) (lf 64325524299827)) (node (lf 8781650092566125265038) (lf 8707601874500905631764) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507124990160)) (node (node (lf 810731505810817156) (lf 95667175669776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94300641436780481776877608) (lf 1004384090159480844) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 2023641) (lf 846766893926121508) (lf 2023641) (lf 2023641)) (lf 8523849851)) (node (node (lf 4362330129) (lf 900812289282998300) (lf 4362330129) (lf 4362330129)) (node (lf 17114325151) (lf 1098994320172548156) (lf 17114325151) (lf 17114325151)) (node (lf 778271) (lf 12751192120) (lf 778271) (lf 778271)) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 1204357) (lf 1204357)) (node (lf 1026919682362613922) (lf 954868679756480540) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 17181450428) (lf 6936606350433440595976) (lf 17181450428) (lf 17181450428)) (node (lf 1597603) (lf 134153170223166) (lf 1597603) (lf 1597603))) (node (node (lf 110510650499205) (lf 3391835) (lf 110510650499205) (lf 110510650499205)) (node (lf 1351139265865875468) (lf 7822284270745919422504) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 8634004080183119200394) (lf 107761535320076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324303) (lf 9445795919713545322558) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7600842263877932630150) (lf 13087522846) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702322573461) (lf 9150512907644345892928) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912724066449) (lf 9002812830075578630164) (lf 114912724066449) (lf 114912724066449)) (lf 134706483601589)) (node (node (lf 1253401) (lf 810731499300290584) (lf 1253401) (lf 1253401)) (node (lf 1126004373065187482) (lf 1004400584444756004) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 16711885013) (lf 104464745218086) (lf 16711885013) (lf 16711885013)) (lf 115457138711704186634616894))) (node (node (node (lf 4630585349) (lf 3359031) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360903) (lf 1015836) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377247941) (lf 97865662087176) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 134156257230956) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 3506545) (lf 9597722763) (lf 9597722763)) (node (lf 105015105904783) (lf 11275305000) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306155323589) (lf 7231970430594467725324) (lf 130306155323589) (lf 130306155323589)) (lf 140203773452463)) (node (node (lf 114908697059469) (lf 13423370312) (lf 114908697059469) (lf 114908697059469)) (node (lf 93696104730989123407757334) (lf 139651399532616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762089264516544363790356) (lf 9445804903823055896596) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712130791)) (node (node (lf 1946378251) (lf 9150404799263056248856) (lf 1946378251) (lf 1946378251)) (node (lf 12886450356) (lf 14161510460) (lf 12886450356) (lf 12886450356)) (node (lf 1007643) (lf 97867943788586) (lf 1007643) (lf 1007643)) (lf 70927023841345))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728185999397) (lf 810734802667208734) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486430125394151096454) (lf 7674692286165279014920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 9003074055346641010738) (lf 7449960491) (lf 7449960491))) (node (node (lf 112709673787531) (lf 3473789) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308936883) (lf 7527091336166825705524) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929465414) (lf 107761669537806) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129722695761)) (node (node (lf 46731190542357) (lf 783705503086903312) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136297) (lf 136355548954736) (lf 66524279136297) (lf 66524279136297)) (node (lf 729159) (lf 114360215797796) (lf 729159) (lf 729159)) (lf 113643491687329514818043960)) (node (node (lf 87421577519247) (lf 810734797835190300) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114341567) (lf 1062972119552196658) (lf 17114341567) (lf 17114341567)) (node (lf 9224371956932425629850) (lf 9445615764733333897258) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141303889133760))) (node (node (node (lf 22541666230281) (lf 3359055) (lf 22541666230281) (lf 22541666230281)) (node (lf 15772016811) (lf 10604216350) (lf 15772016811) (lf 15772016811)) (node (lf 114912455598217) (lf 738667308461096972) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389533805) (lf 1099008059235991608) (lf 8389533805) (lf 8389533805))) (node (node (lf 113809185431691) (lf 107212584484888) (lf 113809185431691) (lf 113809185431691)) (node (lf 33538930286629) (lf 105565330604086) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843434573) (lf 93468420816916) (lf 62127843434573) (lf 62127843434573)) (lf 16577896691)) (node (node (lf 954862087049461892) (lf 7527091316375616405520) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819341467) (lf 950362884863918092) (lf 12819341467) (lf 12819341467)) (node (lf 1728663) (lf 1071946878650089508) (lf 1728663) (lf 1728663)) (lf 17114816747)) (node (node (lf 4362280977) (lf 92367298560028) (lf 4362280977) (lf 4362280977)) (node (lf 140200551768223) (lf 1153037515835310142) (lf 140200551768223) (lf 140200551768223)) (node (lf 843877) (lf 15838576696) (lf 843877) (lf 843877)) (lf 3522841)))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 105561438289948) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 6936615357632695353352) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 134153572876356) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187435657) (lf 3228003) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026049810471) (lf 864783495753891880) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 130851279847436) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192090831) (lf 9445831951809099235396) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1187857) (lf 11275624488) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 131954281152576) (lf 134702322458773) (lf 134702322458773)) (node (lf 941365585509941392) (lf 1062930883168108564) (lf 941365585509941392) (lf 941365585509941392)) (lf 134705544077493)) (node (node (lf 3825410057) (lf 6715326495137909162008) (lf 3825410057) (lf 3825410057)) (node (lf 1548349) (lf 122606553202724) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 846767993437749286) (lf 16711884953) (lf 16711884953)) (lf 141304358985967))) (node (node (node (lf 4630683653) (lf 3522871) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 136347764326428) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412634141899923931268) (lf 107761266884616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 140753863966836) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403045515) (lf 3408249) (lf 10403045515) (lf 10403045515)) (node (lf 131403384938639) (lf 98967723868206) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 9445579719443640451084) (lf 130306155323533) (lf 130306155323533)) (lf 9372026984762366017710)) (node (node (lf 936828446616682632) (lf 14228414548) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107989974220161174) (lf 136353133035596) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 134705007239381) (lf 747687705076613156) (lf 134705007239381) (lf 134705007239381)) (lf 17114783975)) (node (node (lf 1269907) (lf 109961363914776) (lf 1269907) (lf 1269907)) (node (lf 69823350956087) (lf 14966882372) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810635) (lf 107763548586026) (lf 1810635) (lf 1810635)) (lf 70926889590897))) (node (node (node (lf 2617368583) (lf 3293509) (lf 2617368583) (lf 2617368583)) (node (lf 10920940896786378440712) (lf 105563719991326) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729796874311) (lf 9002893888271801679880) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726059) (lf 1062952873400696888) (lf 15906726059) (lf 15906726059))) (node (node (lf 918813498284261508) (lf 3383707) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929043885775664726162) (lf 105565196386356) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644899552838074382) (lf 8781451897892126474254) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 13577380161132323242064)) (node (node (lf 83418980840616371656237060) (lf 1116971880478375952) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524816023605) (lf 139654620758136) (lf 66524816023605) (lf 66524816023605)) (node (lf 974931) (lf 134151425392676) (lf 974931) (lf 974931)) (lf 141303956283609)) (node (node (lf 999903581552459918) (lf 927828389891653660) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691307167) (lf 134155384815672) (lf 106115691307167) (lf 106115691307167)) (node (lf 6241820701) (lf 103366038880306) (lf 6241820701) (lf 6241820701)) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 3375445) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2885984269) (lf 7600842277067709333544) (lf 2885984269) (lf 2885984269)) (node (lf 936859236700815496) (lf 9445471633052583362572) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507057823949) (lf 7674728343549600366652) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96217938927759) (lf 10939990040) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864357) (lf 113261912113206) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843434513) (lf 9932570644) (lf 62127843434513) (lf 62127843434513)) (lf 16846315699)) (node (node (lf 3691192343) (lf 9150449830861283524624) (lf 3691192343) (lf 3691192343)) (node (lf 16845873331) (lf 14161133582) (lf 16845873331) (lf 16845873331)) (node (lf 2023623) (lf 8707709969688055742500) (lf 2023623) (lf 2023623)) (lf 70926889558125)) (node (node (lf 352291) (lf 11677319196) (lf 352291) (lf 352291)) (node (lf 4362592313) (lf 130856849883240) (lf 4362592313) (lf 4362592313)) (node (lf 1990885) (lf 104466221613116) (lf 1990885) (lf 1990885)) (lf 3473693)))) (node (node (node (node (lf 1335435) (lf 3522861) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952419553314) (lf 13690830876) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681079912863791333380) (lf 90169080578056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 130855843250256) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379382255801213173892) (lf 3342697) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61027123585063) (lf 9371846801737359360040) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114897932) (lf 7010564465713276665868) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192058031) (lf 9445831974898843418734) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1140973577) (lf 12080930868) (lf 1140973577) (lf 1140973577)) (node (lf 9002857884217955877012) (lf 1080969472007602240) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 696403) (lf 7231970434992514236436) (lf 696403) (lf 696403)) (lf 1103514964915290292)) (node (node (lf 84122707067016) (lf 7084306412609045069848) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575901) (lf 14966636582) (lf 4362575901) (lf 4362575901)) (node (lf 761931) (lf 1062940778772758566) (lf 761931) (lf 761931)) (lf 9445881521099734106334))) (node (node (node (lf 11074084997) (lf 3309881) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 7084306415907579953182) (lf 1384489) (lf 1384489)) (node (lf 5302198343) (lf 130851011411976) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642281) (lf 1071954575231483954) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624500363) (lf 3506553) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260750) (lf 112161863598126) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306960629901) (lf 9445831921022773657612) (lf 130306960629901) (lf 130306960629901)) (lf 9372022478413690945710)) (node (node (lf 114358941221000) (lf 16644333688) (lf 114358941221000) (lf 114358941221000)) (node (lf 35737953558581) (lf 131955220676686) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 6567806592340562624548) (lf 134704470204565) (lf 134704470204565)) (lf 2039929)) (node (node (lf 4093878293) (lf 113259898847256) (lf 4093878293) (lf 4093878293)) (node (lf 34638307647519) (lf 1826920) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056415) (lf 130853293113386) (lf 2056415) (lf 2056415)) (lf 141304358969585))) (node (node (node (lf 11208302727) (lf 3424585) (lf 11208302727) (lf 11208302727)) (node (lf 11342758052) (lf 112160789856286) (lf 11342758052) (lf 11342758052)) (node (lf 57729259970569) (lf 6936615359831718608908) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250155) (lf 936853181466918968) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 31339638579221) (lf 918833288352202804) (lf 31339638579221) (lf 31339638579221)) (node (lf 131405532684431) (lf 90169885884436) (lf 131405532684431) (lf 131405532684431)) (lf 132507192107217)) (node (node (lf 99516071190661) (lf 86871082516496) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953443865) (lf 14161084424) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038938879508502) (lf 8707664933691781955620) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905708437720)) (node (node (lf 2080612369) (lf 1144001175226662940) (lf 2080612369) (lf 2080612369)) (node (lf 12819292319) (lf 116011094048828) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 130853829984306) (lf 14832804045) (lf 14832804045)) (lf 3293449))) (node (node (node (lf 84122371432583) (lf 3490133) (lf 84122371432583) (lf 84122371432583)) (node (lf 7315218445) (lf 7084360464600666636328) (lf 7315218445) (lf 7315218445)) (node (lf 1663051) (lf 9445480640251838119948) (lf 1663051) (lf 1663051)) (node (lf 131957302051020) (lf 936852083566051388) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 113810124955787) (lf 107215269134364) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325524299797) (lf 12214829110) (lf 64325524299797) (lf 64325524299797)) (node (lf 62127843385361) (lf 9932963860) (lf 62127843385361) (lf 62127843385361)) (lf 68727597867093)) (node (node (lf 10268893319) (lf 113259361976336) (lf 10268893319) (lf 10268893319)) (node (lf 12819259547) (lf 14161182740) (lf 12819259547) (lf 12819259547)) (node (lf 1777753) (lf 8707718976887310499876) (lf 1777753) (lf 1777753)) (lf 114852675792889672658419804)) (node (node (lf 1400995) (lf 12080021532) (lf 1400995) (lf 1400995)) (node (lf 8657575993) (lf 1153052361456877678) (lf 8657575993) (lf 8657575993)) (node (lf 1990887) (lf 129754989428796) (lf 1990887) (lf 1990887)) (lf 3408159))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 1116992771199516700) (lf 99517145063557) (lf 99517145063557)) (node (lf 140750441922748) (lf 6272523563778688778248) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925283) (lf 114361960628286) (lf 1925283) (lf 1925283))) (node (node (lf 110512261111943) (lf 3473751) (lf 110512261111943) (lf 110512261111943)) (node (lf 1351112876378849292) (lf 9150404808059149271080) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 13758980235) (lf 9395699724) (lf 13758980235) (lf 13758980235)) (node (lf 69826572574799) (lf 9445804925813288452156) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113811198828687) (lf 10603487262) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702859460787) (lf 112163071557696) (lf 134702859460787) (lf 134702859460787)) (node (lf 114912858284177) (lf 801722101290909716) (lf 114912858284177) (lf 114912858284177)) (lf 112434528969722038816768052)) (node (node (lf 12282224791) (lf 9664692240) (lf 12282224791) (lf 12282224791)) (node (lf 16845791403) (lf 1153037513016737812) (lf 16845791403) (lf 16845791403)) (node (lf 5973286937) (lf 93469628776486) (lf 5973286937) (lf 5973286937)) (lf 2089087))) (node (node (node (lf 1089541) (lf 3391797) (lf 1089541) (lf 1089541)) (node (lf 100616656707719) (lf 116556554731548) (lf 100616656707719) (lf 100616656707719)) (node (lf 112713432342661) (lf 6936723444023752441864) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 16375513192) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3441009) (lf 1138699) (lf 1138699)) (node (lf 105015105904807) (lf 116559507521576) (lf 105015105904807) (lf 105015105904807)) (node (lf 112713566560397) (lf 1062926485121597452) (lf 112713566560397) (lf 112713566560397)) (lf 140203773485231)) (node (node (lf 5435957261) (lf 12886237248) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930791) (lf 131954818023496) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 9445588731040941719572) (lf 1744981) (lf 1744981)) (lf 8523800631)) (node (node (lf 118757524668552) (lf 98966247473176) (lf 118757524668552) (lf 118757524668552)) (node (lf 68723570810909) (lf 14966734898) (lf 68723570810909) (lf 68723570810909)) (node (lf 679963) (lf 855775195645329446) (lf 679963) (lf 679963)) (lf 2105473))) (node (node (node (lf 11074183301) (lf 3440961) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999399) (lf 7822230222052832739358) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503843527) (lf 1098953083654176776) (lf 15503843527) (lf 15503843527)) (node (lf 108807456308923179341512744) (lf 9002857882564526833714) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5167521805) (lf 3391869) (lf 5167521805) (lf 5167521805)) (node (lf 12282405043) (lf 136351119769646) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 93468018163726) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 70926084202601)) (node (node (lf 7748434236364146507923) (lf 17046986878) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 136353669906516) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 103365099356196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 113643749955258445950943320)) (node (node (lf 2080595983) (lf 139648178307096) (lf 2080595983) (lf 2080595983)) (node (lf 12953575607) (lf 17181597824) (lf 12953575607) (lf 12953575607)) (node (lf 2056395) (lf 1062942977796014122) (lf 2056395) (lf 2056395)) (lf 141304291852480))) (node (node (node (lf 13356032135) (lf 3440973) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 954849990743326750) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485861384) (lf 6125057699778824273932) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8389501035) (lf 1098986069003108408) (lf 8389501035) (lf 8389501035))) (node (node (lf 43433863667727) (lf 878307490117713936) (lf 43433863667727) (lf 43433863667727)) (node (lf 29140480991253) (lf 136351522422836) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092016033906830) (lf 9002749779680795328532) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140753663541456)) (node (node (lf 954846693886673028) (lf 98965710602256) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94300641436780481642561560) (lf 1004392886252634124) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1777815) (lf 855774093315080228) (lf 1777815) (lf 1777815)) (lf 8389615731)) (node (node (lf 1946361873) (lf 11274616860) (lf 1946361873) (lf 1946361873)) (node (lf 105015642808479) (lf 1099000917242314812) (lf 105015642808479) (lf 105015642808479)) (node (lf 1827023) (lf 13153894456) (lf 1827023) (lf 1827023)) (lf 3375385)))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 1335429) (lf 1335429)) (node (lf 1026913085091496068) (lf 12885426204) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 565315) (lf 8707493781512778776584) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 114362363281476) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92919001325701) (lf 3318163) (lf 92919001325701) (lf 92919001325701)) (node (lf 1433647) (lf 105564391079976) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 114358605185036) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 9445804926912800079934) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7600842271574581174410) (lf 864783498371137576) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 103915996881045) (lf 927847084676726848) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178579089) (lf 9445534687845413175316) (lf 132505178579089) (lf 132505178579089)) (lf 136905641205973)) (node (node (lf 1677893641) (lf 819738698689249304) (lf 1677893641) (lf 1677893641)) (node (lf 1126004373065121946) (lf 116009483042852) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 14564368537) (lf 11140923430) (lf 14564368537) (lf 14564368537)) (lf 115457138711704186097745982))) (node (node (node (lf 1409392645) (lf 3408183) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 17046683676) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 9127264264) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 140753327095916) (lf 16577847527) (lf 16577847527))) (node (node (lf 10403029131) (lf 3277173) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971407) (lf 139649252048936) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724033677) (lf 846753702739410956) (lf 114912724033677) (lf 114912724033677)) (lf 131407143362735)) (node (node (lf 114908697059465) (lf 13691805772) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015642841255) (lf 113263388508236) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 9445831925420820168724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16712130743)) (node (node (lf 10671579283) (lf 105563317338136) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 14966816828) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 11408965674) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 70927023808625))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 7527091324072197799966) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 846751503716155400) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 9445831941913494585394) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787525) (lf 3506557) (lf 112709673787525) (lf 112709673787525)) (node (lf 133602810945683) (lf 100067638165556) (lf 133602810945683) (lf 133602810945683)) (node (lf 100948774286038799349235726) (lf 129751902421006) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 70926084153425)) (node (node (lf 46732801155093) (lf 819734300642738192) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279136281) (lf 16107143280) (lf 66524279136281) (lf 66524279136281)) (node (lf 974937) (lf 11006705700) (lf 974937) (lf 974937)) (lf 113643749955258445145505848)) (node (node (lf 105014032031887) (lf 819741997224149020) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691372719) (lf 1099000916571226162) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810525) (lf 9445669807928862441514) (lf 1810525) (lf 1810525)) (lf 3162371))) (node (node (node (lf 40133852274697) (lf 3408207) (lf 40133852274697) (lf 40133852274697)) (node (lf 15771984011) (lf 139648580960286) (lf 15771984011) (lf 15771984011)) (node (lf 119310502109321) (lf 6936714439023520940044) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584194637) (lf 1153051255569743928) (lf 7584194637) (lf 7584194637))) (node (node (lf 87420906365063) (lf 878294296514854936) (lf 87420906365063) (lf 87420906365063)) (node (lf 33538930286613) (lf 9150449851752004452406) (lf 33538930286613) (lf 33538930286613)) (node (lf 44535523155985) (lf 8707628896098669903892) (lf 44535523155985) (lf 44535523155985)) (lf 16846332147)) (node (node (lf 954862087250813060) (lf 100065222246416) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16845889725) (lf 950367282910494732) (lf 16845889725) (lf 16845889725)) (node (lf 1827015) (lf 1098968476816965668) (lf 1827015) (lf 1827015)) (lf 2089211)) (node (node (lf 1297071878934036496) (lf 819750793317302300) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 9371810785588483047582) (lf 1153044112905076798) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 106994141370981130044981282) (lf 15972810808) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375389)))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 1144019866924613660) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 81372987424776) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 140750642741316) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261177481) (lf 3309923) (lf 110512261177481) (lf 110512261177481)) (node (lf 61027123585067) (lf 9371810772940340330536) (lf 61027123585067) (lf 61027123585067)) (node (lf 100344827939109294114947140) (lf 134149814779916) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192090799) (lf 1153051255569743976) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9346855575561) (lf 13087604776) (lf 9346855575561) (lf 9346855575561)) (node (lf 846776247694688404) (lf 136352327729216) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1080978823360118928) (lf 1098959680723943444) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1117027414004498644)) (node (node (lf 84628054252196339615170568) (lf 86871619387416) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362575925) (lf 1062972118612672548) (lf 4362575925) (lf 4362575925)) (node (lf 1117012018828214424) (lf 855775192826708006) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 141304358985919))) (node (node (node (lf 4630814725) (lf 3178809) (lf 4630814725) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 6420223629252828135454) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670170696942895236) (lf 114358336749576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 846774590507515954) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 855780147877691534) (lf 100067235512366) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306960629957) (lf 8707718963693170966540) (lf 130306960629957) (lf 130306960629957)) (lf 8855513644349823500462)) (node (node (lf 936828446616682632) (lf 14228676692) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107986125593821334) (lf 13691224140) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134704738771141) (lf 8707610890496253411364) (lf 134704738771141) (lf 134704738771141)) (lf 17114783927)) (node (node (lf 1269899) (lf 112160387203096) (lf 1269899) (lf 1269899)) (node (lf 35738356146207) (lf 14161674320) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056413) (lf 114360618450986) (lf 2056413) (lf 2056413)) (lf 70926889590849))) (node (node (node (lf 4765048839) (lf 3342661) (lf 4765048839) (lf 4765048839)) (node (lf 10920940896786378424328) (lf 864777998195752990) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729259986953) (lf 9445795890026731372552) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846282987) (lf 1071960072789655608) (lf 16846282987) (lf 16846282987))) (node (node (lf 112159850864778) (lf 3408255) (lf 112159850864778) (lf 112159850864778)) (node (lf 1482805) (lf 864790092823658548) (lf 1482805) (lf 1482805)) (node (lf 131405666967751) (lf 1071934784022183950) (lf 131405666967751) (lf 131405666967751)) (lf 13577380161132323209296)) (node (node (lf 99516071190675) (lf 1143993478645252112) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638497305) (lf 17046683772) (lf 31339638497305) (lf 31339638497305)) (node (lf 974919) (lf 140748495257636) (lf 974919) (lf 974919)) (lf 1153058410315284696)) (node (node (lf 999903581552427150) (lf 10603446300) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200686117039) (lf 140752454680632) (lf 140200686117039) (lf 140200686117039)) (node (lf 8389369933) (lf 107764085456946) (lf 8389369933) (lf 8389369933)) (lf 3547567))) (node (node (node (lf 79791760605869319544422404) (lf 3391829) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7315218469) (lf 95668786282536) (lf 7315218469) (lf 7315218469)) (node (lf 972888033719779464) (lf 91268860657676) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1080994218402152652) (lf 882808888037507132) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 113810124972175) (lf 10201096216) (lf 113810124972175) (lf 113810124972175)) (node (lf 64325255864341) (lf 116560447045686) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843418185) (lf 103364025614356) (lf 62127843418185) (lf 62127843418185)) (lf 9224480056519836713138)) (node (node (lf 3691241495) (lf 109960827043856) (lf 3691241495) (lf 3691241495)) (node (lf 12684976283) (lf 14966439950) (lf 12684976283) (lf 12684976283)) (node (lf 1630359) (lf 8781496945983028166692) (lf 1630359) (lf 1630359)) (lf 70926889558077)) (node (node (lf 417827) (lf 1144009971319816220) (lf 417827) (lf 417827)) (node (lf 4362575929) (lf 1099008065611399276) (lf 4362575929) (lf 4362575929)) (node (lf 1876163) (lf 107764756545596) (lf 1876163) (lf 1876163)) (lf 3490077)))) (node (node (node (node (lf 1597579) (lf 3440943) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 1117004865827602460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 738665109437841416) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 134154378182736) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454313395251101828) (lf 3285391) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026049777679) (lf 112161460944936) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 8707664920497642422284) (lf 114912724082885) (lf 114912724082885)) (lf 140203907735759)) (node (node (lf 44531361898505) (lf 13087703092) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098981675319459988) (lf 1116998269026631744) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1745107) (lf 846758100785922068) (lf 1745107) (lf 1745107)) (lf 1117027413064843444)) (node (node (lf 972861642219094152) (lf 92369177608216) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389140541) (lf 14161362986) (lf 8389140541) (lf 8389140541)) (node (lf 1007709) (lf 1071947978161717286) (lf 1007709) (lf 1007709)) (lf 9445881521099733975230))) (node (node (node (lf 13221568645) (lf 3211583) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174565) (lf 92369580261406) (lf 31338833174565) (lf 31338833174565)) (node (lf 6912811079) (lf 140746616209416) (lf 6912811079) (lf 6912811079)) (node (lf 62129453998121) (lf 1098976173398360114) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 113261375242286) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854109071898132676) (lf 81373390077966) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1974385)) (node (node (lf 3422724115) (lf 16644595832) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813353) (lf 136353267253326) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002018649834406084) (lf 765702100364902436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 70926621122665)) (node (node (lf 4093878285) (lf 116558433779736) (lf 4093878285) (lf 4093878285)) (node (lf 69823216672815) (lf 15839420524) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826971) (lf 134151828045866) (lf 1826971) (lf 1826971)) (lf 141304358969537))) (node (node (node (lf 13355786375) (lf 3457353) (lf 13355786375) (lf 13355786375)) (node (lf 92919873962120) (lf 113260301500446) (lf 92919873962120) (lf 92919873962120)) (node (lf 57729796874249) (lf 81373255860236) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772246187) (lf 1062953972912341048) (lf 15772246187) (lf 15772246187))) (node (node (lf 25840603766799) (lf 3539327) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864371) (lf 113261777895476) (lf 64325255864371) (lf 64325255864371)) (node (lf 8781650092566125297862) (lf 6567779561946705330196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141303419363537)) (node (node (lf 117108257235077) (lf 6420223621556246741008) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524816023593) (lf 14966390792) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777875) (lf 8781451909986754379812) (lf 1777875) (lf 1777875)) (lf 140754200477912)) (node (node (lf 4362330141) (lf 810740295393411100) (lf 4362330141) (lf 4362330141)) (node (lf 17114325175) (lf 122608163815484) (lf 17114325175) (lf 17114325175)) (node (lf 14832795852) (lf 134152364916786) (lf 14832795852) (lf 14832795852)) (lf 3326217))) (node (node (node (lf 92918464454791) (lf 3539285) (lf 92918464454791) (lf 92918464454791)) (node (lf 4093943821) (lf 98967321215016) (lf 4093943821) (lf 4093943821)) (node (lf 5302231115) (lf 93467883945996) (lf 5302231115) (lf 5302231115)) (node (lf 130307833233612) (lf 8707800054874742849596) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 113811198697611) (lf 286748) (lf 113811198697611) (lf 113811198697611)) (node (lf 64324987297813) (lf 139650191573046) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858317001) (lf 129752305074196) (lf 114912858317001) (lf 114912858317001)) (lf 68727597867061)) (node (node (lf 12282175639) (lf 116557896908816) (lf 12282175639) (lf 12282175639)) (node (lf 16845889715) (lf 14966489108) (lf 16845889715) (lf 16845889715)) (node (lf 5973385289) (lf 8707800041680603316260) (lf 5973385289) (lf 5973385289)) (lf 114852675792889672658419772)) (node (node (lf 1466531) (lf 1116991671687872540) (lf 1466531) (lf 1466531)) (node (lf 11806492703664705601592) (lf 1153055659186454644) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892547) (lf 130854501072956) (lf 1892547) (lf 1892547)) (lf 3440927))))) (node (node (node (node (node (lf 1106053) (lf 3195173) (lf 1106053) (lf 1106053)) (node (lf 125906229469349) (lf 100063880069148) (lf 125906229469349) (lf 125906229469349)) (node (lf 140750441922748) (lf 76974940848136) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 12751536190) (lf 1990851) (lf 1990851))) (node (node (lf 84122371432581) (lf 3490135) (lf 84122371432581) (lf 84122371432581)) (node (lf 1351139265865924620) (lf 9371765736944066543656) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 15772278987) (lf 103363488743436) (lf 15772278987) (lf 15772278987)) (node (lf 69826572574767) (lf 9445831947411052724284) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6420178585566483398790) (lf 10940039198) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 99517816152213) (lf 9150503900445091135552) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595473) (lf 6936777493816350752788) (lf 132505178595473) (lf 132505178595473)) (lf 136905641320661)) (node (node (lf 12282159239) (lf 139647641436176) (lf 12282159239) (lf 12282159239)) (node (lf 855787295240175770) (lf 14161313828) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8120901657) (lf 11140530214) (lf 8120901657) (lf 8120901657)) (lf 70927023726655))) (node (node (node (lf 1409359877) (lf 3424565) (lf 1409359877) (lf 1409359877)) (node (lf 127005875314855) (lf 16107044892) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377215173) (lf 747672311913824264) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 17180917864) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739467) (lf 3457393) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 131952670539816) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 1098955282677432332) (lf 130305886871693) (lf 130305886871693)) (lf 131407411798191)) (node (node (lf 5435957257) (lf 13087801408) (lf 5435957257) (lf 5435957257)) (node (lf 34638307680295) (lf 136352864600136) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 8707800032884510294036) (lf 64327135043605) (lf 64327135043605)) (lf 16712130803)) (node (node (lf 1269787) (lf 7084369463003828371480) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 1728568) (lf 8389107741) (lf 8389107741)) (node (lf 1007691) (lf 9445588740936546369574) (lf 1007691) (lf 1007691)) (lf 70927023841401))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 98966650126366) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165191) (lf 1152996279987929096) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487591464) (lf 9445579740334361378866) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5167620109) (lf 3416479) (lf 5167620109) (lf 5167620109)) (node (lf 100617462112403) (lf 11677958190) (lf 100617462112403) (lf 100617462112403)) (node (lf 8707854109071898083468) (lf 9529917454) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856913489)) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 14228095060) (lf 66524816023607) (lf 66524816023607)) (node (lf 729171) (lf 104464611000356) (lf 729171) (lf 729171)) (lf 113643749955258445950943288)) (node (node (lf 4228112399) (lf 1080947481775046680) (lf 4228112399) (lf 4228112399)) (node (lf 12953575599) (lf 17181696128) (lf 12953575599) (lf 12953575599)) (node (lf 1663131) (lf 1153014971685601322) (lf 1663131) (lf 1663131)) (lf 141304291786944))) (node (node (node (lf 7305658333200028598407) (lf 3457357) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736874783047434250) (lf 131951999451166) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 110514274869385) (lf 90169349013516) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930661) (lf 1062963868517138488) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 87420906365067) (lf 10939924496) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987412517) (lf 12080611380) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 9445471637450629873684) (lf 1712209) (lf 1712209)) (lf 140753663525072)) (node (node (lf 954862087250813074) (lf 9150395787665754980368) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819341491) (lf 14161117196) (lf 12819341491) (lf 12819341491)) (node (lf 1728711) (lf 90166933258276) (lf 1728711) (lf 1728711)) (lf 8389615723)) (node (node (lf 4362313753) (lf 1080956277062172700) (lf 4362313753) (lf 4362313753)) (node (lf 140200551833775) (lf 1153044112770859068) (lf 140200551833775) (lf 140200551833775)) (node (lf 2089183) (lf 13959299128) (lf 2089183) (lf 2089183)) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 1080969471201902620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 614467) (lf 9002641686692668473352) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 13154189380) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187370117) (lf 3514795) (lf 110511187370117) (lf 110511187370117)) (node (lf 34637770743847) (lf 8855301938875533361192) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535388872717) (lf 9396092940) (lf 44535388872717) (lf 44535388872717)) (node (lf 110621361578709332567834670) (lf 9445795923012080205892) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7600842271574581174406) (lf 878307491728326696) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 134702859460773) (lf 116561118134336) (lf 134702859460773) (lf 134702859460773)) (node (lf 132505178546321) (lf 846758097833099284) (lf 132505178546321) (lf 132505178546321)) (lf 136905641205941)) (node (node (lf 3825410069) (lf 864774695634042904) (lf 3825410069) (lf 3825410069)) (node (lf 1126003272882405530) (lf 122606552809508) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 16711885001) (lf 129753513033766) (lf 16711885001) (lf 16711885001)) (lf 115457138711701987074490430))) (node (node (node (lf 4630618117) (lf 3424567) (lf 4630618117) (lf 4630618117)) (node (lf 127005338427527) (lf 131949717749788) (lf 127005338427527) (lf 127005338427527)) (node (lf 125907840311429) (lf 103363220307976) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 134156391448686) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 9372026945722454507560) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960662733) (lf 8707709956493916209164) (lf 130306960662733) (lf 130306960662733)) (lf 140203773255855)) (node (node (lf 114908697043081) (lf 13825761358) (lf 114908697043081) (lf 114908697043081)) (node (lf 855784546461073558) (lf 116561923440716) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762974708232082422267924) (lf 91270471270436) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17114783987)) (node (node (lf 10671579275) (lf 9150449835259330035736) (lf 10671579275) (lf 10671579275)) (node (lf 35738356211759) (lf 14966833214) (lf 35738356211759) (lf 35738356211759)) (node (lf 1827037) (lf 103365502009386) (lf 1827037) (lf 1827037)) (lf 70927023808577))) (node (node (node (lf 1006706695) (lf 3227973) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999369) (lf 100066161770526) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 8707709954294892953608) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846266603) (lf 936852081955274808) (lf 16846266603) (lf 16846266603))) (node (node (lf 79174300680324) (lf 3539325) (lf 79174300680324) (lf 79174300680324)) (node (lf 12282388627) (lf 819754096549871668) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465358) (lf 134149948997646) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 111225898279995991999184976)) (node (node (lf 46732801187861) (lf 864770297587531792) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542185) (lf 139654083887216) (lf 35737953542185) (lf 35737953542185)) (node (lf 729111) (lf 129753378816036) (lf 729111) (lf 729111)) (lf 113643749955257345633878072)) (node (node (lf 999886538786652302) (lf 864777994168942620) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115691372703) (lf 1153044112099770418) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 1153014971685994538) (lf 6241820749) (lf 6241820749)) (lf 3195139))) (node (node (node (lf 40134926016521) (lf 3457359) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053937981793255562) (lf 1116979577328959518) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 972891882211819716) (lf 7010501415318493364236) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8389501005) (lf 1153052355081388088) (lf 8389501005) (lf 8389501005))) (node (node (lf 96216999387271) (lf 878307490654584856) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325524332597) (lf 109963377180726) (lf 64325524332597) (lf 64325524332597)) (node (lf 62127843434569) (lf 9002776801278559600660) (lf 62127843434569) (lf 62127843434569)) (lf 16443662515)) (node (node (lf 1237015) (lf 7527136352371890192400) (lf 1237015) (lf 1237015)) (node (lf 12685041835) (lf 1098994316951322636) (lf 12685041835) (lf 12685041835)) (node (lf 2023647) (lf 1153011673150717988) (lf 2023647) (lf 2023647)) (lf 2056435)) (node (node (lf 303139) (lf 864786790262095900) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 1062965523690389572) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 16375513144) (lf 1892581) (lf 1892581)) (lf 3391773)))) (node (node (node (node (lf 1597575) (lf 3391789) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 13422362652) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 6936642379230459625480) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 13959495760) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261243017) (lf 3211625) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026049810447) (lf 7822320299542938452008) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344237589254090412032012) (lf 140746884644876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203907735783) (lf 9445804952201567518828) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1140973581) (lf 11678277678) (lf 1140973581) (lf 1140973581)) (node (lf 1098981675319574692) (lf 12885917760) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1080978823360086160) (lf 1153002877057695764) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1117027414004498612)) (node (node (lf 84122774184073) (lf 8855148807692109463576) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738221977629) (lf 1099000915631702052) (lf 35738221977629) (lf 35738221977629)) (node (lf 778333) (lf 936839987327336486) (lf 778333) (lf 778333)) (lf 141304358887615))) (node (node (node (lf 9463472261) (lf 3211577) (lf 9463472261) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 6641584558137745408030) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670172895966150788) (lf 9127657480) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720617126) (lf 855781789896474674) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260774) (lf 105564793733166) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121509793800333) (lf 8781713105571002810380) (lf 121509793800333) (lf 121509793800333)) (lf 9372026984762365821102)) (node (node (lf 114358941237388) (lf 16107462768) (lf 114358941237388) (lf 114358941237388)) (node (lf 1107989974220062870) (lf 139651667968076) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 134704738771093) (lf 8781397866791225835556) (lf 134704738771093) (lf 134704738771093)) (lf 16577781943)) (node (node (lf 1946378261) (lf 8855355973274968883224) (lf 1946378261) (lf 1946378261)) (node (lf 69823350956079) (lf 14966980688) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810587) (lf 11409358890) (lf 1810587) (lf 1810587)) (lf 70926889525313))) (node (node (node (lf 9597689991) (lf 3375433) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 9371810767442782191646) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 9445831918823750402056) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 1098981670956531768) (lf 16040943819) (lf 16040943819))) (node (node (lf 112159649513604) (lf 3441023) (lf 112159649513604) (lf 112159649513604)) (node (lf 33538930286643) (lf 109963242962996) (lf 33538930286643) (lf 33538930286643)) (node (lf 131405666967695) (lf 8707709957593427836942) (lf 131405666967695) (lf 131405666967695)) (lf 13577380161132188991568)) (node (node (lf 117108257235091) (lf 6715326490739862650896) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524279119913) (lf 1144050653250683000) (lf 66524279119913) (lf 66524279119913)) (node (lf 581655) (lf 801730897383931940) (lf 581655) (lf 581655)) (lf 140754200477940)) (node (node (lf 8191210140077751713934) (lf 1080950779503951900) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117023) (lf 950367286131720252) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241755165) (lf 11946229810) (lf 6241755165) (lf 6241755165)) (lf 3211529))) (node (node (node (lf 79791760605869320014209030) (lf 3424597) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4093992973) (lf 8855220874082240544808) (lf 4093992973) (lf 4093992973)) (node (lf 972891882211819656) (lf 8707610877302113878028) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131957302051044) (lf 8707746011679214305340) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 113811198713999) (lf 13087473688) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538661720085) (lf 131953610063926) (lf 33538661720085) (lf 33538661720085)) (node (lf 44535388905489) (lf 107762072190996) (lf 44535388905489) (lf 44535388905489)) (lf 2007157)) (node (node (lf 10268893331) (lf 112159850332176) (lf 10268893331) (lf 10268893331)) (node (lf 16845873323) (lf 1062972117136277518) (lf 16845873323) (lf 16845873323)) (node (lf 2023575) (lf 9002857874867945439268) (lf 2023575) (lf 2023575)) (lf 70926889492541)) (node (node (lf 1351843) (lf 819754091852234780) (lf 1351843) (lf 1351843)) (node (lf 70922862567481) (lf 1099008066416705644) (lf 70922862567481) (lf 70922862567481)) (node (lf 1876131) (lf 114361826410556) (lf 1876131) (lf 1876131)) (lf 3522845)))) (node (node (node (node (lf 1335443) (lf 3457327) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 13825064988) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115943859833552900) (lf 6936714436824497684488) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 140751448047696) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454317793297612932) (lf 3342703) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11142112669538808283150) (lf 113260972589096) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306155323595) (lf 9445534683447366664204) (lf 130306155323595) (lf 130306155323595)) (lf 140203907735727)) (node (node (lf 5435957263) (lf 12215148598) (lf 5435957263) (lf 5435957263)) (node (lf 1499191) (lf 112163608428616) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 8707709960891962720276) (lf 1728707) (lf 1728707)) (lf 2023543)) (node (node (lf 118757524684948) (lf 9150341748868272947224) (lf 118757524684948) (lf 118757524684948)) (node (lf 68723839311901) (lf 14966669354) (lf 68723839311901) (lf 68723839311901)) (node (lf 761883) (lf 1153012772662345766) (lf 761883) (lf 761883)) (lf 9445881521099197104318))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 9371702681051725103134) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893181639) (lf 846751500763332616) (lf 13893181639) (lf 13893181639)) (node (lf 66527500509225) (lf 1153019369732112434) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 9371873826633658515502) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 90169483231246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856946281)) (node (node (lf 10134659219) (lf 1335420) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 13825441870) (lf 31339772813337) (lf 31339772813337)) (node (lf 8117540287063797563540) (lf 9445498667844487168036) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 70926621122617)) (node (node (lf 33537050976269) (lf 131951596797976) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216672799) (lf 15839518828) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728715) (lf 140748897910826) (lf 1728715) (lf 1728715)) (lf 141304358904001))) (node (node (node (lf 11208351879) (lf 3244363) (lf 11208351879) (lf 11208351879)) (node (lf 92919873962120) (lf 9371873817837565493278) (lf 92919873962120) (lf 92919873962120)) (node (lf 99135754527527676485877828) (lf 6936642381429482881036) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9224444023324234301610) (lf 1071961172301299768) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43432789811215) (lf 878285499884830736) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538661834789) (lf 927840487606960180) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191291231262545068174) (lf 738671706507608084) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 141303419347153)) (node (node (lf 117110136316053) (lf 6641584550441164013584) (lf 117110136316053) (lf 117110136316053)) (node (lf 66524816023577) (lf 122604674154504) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827033) (lf 9002812838871671652388) (lf 1827033) (lf 1827033)) (lf 140754200461528)) (node (node (lf 2080579601) (lf 819747494782369820) (lf 2080579601) (lf 2080579601)) (node (lf 12819226783) (lf 1062965523153518652) (lf 12819226783) (lf 12819226783)) (node (lf 778319) (lf 140749434781746) (lf 778319) (lf 778319)) (lf 3244301))) (node (node (node (lf 110510650499207) (lf 3359063) (lf 110510650499207) (lf 110510650499207)) (node (lf 7315365925) (lf 7084369471799921393704) (lf 7315365925) (lf 7315365925)) (node (lf 99740291179273090748661770) (lf 6567806579146423091212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957302001868) (lf 1062952873401057340) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 96217938911367) (lf 1335324) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337364) (lf 1144014369366966326) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178595533) (lf 130851816718356) (lf 132505178595533) (lf 132505178595533)) (lf 66528305913909)) (node (node (lf 10671546515) (lf 9150539902853831098384) (lf 10671546515) (lf 10671546515)) (node (lf 12819194011) (lf 950362885400789012) (lf 12819194011) (lf 12819194011)) (node (lf 8120901717) (lf 1062939679261524004) (lf 8120901717) (lf 8120901717)) (lf 114852675792889672658288700)) (node (node (lf 1351717) (lf 98964368424988) (lf 1351717) (lf 1351717)) (node (lf 141300197744829) (lf 1153055659991761012) (lf 141300197744829) (lf 141300197744829)) (node (lf 1892515) (lf 134153036005436) (lf 1892515) (lf 1892515)) (lf 3473695))))) (node (node (node (node (node (lf 1138821) (lf 3326245) (lf 1138821) (lf 1138821)) (node (lf 810740302977712260) (lf 927847081589604380) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 17181450430) (lf 630578718380752904) (lf 17181450430) (lf 17181450430)) (node (lf 1990819) (lf 129755123646526) (lf 1990819) (lf 1990819))) (node (node (lf 92918464454789) (lf 3359067) (lf 92918464454789) (lf 92918464454789)) (node (lf 11068532865973654683660) (lf 7379562412976084877352) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 13893197963) (lf 104463000387596) (lf 13893197963) (lf 13893197963)) (node (lf 62129856700463) (lf 9003074061943710777406) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7600770206283894702214) (lf 10603749406) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702322573477) (lf 113262583201856) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178579145) (lf 8707664924895688933396) (lf 132505178579145) (lf 132505178579145)) (lf 136905641320629)) (node (node (lf 6715326495144419672198) (lf 1116971880747565072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1126004373065187498) (lf 14966620196) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 14564368585) (lf 103365233573926) (lf 14564368585) (lf 14564368585)) (lf 115457138711704186634747998))) (node (node (node (lf 2483101701) (lf 3522869) (lf 2483101701) (lf 2483101701)) (node (lf 127004935774343) (lf 16643981340) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111478853765) (lf 93467615510536) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 130857722298476) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885804043) (lf 3482023) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971431) (lf 136350717116456) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510062301381) (lf 1152998479011184652) (lf 121510062301381) (lf 121510062301381)) (lf 140203773452495)) (node (node (lf 79724190736521) (lf 13423108168) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 13422788680) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 9003074038853966594068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114800375)) (node (node (lf 2080612379) (lf 100065759117336) (lf 2080612379) (lf 2080612379)) (node (lf 12953559221) (lf 1826872) (lf 12953559221) (lf 12953559221)) (node (lf 614427) (lf 9445804913718660546598) (lf 614427) (lf 614427)) (lf 70927023841393))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 31338833158153) (lf 9150395795362336374814) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503777927) (lf 7231970428395444469768) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205353373736) (lf 8707718984583891894322) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170899) (lf 139649654702126) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806735) (lf 103363622961166) (lf 61028331806735) (lf 61028331806735)) (lf 70926084186217)) (node (node (lf 29139004497941) (lf 83572547584016) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772715033) (lf 139652204838996) (lf 31339772715033) (lf 31339772715033)) (node (lf 778329) (lf 107763145932836) (lf 778329) (lf 778329)) (lf 113643749955258445950812216)) (node (node (lf 86441664369572064459407374) (lf 783713199668314140) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 122607492333618) (lf 12953575583) (lf 12953575583)) (node (lf 2056347) (lf 8707709972986590625834) (lf 2056347) (lf 2056347)) (lf 1157564758855909568))) (node (node (node (lf 1122313) (lf 3490125) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 136350046027806) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 6567779557548658819084) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930637) (lf 140746079141944) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96216999387275) (lf 13087408144) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987412501) (lf 139650057355316) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523156041) (lf 6936723450620822208532) (lf 44535523156041) (lf 44535523156041)) (lf 7852679219)) (node (node (lf 7822230218758660702340) (lf 810727106085814288) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819341483) (lf 14966423564) (lf 12819341483) (lf 12819341483)) (node (lf 2023635) (lf 1062939679261130788) (lf 2023635) (lf 2023635)) (lf 17114816755)) (node (node (lf 4362313745) (lf 1116985074618007580) (lf 4362313745) (lf 4362313745)) (node (lf 140200551833759) (lf 1071979319612260414) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826975) (lf 852024) (lf 1826975) (lf 1826975)) (lf 3490073)))) (node (node (node (node (lf 1138823) (lf 3424553) (lf 1138823) (lf 1138823)) (node (lf 1026919682161262724) (lf 1116998268757737500) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1614019) (lf 78074452492296) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 129755526299716) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001391241) (lf 3195235) (lf 92919001391241) (lf 92919001391241)) (node (lf 25841409253391) (lf 9150449844055423057960) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 129751768203276) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735787) (lf 9445804930211334963268) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7600842271574514024582) (lf 900827139132686376) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 134702859460757) (lf 954868682440998976) (lf 134702859460757) (lf 134702859460757)) (node (lf 1080978823360118984) (lf 855765297222058004) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 136905641074869)) (node (node (lf 31337759285257) (lf 10200776728) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372394033306) (lf 1004406082002976804) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 14564270233) (lf 140748629475366) (lf 14564270233) (lf 14564270233)) (lf 115457101795695841518534718))) (node (node (node (lf 2483200005) (lf 3506487) (lf 2483200005) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 1144046255204073500) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7822338331541218279556) (lf 104462731952136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 140753461313646) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 131404458746023) (lf 1144006672785571880) (lf 131404458746023) (lf 131404458746023)) (node (lf 121510062301325) (lf 9002857861673805905932) (lf 121510062301325) (lf 121510062301325)) (lf 9372026984762366017742)) (node (node (lf 79724123619464) (lf 13826023502) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107989974220161190) (lf 131955086458956) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 102762974726246480931749908) (lf 6936723459416915230756) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16577880247)) (node (node (lf 1302683) (lf 7600959361861928157208) (lf 1302683) (lf 1302683)) (node (lf 35738356211743) (lf 14161576004) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810643) (lf 104465013653546) (lf 1810643) (lf 1810643)) (lf 70927023743041))) (node (node (node (lf 2617319431) (lf 3260741) (lf 2617319431) (lf 2617319431)) (node (lf 10920940888539839889416) (lf 7527136360068471586846) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 40136939708425) (lf 9445579717244617195528) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 103361072824376) (lf 15906726091) (lf 15906726091))) (node (node (lf 918813498284261508) (lf 3359103) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16308953267) (lf 7600923348458071916596) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929432590) (lf 140747018862606) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13577380161132323242088)) (node (node (lf 83417800140907063963435012) (lf 9663905808) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953542169) (lf 16644014200) (lf 35737953542169) (lf 35737953542169)) (node (lf 680007) (lf 130852890460196) (lf 680007) (lf 680007)) (lf 141303956300021)) (node (node (lf 999903581552459926) (lf 918821190502694940) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200686117047) (lf 122608163455032) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389369941) (lf 11945836594) (lf 8389369941) (lf 8389369941)) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 3490127) (lf 40134926082057) (lf 40134926082057)) (node (lf 4093992997) (lf 6715398561528040243240) (lf 4093992997) (lf 4093992997)) (node (lf 7969930299079227113608) (lf 8707601870102859120652) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057873101) (lf 1153055653616320568) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 113809185431687) (lf 10200834072) (lf 113809185431687) (lf 113809185431687)) (node (lf 31339638464533) (lf 112162400469046) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523123217) (lf 97866467393556) (lf 44535523123217) (lf 44535523123217)) (lf 16846348531)) (node (node (lf 2080579607) (lf 105562780467216) (lf 2080579607) (lf 2080579607)) (node (lf 12685041819) (lf 1153044109549633548) (lf 12685041819) (lf 12685041819)) (node (lf 1826967) (lf 846766896878944292) (lf 1826967) (lf 1826967)) (lf 2056427)) (node (node (lf 319523) (lf 927837185984806940) (lf 319523) (lf 319523)) (node (lf 4362592317) (lf 1153037516237963332) (lf 4362592317) (lf 4362592317)) (node (lf 1925349) (lf 17180917816) (lf 1925349) (lf 1925349)) (lf 3440925)))) (node (node (node (node (lf 1204363) (lf 3457325) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 109959484866588) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734412161093) (lf 8707529810309797806088) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 129756331606096) (lf 6778560549) (lf 6778560549))) (node (node (lf 6198790635083801870468) (lf 3309929) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 34637770711055) (lf 109962437656616) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947084) (lf 6936777489418304241676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192058063) (lf 9445831973799331790956) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 44531361898509) (lf 13087653934) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098981675319574676) (lf 139650862661696) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1080978823225868432) (lf 7010609506107596963860) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1117027414004367540)) (node (node (lf 119307280490633) (lf 6715371531134182948888) (lf 119307280490633) (lf 119307280490633)) (node (lf 68723839311925) (lf 1153044111160246308) (lf 68723839311925) (lf 68723839311925)) (node (lf 761939) (lf 91266444886054) (lf 761939) (lf 761939)) (lf 140204578824383))) (node (node (node (lf 10000343173) (lf 3277113) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 6715371534432717832222) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 129751499767816) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 1062947375842525234) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476885643) (lf 3473785) (lf 11476885643) (lf 11476885643)) (node (lf 1071952929991475342) (lf 109962840309806) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886822541) (lf 9003074034455920082956) (lf 130305886822541) (lf 130305886822541)) (lf 9372026984762097385646)) (node (node (lf 114358941237384) (lf 16107724912) (lf 114358941237384) (lf 114358941237384)) (node (lf 9076653868811560468630) (lf 116562057658446) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206549) (lf 93469494558756) (lf 134705007206549) (lf 134705007206549)) (lf 9372063017957968363702)) (node (node (lf 1946329101) (lf 918817895189413912) (lf 1946329101) (lf 1946329101)) (node (lf 69823350956063) (lf 1728616) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827019) (lf 129753781469226) (lf 1827019) (lf 1827019)) (lf 70926621089857))) (node (node (node (lf 10134560903) (lf 3408201) (lf 10134560903) (lf 10134560903)) (node (lf 92919873962120) (lf 109961766567966) (lf 92919873962120) (lf 92919873962120)) (node (lf 44535120437257) (lf 78074720927756) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 1153024867290284088) (lf 16040943787) (lf 16040943787))) (node (node (lf 112159850864772) (lf 3473791) (lf 112159850864772) (lf 112159850864772)) (node (lf 31339638579237) (lf 112162266251316) (lf 31339638579237) (lf 31339638579237)) (node (lf 131405532717199) (lf 9003074035555431710734) (lf 131405532717199) (lf 131405532717199)) (lf 141303419363565)) (node (node (lf 117110136283283) (lf 7084261372214724771856) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279119897) (lf 1004392885984198664) (lf 66524279119897) (lf 66524279119897)) (node (lf 974871) (lf 6936777502612443775012) (lf 974871) (lf 974871)) (lf 1153058410315284696)) (node (node (lf 2080612377) (lf 86869740339228) (lf 2080612377) (lf 2080612377)) (node (lf 12819292335) (lf 1004410481660166204) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 129754318340146) (lf 8389369885) (lf 8389369885)) (lf 3260681))) (node (node (node (lf 79791760605869320014209028) (lf 3473749) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7315365931) (lf 9371729708147047514152) (lf 7315365931) (lf 7315365931)) (node (lf 972891882211803272) (lf 8781397853597086302220) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1080994218402152652) (lf 9445615774628938547260) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 96217938911371) (lf 92369915805724) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325524299813) (lf 136351656640566) (lf 64325524299813) (lf 64325524299813)) (node (lf 62127843418129) (lf 114359142055956) (lf 62127843418129) (lf 62127843418129)) (lf 68727329415253)) (node (node (lf 10671562903) (lf 9150503874056812068880) (lf 10671562903) (lf 10671562903)) (node (lf 12819259563) (lf 1071979316391034894) (lf 12819259563) (lf 12819259563)) (node (lf 9076798002143725928598) (lf 9445579732637779984420) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 68727329366077)) (node (node (lf 1368227) (lf 864790088797028380) (lf 1368227) (lf 1368227)) (node (lf 8657575997) (lf 1153051261945249900) (lf 8657575997) (lf 8657575997)) (node (lf 1925351) (lf 12617318460) (lf 1925351) (lf 1925351)) (lf 3359007)))) (node (node (node (node (lf 1597587) (lf 3506479) (lf 1597587) (lf 1597587)) (node (lf 96218610196615) (lf 1144027563506122780) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111747322053) (lf 738665112659066888) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 15838576744) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454317793767399558) (lf 3375473) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11142328850567594852366) (lf 8855364989270316662824) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724082829) (lf 846753699786588172) (lf 114912724082829) (lf 114912724082829)) (lf 132507191861423)) (node (node (lf 1140957193) (lf 13087719478) (lf 1140957193) (lf 1140957193)) (node (lf 34638441930803) (lf 113263120072776) (lf 34638441930803) (lf 34638441930803)) (node (lf 1990867) (lf 9002857866071852417044) (lf 1990867) (lf 1990867)) (lf 8523817079)) (node (node (lf 972861642219094152) (lf 6715398552731947221016) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074909) (lf 1153044111562899498) (lf 4094074909) (lf 4094074909)) (node (lf 680011) (lf 846767996390572070) (lf 680011) (lf 680011)) (lf 9445881518900173848766))) (node (node (node (lf 11074117765) (lf 3375425) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 95668115193886) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 74773770469384) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487820872) (lf 8707709977384637136946) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1946296333) (lf 3219847) (lf 1946296333) (lf 1946296333)) (node (lf 63225610018867) (lf 116559910174766) (lf 63225610018867) (lf 63225610018867)) (node (lf 8707800064226900869260) (lf 8707601871202370748430) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 70926084202605)) (node (node (lf 10403094675) (lf 1597564) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 139651802185806) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002018649834406036) (lf 97867541135396) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 66528306077753)) (node (node (lf 85837127663780156267462668) (lf 136349643374616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823216607263) (lf 15973736558) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056403) (lf 8707664936990316838954) (lf 2056403) (lf 2056403)) (lf 141303956250817))) (node (node (node (lf 13355835527) (lf 3375437) (lf 13355835527) (lf 13355835527)) (node (lf 11342758024) (lf 116558836432926) (lf 11342758024) (lf 11342758024)) (node (lf 99135164195684672269221896) (lf 8707529812508821061644) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1941613) (lf 1098982770468175928) (lf 1941613) (lf 1941613))) (node (node (lf 43433863553039) (lf 107212047613968) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538661834773) (lf 116560312827956) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092566125297806) (lf 6936714443421567451156) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140753663541484)) (node (node (lf 117110136283269) (lf 92368640737296) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279021593) (lf 950340894631034892) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777863) (lf 9445534696641506197540) (lf 1777863) (lf 1777863)) (lf 2056315)) (node (node (lf 4362330137) (lf 864783491727163420) (lf 4362330137) (lf 4362330137)) (node (lf 17114325167) (lf 1062972120223285308) (lf 17114325167) (lf 17114325167)) (node (lf 1040479) (lf 12616958008) (lf 1040479) (lf 1040479)) (lf 3178773))) (node (node (node (lf 92919001325703) (lf 3408215) (lf 92919001325703) (lf 92919001325703)) (node (lf 7315169293) (lf 7379517376979811090472) (lf 7315169293) (lf 7315169293)) (node (lf 13893214411) (lf 765688906225369100) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 1153024867290644540) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955783) (lf 548892) (lf 113810124955783) (lf 113810124955783)) (node (lf 93091568025198314593222676) (lf 109964048269376) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912858316945) (lf 134150351650836) (lf 114912858316945) (lf 114912858316945)) (lf 68727329300565)) (node (node (lf 12282159251) (lf 131951059927056) (lf 12282159251) (lf 12282159251)) (node (lf 16845889707) (lf 1062965520469164052) (lf 16845889707) (lf 16845889707)) (node (lf 5973385241) (lf 9003074047650059616292) (lf 5973385241) (lf 5973385241)) (lf 114852675792889672121417788)) (node (node (lf 3557105701) (lf 954863182198259740) (lf 3557105701) (lf 3557105701)) (node (lf 12953567420) (lf 5460866824533992112136) (lf 12953567420) (lf 12953567420)) (node (lf 1990891) (lf 140750105870396) (lf 1990891) (lf 1990891)) (lf 3490079))))))
set_option maxRecDepth 524288 in
private def p37233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x146c29d4f238a363c8a7f7c421097d229645388a49fdb158c2ba87569fd70b0c7984fe9875a3782582c733160a3df2795c3e10bca3caa7f3c5e71e553a862f38ea09b13084c6c44fe582ee179c0e681a1033a03947f246b79b16093435b4fe582a63ee27f1c21306513f8615088d71fbf229c40e453f8a3614fa461c747065f0cbc4614fdd9e9a2102754c3971bbd2c163b583db035e3f541c58ea916093f6e2c285d70a32052437c852b1fb33eec3a34fc18a3205247e04fd782be0c5c38487110c15057e0af815700413f562f38183035e07527e9c5730ae20cc27e8c47f0b913f3e0aa80209f9b1a743e4446788ce15da439c5cf10e50cbe46288b0865b0cb42ba832e9f971fcc44688ca90e71d8438f85190afa1be44394fc982f63f1e2c5819c9f8b16cc2da83889f8714647e0c6f90a553c761ed8f1c9f7f0f6c7ad4fbd8122191a439c52b10e621e4462888d1162234c46587430f0e1af43bc4fbb8c8a22c27dcc08500f200827a1c5e71e853e5e0d0819d006e3e5a7dbc71f1e813ed63b08f549f6700d4068482991a220a27d8c6a31f553ebe7b088ae9f5b10e443ec8d110fa15627d5c72d0e62182a422c84710893ea646b886d914e21b27d3c57d0bae146437c877d037214aa7d2c1771f253e8e2f383e11d4114fe0ae853e9f43160431b874a9edb177c1df8f6c9f3f147c2e44f9d9d3e00827cdc50509c13e6639587569f27179c7c94f978bce0f34792805503a53c962f383cd1ed63c940d580209f2b15b42ba8f93878e3a827c8c0f51d59200642388009f1f0bdc6af482d916a20b23f2c8b50fc93e3639487250c153e2e46288c30efd3cce79988ce9f131a6c26d4f878ed21d9c3054f85807a05847c1c01701a93e0628f87670de53dfe14a8dfa9efb17943b583e10f413dee28d85d90a7d3de628d853e8a77107c29d40a18a3614ea04fc09f000a02827bbc6a30d52182a7bac7070e1a182a7b9c2c30709100e1ea84029ee31a3c34a860a9edf16440ce4f6d8d0a1e2a7b5c5e7079a060c0e74f698b223cda7b3c1ad01ca0732418c84710613cbe1cb8f2e9ecb16343ad4f3d9e7a21ca7b1c65104d93d8646888ce9ebf0e747974f5d8e56060c7adc2c306613d662ef872307621e227abc1af0bce3a841c4817d03060b427aac5df0e460ef43c44f5384d2182a7a8c22b066d3d3e39183b11e813d3646288c29e97231c7a2852a9e9321d43be88b5118d118e2318f4790e6231442b4f45916a21d27a1c3d903063a827a0c5df0ec21ea479787891e7f230c79ec8c511a53cee3b587270bca1eec1e4879a9e7305dc0ce4f3782f6067279ac51b0e163ad430547ff911a1ffa3f6c8c50fd93cce468883e9e6305ec39983309e5f1ea4796c7610ef93cae0bb8ea09e531c3c793c5890ead3c960d681ce9e47176420f853c8cfb02b4153867c9e4318cc31885769e3f195c3584f1d8ed63c6e399879a9d6f07dc3198eb69e33180c2fb805904653c5e01e80d48fcf22343f34f15815a0332789c03d1d3e0332788c57308dd035e30c867a81a7034c00380d69e1f16440cf44c58c5e195c26282369e1b15d40cf4f0b8b223c2639387589e0f187c38a4835900a22fc41a4f058b1a1d62428c88b10a13c0e25284b90b913c0621f84749dff050477ec03d02c13bee25a85c89df311040104ef78816149420d4ef5808a14e40b44eb780c608d23aec0451d6d1d563aa85610eb93bce32586749de306cc0d880209ddf0f3c35847cb8bfe1ac2001c7cb00053bb6152805d04da17dc11b4eeb83620e223e6c7cd00053ba630e86749dcf12e433d4ee58cb2172221ac40f096e10d2771c1f500860c2c1074821896612842e447e9917a20823e9c7d30fd13b862e184c09dbf103c21a4edd80c615da455c89b11553b6e0fa803f040d202602e823289b322f4404405f8822017c26c862d08913b66326864f0b913b5e0c283349dab07d431086ed041e00241684813917e204a769c005000e08cc2fb826c9da3103c023862308613b3e20780470c4610ca748c58b03411316007826c897f13142d884be915b120c260484d8b1e11d23eec7dd115a2132731c1f5008e188c1054891807e03323e7c7cf112217aa582c0b30cfb195c13646798cf217bc33e47f789222c12086c8d10fed042e085800f0219261e1ad834506ba265a4bec34906be26924b2c96512fa1c044c34c439886116473187411d213b360278627043530be6138c21051a30ba62ac0b90b91310e62a8c450e76310a62ac7410e7e3152765c62f0c961ae2764c8b3116a210a42dc8a710b53b1e15386570d653b165d88baf0aed3b0e32c826c9d83379c3648de89d7f0e3475ec76f0eda182a75dcea503aa3ae60d6802088ef10fc220823688e311dc2af84709d6f103c29c861f08693ad632a86530b913ace2c7819e8c8f163c0d04645918a21ca2f4c6470bd21912437c875116a1fba24ac47b09291f463e8886e9d630f741ec8ab29d5f05740cf4ead8bc610f423f84fb09b93aae3b5879c9d531794399876b0f420aac1c546b7984230ac1218c348d6b1adc2fb86b49d4f16440d043878ffe223446c41a38cb617220ccc1a30ac606621c2c3870b8e0e12752c17d03560752751c2b1046d3a860d781ce8b2b16141a587468a8f14642a385950a553a7e05580af0b913a7630185ef0086083a74dc14105a1) (ReplayFast.packedGroup 6 0xb0286ec63d201940b63dc902ca1b7023c0cc50d98e4e1e6286bc08f0341435616786f29ff7157c7fd50d38e464162868c6231dbd433e2ba81a0a19b05dc0d050cb81c6071a864c64b0ced431e02c8258a18b105437a80a0a1870f9c0e750c186ae1d1a231c4170b9a118c80350bf9fb214aa85ec171067a064a85dc041086142e68188778a16f177c0b8872310fe23643c350b589923ea43c350b39d5e0982858c0a901a142be2ba81cea0fb140483e50ad8b86130a855c73307ce1e82854c06708e5429e02a8098a1331ec43b0871f213142961f090a0a14700440b050a18ed61e6a84fc86d0ff9427625880d0a1371d843c350998d061e1a84bc5710eb5425601d8035097d424e01e80cca12316943c3508f84ce0e2a846c58506ae4092845c7610e3e1e1a844cf551f5e1652843c51908ea11c421b841510ba19142935085806e0262841c01702c142062fc8712a0ff1ab426f44d7801e0262244ceb509ae1222805c34b201541f621e84dca0f7120c25e50798872132a83bc641110b221444a50758c3219d2839c4810b9141c60498139026e11c4020906f815203524bec18512f941b63b08778a0d707442ba85c70f4141a67d484c8a0cf105c803849320cb219443b4c4183163102831c4cd1f521e2a830c5631e953d1e2e684171e8e401a82fc4c90d9a22a63e888a8a0bb05f4010505b8e3e41663b08788a0af06bc0e650558c3e10c2829c7a30ea91c6e23f84da8e2f1c6c2f88716a0a305f40a1504f8c5e08da814c21d0575400e10e83349daf088c76b4ff5815a03527c4cf890e853e6e0238623041d3e262a9845c9ecf11ec2644f5f85860cb279ac47f09b93c9639582369ddb1a141dd878c9da708741964ecd8ec23db23eac72b0eb11f3603887cd0fa93aee21e846c9d5f00dc01d853c80b7016c2bb4ea3885202824bec17f0041217e274866709261324434885e91a31c1479a48c58b163d9a45fc591205922f60c18f24916b179c75d48b38b1e40a2453c7231fe921ce3d58872913b0be4801489b8a023e2244cc5e31f35224e2eb8f5e911f07e477644c583f21312446c35b12f9222e1228ecc908f07e4769478f8b163aba10bc1ef042d0b060fb8ea283e707cc160421b83de086a10cc1ef043109960f882648833102c20c441b8816106a20ec40b083914b628c852c89971774265452b8a3214aa293c5190a4d14be28c852e8f13177c3c441c78bc2071a3c5c5df0f151e1e2ef878689a3177c3c744cf8bba1342266c5dd099d13262ee84c88403177426641ed83da080240cc8471031209e423882690ff223443f47f3911a1fca442c8bf11091f3645f87cc909722fc4254805917e2012432c8a710c9205e45388169023229c4084881916a2202407c8b5101d222645a88b2904b22d44124883918a220a430c8c510c1208e4628822902b231440a45ab91a216aa41ec83d1139221e41e889890a720f442948039116200a3ecc88b0fb120de44d88368fc3226c3f04003917a000a2f5c8930bd5221644785ea8b57221c2d54883911216aa2acc8830ab12206440855890ff22142ac485d90fe156223ec85d08f914ee2c385d90a7541360bb81ce8f1b177c3c645958e421652825c591201d40562c79014901307dc404467d83f219f276ac3071da911de0fb84769d8f18bc7634ec383f23b0a755c5e51d55083e0fa820e841b07d41064433881e10ca379c51f0de5050e2908142841307d4104420b83ea082a103c1f5040d08d60fb8234846f07dc11b423383ee08ca118c1f7046108be0fb822e8a87146c2a1453d8a3614f22a0c51b0a8112262098488885f103c2174431881e10c226ec5e309b91126208844884db07e413644df8bc6137a26dc5e309b513862f184e089c7178c27147a18bca1e823ccc5e50f311e762f2879c85a307ec1684e9b83f63a6a824c17b1d4d074e2f381d2839b179c0e641cf8bce073a3cdc5e50f351e7e2f2879e9fab0f647ea4f818e5a3e02752c5e71d49411e0ba819a83ab179c0ea5045887e15da821c43d0a0611d2820cf4b004140fe078903d835e0f740e8c5e703a140ee7d78746a07300d404b503782e20ca281ac5750339400e17982fb1ac13d9e0ce81a102aa3ee27a5c5e71ecd21e62928bc090eb1c047a54863812205dc3234859a0062162294c57b0a32175c3338417206a14a443c8875111a22d446588630efe06ec24c50358bae06e40db877f093240ce4658867911a219a7a5c5190bae0e8c7a550319ff2232a817c17b033d3d2e3be814d1e9540b6393875a9e8f3d1c22e502b81ca03ac0104fc18b0a175c7e050298a1a02440cd90278ae611d2812c71f0f4a1d842eb83a30df6230c3be502391621d0a810c15d1f913b2676483faa03f0fe46ef501d8426361a80dc1450339406679983faa02f22d442c47f5908e1fd280ac177202702440cd501184263612467c74b115e23442ef88cf0f11403e395875aa01b0d24805c7210e953c6e2f383e71e3540260658020a00f146429450058872118240ec8a7103a0a82801c8b511453fae1ed8feaa003024428681369fff14343714f1d8bca3c727c4c43d1f113ff62c78091027204dc05480d5008200f42378ffb8ae6066a7fcc88d10f121a646888689fef00d40664f6383f23d8a7fac3bb1fc53fce2a6854b06513fc628c857d029a1bf42e8852a8a77)) (q (ReplayFast.packedGroup 6 0xf448c4524f8d161e2a926c6ed05a142c601a81272161399617782d91a7d356673282ef05b23562732cd6705c638da6bdc4e909da2c72692cd251af60bbc73246978d2e110c26d524b8bb211fc27e8671085212ea82dc7a520b549262c887d4893315ec24c5247962e44565288fa307c24452922c6190ea5490e09f80b10041490602e91f4a47f162c042815b033548f66428d4304fe37e291dc6390c6e2a5a8cdc03f01a9364e10983bb1b2534e61aa833f06ae265a698ca672336289a612c33d15ed307e6128d651a62090460f4c259a7208ec1238c249a7330fc11e8d96984334e4125823f184134e669c8c18a473354c13d8c94a46f354413d8c92a46b002406752339bee352c1378db4a27f195c89f52319bee323413d8d4aa45f001c00b8162a45b00140088162a45708fc6a152298036003406a52279a8a381c13e8df0a44b00e4911c61d041548861538230a43f188410448278dfa209a90ec00b019937766ee8def05b60b6416b8e311a02151c6a948279fe2053443d882705fd486e8c689a6a43307645225217811636fe03f80209a7309146964c7d83fe34b2633cc7d18ce09cc1388c9a98cf356413c8c6698fb36fc69c827f18f948566d48dd704e634fa909c01702d1484674f91cf0199483e90792111aba0bcc66d521185e20bbc684520f9c76340c17d8d54a41b32041388d3ea41718741045209807a05a2903c5d5018a06fa160c62f058148160228020a4070f5481548818b3e2202900c0ff01f200828ffc0ad019d22164428642a3fb010c2a151fb8086011c29e51f98bf6180435951f78bde1aca8fac2370e6218bc3d051f3810e096c01f8138a3e313f48dc4ad98cd219ac56c51ef8d321b8a8f6c59f099147ae2d284c8a3d3074c2e2857309c5479e37691e58c321c528efc0a123be3de28f1c5d90a85478638a861f0a79477e0228160a3bb16cc2da838aa3b7143423a51d98a1a3b427d7c7a50ec21d1c7d78786a3af3c8411b51d58ae6060426e91d3890e0082791c5871e4547460a1802088071ef420151cf807a010429e50698d1610e423d906909a140ae8d4902aa39b309c0c58ce8a397087c159502ba05647268d481d303a2060475c51c79f561e7a8e2c0e701da00828e1c08700f600828e0c03f22e946fe0548108a37b12dc09c51bb9f0e3ec63cd8fb10f3946e634d86e2a36f1dac1e487bd0f35201e0f68643110e201a7a3c4391e8e117442b8861036e12528dac5c3097546ce1e381af071146c60d781d0a35f158c2b98472a35b142423851ab888a03bc26e517f812645fa8d4c1ab02fa073a8d3c2e1064d446e88d8418a34b143409c51a394521e945155051835641428d0c17d1f25467e3a3832f0f0146763d28b44a337075c4df519984fe33ea8cbc643232b01c48c9c7d9112d41c62869070a32306ac2e4518f88f608028c6c1e312d5462e0f1897aa0bb060482e518981e20742294c4f30a51461e1e880f103a54436886874a9f5b17747d651858206074284fc0e3213e071a24cc5cd082e12628c1cc9304e236ea8c0c66d0efd45fe286847095fb1c8438f8afca2fb1bec37c8adea2f745ec8be8dad04f631ea8bec26f04e232128bdcd4318ca09d469b48bb84de09cc6fc47499bfa324c13a8dba8a8f010c296c621041d113628c844d10e221ec322887d0fa622c40c984530e91113e0228ede889b14642a3852d089e064c3f187d310fa22ec226444f889e116443e88af0e9145e62be85851375118e2798462a2ef15fc2bd89b0a2e326f48b88a64a2c309bc6de4f8fa2c245dc7c78e44a2ef0b841728d76a2c336048b08e84a2eb18741075173934e29340ee896aa2e307744bf516f81e607325fec963148a07744d14bf797ee1ddc5fe516d882e401a8b5d0311e59259e37e8966a2d31bec81dc76120761e228b3c71f0e422bea8b2cb430f4a2d1a8b1c3a10cda3a028b0c2dd1c9520c641888daa2bf15f437c85cf217d457621e850108e9456e04a817b0c8d456634e879ea2af0f0c1d382c31f89455634d871a82d71cac89a416582d600240b251538df21d1a8a8c58d08d9453e2858132a29b001c04c514b87961002833c57b20cd4526342878c8f9f02cc010447d8f9e11f2447c0b3111d451e08184e2a28b1d8443a51438cae0a9c13651418ca23ba284fd09f099944fe056826ca27b13f426f50c18df6430289dc6210e2544e61e491378d3a3aaa226c44d0e9144d63df8f64a2670f1420051318d36136a897c3d30d5a1e7a896c57503a944ae10e8ed7065a0b340105129816609b2893c03f041d449610e8258a247087c12b51218c32192c3054851843a097a2f5c5eb10a2106288fc2b10d654476134838aa237214c40351199c26149468046a78d4e1a8430551178c3610c288ac5750f35444e0d680f90399419622485768933149c8328498a223149c7ddcfbb0e85443e3a1910d90fe22e2885c1731f6a1c8c44088d4a21317e438a51078906130a882c6eb0e29440e05480cca2030cfc3a350ff8ed61e8287ec57108e943ee21e84daa1f305ec0d050f79e96231287ac5a5092d43ce04a8198a1e301fc0bc8f0e9e1b158478650ef8a161b92876c591206a4392875c5c5098143a6020861f0865439e21c8f66a1cb16443ad50e3811e0982870c0ef0041437e219861b098103f60ea80f781ee03f401042c180ba) (q (ReplayFast.packedGroup 6 0xcca991cdf31bfa14946794df19bde0fcc6ff43f1a6460fcc1f88df0a64737841f78ddea643015401a809a80ef0f7c3c08fcd21fd01d60ae90da800301d400080768e8b1d142a5874ca63f1e347d4918ea63b05ec86b531b8afa1be42938415235d400e1f2873302f6400a98cc1790102066a98bc12d03314c561ee8ea0a6271c7c1db8f40a6231ccc39682d0a61f174c20b8fd8a2db17348b6530d83d2253a985c99303c2251a7d7c71f1f5d118e2bd8462a6131ee445f529783b64a5a94ac1f7252929d65388a74a4bb092492e4eed8e463bb2983c17d039938b61798e2c9d9b1e9c766500b8b0a402a97fc5e525fd4b0e30f92c29eb31d847ac52218c5e48828cdc0ad2335430e0c190c29137179444d44c5854e13122a3c3110a8d4c161648f80a3d71a0c8f5878aa3a71c7c3c444e189c2137c22291d2a00b0b0c102820320091e76398872d1f0e3dc43ce4fd98df23f6429344898b9202d42444fbf8e663efa461c71f11863cb242fc47b0ba6217a981c31b06261bb4389530182ee06847a58fb8a5ff147420885910e4e15da97ec7bf08114bee72882db1d013d263808f490a554be64698f4d0ef14bde4698f4d1e594bd62f986010ce94bce20786050be6162c29e80a102ba1c52818d0310ef54bc60ca8576a5df483c68982d719c54bb635884e2a5af143496b52eb878a0ffa974d1af0c8d4b9e48081d911cd4b960f18900a5c7036c62b52e186fa172296fc2d725bb36ac1398de8a5b71fd40df52d98296344a71cc7331c714b5e20784110122163c23752d58a0a4b3e209841122614546207841122a1394e2c4853c9c83164428e84110e5638e60bd85769ae70f3c7984d698c164b3449d92cf124a1ebc4a287270bca249428e84111ad216442bb8177135d35a647a81e5120126be4d789009ab7356c6b98d6905ba394a6b9c2d705aa35ca6adcd5b1c720ba472052d391ea4b460eb8900a59f182c966893b127e1e9c79d8944a59b1ec449f5005865a088c1128ef11d7a0e2242cc4ed200a216436a52cb81d2121c26e52c98f724362963d0c90ce619343cc50b98b9e42e42954c218a023aea60fcc21183d4b1610e83d706694b0e29c84329eb31ea47ac478187be42823bdc77b0b361e0294fc6690da1494e059865724a54a6e5ce8bbf052a2dca94cc771255a222c948928fa51e0ffa948cbab170e09bc5ce528f815a4a2e1e28f62a50f003c0665281800a003c068488b97562e1c13e8bbc8ee3222c3b892609117222c94844358082186c21a4bf58d321a4c3054aaf89523b423b8c77111164a644458aaf12de4a3c0ec8a0a8ee3222c2b7855d0ee24a1c10547718ada157430e862125021d5c3b88bf517894a1e021929aa50b29943418a5a96ef03745bb526f800a001c0874aaf8ade157486b4a9f953e2aba445c88b24dd2eb60568f629117222c5e283f9174d222e1f685e50f8615b42ae875911160c34930928691170fb45d685e50f8615742b68759061a0c0c3e2825904c2222c9428367061a2e1c5de827317394a162dd85b9071e19f49458b7b825a1b824d7c1db1211222e1f68bad0bca1f0c2ae856d0eb20c3413080350f8a1b74386870f086a4a14932855d0ad611b41f685e50f8615b43ac830f253e178c5d38bb517722ec45df8b7b16e611540c684c7135d07be0f7888aa583016404b52bf8bee09b295ec12d01994aee799878ca573002c06a52858dae4a1295bc03f24454ad62f7820aa56700fc10552b183b629aa957c1e513252eb69378ba707e22eb41fc8bc507da4a0418692ae83e71b9c0f952af96ce4aac5c3827106ce2e72956cb6725572e1c13d8baaa50315b42f2855d25014aa601c820aa54f28a42f392a2a54b18bc11a52a394d24a860eb89c095432a845d3529f8ade15740ce529d87960ffa94dc19d25334a3c505929783ae26aa94ac5fb045a0082937d26f17552e665d38b8704762e6293dc05904692fde1e183fe97eb2c5493d8b4e97c718bc1184bdf80ba08ba5c8c2c90de52d765cc8bb904862e9a5abc7a9158d2ab63d28ac295432a84126824717212a865ae824916ad2a1602c82328eeb016411747718eea2f8c5f2877117bd1dd65fb87750ee62fd2538c5e30bca29c45428a76953f2aa43d28aa6950b178c2f28a710d0e2a82538c6850d0629c253ac5e30bca2ab453a868b153d28f60268070946f28dc51e83b9150928de1df83bb146d4a4e225850ea517179c945529195164a3c505856f0aba07640eb896f21ae26aa947c5e714a14a2e944928b251b079c4ac528ba512179c4e9528983c2076c4a752878bce4a0c51d52858bca1f12941c1db13c54a063ac87c2a4ff01643178232a4fb1ebc3da8b52a4f717943d692798f662d4a932c5e30bce02a493252778bc6179c93ac055021d49960939264a4e71894321527180ba0ab4087526f87e62e9a936c6290435255e4ab81d7129949ae0968260a4d31b6c35a52678e1e4922443c8871019499602a8106a4c718bc40452619c122e9a716c2eb05de35d2704cbb904922e1a149ce091b760a4c716525f8492354292ec24b1855496e2c685910139496618a853906251f7605982a504d9031e01684190fba031a88fc64b0c5e1b6426a911e88633b4421892578076098292ac4691da1494e155826ca4a3214c3ed4d03a4a2340c17a8d54a4a30b7c16e8cdca313) (ReplayFast.packedGroup 6 0x278c1ad80a31402437450a858f0122066c0a78a191e4628842e7931a829f1d849ea40a3a0423cdc510857922a5014e042819880074faca0881df03b6117416983ed0e7217840e0933b120223f450088fb11fe28ac3908345075e05cca0b8a210a3215f42e786f922be3f643a38145006222bc86d882910fa278c194832700a6084c09d89f1029e4cdc03b87df1e1a000c0518fb8a82f0ebc1a2941707360feaa0bc1db08ba070499d807513c605740b983af068a1c841f68739107e210c4148889065243741098a1513e202447868076a82b3fec286846ea1bb160486e54138a1604e2a08d3eb03b628ac7f5845ca66f06c499b50dfa1be12f2a07c08b281b05640cc52b5807e02b495a826ca81705149898a20a813142c25f4fcd8e660f947e654078e2250162148542a8031c2437953f78ae606829f7c6690ef543d6049813890cb01740824049884e3abc8e791fb00911fc63f887f510ca233487a50e789ce439a9e7cf77279d4e1610e873307ca0cd222ec45d27ed4c4e2e7938488bb11749f345978c7a1d1222ed3eb2626076c22e8597251216042be8a21143228548d6c41f012246b222ec1db08ba28aa2cbc351076e45a222ed3f703b628a422e93ef0df60d440ed8a21140215f41d785970e8d117622e9288a507107c2c38ef900fa11ba22ed31303b6077c50c845d0a164fbc37d83511402263c1d785970e8e1604a004597872e3b2222ec35108ba1bec1f687390f92165a22ed2892626076c50c93ef27d6162c1cb86fb06a2076c2f08a01144a1c841d7817308ba3b249e98fa1250628540479403883e11c222ec5d906a2139427f8509143a117450a45978e2e39ba22ec5810c6e10e422e910d118e16842cb9342a7df0d4439c93eea803285420f809108e14ffe2c5931ca7fb3bc42e453fb8c1619bc24082690cb94f6e054813891533c749ed87c88da71b4c45484cca7f3099c1c744d389a615da783c53d1e0e3de2989d31327ef076c4fc459b8cda030c2cd93d4a7eb174c3bf85a509254ef645288c8a6274f9c2e986fb072e4c4c9de81db14554fce28686e4a77b4f9c1cb86fb06a21ce40ed93ef14020ebc9de53f19d921d1a9f7c1db07da0f6c399807713e20ecc6f053eda06a01da22ec6370b02222422e85531f41216e279885aa7d7076c9f4c1df131d4f9e0ed8a28a7cb1b5c87f53d386aa4f4a42dc5cd082e18dc42d4ccf872e4d02089cc951876044c66753e38f8639829f0c09522b94f7e888917d15c94f761ad83451501206640c88cca7b71f0c36d93d98e660f6c87f485b8b02216a9ebc0951d654f562e9839b23014446169917d0dfa2d127c4c57d222121de34f84de90b7149c43b864510b622c47c453d38c721d129e8cebd0b9144de1db905aa18b0f7c89b4ef988223be280bc21d1ebd1d361b682b488bb222480b874d218a11729e7c73307ca1e829e6c73307ca45629e5c21d04ad153e2a78882a7931ccc3cc53c782963d223a3c721068a1d1a9e2c3b7075e2bea9e1c31b0c324c0a9e0c6f90ef94efe39887a09f9b1e6c7e687a0a77b19b47ee53bb9d360e329dcc4470c694ede3998076a31f13a4071918ea76b18dc57f85030b0e10f49d9c09308e94d7e34d935ea76317d43038714a75f00fc9b151098bda44229d6ce5505ea35aa681cd031ac238cc1718d0ca75717cc3028714a75308dc221862f09c54e9e317825ea74b3c8411a53a38bf6181439b933ca5db17ec208860108264bb29d0c34915954e7e19f8af8a17f15f485f539d95f60ee4563539b82f60cd29ccc2a304b14e5e02a8104a34b02448d250d1808e434292bc6391c4910be2178ed124ad4e5636c8798a727010c10653918126097a9c7c04322e94e361e182d097f308bc11880611e4129d653a8bf8a24701ec891538b877e0ef45594c41982e31029c4c40907fe0f243e0538788120ffc1e787c0a70b15f47e153838c3a08329c0ccd7038a3a1a9bfc5610ac60cc29bec5ef0bfe1c529bdc055012d4dde3b09376a6f317bc2ff8712982f06340c88c16a6c34d844d1835513353566114833499c335646888ce105ae341a9bbd2f920b54dd62ae85c8a6e7087415953718dda4d2a9b7c6190c36150a620cc411a21311668a818b18894db62be8581164111062208474a2731ef489c536987424da49b350e181d243829b5c7bd080d4da60ff88c7104a0bfa9b3c66d07421dea9b2c1ff1a854d8e310820ca2d31c7c8b4536186ae0d7c53d535f8a0a137a2cac6190e250af61a58721111220b42ca83270dea0af418b535d888a138a9adc3c91d554d664608f611f69431e8638260a6af10fc31a53558f7a3c72863d0c7013141b637c866d20d94d4e1e490a0a6a319b40618496a69f1ef41e48400a69b0f543e051018e4244029a5c6210e294d2626f84e3087a145a62ac5e50ed631541c5534783ea0c4a9a2c5610ac64b129a1c3970df61df27eec3fb1fba1dea8c7c687231d43d63bf859b8b3643d29a0c6fb0cce1dea7afc3d71ebd4cfe6a688bb1b6d4cf6208851d0aed411e2c58155208d4cee94489d2a673389436e8e1ea66f0b1c99753358ab615a40cd53339aa24cc671482731b753316649852518b5131e6f28cc5098e37aa997c17502854cb66f98d4704fa383a995c55b0ad2067281ac56120694ca694a823480cb05e40325327a3820982992c1fb03ee)))) (q (q (ReplayFast.packedGroup 6 0x8a47af534783f64d1aa0cc0f527df13fc9f6c47f09bd1c6e27e924b08221c6a89ec47f2279492e28d85e308fe13f434b924a9fa3178c7e853d1885614f29e3c22104b10aee11582baa76b190c20c93419096225299bc47f09f643ea987c3df1f61492e92593d09f3f182c75e8f9ea5871ccc1e7879ea26311fc27e9130a47706cc2e451ada38a04ba7ddcfbb0a553c467888fbca2ab21ec3fa90ce9f3b15a40bc8f9ca21f110c2bb50cf873e481a3a5c63d06aa1d2a1c3c387038d423e778908f0041403631c900ca10f05d40a9819aa0db1a0c5034f5187ae3d422d0c1490a55007605e85a08017002c00e81608f3b3a7c06a479b8f3a1e6a82ac47f2355410e0a0804302d10d761a2835d134d3f0e033825e9f4f01149614f898ac2433a41ec2ab0dc1203641e880c9ccf14f482a8f78919f1c7c46748b38086081a439c153266d01262c7815b00911d0e1668168866f07ec0fb83368b4304bc09c80d909ca132a229c1fb03f20e12217c0f50d3e22620a7c14f162a053c2f0842f0b42146437c857d11664f1c7c48b110e862ba40b9872108a613fc2848b0715fe10e431b910e88a715f437c85cf08a62bfc31b8e6688a715f437c85cf08a51d0e0a78f8916221ce43e493c70b421784439874315a121ce0a6887320d91d0e459814f1f122c442d086f9278e263457f86370afa3e9c45887430e3e3fac58b4f89885e22cc2d0857d0b9e14640a7850b20863e248438ae90e424554457887121ba3f0c545918f828a436a8aac1730bc23d8443e8fb5086e10e48aa8b16a10f053c21785a1278e410c7c4850b034e22cc37c85cf210e2b440a68ff1074621ec32287f5116206fc2cb80bd22a62a2a843c14f0b424f1c8218f89116615f437c8fa71162234c7f582c3162e1c7c82d874307560efc31e832d156a08745454fa78c8a3d347f58b170ec23e9a821c42f0a1622cc2d0857d0df2173c0a785e10122163c8218ae902e61c848435043931a22ca733c743116219147a686691f8606e43bd45a1829e22cc586842f029e16848d693c70bae410c57f85811cce2b445748b110df60e8c19f87210cd2467a733c7390f924fbc0a7807528322c4491d8e66a0db3c7458b45a1885e053c2f0850b208646b49e385d715fe16048368ad115d21bec1d1833f204a05cc3909101162e22bc4588f4d0efa168443e8437087245568aa8b06a0db053c821873927de01d40ae8a8b15d25064a0f8721115e20a47b08fe31f6a2ad49f68b16a087162c0a7902102f64c7491f93c715a22a2c1d183a9040e4d927c4c14f15fd31468d58ef090b74f4c4588f4d268115161aa902488bf10e4273845e885f4fbc0a787390bc215144d593c716062c342eb86f90afa10bc588885b15fe02442c78fbd033215d40a288731f862c5c438807710d22ad48c79043160d26360bd8fbc885f15140a78b0d0afa1be49e385d716064fbc4d585e1131a2ba40b98721085e1434229c0910b1e421a217c721161a15f437c851916062bfc20b930f0a4e3e2419f834910e22b44545887d21b6023c2298261085e0c44628498d829e4fbc4d5817b131a3ef457f498d8afa1be49e385d7034e053c9f789ab0e72105c293887b0c8a3d143fa88b1118e2634568814d10ea0e8c2cb81bf0ec22a2c05e8b17011e22a409c498d9fd641b458b48b3a7de053c94b898c8a8b4fbc0a787390a8a26ac9e38b0315a2162c1d186fb11661f2458893411182231c4348f6111124f4c545931d15d20cfc7da91010e8a2c5c2a493b5160e13a423d918f09922ad433f931987be3aaa459c14f0a8a2b4437d93ef13562c0c4598ae9263222c47a69366a8470ad4a0bc2b926d3017411a53198df644042c0942291671bec9e383a30bae053c9f789ab0b16146c39c817b263a2a2c45988af116221a47a68f2d0efa2c5c2d285e50e660f6c03b857721fe2ad421b867f0d362c1c07184ce91670d5437d859715fe22cc0a293689e1b411c0104545a7de053c39c94170f924f1c94b807520422c0c588941915162ba433386390e42151445788b710523d844528fe31f6a2ad458b83df1d5619fc35686cd09d22c1a2a2d3c7252e05740a78b03282e2c449f79021283201d45458ae9266e18e43338923124a162c2eb81a70e721f242f090dd201a1d1457f85450dea024498c85411e1a3fec21284270042509458b87611f6a234c441847b160e140c9655425a58e3a4aa0bd3ef029e1ce49e3929700ea40840ae941915162ba43909337282e22bc86e9423a8422bfaa0bcae91516248c49288291ec23ed458b94171fc705cc1dc8fe2a84314347fe541fa1ba22cc57f541d8c361864050541b8df64402a0cc9ab15d201d41a48a8aa82f2ad403b869d07be1cc478680791f7208d413382b48da713b421c80e30d0e1b4aa08c03d02c5502e30d8674a7df075c9e3510d8b0a0d2c390910ca76715c42b093b2a7cf019c09c53c7829e282a79ac4ff1e694c6e2fb8674a2bf05cc0e35153811e04e22cbc3550b2d3cf682d8f3d26253a063348e809e93173c7a45137879e101a7ecc6030ce923fe64182791b5523ee1d093ee8fbf173c9e3474783fe358222ec509083e12f21d7c3ab07220ffa193c0550041053e00193e6814715f48a94003a512000c89b88d30c8a077c0ed845d131e028c0ae940a814744dc46a888911a63d34322871f21b6) (ReplayFast.packedGroup 6 0x5416047819ea50705d47b7445daa0a17142da85091e461174024813f29060324941815eaa0b17142da85090846032c25e55038b1a11d2405c621101554060fd81f7065953fe3d38aa8a8e3183ca384887835e1dac1f0838a8c83086c4438640a9fb1eb438f878ca77f08c45f193bea8830fa408187a10b86171c271857303a93ede37e90be9103173c37c8fb68ffb1ff443687fb0bc210e40718881099d1bc6a208e9b0de21722a7dc0950c8d53e60ba81531edd0aa607b82a9235153de130825f0406087c8474a6185ae3922521ca61148529b60fd81f9071d29260bb81cc948f29845234a4394862922531cc8f023e30da530ca6314da1c045304a638df61bf453154f5823204546024a438df2290a71cc5e51c7153ce0bc805aa9e309e469b53798bda4c6a4b3d37920e925964b2896712f553be0fb81f9056d303e607811f18ad3e760ba8f9c92cf1be44b34f5d87b23d7245dcd43117636b2a76c57b217153ae0d681cca8df091c1208d2ea75b12c4069489da8de22749d64d5585ee3552a74c2e11c7538ce71982db05e2355a719cd6105ca38caa73ca3f03ae2682a72c9f103b228faa71c3c31d351a4634890faa9c31cac19854df82f60cc2a1cc5d7074a50e2a6ec3a717ed536e7b49049006e05a2a6cc5ed0e321d6284fc439213d535e1e883fea9330f341ff4da5a932074a5f4cbe917f23692a6acdef07fa3782a69cf1b0b8e430aa68c553099d533e839860aa92f525ca3a4f5b8e563d6aa66c0630465532e0bc80810c8d5326161838ea98f41d43ac54c58ce2182aa61c7610f4e1e1aa60c183039d17ae20585eaa6770f14136479f8e4e1e7a946d36f0a863de425b858721754a265888b170f4e2c52721ceb7046a01842bb4d75924a24fc3d9893a9abb2b1456187b31569342682b83ea85f3033405581cc80071ecc00142f585ea4a2450581d912dd0bd617a928d14a10bd699d89cc85bf003c003809a85bb0b7c17a8e4305ee0b7468442dfa9820b7c6ba82e71aad0b7e16f82f91ab9530666d8cdf05c2338a721c2f51a0a0b9468f42f585f60bd41718e42a97f299c53487a514d552f64e189c10f4a26faa5dc9850f4a260a30ac00f000e025a0f6c61505f600bc0f654b9800e082aa5bc61103d952d62e381d4a3d71ea4a21518587a24612425c0f30a0a212a848cf6110d21a0c84881c523d53be602a91be88df05e407581cc809302442c785d9083e3c8c284804908de055477c80c920f552ce4a381e71355342e68582ef05c638f2685cd1505ae342a985c23d1b1d39de98589aa9a43348473b8ce505be357a73bc2f505ba342a690cd771a420b8c7224c4f989e116473b54b1887e11caa57c3091d35145e2c68516a95b1eb43db8b4ca5b74b6c43d54a3a9462be242dc7b110b552ae0ac91c4a95307d40fb8256a94f17542eb8b32a94b2a845fc485b8df6216aa51c7b115e95286130825900b208daa4fc3e1035e4284755857524a60752928c60f08b200049288418a93b1e943d88b4ca9370f549b55497a92e073aa4cc591292f06840ce8055006e490aa4ac21314f5521e290851b02d14e4e2ed85c8a48338943628e1ca47b436c0478ee304c1212e0bb8f4b039a04dc0d58fb890170c449c941ef8c1e07bc402c4191096202a20dc617100a212c20d81eca3eb48f4a43512d891244b2802d1f5248206040ea453f8b1614fa111c3c31caa0b0c1c2832d06260c54112822302be1c44384826b0c1539561e190049c7739546ae8e4305d238ea72ad4951aea0b5c72a549585aa0b746b552c58e564b12a49c0f11fa942464348f61212147862c585d923c23deaa48c2130541523e328864d071552360078232a91716443ab54898e32394c38a4cdd99ba0b9c6b5523da912323c13d923ca91309f413f8c84a90f353463282812479521679090649d7713ec75d4d2b9a5639bc1778d80a90704fc0b054818a36147c38c547f876a4522a3ec17720ad3f8e39083491fc551ee39987a0a12313341008553212151e62b981cca8ef1a7ca0c547582ee074aa39c76b0f31106e0a5841aa8e3116420c546f9a1a344c17b8cdc9fcb3f940d59300a6bb152c7a0465b8cb609b2894c651225144ee89d8316820304049ae532582f61cac99253cf9f0e4f3a751c70b0b123a8a986c1e526194ece28693b2a1ab1cbc86a516d8af645b2990c12726414c1e0d59306a2570f5c895444d8b061132802c1f52009484628d92109bbb0b4c6ee506989ce41a28eac17d23a9442e2ef910a9eaf114c7ab546da81612f2a35c6e309521b7aa34c30728cf1bb438c50978abe425a40ec81d0ff9519601d84330c3e1d62a31c43f08d91aae35584e2a8c30f7c87f545f8cfe5062a2ec6210e31516e1d09438a8b31ca43ad54578e0223eaa2ac4e5097d514e021820ea8a3088412f544f8ca219d2a26c6190e3150162969405041d512e75e87290eb15126209840f0985511e3bc82ed0efd511633483a128871d843bf54418a42147c1684fef8a123fba8f5c78d0aa647aaa1fc7610f1550f613380ba914f0d1c453535d88fe4d72a1dc4ff026550e6334877ea86f16247bd5435a38a04caa19c3bf249d50c600a801b0822041426e542f8f7e1002a16c573066950ae01f91fea8530efc82d5427890602eaa12c2751b7944ee89d8312a83f130c25f847f0a294e5636e93949ebf)) (q (ReplayFast.packedGroup 6 0xd2c2268193215224a2747c901207623d474781e512493a3e083903b12121ce48fc4d299d3234a4747503baaba24247d281770bce041c39c8925128a1eb47a18fe7123e4e8c1d583450af2162c499903b127d557679589088a7b0284188853ca5cb0c141838542a3f33e4c2b183c72b3a42be207800d003e05849d585409d2b0e9c72ec3c707fd366e34583b50f1934a62928d2899830f840d790af00ed26be4d78f7c97e342944d7c5751f45224e1e2959c865f1be43d9871f065e224a470c39d1e9d01a603488e091d71a0c3d7878c91bb173c4d741079276041c4a28f3b11d62492083c8dd12124b4c480893f0ec223ac4928783127624bc30085fb19821e8c3df89370d5e1a0c083891f2b462dde4698f4d2871041e46e8909127624bc00d801517e239040838b7711cd330649d840f1b3624ccac3893f11d624943c188dd121224ec4978601003617ec00a8e5d2b4a245c08786b901c61a2cad78605003e17ec00a891f05a2330272ec783125e180430286090bf617cc49b86af25ea35a434186691d29366e47589251276148caae9582935f0e5cac748eb935e237672e8d9b11ba565c0f388ea91bb565c46e81e511bd39764928d9b1f4a23d497288e69b3724ec49786010bf6366c49281af1f4a0f1c79d8f6b231223d44a2891f122e1ae434583bb1cba0ffc19e83a71235366e497893b23f21e0c30085fb002a3d0c81f891f122e1ae411b868b1202079447a95791b36244a8fcc94523f224ea6cdc3410426366a8fcd03f23f156be3df95ad8786101aad5c249183156a639387b928e5569e2c684728f031c9c3dc8780ab4b1efcaad55a38d061c8c3c35589881e003400f85890bb20284ac495a18bb2394aacfc7270f0156761d383fea3f31c9cacd91f91ef947ae1ce91eaab371c9c3dc90a4ab33146421c868b216d565e00d801528fa559c08452cd85a20e3a2a7c93f259a177484c854f11a624ac7a6920f0efa562e37c8932a96b0d2431e8d96865f0cbc051510d82e24432977c73f07f523aeac588e880d301a4475520f8bb24bca811c51d0822162c71c490f8efa3d34811406b87ce3c6c0c194b480d301ac034890e99bb0ac40844cc1846e3302669d2ef241e0b6c1728cdc99a34b4c4844cc199a2334c1908cc0ab2b4b9c4845279a4f235126aace3b2b26355471955939c760bb471955918f7e43925f8c59102f6390498e8fbd122624a431d8bf0a6174c2c6b682411b1d560e00686050be61c64ac18fed1edd563e3808f4eab1b0d041fd52ff82ee4bfaac5c1e911bd56263878160a67b1624395933cab0f1c3cab755858b1614f2ab7c58b2add4bbe90792ef05b20b8c6b554698b7e16e42bb5279990e09c46d74c7f8ca21f7255ec0dd157931a66348c7f04e6328a39ec73d16a145a60ff8d408e7b49e458b473ba2d21cec39e8de6a2d3388c3a08deca04f010c18582068c8f191c2c790269f8f1884a34447d8086082a21dc439087611f243ec7a522d115660ae8fc6803b177427384390a32173420b885d10fa1564430885510da0072ac1c01f02d156063d2903aaaff06dc4f5557daafa34340c88c14aafb06340c58c3caaf707e40fb80f107a20acaabcc1772a5955dea07957590e60082873c8d710da439aa64c23b1bcd2c167ea81af27b21dac582925329920ea2ab9c5c509751cbe39782cf066155c63df904aaadf05742a0556da9b655ae16694e0a8eb0fa40789474aa2b0574a8a5569812a3a9a2a7c7610e3e13a423d90990d0642d42a788d2aacf05dc98a4f838e461e3222fc03d1f06058a00ec45f00ce0072ab2c7612ac71c8c1dd9068aac347ec296548583ee07d412c4edd9dba52128c8c5212321557e39585768347068c1c7555d874e1022aadc3c5080d55662e79542a95f1bb4a57555782f20682aaac30d243d554e394872522431b9489086e2914f05c4453555187a2101aaa7c3c7080d3d4e7a982b8aa9b179c1e381af0b920e2c05c826ca40b02447de94cb033205d49025471805251c2aa5c5890eb55526285867aaa8f08dc12f5545800a001c09c812f09aa043aaa1c57b0a55308ea378c22aa830f249b5553f9b0e331c1478dacaa7b0abc5f1524b8bb2492aa9dc50521c213828c9c1d912f517a6922867a80e3013422c8071232617a2a9cc36906d63c0a31fc60f08aa1b1420c93410c7d3bde01f952f0616034c06684af002e05a40b088978b16028244ac0311ded1f662ec91fc83e704ec0f9407390a61f6c039441b912a225c20d87d900e519063138640aa6f00ec88b55358e4a0b4250dc5ff0e3125de9be867a92a3254405f80c3143525464bb80c512a154ce9a085e8aa6317fc33d45339dc60c34a978719291214cc8fd552f861a14b2a96c08f1d4d54ae7318540aa53163480755278f46101aa8dd51b22d954963df8406a3fb011c8fe552383c6268a855d0c30b8e42aaa90d05d0aed12563998334803b10e423d801d0929547e047812e899b10e427784cca0c71a2c831535188f64d42a68c5a529a154763938752a0771be438f903aa303175c1d29180aa3721c443490e69f531c9c8504f679f523d9aa8cc0f12056473c757812ea06740cc3bf45a18ba21682a8bc727214954563879436aa270f740e9551189de41e2a87c5c7039954360af8f78aa1716447f2419f8116067aa84c0390331541e382870b1eed) (q (ReplayFast.packedGroup 6 0x48d23e5c5f90f9528de3b092f723a528d65398a3b077e2aaa4edca37147525764ae89db03b228d2537caa715521ec45524a3793c607644af4a33946e28cc53756338bb2162405056319bce091c6a54da582ee3694826562f867e4092883c5d9220d1e6e3b5879aac5b023c12f438789b6137433f80d9070e134227bc4f70cce125a91dc20304c1485e90b81989cef1dac1c74dc19a9a36dc1388c8e9b033b741994c9d993a357c1388dc092af0b5c16d8d8083bb39dc4ab923b03ba294291dce7703d2255a4eec26d0cb648ea4d4c9dd06b6280a4c3c99d130e26a269dcc6904f209fc69d562b937e079451356299d3e3c5ab13cc5504d926a61ac8341135144b62b3912cac47588cb138ddb05ae3542b13c2f105b634fab12cc8105b6324ab11cded1a820b946e75621869a0fea4abce7712ae077c4ac561f8556015426a812b150702cc084499d950626644c3899c95072a0c53e834b151d2a0e1a18987150558762f285e30d69586e16586f2ac332ad456087b51589585e2ec8fd0ac2b16242bb51bb820e1acc8dd86aea067187477144978b4e16a48198496ac271c447bc5611854a04ba8e3c7670ed23ddc8e3560f83ae293297dd2fb1c7d5816b028992ac1b075c532560b8f622b82b04c7670ed23dc48e35603ac062912851c0052145581e0eb960583b2251ab01c1d7134558060f18958abff4c9448e55fd9ada0b646af55fb83b2258a841c007210541060bb846f208157e6103917aabef1eec20355f583ba253a689c35702961bf468955f383ae29a2af8c6211f0d57be0ed8a66abdb000c4e955eb9f72066aaf4c3ed125d0a6e6c3829b1bf5579e0ed8a68abcb187412d546da8da19e2122cc2d048a37da754c34d1d51578e80c90d2abc30f5c7ad40fd87ba03f253bc5670ad20cc2519ca77077a28ca5f9c37707fd2fb6328867a96ff2dfc5f9852517d9577e8a08b9aabbb0db4198451d83f2147c28e86510c3a182aaedc5ed255157663259074abaf0ab45ef55d58c5e0abc11b55d384aa2a12ae8c039041d573e35d8678ab9b15a42ad81a0ab97146c2b2855b08e611d425590d08c87184411f86270c851cf639e8e3b162507be22c81eeab93192c35955c78126034aae2c12d2759570e01b81a0852f00f4a43421780a20a5c10b4327806a147429080a9064d4dd62ad9374ab835704ae18c7b04ee3212ae1c28104f236b2ae0cc8f1b6e09d46fc48ff91fe37a285cc57f217156fe30c9480ab7b17b42f786b08e7b1ce439e55bb802a006c082473d8e7a38ec3d28b149c771cf43d687a9169d38ce05981049c5b2c5437c8b12913b2274add8e2d19be0bc468f4d559aaa38cc71d54e982f60cca6aad4e91aa956ee44e8e2d05d20bb467152e186fe4b82a59d30d135625bc0f18a0aa61b4c34a59898e998b331464455b9990635041388daa8d7f1afc71086c71c4d1afe35f86c31c3d56de7b0908aa8ff2b840ff8aa499bb02a409484d500ba3372987c76b261d07be01481eea4a300a492852d3824a4b4a97ac5d325e947ae2eb91ea892b05ec24a46918f5e51fa0f9c2e703e516862bf85a0890b121434848958c262252845c7a5211550c62099430a5db4bb4083465b8172196a751c5d91d454b3e9678106a5ab4b5408355b5854a20242fb87dc857b05c415e471b8bb21c6a7ddc57d1f7550162ec94048e9716043a550c18b0a4302667c7b1199d31560d98c54a6ef1e949bb5329a65208ba9a1c7b32685419e2e69066a86350c408351db8126476a7a8c7351ea156ce185804302c156c639490e4aa9717b42fc87292a961c62acbc7bf0dc9563e1158334ab1705dc91f902aab0700d488150d58eda4352aaecce904e2316a95ec035015a4af2a91d5552a55498e1589262a9930dbc75a54c79306078c514544192fe26f40f18a24a7d3258ca9189f8a7a3531c3e051198bb24f4235bd1191c61090612086b71b0a09061208c2b048a379a120c243048230d26c5cd8b27d235041218d4a9b1734b46c282491b154fa611f94c8a757179c2e48569039d4e8e32880d6943717bc50d535183f2001c00d80b323914bd62759350a5cf00e462052d78b1e02340cd52d3823e322a957c72b0f8142a64af899b03c6278a62bcc7319220a6c62b4e8f9b1a389c14d8cca94c3297c53486f914cd24be497929727d2282a497c9d3255e2942494c3c701e646c2489c6ad2881153e2c890cc889b05a401081791189041e2268901020e076c4924107889a24040d381070e7224bc85492d314c24b9c747893f128a246c2eb871f0ec21bec1d1854f0efa24dc46088cb118e4b5c7b08ff9111224a47da8ff10b021d2c48f893327fe244a973c44d25ce4bd408390a9074e29842268901034e24bc1ff83ab078a35fc96b81730e42251448b892901c61a2c2c087fd038d4bd608387392152247c979c3a7001a1804302801b0be60f0c8ab82c325e60e1438983150416405c1364d7f8e720e9c9c44a6187922984ace891a94c347e43de893725ea24fc1e481070e720b4c37d93ab05a600342f983ff041e4ccc334836d1cd229846bf52d3820e1e8c81d91f98792101a854d2d3089940ee49f87a512893a66ac5893e9d1f4b9c22647d3829e0bd2226c901207623d44848107125e177449f8e8f1266052437c8fc110f61f4c0f289250b0a103c2088f431f26247c2b1816d0e42) (ReplayFast.packedGroup 6 0x7648d3897b2d97197c8775359968a2b7c1d185d71f4a297c39c93df0e2e5b2c579833f2dae2afc1dc8e5f07922d1c9ac8f2cadaf0f1489c8e5f077a2d1ab65c3a30bae3e9452f9355168e1c7c79688c1118e3d844449429157e07644bd898d16421d2cb6b4f1b968a3e9452f81a7126624c41d3887311264d3ca6e9663168e2bcc869817311b207643ff897b038e142c78d556d9442347c5a08fa514be2d14ab68abf2d962d0c79d8b470ec22ddc76656cbaada288468f96cb15be2d145a08fa514be4f7cb6f9545a7be2d145a083c3157e288456f8fa514be23ec46088c71ec2222476681d927a62d1c4bd8aa327b23cc486d808f059a05a49049544aadb28845a285d71a3e5b2c56f8b411f4a297c1e296d916863cecab68b4715e65b8633491a6adb35b2c56f8b4516823e9452f93df2db25b7e5798721067e0e8c2eb8669233e4db40ec897b2dbb14240488646adb33e9452f88fb118e22240ec93d312f65b5e551934526395b2e5a08fa514be2d14a6e8af31afe2d0c79d8b472d8b1d845bb8fb4aaf72d1c79d8b429a3f28844dd8d1f168a5b2c7a183c715e6526c5a38e9502ca2b7c0a3908d16861efcb628d2312f60eecabd4d1f937628845a096cb1e860f1c57996d902ca2b7c0a396db1a3e3cec5a38b450746345c1dd96d6adb726ec7a18af315be0cf40d78391168a175c334917916863cec5a3876128b623047b08eed2b462afc8c28b36a2f345e439093df233d5b6674a96caa77b13c434193bcadaf078c55f903f12f55b563628df69a3f2d145108adf0746347aabdcabf078e55ea9ded439277a4a7ab69c3cb29c15b463e08408ad9f076452f4d1f968628844dd81650e2e4f7c56f81471a3d5b3635d87c0ad9726ecb368a20ad8b26ec0f18a209e370364b62433787ce05dc39983371e36074c0798106a187179c9928e412a153c6e1f3902b218602142e390490f923c6ab64d1a901ee074ab63c5b30b8612f2b62c135026e03247dc56c3806a0262abdc50b28ee041cabd902b01e22662b04c3e72c123c6aab6c17b2ad95b063428e2ead7f0f3cafb543d8192120c0d980e72879531633794c4ad7b09cc71556bb8a0e0254a8156b989a215542d284cead6f18843ac56b586220982b59d239175a4582b58c4e3020d1d0e0218742ad5f0f0c7adc17b1eb655b2b56c5070dc103ee08082b901f60082b55c3a725f95aa6aa987548e8f0cec3a356a78d16422ab52c7270f415a8e078914f2013032480456a18aea158c3ac569f8ae6074a896c76b22595a7605f8c8ea25b06bc2f383e1214a44b4755569b812a0982b4ccf3311d5511e0ad8052a16747ec85951a78ec21c8c0b983bd1eaa234c46a8f4d105a1de43bf9447234d42d61df80e320c5167e85a859f216d5a5e0ad844ca707362c120803927055a562a1859294fb28ac3d48a28933304dc01a8134932f599c8e18136869f26641a78339132d266653e833d1331373e8d5847f2d15370e6788ded1a770b9c6e74c699a76370c63482711acd51e6079850509be22642e29478ad1359849045237acd208f4b444e6f8b6a0e32725d2371bf938f66d98d4904de37d26afc0ad1e2d255e4ab8e3d1abe0bc4725495792ae35b41728e6ea41b48346d45691a6665a4490a4d2ba42a591c16c8d2aad270b64b23569185b6591ab47c1d713c5009e0139196ad1b09bc6d8568b800a003c06a5197809e189c8cb5689985a09bc61356878abe158431a4071805201c2b33c4132ccd5a166da8c8d04ea37dab41cdf3191209d46d856819aa630ec1238deea2c337fc8b08d52acff104420984db020d4cfe45d933f1a9a09dc69b533f917609f499f567d9bbe320c1408de8acf710e452b4eeb858e3baab3bc4110826041c2829676acf302b4b2f567789b6494c34f865b09b959d60598134ace7466c09756718dbe131412c566f815a4ceab36c1d714bd59ae6ef8dab04de3502b34cd8704de360ab33c4112cae041a91cd2391bfd599634f810717e9598e55f83bf168d4ae600c92b897572eac5b38275173959668e0965922e9598600b800901a934ae6748d2b19b1597e01a80d4acbb580c4fc565b94be075c4dd5659807204baa73d4e713e1595e28284dcacab270c978ca6b03ae28aa8aac14d22aa3fc20cbc197290e4bc2b29c011000a05a2b28c03922e9593e0eb89c2ac9b078c4c252db829a174496d8ff0ac97010c632564981ee4722b23d2dd1a81591601e803f19a557f6103902700a5140e2818ffc85f300d4ac182f8a9e300e429687549d0f33bc67f82db19e1396e01c8255040d391e62d827919f537068ba88fe9b5f55840504d0b9c8e396c16d8e8698f7354c6de8271192931966e08c6504fe53c2632cc6504e631ea5e4cdaf1a892e8e5e48ba316c5339668595fd19c92e8e5d382d717452f265d38b8705ae09fc5e44e659e42362a171ce652c8a33c41718dceac8b0bbc16b8cee9ccb35047328cd8ac87005c00480cc9b5f381c1398daea427001c9095641806e0582b1dc2ef16c534ae131963a85f70bec6784d159a56345417882f319c9345668a82fb1ad958fe3109126ac7b00e41034f998b223e62b1dd2dd05de58e6674827319f542062f690808d531aa43989460892b0f3c24a56378e4e3d92855c73303060cd4855926303a558d60ae8198a5ef1d9c37487a0a46b3c8454251d3802e))))) (q (q (q (ReplayFast.packedGroup 6 0x55ee0f38960aae31caca6f556d828a3dbaaa2c1e51379544e81f930ca7df05dc07881cd1e9606ac7dc819b24124fbaa66c17900f20682a60c3ed261a52e681f892e866f0cdca795495868237aa95dc17b2bc12dde2bb8f2129990afe12e92bb057e0fb43e2904a857f097415f8b772923079c4c14b77a4fa079c4c2897f16ee25aaa3ac96311ba25aa95dc3ed057e4c32861d2bb07f536060bb85910e56430c7b494db10c614840a08d8087c70f8ca6042bf84ba076ca3a82bf1e8605ec7b48fbd028a17441f687c524fa29a45358a571f320e742bd86f528193fb679996209b4f3cccac649418f520e742e8870126ba451215fd47503b60fb43e2927d057e579c5a58b5315f2559ca3e9579158a03cc5ef8aa90d0a1ad41098da6857f0afc4a0956728fa03cc08386b51fda5b0457a893511ba542c5704fed9566245446e950b156125061ce85910ba229347ac88e10762236c37a88451fda0684ac6808f14750afe1ce85d115f625045358b4d12862514ab3950b158e0afc573547587da51d47a1892e933f0ed41d8899ea8eb079493e89a7138627044de8b7796ee3d62a06d16b0a5549f693e8b4b0f522d329f7c1771e9607340d58fb9025d4f6e57193498e022d3a12ec25d2bde3cac9a453598bda52820cfc159033d4d2612e962a9f7f060c7df52ffa97209b2541c055150549161f492452352041cb24524587d2244c08192449eff331c7bf8dac85370a6c66352c787d20ae293fd0a507c249162ba81d285fb0f840d7838e84bb0bf4984825ca3db076c482519381be52428c5c49f095e1722832c01102ea419231fc6250c7d40364d18339134d3dde4cd8341134d390e3dc8727214a24ba6cbc5f92019249e35681071eed22fe7c390d88ccf0fb417a4665848e350a330c341067229ea17ec2fd04ba0fb479582f485fb0bf412e8f2b0bd7076c53243378b820732180c5b503990bf617e88bf04b90bf6180825d0f460cdc17e42bf829a0afa1f2d49515950bf680185910e4e174479581db2bce291451f8903029a0afc526817b07b64f64824931d24fe0cd215fc701075a0ce41fd8fdd107e210433386650cc220a4411864505fa0bfc29595590a5e0afc0198ff3042a17aa19bc30104ba0cdc1f2825d0602390a19bc59107da55e497f83371fca218c0fb8915123a24444938341042618ec6cb4e4383b63cac51f8feb149a0eb453487a31e161bd43348fdd068228ec04796b521b50f961ce95e6860309742918e4307ca3cc47b4814129b60c041f84e4383b651d452695e70e4e17941f6852307be51843549193148a053419c87010b222e946f68cf1231628ec721880b1b15464ea3a872728c21a8c3548909120a16447d0518b811e097c87182a71f8e0ea41c2425d84ba45a61f694b2a01b17fc3594d8981e64fba12ed5e90e4e1794291876b07c23df481f825d035e3a840e88569201909760f2912f134e26841d683e111e223d481580cb04ba06dc643425d83ca23c41f088f5205606bc89789a713420eb43b5900522d23624101808704b945a6291816513460ce46874d89934236244cd4f3581e63cd2897c3e703063a82886c62f066940362ed8488a0070e541ce8ae49f433dd43ac4f1b94d21ed45324d2395ea1ed457c40ffa22603fc01044cd81be133268bc2131fe6403259bc1772a252c861f091b08bbb1774390834b0c6e13b47d08439115e443443491ec90b7108458681e5137510865108d171f4a44bc68b893112662d1442d8421165a400c5798d231e761efcad28b47157e1d84a108b212ac62cdc2828f1aa2cb0cec8b44d23968a3e9452f81a71a462d0c9ac954122c9400e5a28fa514be069c691957126aa2d0c8b293589a473e9452f83a729ba5aac975954115e62d0c55f9663168e05cc82d88d511b220b43ff8fe3038e2a8c06c80e3011e2cdc282813690b72d146918d1710b63cec8018fa51682297c5a396c515e52dde3b08b76a007216cb578d169aff4f6c09b485b90b610846bf8717165a2d045a28b4315e62b7c8be8667067e19e47344d7f9afe2d0a42dc85b0f8256b242dcd1708422cb47f58d2316822d145a18adf0746216c55190032a8945968b28b449b4b39046d25179810a5032897d6cf12f544b6393912ea19749149634d17944226ecb3683c72a4e345a691cb4516821ec43d3957a8a274d242894d1793762d148c981652196596c1e381af0842176c68b912d03c625ec8c48adf15e62afc5a38147211a0eec5a187bf1a45345e8c981652196596c2108b2d23160f1c2ea8adf15e62d0455f814707460cf4333917916865b6c79d8d1707762d1a8c5d18b2cb544b63de912ca3270e9c72e965aa31706bc8c4918aa1973d0cb2d4d1f8b8617141c444219a3e5b645108b451f4a297c0d3842116863cec5a387a71682464c3d189331262142c78dd6a921c9108649987a31e3655b42108b3716822c849b68b450f4a2d1c78e935326b644e4579871d0cfe2afc0b987fd0772432ab6ccb451a3e28844dd96d916863cec5a387a71682075c52f83c72a495b663d18b450f4a2d1c5f8966cadaf1d543928718884324c43d1956d1682141c5a287a5168e0f249a9879b0ac215c4210846caadb1ec45a24f1b968a1e8c3d287b1168e2d0434d935a9a3f288468f8fa514be55b45a285d71e362b7c9ac8b432ae23cec3df8af3168e) (ReplayFast.packedGroup 6 0xfb4497866113860ed43d48761261a3ddc4698f4d0bce23c447a93d5136606bcb5146618b1240b22f5c7b90e4e1d4c3828f712b510f9610a83e4884f3fb47ac43e583b6079c0f2954516820f940ed859107da0bd4213890923da38e439587c50eb5109e0ed96f507ca29141ca85eb149a109c535901d0f5e198451d958d107e3d847ac95e68cc3076c1f28a4d084e29acb7a8a450bd60e549808a3f067224248f683ed05ea54b486d817502b61134a1e8a590cd619e46f4442787ca076c3308a3b2dea17945228a4d0672146c2c88427147e2fe480844278cc2076c1f296f514d21c9c8f685eb28c21a8c21381db147629a452283950bd60fb41d482070cd207fc6b886791d4619d2213c6ad14b62424a83867f0b22056c4a0854114b21054213967b10bd19861f291ed03b624241f682f52a5a5bd486d815b02f23c6c3b585e5148a293419c83951e123bc451f83ad07f621047a681db1e3629a452283950bd6146c1f683a90cd223ec72886f50cf22084b1943e59e865becb7a96fd2dea05dca9686611e9648fc2f3851b0b2206bc81f8fe72cb651f42378bf9103e03641f28395158223acb4c87231d612b063c186b5020e2b04b628935167200843458155265e0d946d05699903e596c3d788eb07f65a6455d56fd83ce25ac4bf8963072a4c04ab38960adf705dc0f38f2b128a250c87b8984adf33cac4c24b419682297c499893112f63604a858af315be0e547958b47260240fc55f554583ca0fb449789bb1e8655140f289a72df2270cb7e96fb13455bf61f6892f03ca0e54980951313415beeb7c83ed0e1e1f143aa56f983ca269c2c488f111ea0fb4986892f2df226841d696fb201a0f846f056fb8b121c9c3878758adf303c41f481d10b6a5462b7bc3651b0d397e77894ce9c6b397c6b182e51c695bd62c8870f02ba40d43ac56f187ae05ec19882cd247e4714b7856f3820e1414b3f47538b121c2c3a956f1866a0cc411582cf1ea54cf608385e326795bbe2c4870b0eb13d4eb328f52addb139c83c510d9f7246b282fc15b22313e2e2ec95609e130f7c1f683a907e138e62c4851b1c7205ec39385e507b64f6419a910d00c63e2c5bb808f205e056c7788f090a6e2342784c5891e113e2e39385892a0e1d62366c6cd20be22842d28f8aadd74c14b74c92728c15b9e7ba8754adcb2d1c3d48b44ad3f0a9c35c550d87ba040cb4f84dc91c3175c47051938b121c3ca864a6d8d16464a07ec1af07ba29b407e56e38e1e1d52b6fc69b25915b6e79094cf8a363a8c2ec8ebd299d500e2839402a0e71ca47c68ebd20e55b667e8876f1d7a3e348874d81926624c46c089baa1cf1a2c873924ead9f4c9472088c4ad8b2bd4560821315495b0626e8106ad7310942a056b58f6a2b92b51c70f0bb23a8c2c4851b28961d642e484811f193a962ec80f1287a0f74b3381d31d4a0604b3680211d5e5a8ab36c1f703f20acaa31c72b1e513cce28494629c773b6433a49418856541cb19425d820e471210ac2151c762b8c12e8b511e660ed44a08b4ea92b40646cd4f33842a2b0caf7821507ba3f9cb154e3b87320854af78f431e66097410a83ed1c753cce10a81e7130257bcb15949515ee0ec439195672cb659b45618f33167559b60bb8f4b127224ec43981af08de0084a07958d154d525610a825d16a14f862c793e0a3d702442869502842b525410a91eb03b617441f6966d02f6492437a95e705ea3da47de8a57073a1ea40a2857b281959b62e883ed2bce0bd480e8a4d073a1ea44708f590dea236c42295dd2b1a28eaaeec08f2d423a9aa4ac1db04ba0854535547586ce5772a2acf8d0eb547ae10a95e8a28f036426f5063876a0edc51f501d87620edc52650078c3a5282330c66115020d34565481f876a0ec4559481bacca104c8a381068fa303144ba43e595962b6c55890070e461a2c1f2881f10363f7c3e8882d11ae5ae4194500795b62ac434583e50541364e1a08d92866f05dc2f3911301fe0cdc01042159e8608540bb859104ba174480e81e72922559c7f3905711ce23944b58961130a0e743b087a9075603647ac947511a6236c4398f6f0c8a3d3442290cd028a05648f5805501fe197c8df8979200e25cc04a958d12bd401e2bd84392ac6401c8318975082a515280ec2151fce0eacabc81af08de559c117965b04ba0fb4a4a9003075259b4b5a894115522be480e8ac4ad6b29ec5728acb0682578e3d495e2acdb2aac57d901d158d525608395790b223f942fe86031286247448a8911125a1ae43459494a9a32bec5558213158d41de2bd9144984316346104f778f16493c479c67f28f226e210ac21503ca23be7a189a6857f0ed43458d9b29a2493a10ac21504ba07944e189c111ba268a10ac2bf0d7609742e883ed1eba544c0f2930d1342270c4d389c111e623bc1da839d11c21ea47ac86f50dee1bfc46988d711b63d347ef884523d60fec1a08f772d42415c06c80f30cc626e4345829f054209e4108821504be41dc0938c8caa270fb4a895663893e034ab2dc0f328f93cce7998d9aabc3084c5d28bf91b094c061da87af2bc136060bb85e70b224c046c081ab22dd57867768339203123ae34283b50f5e55e4a3e80d901e657841ca965b15022bc4b10883f10d23d8447594d10f15596e1da87af1dda198480c55e18d0a2b2c1f28fe11dd9)) (q (ReplayFast.packedGroup 6 0x210c44480a314be05742c5883f1052084c86e832914ae05b4809438983ce0afc0ed821506721dac1f684291f9a1d9407f8691120a2424522895914d229343d98721148e01dc52f85610aea1cb40ce8e9b071206cc462442983b6153419c83ed1e3a1f2407f8a4514d23c749ec833907da22a410a86fb12121a4436b83a91bf219b46fe8a5908521c5a2a6c0ff0d2208543b281db148a25645348a3f149a175c3d98721148e297c39083ad0df61ecc482890712060fec847883f108215342c088291e9a295c194804904262964667874488df16043fe42bfa56203fe34895670c521a447a1881f073208543d6878302ee06bc15f887301fe3d2cb2d868d08de1d8c48a8ab300420d140ac940f25ae29cc7648ab68ec71c7c3d68763281e008448e892d068a52523b1c71f0f5a4f741fd949510862a74578892d111243740108b1f02b24b5a07fd57b057e21cc40f8399042a1c7c3d681770ec6079c82b940f11ce23944b580ff068a52544bc4763903e0e6410a87ad27ba0fec41f8f6120b6524215fc1e7057d1a3608380f32cce4bb215fc215057e2acc5588ac50df6238215fd003042a1d9440f81af0e3e1eb40bb83390d1a415c06c82bf11821d8c4c18ae5127a24fc7a5808f08de291c4138b448ec705dc10a85d70ec20cbc9a18adf12c6246448d8f4b011e11bc41342bf8f5a21a47b082bf20b62cf4b2d89828d1b1e0c1f687c30eca207c38f87ad02ee398472b83671b8a415c5ef8d9d0522430a162c153058a4142324c73d07521f0c72b46298c52559c34846298ec61a4210dc649009e18a4148821b101a1a323b1d10f042a0ce41f68f2b2cb63d0c5638b3f15f60d143b194ad169a1f1c35a86871cd91d8e79589451286443c0d7846f02ee3d2c3d795771e5606bc23789451e860ce41f6873d0ec5209e91f8f0c8f5f3cac887965b167e25144a181af08de05dc7a5821515561ebc4398fb9004248fc0ac8b47202a17445948f39166a142c80481388f5f443c7a1947d17be3cac555821515f60d141cc8ae70f5e07fc4138b46a21f079cb7c4ff38e7e37da7e7c01924391f4605f87d09e8f034c2ec92109e7315f431e841709ce3d1a6cdc5d90a7d22163db87b316951d961a8834515951d8e10a8afb068a250c8b381771e962b9c5238b470b1648fc7e78f388e8b210c44488411e9a20fc41486fb2686506c3bd87450eca1d8c2c08ff30c1a189c442499f9ef63b42348c3ed125e544c34848f38ec250e2348cf430732366c4cf82150e3e1eb48b4835d13421a444de83fb107e3d844794d9b9e860ce410a83ed13860d7466083e1134e3fa44d048f38e3e1eb4a7e8d9b11e542ae2be86f928193b2676490dca11f0d149f8505f87563f9a808d4c50975403623c91469f6f0f6c7984a478ba205347db46918d220ed480c4a439486291a270d67f09c11986064866087cf0f9c855498787da261a197c32f04293fb681395229f6315f4ac04f9da4fa4a2240dc41110350bf63b582fc9eef1eec8964b918eda2e427b8c1272b053d4e36b95d89e370c1c9b84a0988422822784c58b20bd1216280848486731ce419c4eb18d2a1a3c34d81070c1510eea5494f6881b103421d4b0587b22c125f5c5f929b12fa65f58be88fe3114c847441b8ba61fc2017c02f0835395620792049b4315bc7ce4d81874e3952299c6210a6525de30c897694871ce452142a983f20aa23efc57f0fbd35c6791830f0a750aeeb3282bb1ea52fd675e8bf527f52d060d984831f3d2bce0bb855895830fa41f240fda0ba03f255fc2c720a12a8e078966d2a310e263b583df07520e22498c21d22563abc8fd8256915b4024099421583ce0852266c68b0999085619c82151301198628588ac842b0ce4af78931042a0ce43308b429377178c39a910e8853176428d876b07b64f6478e873318aa537c229868f0d2a1b5c167826d0c160e2c2149572928311ecb76493382ee3d2caf54931867258aa40dc5f30c0a206a475c5a7099d1d4e7c387a08cc324ec49c817721ed17ae20884132d610f968e38fb086730f940ed82150cc21d4c52f81db23da5bd452283950bd629ac48483ed05ea164453487610f520ce451f906311d629340bd8f69263a48fc0aa8a3b2c4220fc7b0878b249e19fca9d8a5a91d70e542c888e1084e1bd451d808f10bf3e243ac433983b647b44848a6907da0bd419c8a4d0e565bbcb78433983b647b4b7a8a45072a17ac53583b10672578a2f5c9090b2217aa3a9c1e703ca1d4cab381e711d6258442f94911e8625ac0bb90572dea258c1ca88e711ca179c2c8876111c2109c37a895f1d4e55a47b78759011601544b981550e521c9407f8e5f12f2558c4ba48ebaace179cabc81771e965b3c91f885f2dea06bcb2d846f020e23ac0108919122a24441ca891d084e24f2475d47d1fce05dc91f8155208e4144093837706ca57e242fc1e710be566c4c2485faace5bd428d81770bce1644abc8f4b2d9e2fe43d745eb8f7217aca8e47af82ee48fc7a581af1e563f9c2378943128a2b9ca688021072a0554b7b90508ea71644499893112f63604a85957915e62b7c551839527de2afc9848b47168a109e1d687a9084d19861f281e5042a26eca6089c103ca0fb449788ef03ca0fb449789a10cc2270c1ce87a90ec20ed49868f7711b6211418e8753201a0fea3a9c1e51342) (q (ReplayFast.packedGroup 6 0x1cd4ac740f7928e07644c980f71366251c024825313821d848c088c111963d8443392f5137206bc7a19185134e0e664d082898776434a07bc94703b2251c4c98289138202fc4d1804904a6175c3b080f7084205348a283390e0215e42a4854b22ee230446588691ec21fcc7fc8787037e14bc1e38f93236219fc2d384150ae6036499b89b90996139423640f7817e012412985d90b121d842eb88f111ea0f1c8d08f432362477c4d380d90dea1c8c19788c1119621a47b087f30f121e1c1dd867f13420d4407b89b922323abcad18145137a06fca0185a72a2226c2144c9bf1382094c4d18049042a1bec19788cb1ff23fc421088ef075646a42ec89a311e223d4b1783bb0af216044d08f93236226c407b841f1d5e46ba024c253014626ac5688049136a028c5818b15018a175405187610cda460446588c90fe6205c1448a51034e469c9038ae9028a1eb47b48b128513028c1cc8b132af22a2c0ff82888733028c4928923042a0e641d5958b161926d602480d301462c0c06283a919091e3627f847f18a23f4234bcfe10f190e66051871f073101260518ad11356094c58a85d7136a29440248b0d029a451419c90ab0af6230417a8b1315fe3d840488fb520922ba2024c0a3136a294458a85d707522b4449289231356094c2c58f09136e1eb45898ea3041e01246bb81ff15164c744838ae9196209fc8d340498f8a142c024947708fe1a5c8d5850b0bb22494491890722a613045458233270501262858f091d46083c49180490bb2162c28d8ad1124a241c8a98a8b03fe2e3c6b0833b15d205ecb67872b0cc23b749c149b785ea26d612980a3162a1d842eb8ad1124a248c4d58177136a2c340a6914506721c042a5857b1182232c57f8f611ff241643c3852f075619fc20a9337160e1a0c3458b11156a141c238808d2d9126d605189ab02ee249449190f7014626ac784858b02ee0ea44b780bf190a179c7a391032a1d24b636e91f49207240c4e2866d1369240e334866b136d238616b8c809153050490442539152270c0518b1704a6164457381a716a6175c4818421029a1c040ec898511c22d34a2b88cb0fe63fe4867852f2ab22cd420a8b2901221424788490396a6094c0518b17034e1ebc48188e1169a19e452f8b350cda03142c88ae7195a24b47cd91272c7e17c4b5b854125f61cac74d492d966a19b40628cad146e24b252fc0a3162e094c5a985d70f5e240c4708679169a2cd433680c515ce069c6478a37083624b40df918f2bf928de59a84e509e63ff4594492d8bae106c0df8145262e3492481c94300923a8c784820f11c2240a483c0c9118a05d40bc900892072ca45a68ae721c62aac0ff863b1a95238657387bf25fa22dea92859786ca3772129cb5115ce028c58b81a716a6175c37d81d9130a094c2108717029a45547f88b3510f63d143fa88c7037e515c3bd80bd169a197c13f94091f363542129cae716a22d4c37d89430b16094c5a688fb1196231c3f9888927a6165c5558b2921b601240a292071669094e2c58ae716a22d4c37d8253166a50849b38b29118e22242cb42538b162b9c5a88b530df6175c4a180491e122ca4129859711621fb40df8145280a436c555881183fe0d5431e8d648b2f16042cb910115564c7457d42538a161bec05e941322a6019c55581ff06aa165c31e88b71022094a456d643241122a60518a6b13863e9458b489982ee3e5a421cf091cbd20360ec89808fa707644b547c7964e1d2c55447af83b226123d6c1c10fa51d9606d8abc8ec70da41b783308e8b16042a246fd877a0852348c3571849199e3df900e8c930d4c19e8a808c53146cb6d459f878e40aa1cec4ed0739153621b84391e6a2c1a1cec5830e460e72214c10323610e7634184390b3d0e660f28f4315d10e5634584eb01be4c7a1c4c7010dfa2d521a8c3d1230a040c8f443398e020cbe2eb8f2c86530f34a8085e71b49085637d81e78bae28da0f2c33f148d028e0f280a283b709fc71540ff88fe13fc8d588ac8147076c07f8a6901fe028c19481e706721a443338215202e29341a2832f00ea297a19cc21501fe29141a8839501461e0c19c83ed0c91079e07f8215014628ec1ad81e714be0cbc53441e783ce0e24810869083cf03fc51d80a3148a08541ad87ad0f060ce41f68a690f86175c3b090250df64d0c2c088c1118e295c7b0888921164f4c33f8a6503ce3ffc4ac438981fe28ec051901d149a0e6410a80ff01461eb45348da71eb10ca607f8a6906521a440bd80a301fe418c10a871f0bae0e744408f4114be1bec2ac8a448653028c07f9063149a1e0c1f683eb042a0d1405187ad0f060ce41f693e281470e6405142bf811e411cb4b90da81470e2405181db0d2203fc7f58a6a8147076c07f8a6b01460e2419c83ed00ee085407f8a4d068a1c842ba821501fe29a43d985d70d220ce481a8559028a297c53090be81470e2415f80a31fd61a420b6c69b1131028e0ed82bf0712079c07f8691042a25645348a3f149a1ecc1d68721068a0fec41f8843105222240518a5f02ba05b45328d1721b628ea0b6c0ff149a28fc35d869101fe085439087b3068a0eb41fd88431112028c52f815d0b1620fc41481e712b210a451d808f2a0a37bc6f08ddf185605b43ca8367065237ac10d8daa88531a4407f82150e421ecc1a283ad07f6) (ReplayFast.packedGroup 6 0x108408081fd211619fc0d289b3018a19b41438263056a08749b08edb243e32920d2d08b0cfe50644dc9099137a142c370920b206645d49a29118820301244df825313821bec19788c11ec2422c33f821501ee03ec7a18993077e26840d289b3018a27044d9866d137e1bec1e18101050640a410e812704ad0a0e4df899b26c207fc6b589771acd04064df8101224a4d820d2c6fb065e232c7fc8ff1084223047b0908b0cfe08547a18993077e268446388890fe61c7ca0c89b9213226f42858f431326069c2eb81a5017a06fc0a28f2313621d2c892899a834b0f0c0d2836d1da60cb4ada8134834b56e415a821d26c103ee07b804904a603ec7d281a50d0210841e086fd050613dc2b583ff0b160afc29785b30b6a1c6c65886890f811c6e7cd91272c7e466c2f893bb0a811a2664f8689195a19b49cf8b4e8d131b748a9920a857f0afc72b8d7719620bc416b96611d0a493472242bf8b161f04a1082bf2cc21a242d985b50e360ddc0568d5526fa4cea38dd33f0f1a0e32344d68b2452146c8e78e6701aa3bc405780ad252259ac99f879d0de25074882959289ef0a0c129804901ee03ec7d281a50dfa1a0421083c10bb2483c29783ff120e0afe64f8c6b05ae45ec1bb8c968507094c02480f701f63e940d286fd0d0210842c581a9050614bc7f685b30b6a436cb1690d71dc605e42f685f10be608dc74d93f9057d0a0e02480f704a603ec7d281a50d02108414181a90782101c0d487c128421a24b30883b09ee1c6c2d985b5102520ee6af80ad00a60352409cbc9071e1e36168874d8be254c238dc58b239e399c6af8bc912ee445c44b46898d1213de1de8af915ee2bb487184f68d1349e46508c6d06da0b5c64c428384a6012407b80fb1f4a069434084210782176429786890d02108490786fd120e0a0a37ec91d12721bf449e4689a41e3c242ec851b07fa0d941b4836b19ca255c0aa93b1089a241c2418b6f0b911a062e8814d0d021c8c0f283bd169e0ce479f90d28d032be48558af68783094c02480f701f63e940d280c50ad6146c2ec83c10a5e0ffc97580bd255645ec2cbc65b25c115ae5998aef0dfa2cc21e0c253009203dc07d8fa5034a176429780bd03520a0e203920f1e12176428d8fa50f82142ca0991a522a604d403c8283287a0f0449c91c50a0705d446243c187820ef457c8aed09ef1d1454043c1842a2be4194c33f1bc10a0e9c5927903f20dd4059878d021d06a61fe8596834b03dc1298a6914ce293443386fb2c5e0cbc2c088c114ae3d84a108503250a422a07dc9bf1382269c10a83bb077a268481f899281ef03dc024825301f606a40d2826583b2260a0d2c1a70ec209940ec896312ea06948c08f69119605143f990ce84cb1d840d381d91302258c4ba821523020ef48aa88cb12d610843f98fc9028a481a0d4c0f7009206a47d28a68835303eca5387d101ee012412987610352164413283291ed2256452c81452302232c3f9920709ee199c5324265835203ec06980f711de256402482530ec223bc52c8a4d0cda46044608f6121a60eec51f95a50cf25a720d4c2530ec203eca5387d101a603dc02481a91f4a29144ac8a6714b21bec33691810202232c1aa87f31ff228ec7f8915b0842295c7e484f5028a125c86741a981f61f4406980f711de29145338a59149a1bec336833f020332944bb8ca281f703dc02480fb0506260a07dc0f7009206a412980fb020206947b49049006e1cac0bd88e711ca1d842c883c31eb6538419a82cf00b23bc4333862912fe15ac2f1943912f2230484884e509da25cc20f846c834b258c2eb896b1f6a469c46986691e9a25fc19787bf0dea1d52080c1d901f703dc02480fb1f4a256207dc1a901ee0124129810101f60992080c591065205ec99290491ed200dc1e18f5b12121cac3b083c329c20cd416780591de218a42f18a5b020228fcad293bd14c904062f1828b01be042c5b940fb817e1d842eb80fb0842053419c91451182232c2a5857b1ec21fcc82c8787037e0eac33f81a5209a293452b83bb266e28fc52d95a52b46299207dcea30bb23c2428d80bf0ec216447d289051212293439183c1118223247b0881720b21e1c1d583bb0cfe28fcad28a650cd2568c1428a5b04c6178c0808ef12db205d407d43c18bb214bc3b085d728b60cbc53286f50f7e50dc793895702aa54d20d4c0f70092094c0d4898112c6260c10a86fb07560cbc46088cb118e3d847fc882521163fc433f842107820ef41df896b12c23f240a282ff12be3b4c10e874d07fd0bfe0ff835505fd0f0607b80490352258c4c0825313061bec19788cb1ff23fc4210858b11ce23944ac889910cd06a607b804903520a0e7d281d914d106a607b81d9009206a4132cfa5148906a62eb804904a6219c0d48421029a42ac7d28a668353483c7e48145063a175c05f80a31f4a299c10a86fb065e230446588c91ec21fcc40b908b037e06940d4871b078220ec409828314ca19a4340826505090a0e51f867f120a0f0c92583ff14b61a24132828314763b4c10e874c850707fc141471ba11619fc48296a70d0a296c38d8a6490cf012412988ef14ce293438f81e508421764297886691df3e94024486794ce293437d962f067e0cbc2c088c714ae2094791814505fe07fcb4d8a3a8b4f1bec197452f8b163e6cab088968997)))) (q (q (ReplayFast.packedGroup 6 0x3ec1e18181080d0afe29b8ed8830301241d480fb078654040a381891e8606041a9835703ae08546988a6914d6242451d872b0b121efc2eb87611dae2994334945b1192229415f9083034a0f047a18a6914ca19a4198867914b20ce60628c8e866316243958f43121217644988a3f0d0a4a7c272813502721d6412c90b3248649dc382897d0c510afe3958ed70b120afc7cd96b72b42083c33c92e6857f540466c82e319f60b341b68679201255720d2d08307863e1401e958902c225f4ab5418181f60ea47a18049078654040c481812146075c53581a50e5616243df83c114d22994334872b121216245d38de90cf24f442ec85f70bfe194472f91cf2b710a0ea0e8e3a81f701241d480fb084215fc141833d15f6451457c42838092062407d81650303051c67841018ec21f7a07dc049020203ec19e960e81f737bc08080fb00920ea40a381890f7e0a0c0c08cf103ae29345348a650e46175c3b0866928b623047b08eed2b46530ca738a5b0cfe50647c2867914b20314651418183020122141c049042b075cb00410181f601241d483c7042a0cf4324840715f2247c48e83c70b1206243df91a123622bd4334921b01ca040481591c32b66446433c8c16842b0ea4aa781af07520f1c2f380fb0a3601240a381890f7e46848d88215207e039467895b302c200f4adc836d06ea09b40d185372c45094e3418aba842b01240f181892882531c8c689850cd2175c3b0877f11823d8477695a312c246144bc40fb809203ec0d4c181034b06240eb8d31211a29a20c0c1d714d503ee1d480fb2a9d03de07b804881f70ea41e380490d2206243e091a11f26158c0c090af01ee40fc07d81a9211a2be40d28ac483532bdc56181a58776378207dc0490d22051c57d8b5116a6250c39085850bae1bec860919f117219b43f38b35217a142c80493e681ef078cb2694c7211a2602024c04901ee2fdc07d804913463e940d240f781f601244d18fa5148a069c07b89191236094c5728761034a0f0c0bd81a90b2254947b7872b1eb654b45708145204e0cd428d88c514f650e446587f3049e481ca1e8ad68353012407d89a31f4a069457285d701ee094c57181a9263a436c2c58145215610820d4c0fb01ee01244d18fa5034a263456a8ae30b02094c38f8ae50ec2175c52281a714f657f431e890f27be3f2410a814509ee2b5a0d2c25301f62b943b085d7148a069c07b89a31232246c5658173077a3ed446988d511b21fb47a688890ffe50e48c081c715c22b5c06c850b200204d409b899915aa02f4064808f00f206fc0108a7b028a05d486e8f6f15c505aeb1e82070086066207dc0f70092094c07d816b1f4a06945fb92fd0b2206a486d808f1f12098402196b7041d06a62c881a9243e58f442f41a983524d945548339150106a652687471475069607d804902d616447d280f704a60694992872b078605ec4c690491ed24c747ad9525247e0cc419a806700f258f40a281550a364cf41b68211089a06a40d38283057e4714a1e94a70cf22f2463281c5017a06fc3fa88cd07325114554439983fe32f215fc23316ee093c3178a71146a2f9a141cb4b154a51fc12791c5287a19e45978bc90cda071465f424fa4c22dda0d4ca691476299452b85d70ec219a43bf81ff0c76231c407824e834b164415f81a521b6435c0ba81690086438a0d2c2bf08423e94afe81a5050606a457c8af51502451433481ff0af6353457696dd0cf10afe2c882bf21b6023c7c4839907835adc7714399a1c60afe28d8fa52bfa069414181a915f257fc48f8af5150219a40ff8d4d170e354c33c83fd1e12176475189071a8a38ec9c581b1036644320d4c3bd03520afc5548339954a175cb7042bf83fe0cec6b142838f7e22da0d2ca4d22ca28ea0b5c0fb01ee0124129816b05062fdc4d3416b81f603dc02482531382175c3b08283134e3d0c4c981a7034a10840a691450672152c8bb88c1119605ac7b087f3137a3db43c390cf13421a0c4d98f91137106967a18993078627043b088f111ea162415f8667034a26f43bf88c11ec23db44d092c51da605fc1b69373238a021c42842bf8b123d0c4c983c30e5627044cd8fed03fe56bc4de86691a9a354c6a2867927a20efc32589a11a9e506434189b8850727042eb81a50ec21dfc8d388c113263d8481f8398834b197c334866d137a26cc285959682030f1c815808704c103ee02480fb17ee012407b80fb1e860f0c1298101034a069c15f82832bfa4c7486d858b0e864dfa15fc98d294e0afc210814d078242ac8aa8b32857f26340bd858b1f92435c0a282bf169e2cc43b084f7a40e3f2c8c042bf8e3e0afc90387ef0fea222446685a70f8d0afe5998b1d0e8a2a6a141c253009203dc07d8f43020206940d3898d042a108438b82830f82142c1e092db057e02f48a943c1969e41dc59242bf829a174438f911121563eec523925f15510a0e210814d0ba21c5c4c68d1512ae0b340b48085008a43e42bc9145169e2c9c38f911118863eea10ac3c32a0205ec7a1851b0b16483c4838fc9118a176486b8483287a101c3e0850b0cc212f409a85390166435493c95b9298a28d47048e64834b26345348a6714ae16048a2854508424ffc51d4101809203dc07d8f430786094c4df89c113261bec10a832f077e230446588c913423d847fc88171fe2) (q (ReplayFast.packedGroup 6 0x3142652c7a51555316662c8cf2956f2adc6c34c59836e3212604c5b52ae52d565aa8c590232302250fc65b0d6a3c7c9298a1e994716242c68ece994316cc7704c9f8b6642b264cc199125d313e50587b514512a362da90ea93cb2a3405189e498872c440518a2496e7313c552488596e624d241dcc4315491ede3db88848f571eac41d4c97814626ac0f1896e98db128c77d4c6b956a028c4f84c5193c6028c5454c4fa9fe2aaa625cd2315d1310e54587b5155130f678e9220984b1d6c2c6809e98471c9ca394c1d93821e9c4e147ab8f562d443d38b4e8f571eac3d88b52943f18b426e47b78f6e2c4c3da8b4e8f6f1edc50f4b7392461ed449e4b3b8476308c6c8423b847608f4a378d608477307411d8c3c964b2f9c3cf88048f67425ca8144ef964a13bc59d8b3d0f662c1a592cb2515fd2ca65948afe968b07d45a24aed95da2dcc727823b1add2c9659287b3164d30466088e7308b6311a608c45508ae312a013c45b004d2f9e5548a8b0f522aaa5eacb7d1aae0b6466f4b7d85ae0bbc6824b73a4562bb25abcb571ade30741268d6096af2d5c123824918952d5e727824b18792d5608a811f18212d36118822f0bda00141054b49adca2c325a2c72721b21d5484b86352be12cfe1178231001e4afa595d459046d2ca659387a916512c7e55a8b5715892c7628d961495e34c842808ef895db367c69782491b212b1e34884172dc92af66b489369287250ca94890e95771b1c6fb4ab79bee090c6ef4aad824a30b208dc11b198d29c66428115198d297e0fa81f91175291e0078007013928de3828f26946b282c51387b314511f1e0fa87c6945f18ac3ad4a1f8f622c524f7c4091f392716aa58754936f2bfc586951b160d26d60fa8f75275d26662f3952092fb251449f87a9124925e682e81d4929346c40ee494381ee412c4874931801e09b23fbc7410fed204e409896e925b3c74262410ba14a042a377c6ef28d1243e12c862f294123c632b862f2d3d03de07b826091df00e49604885962222145a4433392fa0cca45bc8b716050fe620483f88a8b271c06d894887f3377c2a283f9141520164028a8a91d73b3c26148e58ace16fc3cc48cd87a61e7a45cca7d141522de59a87a9166522668d18a2690f752ec4c048678eb6157c31a48658136027c2c894f290bf2b1c5568ac490772d24a4e8b4a900b2014553481797c22f542928b7c9027260c3d98980900b1ecc55440cf815a033a321c0351e29106630b803308324d0432140cf806a04b406747f588225ac23f9c7dd0fe606bc77247f3854a21923f7c2a308011f9e0fc8ebc809f185c019823d009e115c402926c8f8f1884b32478d9e3a1ac23c3c2af23751356317865709aa0b0478e86b88e97187433d47478db24322063c6bd24e50296052811708aa123430780c68e8b186c85d474395d22ad41098a8a8e37112c288401d8af6007237ecb030d232c3420b8afe8d134f1458b83bd15d11a063868ede8c9300d49bd45a9a0da284a2d3c0df140d167e6278e7e8ad715ac341868513dd094e6bd8b1f09e62caa06ec0dd0d0a094a06ecb3f0d0e2b1a06dc0db01ba27ba2b5ca2f13e61a1c50f4545881237c450545178e4e145c86544f7881224ba10ac2152c09135e2f885ff0ce90f062769078866358e466c432b8ba24c4c43d8f450fea231c0df85a9278106a6240933b1a3d0696ade8ef2830300d426b80cc8093028c568400b81f637fc02480fb00160624b0180a315a20ffc05183c715a103de01a90c6801701241e0800b084215fc0eb8331078203ec72e400b81ee0f0402480fb031206a43df832b2106002c0eb81a50cf23e1427b8a6914b215140c044f78cf213dc8fa95c10bde17cc021933b2055069602481d703120cac00581a907821efc07b80fb2b123a8c2b58a6914ca29ac2eb876128b623047b084f7034a293477687232b4628fca618581a8be296a2b5c1890016428c27b91a120110cae1e081a90f7e03dc024814701f6075c19586791a3a15362a28b4b0cd62cca195c58903125624ad091191f36337c68681ff05ae0cf4682854d1476293412c832b07fd15360fd859e8a8b19a43368b2e835303dc1e0804901f606243e085450352153401e8037008624b409c454da34205822a2c04901f6051c6794351807a00dca0940f7878201240c480f70f7e078c10a94c7288226142eb876128b623047b0835129861c8c7a1918c86a319fc342868312c20d444bc44f7a8a647d4a27917a878301240a380fb0312028c58a87c3162e1f142eb87610fbe2c34a598cf3210624bc27b8b031f0a03143368cad0dba4e3c1e044f7a10652cc051892512463a8ca2984f7017a00f4a41902b20ba0eac0e680d901e203cc0938ab5160e500c927868b15fe234c46b854d0fda21b447581be89ef142c8fa83c1826a45ec0788f628303031465640fb809206241d48181084205940a48d0100920ea40c084210292174407d818907fa2b9c572876121562b8c3df8ae1287223047b084f707822b2a27bc7611dda3ed4ad18ab1148a10a456d418181f601240c4818107833d0cb014181875203ec02481892c0601240c491a11f26158c5738ae515964fa43b08723125240fc56d8ab10d161e1c4698f4d065e460437a8ad70bb2477a07dc0fb075201240c084210afe075c7a1833194d6451453441818752) (ReplayFast.packedGroup 6 0x45d439e897d0eaa51542a3870f0b223052068c6bb22f648cc71e80a9024e00d4068848b096e361c6a18df308aa1062433c24504be2f9a0f7c05110ce18740fa821b0db2345c325873d1f1a07bc58f953f04da001c87291750eaa3ca42a38c15969222e405189ab029233ca0f7c73d00a2219c0fa821b0db2345c325869903de00e4b73917483df086c028873d10ce07d432586d91a2e18747c69665146e2d2434c828b0cf6122cb7390e523823e6ca298b55229e251c4b1814b19ce346c60a81ef1a31345e20884132d81219e12c8aed17cd086e204821b00a234bc8a0821b00a234bc30e8d1710cd34be69788671ac3308c3db4d2f84b234ba68bcd172b5235d268bc65103f2345a6abd0c51ec534be43395a915da201208bccc7022e37d2433c40910ce3e725f1cabb0ce9219e028821b0ca22f8c30e86e32a92219a692d315125d219e20486e3043601445f1861d0ca207e433d873d12fa12c47c68d250072219c1074d25917232f4691486790ce5b9a658c00f22992f8e12c8aed1961239655d867a8feb1e9c573423baace0bd210dc4090436014411d861d0fea3e742f288e521b216cc5a2c5c71c75243601c8b088feb08ec486821b17c61fd4b798b448feb43642e1803926122d14b1b90a70fe92f8e11d890d04362f8c692812b0dc534963aa854721da2b0266fc0a92139325e6118f9c921b086c11d824504be24325f1d53f056e2c7a560cc97117124365f389e3014624345a246c39bf61b0c6fb4291807e440a10dc40904361eda090cc2d190a04846fa421b88121aec39e878319be08e45f182910dc604ac10d8d8685231cf4028823b0c3a07d46ba82911aba2b0417a4d179f5651ca66fc23b00a2201430e820b007209161228d8699bb04b43714c478146248a5f1d53f056e3572563c0d322f5086e6d68dfb043630b211dc2590475145e25885168477102411d4abb8c321d524dbc98512fe1e9c4c1423b84762bb441d423b84762bb453982919b0e36b41488dfa84770adc8bd823b02521b8a11dc23b056a2f9c1f48a8b12be078451d423b856e2cec11d812722f508ee15b917b047602a4990803501a2141c371423b847648dc69747b58f6a260a028c0511bfd26d6374934a91772f8c7bf405188122aec028469f8c6256c4349cf6501ed01460288c428c8337dc6ef824d185913563ba8b5687f30f0c262420d855e1012028c40900a104661e1823680a3014436f86e5041a0fe434e81190a16190426a869304aa59ca349c20d0dca046493591f48c831b9408c850b27e6044436f820d0472014435d88bb2b8209547688cdd00e330b46638ddf1be637dc3a0807082331b7c1fc869d0dca014408c84d51a2d0fe610686e500a21b7c31783f901461904349850527e6142c47888bb2b82095401f8ed10e7a22dc3aa8df30d221c3c2c4900f0eb608dc7c4801113560584abe46938c82083437286df07f2028c028811909aa1cf44b7869304aa1fdc5aa4693928647d208cc20d0dca1b7c1fc80a300a222ecae0825519ba0462320c20d0dca1b7c33f83f9014601440fb82a70d261a7c45d810704aa19049f9850b1da21cf445b87550c421f1c3828f8d0d2226dc8728c47031626aa320c051041a1b7c15388bb04aa0ac46ab420d80a21b7c106862f0d3a3c74118420d80a21b7c93186e50c5e0fe4051820d2b820a9c4788a850a0a1902106c6e500a21b7c317820d054e23c411984fd0a0a4a02106c0510dbe1b9431788bb007e337c28293f30a163b444da82310d7217bc106873d165222dca318ac71be526d636f869300a2498c66f9667136a22ea66fc8bb00a21b7c372862f07f2028c6928a8504664a0466f8c2c9aaf0fe405181189a4b1b7c34f81070d2601444dac62f0e7a26d43aa411b823630b266fc50717ce25bc0368b28987b30f478f4ca5a096309262cc62f291a450a498c5ed0bde24c4119418f831e3942584d25b0eb52ade82595b1046d297e002928692e325bc4b6c0a3129d01466ff80511b0d063e0c78d1c8fef02b4448405188120142320cb5512dd014655d8050823325bc04cc119185901466218a5f07f22adc11c86bb19be57048fa805127e6026437286df0a16141432b8ed1020e1904047808702561d543108f8d0eb6158c4978c59039a0c44a4146418222329204cc05119be47d41fc80a301321b9428587f68133014466f941319be47d402893f31da20fe40518df9190a37cc2488b0280a3337c8fa95c114be0fe455b82390dca1b7c32b8d25007201443aa86210c82141c27e81071f1a1d6c8728589013248b462c4641a3ea1b7cae086e52c3e49541fc80a31bf232146638df3092204544b640518dbe5704372961f0d760fe40518d5709fa37e46ef8df7198e18343a0805112e2190406f8b089aaf47d41fc80a30fef49546fc8ddf1bee32143fb8df29a47028c4b74cbd997a30b266fccdf0dca04b46924cdf9a4600fc36f86e514be034c06691030a0e003c00d80ad2a7e349404c8cdf0d261a6468696e729e1349612f8ab69a47096455b4d17a4fe0bd2686c73d0d3a357208dc11b1be9046608c8cc69a0b3c3c2ba90e49a031164a99947099bf2c7c9848d5c999f027402dc05700b532fe01c936295772aec6fc4cbd823e3212652cdf9185a37dc6f9860d08b200a48cb4a9f953e32945534cb188122f9a55bcab70812))) (q (ReplayFast.packedGroup 6 0x10243db90c50e7901c6013807101a2046c02c904b0b22516411a411b804e017c03880d102360834560424595763e347b2420d841a01643cf8727054624348bd90e52071083602c82a7254a412c81c88ef22f5046e01380d100b201c402f914b046a18c4872890d20721262068c051041a046c06886e30962017c069420d80e2017c5aa864112bd046e02f802700a20abc10686d9023650bc4b8420d80a201c410692b716ae017c0288b7312be145c08d420d804e0a9c028864b00be2d548bd861d048a26da038c05f004e01440858071041a1b8c9d684d48d27439434944d580a2009c0fb805f021601c410685eb08122aec12a917b0ca20a8c7c690e5129108363aa8255043e07dc36c82a71a2e554c8bd90e51eca5b0a038c02700a208840fb840900e217ac3088f9c80e32aec038410b8812026402f897081a3102402f80511f3a1ed408d851716a901c632587ca80bf014403880d1256e017c085820d175a3dfc371812d16ae29ca106c05f218a042c02f805100e2034495b86e3025a2d5c8998be68217017c0288071004e18bc36c810b150a04da085c05f004e0a2c157810b080a3432085c02700be1a74028807101a24adc1068be716ae0164952949301ff412c497405f80a201c406892b7004e22d45d6805f01fe3dfcb0c8a732586135207fc8b500a201c406892b7004e07dc325862f0d662a141198011002a03fc5ab8a6f0c96312202fc0d100a222d45d6802725da017c08548b580e203444f788b5119a4d6c3db48cd804e22d402892b7119a1c9c41d8b5700b200d458448b5804e0abc45a84050f6d22d601380510c962aec122478780b24e9210dd60d1449034610d80d100e2009c02888b50dc6142c3c3895b22f63c7459f495b8c3a2d3433d864d279122d610d80d10bd601c401381f700a21e1c9e688b50f360a8c8bd820b000a00e411a914f11cb17dc33d48b58bda187411a917b001e355a3c3c4090436034403880510dc6142c3c3917b0ca2239439e47ef835e24ba3c3c0510c3a082c01c84f78c822f9a24cc7ef22f5086e3c380d180e2009c028862f01a21b640998a85054e48948bd40d1804e01c410d80510c9645ec30e80d1093213dc3e5c2451f3913de31786b3150a50ea24ccd69043718bc1538c3c81a3009c03880510c961014317953d055e3bba038c0d1043601c466e80d10436014437182610a1618745f68051004e07dc10d966701a201c405e82610dc61394285850d2382102424c8f7f0e7a3574963876b0f323e2449744998c3a197c3aa870f0cf61bd42fb8611116e2ca424c8b4880e3034410d802700a21024038825522f61b8c328850b0cf62aec39e90c51e3a4d62038c21b0d7608e40888133229e14341308ed100e1034610d87cb04c2023c068869d121e01ac27b40d180a2086c36c80270c5e192cb3381f7116a3b2c204873d2dce1d5455d8f8d212e1d6c872895b22421bb438296572596158c13085c501a2470a45ac05104361b64013862f0c96599c0fb828b043e0a9c15784011a1a5b9c55d8f8d0eb643942b1895b04c245ec01a88b5125d256e12a91c102651f2e10d8051004e1b6412a81368437086c3c3c9ef08123582339c007002e1c3c0b14611957622fa10dc9ef004e086c028420d841a009a10dc64b04362f8c3db42458c5e07dc3568786843718bc32581f708020abc1e786b32baa004400a805901fe401c339410b9efe1024b0c40d182ca050a02fc1f70c9618bcade87cb0c15009e068821b1ac61a6c34e805f048a2ce402886d9004e097c0858aed1bea2ab44af4245843601446b1810b15da034434e805f175a54fc53982590217034410d8d630d3a014402f8bad0db24b3c34a869b0c9607d495b91c104be5b9c59c953f0812343202fc02701a2086c6b1869b0d3a017c085917b1506086c0288d6302162bb436c811704b21842085c0510436358c068869b004e1a740fa86d9259e1874122864b1f56042a122c0510436358c36c811701a207d430e8695259e017c01c80270c96102410796e71025017e6b1805104361b64090824500be096c308c02712bd017e028821b1ac61b64068869d03ea192c967861d1f56009c34d810b00a2187410d8d63048a1b64090802701a21a74325825f12b64bfca9f402781a2086c6b1869d00a2017c0138611256e2eb40938aed2a7e29ca308c02701a2086c6b1869b0d3a35ac02a86111af645ea308c0510c3a017c954802780be0444068821b1ac61a7402886d90d7609146b792b7175a37d49198d871a8630b4308802680bf034410d8d630d3a0144204805f175a097c093953f18d5017e068821b1ac61a6c34e8d6b00be096c8bd807b1af702cc5f8810e80bf35ac2048d6301a2014410d86d9259e1a5432581f50c3a3eac7c38eb10a3e35bc049808f010e017c8ba96e7125e03948e18999059650042c94d6f9ac6014410d86d9027135ae6b1805104361b6409a4c47988e23f26b4d0c90c3a45ea6b2c0a3189f313c51247b592fe1ed44b74d6388121edc028821b0c962f8a59cc1271df12c8e5918b2f09ce2ce2697c9ab06962ba268dcb130146289a68cc0390271339e9a38f7498932aec3394c15a38204e2068c0d113dd219e3448a50883339e462484591ce107be6fa86cb1bed045e08b8c8481a310240f7805104361b64325925310ce03440fa861d0072) (q (ReplayFast.packedGroup 6 0xa161428f2b02da0e9c1aed5ed14150a16142816d052a0e9c6608fbf07c20d745008fe913e10a561d3892e850b05b41d38a0a82db028c1d38b1310763cac1d380a314a20bd43d681a701460e9c41d8feb15d221bc2f287a3218a2ad4142816d161a146c2c58d7100ea2fe457f8743296a20120b6c3b90bc205cc39085190afa05b43229313028a436c4028fe3105e1ffc43f81c7086e038c8988b06850b20ec43780a3074e3fac57487a3218a2ad41dc81a702e61c8449188730bca0e4458180c50cda217428d858b00ea2fe43a188051fc620ac41788150ffe0a140e3829501b2038c58385050d364d7c2708c770b62473a42ec0a31606069c2eb8391161a14642be86f902da1fb432292070a4e051420a86fd0b1e0244a0a416d8bc21fe442e81c7086e0364071816d160d21be41d8f2b074e1edc42f47b582ba1ed242fc0a30f5a294241dc3a701462c4c1d3876b0146248c49289ab107652cc94b8a5107c206bc5828ae91a5e1c8442f87a3198240147ed8b0d135e46c47d1902b0db61b5c929856323e63fb4b23485f8ed6445241dc0a3074e1dac3c187b70f9252cc0a7924690131bd437c88089027163c8d280912996421c80448099b3610823e5c64b28f5161e2c396b88f6b1764a0341e58e4207923aec66d196d148e0c485230eb91e7e0c683308f1b26a41a0834513cd1cee37c873b1c61106e20d92068def174c37b475d82ca1c5c68946ff90de481a37bc4170af61c048b585268d871caca74469f9462028c58d46939632028c516469194a6028c4eb46498f4a079a2d4c5a9141918c613f8d448c232d941388b848bd73704adc4517886e0e1a148c6f90521103637f86f70a3215ec206910a89ef19a46f444ef9e0a1d7497444d5a01212fa24cc189111a0d1c575441993fa1064518443193920cfc4e54419867e28121f8d4f5181d062e67e818b18710f96b5b91268507146c14143279856047c64142afa4a646c2148d0311f8108368d4964883df1c8481b41dd9eb20ec41a1901882430ef419f887c823315f437c810f8b9e5032085c88d133903fe1db89c681ef173c9e040719802302c1398c0280d7173c37c857d1185017e0138dfe80a3028c55a4027804e017c028806b24c601c407b88091e3217b407f86750dc604ac578810a81ff576c40440f780e2009c02f806b00ba07dc15282ad081203dc8bd9265024e0c9c32493210b1e03fc3db873d279a45642ba93a481ff049c324904b024e1924ad8936881ef01ac028922500e3009c02f806b00e220242fd85ed17be10240fb80f7021e582432080ff1009043e035840909ed03de03584090c8220ea038c409004e017c0359263055a1904592406b804e017c028806b00e203dc12a8409055e31fc8bd8b390e7a47c485840f784c201c4035802700be017402880f7007e04640878cdf237e10248dc873c821f02a402e81290dc61024160873d29a61a6c087411981ee017c054889100be04a40f78409203e2c4207bc07101ee102465e881281ef03dc01380510c3a01c4035805f00ba102439e81190dc6142c33d85f70c9a4f2411b40f7855e01c6035802700be01740388255156e0f942c68121024e03da090c051004e017c0388255021731fc8bd407180e2017c0288261041a048437181dd02150486106826100be0a44090420d80e209843aa80511576102402f802703ee083409491c10dc61c1c3178eb112fa44821f2d00f1655042e106840902150486106826100be009c028911f058204843d9900f12e6328c167cc1108310836028802700be01c455d840900d601740fb81190dc65bcc285850d0862407c6f9820d0cf616242fb900f046d083655d867b0bee184434888b68233009c02f8051223e04e2085ccbd203e348c4a6407180a227bc0388abb263501c60288abb004e07dc77986c3126e1842035c05f004e014415282b1055a01c4035825522f6100401a80a90232042c3db41198f3e3e74085d09d0dc501ae02f8027055a01ac08582610f6e009c0fb80510c3a1cf46ba879a82170984038805f004e0ac4028810b0dc604640eec03f19bd0466013805f055a01ac0388cbd07e225ba085c02700be0ac4156879f1f3a01ae013806b00bd01c6013805f054a042c07a8107055a07dc028807107ca18741304071804e017c152810b00e201ac39e410b824e09548bd4071804e017c03580f104c21d542a390ed125d01ae156840480bf042c038802700d61dd408c805f1e3a1cf202fc027021601c40358a850c621dd402f8ca48233009c085807100d62a14317877500be0144961811910be21ec7bf8bad14e10466542863100b22adc612406b821601c4013806b0232102439e8f1d04aa52843189472823301ac2f5810b004e0954038805f00a204640ee8f7f22f62c7c393869283bb0144013805f00e2042c03585eb00b22adc0fb8651048a32c47b1411984aa0164200811922f61a7c79286928233016455b825503ee19441bb8245210a0c4c4e2811880d70834085802704aa01c402f8051121e1b64167840910261cf434d806b03ba02542778df4859f014410686d91a2e009c085807104aa243c317805f03ee1d5480789432242045c167937f078625c2106c20d055f10243db420d80a2009c038810b041a102464b420d84aa192c317878d121d046e2f688e481a3028c53e407180e2) (ReplayFast.packedGroup 6 0x52ca306c2e916f903ee03780fa818f183406348f38f4e23ca486c3fd1bbd23be2c68f3291cb373c52f488180de25da43fc06f285d20de037925890570a9c62c481f8e4a28da40dc06f1ee50c660378318862f01bc18b431b80de0c6a18ac06f06290c4e0378312875301bc1d44745896e1d12406c60910351e3603795be852f01bc14b477180de4d1a3b7c06f1db51a2603792988cc701bc3b844978bc65b6221dc06f087511362268160857759b415d44378ace41ca214c06f1fad109e00c8b40857b01bc15e440da64a38e21f1c52120c9065e01b8196874f01bcafe435d8b3a125a0d1c76f03450bee17882fa865f1ca45f5430f80de44ea111c06f04450c2e03793c2853b01bc9814295872e109a139c3bb14d90946b348d2c83cf028c3c641dd8ede4472013c7a3004d04c60379498816b142c09b406f885201bc05a8295026105b6a628c64826302d403783a7162d02d605a83a702620d74098806f016a0e9c39e83e282630e9c0988a0b016a289c1c8816d15e6559c7a18a21103e22020b6c131131e04c41d38a0b1e860772098c3a700de02d439e80a3162604c4a59882b07221be482f81e6826340fc1d380a3072201bc05a873d0bae1f0c3b0825118d63d0c45b83bb21a6234c7a691810efe5b2c58140e1901a299a05ac0b502da1e8c41b40b5874e02d417a83a711ca22dc05a83ad0ec23d544698f4d00de1a240b682510722038405193d51432545451085cf1e9e1bd405188b7188e230c2c894cd10fe577411783eb18d6364c4f140e18ec23d5446c87ff11a63d340b98873188e230c2c885df0722282c49085d7034e4604197877f038e2c0c33180d92dea5334285887f20122c340988c6b086e0244070840c816b05b42c883a7188e230c7f28177035e179c43988e5116e1d84128806f07223f9cab38af3219a34240ce83ab06ca0d9c1b58c6b05f2036402a8159061e0c2c01080b5106e1d643d185670e4a1ca486985c9046e234c46b85cb0bb63d347ef94c50efe319c6348321053a09cc13c8c6291cb05b42c88f69061e1f52206c40d15fd23360bb9496918724040518924916f2ba40518a008f5328043e98a4c82db0e9c45b816d131e282c0eec7a90722077450048b7874e52cc1d3892f01460e9c4d5816d15d222dc3b0825100de1c8c3d180a3207e31ac1dd88c309a2234c32287550dea1c3c2d08b48918719fc3459479160d05b61d3816c916f0e9ca5983a704a224bc05189ab01463d7457481af124a248c2eb8761072240fc63583bb21a6234c46a8f4d105a0cbca219181114e1bd432f8b031516142cb5086e11d42415c7a5890f06ca03ac185820323a1228e4ec80a314a921fe439850b287a3ee40cc94ab026d217e0798f350ae6415a42ec2351b152166043923a908b362c93d9680906f43943aa830f2069076e6a981db19291f5e41b87d690771ae437048358c5e1b8a407d3750339201628586e28d4719fc26f425184a210a61d3828484a301bc12883a7162e0a560518a2a84a30e9c621806f074e3e7412883ad052a0f8c5058003144d0f8e051885f16250a561d3866904a201bc3e28f9d052a0eb4b7183e30ec20e4451085cf0efe23047b08ecd1f6a27c495d8a0087c7028c47988c11ec23b347da8c6b25762ba21aec35d144d0eb652880a313a50a561288294860729340eb89a684a309441d38c4284a309440bb9315074e1e9c635868507c60eb41da8a0b16260c0c47943ad8cd21a143d3876107221e2c46988d711b63d34452884511e61dec1d68a0b25de289a1f1c3a700de1f143d382510b2205dc7b790cd1d42415c18583671ee231ea1d6c6690d9d0c0eadb88c084a301bc1c883a71f3a09444c78a0b03ba3d0c5004251874e310c0378f9d014606bc47988c11ec209445748f5d07c62c4c55a86852115094647988c11ec2028c3b08eed21a6568c55a83ab08522c1a0b6cf5d125d01be0b6872100dd05b60b6806f04a20fb49848e4284a30c0c1d6806f014605b41f688fd131e3fac17a880f04a2278a181c18906060eb61d6806f01463cac4c743ad831201bc051816d0e4e0fb41c888fd1886313c582866907c228041a1951313e20eb47ee86f510750c0eaf4806f874e0c0c03788051626164439986a31ed10c0e4028b1300de0c0c545892304a31c9c2c885e50eb21c341f38250861b33ec70785251c5109462c88759061a09446c5856917f10c0e4028b1300de0c0c17a880f8e4e164486d86a3861e1d621f3c7272dd21c1cb754347906a0d8a181c06f02ee05b42c8872707c23df40e9925305fa0c0c3ac42518b221d64187830d1e1e1dd46c5406f874e24bc037885d07cd01be497885d135624944918b1510fe1c9c3b5959b2a2e0f840d78f7d18861e8c33f866900de2bfc1288ae915160d1c3a190051b0909462c687271efa1aa43518fa080df2ba454583470b0601bc31d88590d9e2c1c4518913101e1d0c12848b58b6a158c551485d874e2174497488d8e1e16243ea485d9f7e217243fc805162521be3d18f1c90bb0e9c497880516261c9c491886f0e0e1c3418696e910b921be4028b130e4e0f8441d485d8e4e243c7be483b8eb2158c750482f8f721d52415caf31619205637087950dc9201639c816c850b1c8458a416d82da0a14390c0a314510a160b683a7162905b6142816d144d10de28c85cf1105)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d840d38386802b00546c9810311da028c4744103802a040c46f80a311c5040e0f1801503d223e2034c27d1aa500562f980150c0219d4300801b020609b4006806884670f1c8ee4103820e565408183d1236101a60668d9c802b364c00a880d04290056006801b019a041c2098601082209b400a94312b761b642714015878e180400d826d0f7e364c00685fb0be621fc107801512ee54a48634015922e364c083800d0bf6005404b8233185e369428080689b4b00542fd8233001a364c04b915100d3307c03446d98db2367600685f32b823194037820e9b37509464a4d9391863e94aca4d85a89212f427e86749af737fc6de82771c550fde1fb80269aeb247c39189449ae3120476c84ba9adf1c34b5b831a8bd3163428687bf27e61b8c32585e8875f21c47a28f61118e1d8482d83af01ed0cd60bd8495255e0cd2369c63b0da535ae1e18c0e94a70ef452941ef857a07bc0a282111f86064a6b4c3e7040a0982157c3d5055d11ae82081cb205503f613380fc88cb119423585769ac70ddc99f490b9606028c50c48f79216028c47b49c7938e385470f86c11c41271e4e386c90d8a389a4e3c9c71c2d284e4f68a13077e27326b0c1d10429357613a8ce90a4a36c26abc7a32b5934de1408e2a9a5f351469b828d1a59348e8e68c4104ee55f268fc25d0571344e1778d5093f71be438089fa9a1b02cc32d8ec30b91305636e8c14859b032c8048ef1059a0e3a66fc51b0bb2032c9fe4ab784f236f23e5c5e5050650742e387cb0ce9267e183899e82ff0f0ca8093851da64f2c0bf836d010e09749b946b39f3636ba265c51b0bb23f44a6486b2879f1764a0e4223878654040bd872f0446162c28d85e50ed61ccc1e78ab7204635cc24a84cb27b23d1c356882b1dba337c29d85870cf222cc6324cdf9e3647946324cdd877e27c2588cb111455336e9518a2893170d4c19d898a9983075c7a18a68997b0f1c6074cb789ce41a43458557213d280e65b89f506aa280a65bc33b069227ea582cc0b13f12ae66c587752d012ace2ec889693a32bbc55c8831153523be5828d8a883f107c47749b98e1e58ca199c009003e0504199425d81ea09724d0c1a722bd18363b090d30f162bd43428ab285d726e407189a085ab340c30682eb05aa336a06dc54501b6037c4e84cb19bbe1d046fb4ca5ab6208c264bc1d9144921f62c2887c98fb1624333487d86ae21f263bc3bb0729052e380814b21712dde5bb8ae4968f46745a34b43a7be2b8c9a48b429807300c571833b15ed09961328a2897f71b246fb4befadae1d6a5c1cbfb17de14945c14c698df24dda220c0830881319e03f95568f5f1ebc5354c638bae0534380954298b32b2c52283b91561313e4b5896303ca2602624c31b02820c5261ec755048232fc6c549a98b1a26a261cc7291ec9307660e89bc981f303c1ff4c25984a0eec1de8a3e984b4e745354b4196aa2d02608cb2907fd1fd63fa8ae095f72bd43d38afa9017202c3aa4c0f880e0e443d180fa84cb09945344c0b872203ea601c355274130061a495e097d71dac778838a97c7157c9fb4bdf95ca582c5714b419682278a5bec585144d2dde57187a515cd2bae5758af696ab28a451287a714552d26a518af6968328ac5148a0113e220c44c74b39a7be4f6a595c4dd09be110c78f4b29878e0852592c9f10d0a2892591c71f0f4a3f6a58fd30b18752c6e7d590a096232c445894b198e3e4302589c0270015229eb278a6a9063229c1dd883121a52bce57989e296232d4c1d18ae695e72bcc5134b098746002a070c0e1144d2c163ba94a495e7274c4f88a2915e628ac41688d528512bce50089d31fc627c2578ca7b150207944f1421595e608524eacaf1147526564ea899495e7581cafa898e8437086c4de4af1ad1e266a3e9c7d31401085610a89d293ab58344ea4aeb95f61e9457c4ac1944e28a43d88a24957728ac500898f145204862c28120956f05ec2f2873316ee1252111d6f502ba1dc42c582c322ae4bcc81783132c26088c9544837863620dc18b4aad8cb6450c271499f860a267c2a04aa38e124c1241bc3052a5510a61e182c3065a01bc68f881b08a6455c28584292cee2a8c1118e63106d2a8e25d8bad097910a61618f5f04ce09a4115967708510f3e1e7876b28f6125439985e502f6263498e8edd0d5a2dda265c4cb279d2a0e32586ae94fb05ecb694a538df2294a538c06f1dd529b63df96a9226929564698f4d11e5294e79e81b90c91202e4058cbf033128de4868e5694630eacace4a2d8b22533498e817b264a536c3958f69002e002400f81412da60ccc4fec32f0465067e2c5878f033e36fa4a1c159128503e62c8915d011a020401080f9090e41f24f7c15d0e1e561ca8a8ed10635279e7678fa7062927660fd81f50629275e1098c7c841b0f4410649cb800a0044226406582ee01924e3c6bd1c3101960e680651d7126de0fd85f503ea181c389831493531ca4822497d8ac21cb478349778eaa5284310820f29e20014aa349718a36585a4adc589103e5164a67494d873e009a4a4c3e1055d22ee45d953e9287080c18d48b587a2461c45a9188924b0e94013475384420a9c3a942af935e0abc44341a9890606a2206d0230819248668b91d483df0d2c0f7449986b21262035c7a500d504663d2811884a7094c59149138222) (ReplayFast.packedGroup 6 0x23b245fc7d70f56085c6a088bf0f464d6c470892d067623b612c8a6e917f1f5c3d5806f09ae479410b87a326a64d6c78e876b07922b042b085750c9619d430d88331d361504210814d0432338a419c06f071e334c2da81b1014205a4ae181648faf1eac3d1861d0cea192c9ad462795fe028c50a460387fa31ecadc90e30792180c1fe806f138a0f0ca50460380de2ddca5e833d06ae0f0c57b458785f60bcc66c44d9801a4de433a86030c9622fa1b0c8ff1b5209e4b12435d86ba36a416c8ce886bb391c13c82d9190106de2a6800d067219e40378677036e1e8c1ae95550c42151ca978007001200e490b83610837003433b83c91f524df458d4361988230721aec1b70f461d543d583c92a4d0b9e1ae88fe853323fc6eb82d905310a3614683611c6e0b9c7344361851a0bcc16c8e4886bb0d746eb41b78cf238ac0db8de8866b547c3ee962c836f000433c81b7066a0d7616d8e28866b06dc00083390cf201bc1ae8043066a05840a08dd6866b0ce477185f1008601bc1fe83611d3605040bd833502d2396c74843618cf2375a1aece2905e633ea0dbc00d07fa000419c867900de19dcaaa963f0a8e54bc00380090072485c60b835d05b206dc76a8f1b2d7e303c4c741b7993606dc4c7435d8672151c33c8cfa86470b6464d42999c8e33aa146cd271a0e0b6c6884219a2224d22000c91d0001085e0378bde800301bc5708ad9067219e400085472a5e00e40cc88ec800319e419c806f15c22b641ae8f9b07da106c1fe8de91c0e383c7148e1f0e7e000472d963d1b1a08e4313832306c220cc26c82170432332c14682991b6e494c713400187da298c61b824d08b2064400087d706c5106e0378ad91c550d7619c806f2c7e0d745708ad90cf224041fe841b0f76303c4fc441b80de19e45708ad9067258fc893835d15ca02f45718e1f0c6e0a7456a8e691d8245f42c38145083524067358e970eaa3a4c39f8ae286bb01bc3d1875517bd0ce6474891d11d201bc570867906ba01bc56c8ad7067227e23cfc06f14f50d7633c88e900de2b84480806f15b238ac1fe80bd01a61e7c5728fa512122f2449b8199028a3c5c0548d7f09ca0d7449589c886bb01bc1c8835d15ad106e037839115ae27e41aec35d083524de0378ad91ee22914495c1c519951e7e0378ad91f0a24ac60b96790f3d24ae03789a2923f002c4fc491d8c1201bc79d8bde922327d40628ac8920323a40378ae10cf22402304c06f0c1124060378ad91bd123b662089a291d319e448088ed0cf223a42a689111a99246e60789d292333da47e48716922f238cb14491181a62424b308fa500de07fc96f82f105de4854998833106ca0dc492682972d123c5c4718bc927fe02a4b148a3b038a2dd2484cd5f2cf20662474c67911d23192481c31f1a8923b633c88ed11d31fd447448ed8cf223b40378c651f0a0cc4177818d120635320edc06f03b63e14672836d1aa60bbc1984901ac8e1fd46a048f986ce101a47ad5ad2ab6103a476c8ed0cf24b743fac36d0fe923b633c88e98a9a3532470d13711c1239e57d8af891c714dc2ed48e19e762d2246fc33126660bccb2348c385e64cca43fd19918b52036676827118c11fd61718d5f0fea09fc4708c828feb375c16b8de88f9f01bc819950922e91ec60eb8a588db315842b88473095211d2346d1831aa119de1928c4685ab0b545ea460783f207d48bd43259232521430383c50c0e19dc48881f703f20acc0fa81ff064a3dc460f432583f207d40fb81fb24f248341928d2c8c0f07e40fa81f70c0e24440ff8d2f1229181e33b86071222180c0fc81f503ee17d40ff833b1732591cadc8b8b2a7219ea33bc6770786247233bd5011239181e0fc81fb070a2464303860303f207d42fa81fb267e19d433b87bf23ca355233bc677074224f233bc1f503f6009c6bb8e4505ae28da304c7f515c9181629c84bc8c031c8c63b45fb8bda47da2f9c5b3236910be00681f90f9d104e9058207007e5702208c1f7081e08ba009c01300f2006c0cc440fa1b6023c00d825f04c208dc2f69452820f2b4400fc0a313f1006e006800f139500561cf800a801b007c00a801b241e003200dc6010be619ec914893f120224ac3368338801b041c00684110036103c0668f3519a1103e00f8107081e104c30085f30bb2361200fc8c3003e240214ec73f1c51007e00a86050c1217cc49d893f003e1e8c3d8903b126e3ac49ad401f927e0e9400a893b1d32108430285f30e26003400f829d00de05a448d820f1fe205347a28ce30656231c13f877a853b0a7449f83a5002a24ec74c86050be61c4c3008e850f7a24dc33a8e80853b24fc1d28015127610842be8e990c0a17cc389800d0036002c4a28c0b021e05140a488f5053a082c86d80cd11ce02fc65743879b3637fa081cdf907e637a200ac1030c0217cc00a867724520e1c2fd868d085e2402346c8c30036040c30085f3002a19dc9148d9d001a4cecace820e8bf7040c30086050c1217ec2f98abc885f302c8fa43879186005491481030c0217cc33b810700363ddc1368d9c802b230c00a810709fe59fc08186010bf61824006801f1a2e097479d86b0820710440838015085e4b54346810325a22422081c01525aa25142088107002a10bc48b92d50d1a14142f1841311ea242472083bf123e35d449f890102e6)) (q (ReplayFast.packedGroup 6 0x1b7a406c4090db20ffa405c2390f7e5aac4058591299a516442e47d784721b64204806f07862ae41e48b7703fe300c6a046d987861b643e583fd0fae4cfc056933b0bee362c15182308faf1b746c595d7026d1f2e1fe917b23ea194436e879facea4cea36cc0791b160f14117401585a6005231fc3a1072628421a7c34f06760d341a989a48997293c05189ce868f1864a3342fd80360ea217dc23911dd0afe75587270f910ace037878d057e5132148cbd3172e0b5c5e6422980de0e449ec891e836716443ac4101901a3a1a05fc06f1685006e05f873b07fa135c0db806f020247943e0821700363e6c8ba861d20661f3c2a180390cea108432590ff0db22ce47118d31043618dc52b89b103ae285200dc01b00de135c08091e5017e1a340d98b39084106ce05f801b2b721cec03784d707fa04043e082170ed617948f29379036e17640d983cf2c4651ec3e5836f0996162c89293611a61085e8d48f4305a20bf20d9c00d00de27e428d91e50cee2914b0181d923c22acc0ad815512c606cc41041018e76085c3dd81ed0e761eec10b84d7036e01bc17d82291f3640cc3e7854308420e445158a290202263a114c00d05f61cec3dd80bf00360ff49bc84d7036e01bc33b95b924f20a447a18a2b13a60efc4f8912513c6362c93083530452263c4218f5a8523003400d873b07fa02fc93c87bb26f2135c0db806f0cee0f3c30c90751ea6513475e864f0bb20d1c0e4829105650f3eadc868d2c460bcc1788e9b19b10d1e00682592942087c03786770bb23a8c2c490b31d7a3bc41c78e9b10650bee39d87bb042e302a159d42314650a4611c8d8b282e08c205fc73b042e45043289075017e1eec1b6962303db302c47640bf8e761f04328907506e6450400d83fd26f201bc1b6829121fe4f642b08575017e334c0a1819d05f631fc0f6927b025e4fa20f6c00d06da334c037867704c2528413391c327d102fe0db86510cea1cec1fe87c1052243fc2b083cf0aea4f644d7836d20ea450410b937900de05140b281a103da49ec871842100de0e44070962315ca27e462780bf065507b6210806f03d90a461b6873b0f82194433a861b20ea0dcc8a083fd042e06dc92981d105224dfc2628d8b04b20bec1598ab313a90bee66982fa85230a4439d837307fa0db41ba87c10ca219d430d90752282085c0db83cf0566334c17d8ec7105613148a18fd11d763cdc7e98007095a4b2c86342fb9b1609643cf42b386da01bc210816524263cc48a181ec85231cec1fe836d2282085c037851b14ee108426281ed9b160964050caf1154d006e39d83fd036e01bc25c84a52382006c3288373175a0dd483a81c926ea02843ac87c10bca43fc2e482a71b16096414b932b13a902862b3856d1e05006e03791c1036e12dc25884b9052241d433a801b26de06dc24583ed014233d47088d471c1a378c177818d04921cfc1a381ec814301bc0508cd91a820acc6a840a180de028470d863f19ed02863eb80a119fe388c17788e0814301bc17d88e1014233e23ebc06f19e237b431fc2fb01410ace17980a18a4a2b7a00dc2910cea41d403791c1036e12dc258873b07fa085c245937900361dac1b887c11d464824b2981652c8604f48d08f5b2a5a164411a81a11b163dc41598a332c4635147018e051c022384a6a401b801a0a5c01e829120ea01bc0db84b709721cec1fe82170cee028400d429180de47040db84b7096212e4245937909ae17bc325864d05221e348f2944d29121ce43eb8b87176a2ec45df8bb9006618fa148c00d0c9a06dc25c873b07fa135c25b806f0c96085c33b80a1052200f414b801b9e263c0c00d8ef085230ff403791c1096e0e4432f8543084221e4781836f19a62b94476800b2bee43fc57190350522268a476c06f13f121e65d7887916f1028603783910aba15bc2f285bb01420e3c21088a9033a4a9c07d806f0722263c515810113f11cee10b84d7036e01bc39d878d23ca41d4a2685890ca23e2c63d8bc512551cee10b81b711da240439d890912ae34541b7837106da0a5c5cf8f02921306dc39d84b709622404476821709164de40378ae1248224b432889090ce924b66e28d3d1b92372c4708dcc921306dc25b84a509720dcc1ba9375283a10844848b831a5217247e885e50d5d1cee4768217036e01bc63d865106e60dd41b6867512ae1d5430d892d0bb21084572873b15c524b65e2848b1aa637bc5e18e131c4a1724470849d1c3924060db821711da098c63d84b70972240414b890901421574495d539080d242614b81b700de19dc90481652c8656b420383c52a725874207926114e924061318c7b251a1ada476c21709ae06dc0378f9b2066150c35bc6b70841238630b80330492115488d94b6917f01bc21089fb15c906ce00d81b30041150e2ec95a123ca150a3ebc00d007a176433b8e5f1e263a7c4e542178fae135c037944d042e4de4006858900de06dc3d18677080e0da4a67856d0eb507268d893ab03923a82419c00d00de19dcadc82e306de533c5ce883304e22e1a419d63b16c120361798d3a8faf1e8c3aa82168eaf4dd43ab421791c222fc3eb87ab0bca01bc26b91e5042e1e8c0db935326b63c743b583c9158215842ba85670c9619d430d88331d360dbc2a08f030842053410c880c91c3085c45f81ff0fae1eac3d1935b125a) (q (ReplayFast.packedGroup 6 0x5d4823838f21ae1084605875f0af23d2420c4325807a3c5cb308d7f0db6347a158c2d300a6023ca54840f0142097c2859413026e4c9c15886e0816b014c050808f21b6097c1348267054a0cd405a8f168143003416980530026023c86d825f1f1252a405081b700360f14a1e840704460dd413482a7066a1e8480487c102ea3a9a111c22302ea04fc0a0952d1cee1f02111c00d00424024b2540a180a6023c12f840907fe0f4c15182ad2a3e1f0402983ff05a6023c7c4859107ca028433c933e82db005451340a1801a014c009808f04be52a498e90d7081e05d415690092a3d014e02980a11015014e1e283c307560284029832f16e6278c5558aa51552295430640a18792014c05081b707fd02868fc87bb0f461794029832f27120f243b5806f074e006c33b8013044612540b680a1084105b6006851b1e1217644838ef118ca1724217848311da04ba029d541065e014c1d5850280a7003420a836b065e05b455587610bbe0c9421085cf0a32014c28584df154e28b45368fa513c62a5c53d8a81147615ec6318723034e05cc438810d1ec216ac7d689a109a211e454e80d90d45137e3d288ef13c51056006832f02da2aac192836b0842173c029850b22f2567440996ab07562a7c553880926da4ddc1d78f3d0cbe149c0a28415033212fc03c80c92ae90c9619296ab136d05b60b681fb03ea0c940ae831282db00340298907065e05b454f8053282601e428581351e12137c217917b18f60ff4281cc0f13c510be00680b30a0610ba0b6c00d0b16014cb5587bf25fa5164a92881f02d60d9c0b6436b865e2aa2029c32f00a65494ace936b153e278c4778aa880a70eac029842128420cbc7d2954106d6278c0378391155229ec54d8a971476053463181a70dfd0dae0298421065e4bf455389e30e6e1be455440538f962044197805309be16c453d8aa90a365504405836706ca0dacb238c65242a4b7c16d93331536245c3368b929017303c4054811865e202c02984df0b6229ecaa087cb181e20361b383651a551f2e02984df0b620cbc405954114f60e7c58945b180de56740ae8d630625137e2c5816b22f2057441b87110415014e40594210b160cbc26f8053206a445c2a095410dea16c4ace96f507561cde5538aa9155617ae1d286488b631d348f287bf0eb5137e3a6880b02ba16c474d84de8b634d546b544df801a162c0ae86771166056ca66880b065e3bc426f83c50b6217ac29b962314f517ae28d941d0cf6192c76c8a7b153629cc06287370bd62d8c16b920c8e6f41bc94d45b186ce3fd43e544df801a162ca66815d0cee056c77895412842445c0aa844d0e9a046c1ff9525080e220439b86dd0dae225c6bf85ad0b6216cc0cb838f089210bc26f480b865e278a3e5c3ff08121f2c8ba8e9d02d65704406951e853b387c14e8de88beb17d47ec479f874a2c9a304c00d17d50e266fb8d4b04fa387a197c239065e10241ff838902d645e410585ef0c3a1824405879f2cde1aa44088db504ee37da408c81104ee361c121890c902336ac1218d828d5337a43548e1e8f3f1e7cae0480d81664cea405c241025a59f43b182431b0e36341408c728ec7387c6fb82811919135600684d48e771e54ade46a984863632304c38904720cbc1ff860907862d32304c32f25d50e2619783ff04720e2499f91f5015a4cec2fb8d8b05460f0c1184389865e0e2411c93790c12362c1188a8520924e1a304c38926f20cbc1ff840904720f2c1e987c10b22533442e432f865e0ff411c83a707121cecad683c507920d9c55c86092c8e0cec4734411854624c219ccd730f810cbe0068239074e49846c583890036101c03786770672004c11185910d523adc11a84110e520cbca1e89071e122c740ba910c8d5300342c8806f0cee05ec397872b2d5e1d8c314422380de1f0435493d9044602fc415871726651aa63b593bf0d5208d23ebc36d2c450e261c49355131a08e4ad694dd07861efc0b58c0f13f228544088a268db3090435c8b7a871300341c4959d047201bc20486d903ea21cc8bc820b11262d341208fb901222d747d2861d0bde17b43108e632ade1ef43d1880b08421f5c05e80ad264204b437086b92596157c2b9819d028a2bcc0378239101a0e9445d832b1585203611c8ac515f230045a747d796ba01bc11c95c12cfa502432d85db25c22bcc3eb8af906922d3a3ebc3a517510e26aa0880d12020e2447082390fae362cb4592a5046a210c08d81290dc11f5e006880b12020e243eb8fa50cee08e428580c90196231409b890924c601749948ef115421b8c3708521208e1e8c7818371117d24264628901183d1f5e1e287d6918b0e2448088e1047201e404893211b16210e20892a5078a0ae21c4c00d120223847d28677101608e4421850b282604d403c80851b1610449b49263078a039c88691090dc649e40ba868d0f4623146058388908724044708c650472046c421927b1b15210e11c812f26d2210a480c23902d52386470880c91df0e94005480d847205ac40648e1847205ac4708d8a91db140c7dc48e1801a202c7d2836706da08e40b595410026101c3d188bf0b16146c33b8b3f054a08d493082671e4205d47dc9295033200f409748bf8e2e302c5018ded117e38d41c4c421148622fc1c489fb077a2812421c2392416307a419cbad227e) (ReplayFast.packedGroup 6 0x1d845aa8013131e052c74a89f8826300744e940b5803a274c1e39525144d007600e87a32a9e00743d1801314ce29a44c98905124a01bc5228147181e0da41e18a4d067a02d45d387ea816b0594678401d981600745358e951621007600a801d016a04c45a796ab15c904c681f801311de5aac0988af7137e2b0c0298831154d02d653396ab14890076605801d207e29a453288f311823d8405a929d149902d63b087232136568c2c0401d802a302c00e831d293202d45328a3f074a19a43428df9034a37ea00ec013197a29a45328a4d11e6309400e88c0816b2d3c5728a691eba2be203ac0b5036a202c3b087a502e21c7c0098075074a0d7c0a488130f12192446986f91e9a108447981d7085226f20a4c1b5101601d41d280131022264c0a4842106be1d843d281710e3e204c3c488d31e9a23cc2148a64902728c40b84149829204621afc80b00ea0e94408817100de004c1af8993149a0d2c6ef435f901601d440881b502e21ce4009835f00a701bc02996d086bf0e943d281d7134e266c1de8a53003a192421088af0dea437429d89b080eb20440da880b0ec21e940b88013131e274c2c2807513c60d7c4098a01077a42247d888cf0dea108431e853b1429204ea6e817080eb1ce403a48119d2a05c2405c17100de397407eca2900264a8a006c00d01f911ae006846a9013003466f42cd801a0b323fec00d24010836006820c833f00340cf4065801a019207cc00d01f11d4e00687528fe3003445a47ed801a23323f5c00d12b5091600682448fcf003467347e3801a1f9a3e5c00d13311ec600689788f370034a2a4629801a18a23bec00d104d0aee00682ba8e6f00348084427801a109a37fc00d12651a9e0068bf4866f003419b46a3801a464a21bc00d086d183600694ce892f003424b460b801a40222efc00d298916c60068f8c8afb003490b4527801a1e6a291c00d2aa51136006844c89bf003442544d1801a470a262c00d21c11256006950688bb003422e443b801a10ea241c00d20b90aa600682a8885f0034a854419801a368220ac00d261d103e00687f087cb003490143d3801a36021d7c00d28690e9e006944a86d700347cf4351801a490a19ac00d1de10cbe006902a865700348e44325801a1a9a181c00d1ee90bae0068fb8857b003445e415f801a057a158c00d11a10a260068faa844700347c34219801a3af20f7c00d1d7d06fe006860a804300340104171837e19dc0da8739002607bc51489c115ca005429187ab168e57cc00683c71f2640ac2b1817083df0c7400987a511de263c4fc8abb10fa274c1dd903f13e106fe0da8013037e1e94477898f13f206d40df87a5002a1bec2c283571f5e19fc3d283a1163222c47a6877b0cbe23ec512850b0dc106fe0098a291382330457c41b59456004c4e18cbd25e105c61a8911881ef19a400d8e6a816b2cd459980f7016a2cbc50c87b1001a1e9450c801515ae1ce40988aef06962c8c21088b500a6274207bc013136502d635d87390f821aec0db84088143173c634407580a601bc1ff84090f46004c512898f144e28ac5be80a10e3e0eac0b8807511aa45241e289f080a701bc1ff83ab08121e8c0098053131e289c5148a2b16fa416c46a80b513a60f34500817100e902d6009898f00de0ffc1d584090f4605bc03a80a18786280203ac82d0fca0d2c0f7405380de0ffc009805313820f1caf9405380de0ffc44983c700de0ffc1e185d7074a01bc20483ff07561e8c00988a70ec20074460877f001a0e942eb806f08121e8c3b0801307fe0eac00e88c10efa1bd44ec87eb0fc622bc336807500a6051418b83791a6206d407b905b0842235446c87ff06060af44d9899324960bac8af40758cbe004c05e967d1fe634c2029c6f5037e069c6988993149a29648058a61069616140b8853b0326295c22d850b1c9900767b090d30605004e029808f1f12028400095912a82004c4498ae516ee23bc4fc401380a602d41ff83ab00261e8c0009541011e3e24ac890db028a52a47d283c3081e01d421081ed0ba200741d2821915862d4457b8a670512069c46987ed037e481c05e941316610866029808f2952436c0a280011f125644aa080130f4602d41ff83ab0786103c03a842103da00741d2832b1e7a02f4062941316690076006800100a6023ca5480b507fe0f0c20780752a82436c0a28f892b220eac7d2917902a610840f68af9158a2d3c5348b530afa2bf40b9801d1afe04dc01080d921c2532c4d08b3d164e1a2c3fe401d8a1a14142858b27167a007459941ed944e28a479e8a2a816b004c3d180012a8202840f6401380a6023ca548409080e01bc1e1840e80030004029808f0b223e2486d82610a8e1d62000c053011e52a49c4806f11ea014c9c4806f002658b400d80a10002023c7c494a921b60ff43e090ff016a103c262943d044502d61fe805300de004c00d80a10002023c7c494a921b605ec9ff94752426088a050c053011e3e24a5490db05a6004c050817b27fe28b490980b5270e0bf40db94752b5a0f0c11140b580a6028416993ff145a108410c898d21b605149aa95ad07861e8c607816d142a28a451583af2ab1028600682d300a6023ca54840f014244e47c495910026436c0a292eb078a0e4420387a3016a0ac419281390dba23fc632923d008617c48d68ef11d36)))) (q (q (ReplayFast.packedGroup 6 0x88e370825f1e860b020e7c0a3162906ae8d087c282fb02ec2da850b1f3612fc89385ef02fa1b8205dc0bb039e002491181ab0a4203cc078850b03ea179c731820b1ae217b437086e50dde0cba068c0d11172249458a41cf8a1607d4075860b01ca346401040bb8176142c3708225017603cc07880e501d6142c0fa8579039e01bc102820324a60084ae08f71274e1ae40df828904460b2c41886f2839f142c2bc80bb0caa17140bec0f301e203ac28581f51f3643bc25f84d5224e05f42f681cf0ddf1e5435c4225817603cc078850b0dca1b843dc82250af21ae42f68f9b224e12fa32ac50b0b273e6c25d457981ca03ac32a865303a9089607980f101ca03ac0fa85e700de080c92980212b8214840d58f711d6a4e9c35c40bb847203cc07880e501d61aec0fa85e70916187405d855b0abe15842bc85930e7216242c8858d1946206c10196ab004206ac409882f0eaa1e8c36b86ef094a3dc4781825f0ebe20dc112884b01462ad44d58b0715fe2ba458b95991619212e5058843116e0d0c4c748439bc6379c6808c2a906f06ac33785e706d51bbe28581f5097a04e42e182550ddd206e285881a8b27142c2c9881ba38234648ba459381ca03ac0fa8203004220c405d881b096e45fc419969502ae164a419c15321b5206e28591530a1643d405d81f50406206a418c3111e36414240dc0e501d600842c9815f157d1bbe31a961b0bbd02ee07880e51ec619bc30e80eb0a1607d405d81d50b7a1294250835f0dde00e4268808f041e01bc4098749092e206c2018827904e028c716885a904f28a451386f91441206e03780f12a9a2042409c3111f8e4142408c7c310211bbe07586ee90231cf41c346ef8176039428586ef03aa129409c46ef8a1612e409c41d58bce46440fa80210c16204a05dc50b0176024c8de917e8177142c40d81f50176120c06480e5026902ee30e85c703ea02ec8b786ee8177142c40d85c70b8616fc2d985e71e42204406480e501764b840ea481b8b8616cc01f8813808e12f2408c5c70b8616cc0fa820f0042097c40890df1ee20732408c1f502be267c82846ef8bbe1124377460f8c1e115431293b480030704000480f84ba0ada318c3c310350abe84982972426176474f418f804e395a00eca251696310c49a83a50c6226f410d9441003a06dc59786790a9a0314656818f042f0f1c197418f806a00f40c78c4c803b310c5a586310436510440789bd03ae0e9407d82af091601d400e40fb80de03ec1e491b110be40fc4d792531b2e085a407c7a317e232f2405cc430feb2994000c00104351f7e20c880e8da317042dd85c701563c4c367cff7033119263d18f9d2a2e1eda31cc3d71ab118c662185a38b0200060008c9712fd16762a082288b07321c3188e0680d70e8419f806a8b0329947d28c428a0753ac01044978b621d62228cb9b175209bc5c24429871212c4918435f8a7a1aca177cd310c72086a150cc8104ea36a2141cc8d04ea36d213fcc0504ea309a0cac1951c3d08a6210821184224c8a0edc74903b64c8a108c30d050233120edcd5d1989070e14e81c304ee37f47f98dde838736ec6d5873f1b6906d64ed801313a9065613b8db482e30cec1a989a68297032c197414994be424c7b89039015606540e64121829604840a4806f0026591c0b883c7031a580c4c44171836e04840a595410292549cb23806f0026302c0c68988829706dc0908c652cc20524037814b0f7a4d4c98896932429052e0db812118ca59840a4806f0026591c16c82f305de4854999924d1aae052c60587bf144e0d5c4c74121829206dc1b381b5038602b409087bd02e1070e1b6836700de076c3fa821104fe070c6438c81063e320a108cdd71c0e37a418f806f1595076e6a08d3f05b2076c6378d79063e24420edc90303872b343368ac8836b0d9c0db9355024105c69ad91390d1e09b20a5c1db1ad90526009806f036e052c1b38171024305240db82612cf204840d2c13502df494c3704121836e09841b38407034a004c0378677010e0cbc69886db02de06d4515898f145227e44e98121140105be0db826106ce101c3d181a5002601bc33b8087065e34c41b68ed3045205bc4f88a2b131e28a44e983bf10f906963df81a4836b0d9c0db8c0b02921e8c0d2d5ad2ce105be605806f00262ddc0b794bc82e301bc00987bd26b644e4347883304da420c43f8cd882df004c037814702960d9c607414b98ca3e1419841498a0601bc0098c0f1432263c51489f90cda0d4c0ff8d66826302d40988a2b0026593a098c0b500260524950814b118204c20a5cf6103ae3b344de4149816a0efc0098a2714522d5451287611eda234c46c8f4d0ffe052c03781488297263c0b788fd13f20e843ef88fb28b6108437a85cb0b3a146c2c48ea32c663dec8ef81c7085604f4a4180e3092e28720a4d4dd16aa28a4512866905162c943b08f6d11ae229436884e50d9e23643ff8fdf0026263c0b788fd077e2d0450088590292071c06c80e3026e04d450e807b0c1611fc9f684dd066a0b1c59595bd088607ba0a4c013131e0efc2d181c3054208449c88a150b06114485b413183ae270447989bc816b007405a8131144e052421085d90b120524210851b11fa28ac2f38f43035e0f1c81f91b114020a0c19789f11a1a0eec8fd8bc8829328a451286691456) (q (ReplayFast.packedGroup 6 0x199e182938e8afb2e145d4827d1775143e64981231c350ece439802081ff028c1d980ff13e50ece1f683b3076a228a22ed01b1e790d761ae8e16853330dc14c8c1886bb09f46a4429984fa30b20d1c0a900ba00820b6c335071900162a3806f2a5e55547cd803906ba05b4002945d03461ce411c8cfb08ba1d3435d848b0af9068e037800528ba3f1c0b6835d034655547cd80b50a8e0b6414c87390472375c6e9845d0e9a1aec2458d011ba90a660028fc72a5e00e4614400582da01bc7cd85472b420ea40db816d00de3e6c2a38e53000a0ea42c4835d034654bc01c80072c7e555405a825f0cce1efc76a850f053115f667c8c131a0233d2287d1431a0a1b7c3418af5067a26f2191c50f138d05b61ae81a300de3e6cb1f95552a5e151c3108f1b0e2e26d49be83a9064611744408f09223246dc0b683c326fd05b605a816d067e0d5c4d34323875200e40048007016a07d414c826d26763b4c2be8323104e05b4784944712a105b605a87fb02d90c8e1918c5e8afb1d4c12f435d875215f4310865f0346151c05a806f2c7e0d7476a8f9b1e36519cad08c7d0a9915f6a9780392aaa097c2a380b52a5e001c1b6865f22861a0c2be83a9003a1efc36f457daa5e001c037937d04da0db4aaa81a306ce3b4c004854703ea20b405a857d15ee0cf44df482d816a209e19f83570afa269a3fdc7fb29791f765ad8b590b9111965db8bb90b91106e03a8d308347106c232806f2c7e23fc1b68ba5174e0ea441383fd0fba17fc9be81a328ba1efc2ec81b6904f01bcb1f841b075223e447f47ddaa5e555401c825f075201bcb1f841b11fe54bc003933b104e119401c87dd025e3582413d52f0072206e2a3819888371f3c20d40058a8e01bc7cd845d2a5e00e4002881b2aa9106e2a3806f1f361174a978039000a555440d841a88bb01bc22e867909ae5684a26481b8a66206c25683a904be1b8c20383c32ba9206e037888107521d3408d825f289a569463e82368a67206c2998880903701bc2ec87170a671efc1d4441b88ca5554a97803900de3e6cb1f85470c4214cc2f485ff0dd61d3426b83a92826106c1fe825f071e1f746b0441b80de58fc2328547075254bc01c853309ae1d34a0986eb0bf218847cd85e92aaa02d420d881b071e0f141e18ddd064e25dc43d481b91f20ea2232d52f007201bc7cd963f2aaa16d42e285c706de119429986e90e9a135c24584bd0d764e5436e850b00de3e6c11c80b5064e3774a5d884288cb01bcb1f837311fd1176037937d20e9107e20f846508ba183240ac2c306250abe15780d29027494c09a47fb867a2baa3d8c01307511c7638e82f105ae2f2a38ecb9505b62e22377cbd105ca2e3235cd24d295e4a0a34dcf9d2b3e5862341c6831bd2375c16c8cfa8d071a0c34d82d919fa1af467c469b9bce1af46f546839bb21af46ea44958e4e1254a304655a7ca149a125d63104963502329c0a31619134e2f184d28bd31bb4a4445c38d3a11ba289c12f0a2515e6ab3856ba07e52ca237c28928c11196382853a88073b6430d867a8763055401042bf857e43fa087c5cf26ba043a1cec61f28ca520423240b580de02d408342cb9136170cb6f40fb8b9e3cb207bc50d21e902d60378391016a0e7407b81b713f2597407d93e881ef03dc03780b50f7a2c1207bc0b500de0e444fc800b1e762b8c07b949b0596291207bc06f016a0e444fc800b226e2b2c1ce89a31e762b8c1a58ae501ee2b821cec06f0026258c4fc8fa524310b2e3de839c816b01bc1d882cb016a3e944d140b5923a0ec4165806f016a526c5bb40b583120ec4165806f15ca1ce49f48f3b035e3e547a180b5231224a42f48ae715962b5c5588adb2aca2b521d8c06f038227e4b2e806f002657ea1cec1c100de4d549ad9353227227e4565867f0d361c7462c8ab1034e05cc56d80e3038e1fec237882d15aa07647f18963276629ea180cf9b09850b2e0378a44850b004cb2e422583ea188418195d104bd07760d189dc83ab195c136417d817608940ee84ff01e611fc79a91ab0ae6110ca868b2b0d6205f4329830103a9077605d82250d6a03c41d880a305962c1c1428b170ec23e74605801d03ea06bc1ee943d2ace524c0e981dd0f6226ac45b85630d5e011c01c839d29622bfa112c2cb044a02ec00e83b101462c5c2018f9d18160a141d28e82880719fc3418d89160d0ec605d801d080619fc6c4903f0ad509e61d8827889ab18747794403a07e02ec11282cb035e100c2b98f350d6a3e7471744039f3a38bc8b786b4850b0b2c1424225844a0b2e0e0848b00ea02d213ccfd5116d089605d87c4844736ec7148279192506b624181cc82fb03240d694268177142c05d817d019204d20bec50b03ea02ec0be8483026a052c0e692b71cc630220d5d307026a04dc82b80570c15052e28581350192052a0bec03f007204ca0a5d307132d02ee07880e502963d8c05d84b90cde18742ec85b30a1607d40be9153027200e412a84d1041e204c0378749044606ac36b8755081220420d5c6e3035616c424b961b0abe18d40df422380de100c417882682fb02ec0a584b90c3a142c95481388297142c0fa822302fa398c25f8815029505f6111817d01ca07d410184831f45088e05d85d90a16088c25a8e6321ea3b3a111c50b01e603c425f8f7104464acc2f685ef1075) (ReplayFast.packedGroup 6 0x4e4b2c8c150a0a101c1e2926e908701bc8ba80090c3a1d3433d864d078e06bc7a192cc907734c437d8cda8f5345ec8fe804700861db60ed84208e6b01fc0b646cf8342085206ec0dd00390bee33c80d305f61ef43df86cf2382014c95b45d58baa174c51447318aca0e3a367c6cf0cf10bee17d84088d9f0bec95c811b0e9a1b3c3288ff5037e00f430c86048d9f0bec2048e5d02fd18c61e483848c53458471e86cb24650b7616e965c8b27159c2b6838e8b0b2ecc5da8ed886371cd4a16863485f701bc8e080b501a6004c7c282fb06da4e8c66942fb81a601bc0098f85238202d4171874d01a606dcb3082fb06170d9420342fb80de470433b80b502fe0ff43df8f43065e4794168964484a745d42c942358bee17b4459418189ca060426892cb0192094a0bfc17f052645ec17d831b0f7a1efc18582350236442424584b9096e14cc20dc41b042914ce0ae9584877b0934ad5430b82fe0c6c3df87bd05f61864149845122f64a4438b871310be1bac25c82cd1e260c2a11ac29302fe0c6c3df87bd05f611448bd9291046a0dec38483bd0a66122c2ef8075127114ce0bf8293252245ec22882fb063608d43df837b077a004c3de86190dea197c33d8ed90b9614ccb2a8cdb26ee34c2299c3ab291d0ef606987091f9e177a1bdc61923ca4414781874c846b0a4c0bf845122f64a442da85c7046a3c4c56384b72b0a085211ac37b02fe0bec18d87bf0c3219ec9be829322f602ac06a968b006a09843188235183e06d21bdc01306361efc3de858486370a4c8bd817f05f60c6c0098679096238f47a9923304de086a18dc17f05260bec8bd831b0cf212c471e8f53246609bc8b8431ba2f619e42588e3d1ea6168c919826f8d8a09ba17dc62902fe0a4c8bd831b077a1144948885910fa0a4c8bd86292cd605fc18d83bd08a24a4429982fb1e263a7c36742fb8bda0ffc3c987c10b2249241bd83c505f65284ac9831512b918a6149966b02fe45ec18d8533077a114494883ff115e3c4c1bd9593062a2ff2137cdb904de37ea1c7c5331c7509be1378d4e863705fc1de829322f6034c25b84b908a24a441c7831b062a3c4c1bd83fe871f034c396838f113a2acc45646058636227439643bd877a0a4c228917b252205fc30283150c52046c1e283c3294208c46c581b48c530dec1bc8f028c0b0a4c1ff45858916106a1dec3bd050914ce25c8678877b0a4c8bd8013071f0b4c6aa8eff11390d561ab835485270a4c009817f00361efc3de80b50722197c3d18d3100ea302c4c78a2914560d5c2c286fb0ba61c7c8cf4293871e05fc00d87bf0dae1ef41de83fd016a1e8c10a826501c2216437d910318160a4c15c89f0877b0e3c0bf801b0f7e02d4346839984ca1bec070438f82fe006c3df86dd0f7a0ff405a806f0c32479c38b8533110244141c785c5059a0e6430282e287331b4410a42cd89160636009841a82ff31940bf82cd0bca4cfc03796430ed60854157818c859b05fc99f83fd17921e8c166835398161ea44e983bd14550b363d1933f07fa2f240bf82b5042a319442c9103016a20ec60589d3036a07141cc42b59816274c66e8a2a831b591c99f80b500de0cc417982d92666485448c924c82ff4cfc3d19647059a05fc00980b5031a27541a98354831b4cfc3d18c652c8e0b340bf80130242122c03a8d31019601bc33b83fd1086182c19a85210e620634198814102ca04f41c78ea30b1217642dc876d043210dc31485770c5a0ad2398c01306ab302c4c7417f802602d43dd8d3106aa0d5c19f81b502fe269a166c013267e591c037867707fa02d463288b50f7a1eec4748d310ed60d540da82cd21fe4f6439894a0859b0984487807b059922d699f88b500ea122c09048b580264cfc69880b50f7e23a43df8013116a539a177c2ef13a922be44e88ae917b28544b981d914ad1e7e45e84f90f3e285245ec983074a253a45dc5610ae2319c71984e280e71164a38802900e522e6219864702c522d639c87bb02610c0632d884b060122ce2c4849691633a849a8848290bb06cc3e0439f90ba0e7c1d08a28915f0c6c5fe485d90ba258a453c5a3112719a4132423f9126359c11f8d989137168ca2048938486092469986bd1a690ce653e833890ff00cc124860e90fb034c06684b9015638ea23ec61d08f91d963b28a5d01be290242fc74d0b291d2e328874a85070e1c43e885f04ea0a0c3a08daa90fb32c41c3485f99061d04646401f803e27da42ed21913f1216601a803d03311cfe39f80e090973d8c00391748bd3186425b85e8908b017c69b8c948e5b007c396804913ed1cb639687a30f7a27e44778ae48e5b02d420446398e5a3a6c31c483b87ae4dca1fac3f5004d0e9e41d83a68c1f1b1430744979076125a006c1f900190cce00b833281b7044406d40ff81fe284a31cc72712f906160c28638908703b48e5480b8382202a31fc39f0c7d068e0fb81a29077276433b47718ee219da41bc1fb0dda06fa127c239049d18a60fb8628887729c421d47f381661fca226c677089920c611c884485770f5c15d44378ada10da3f3c06f0fcd148e3a78522905f028c1f6869f06b627a224cc5b31cdd042e0858987093226722d3c5a713d920b65cd8ba904ee2eea413ce63244612fa24cc49913591fee05183a5073e2b4a3a9c2d316111a0e50b80a31601))) (q (ReplayFast.packedGroup 6 0x230c19846c38e3a1b0a362c01302c91b0e3778bc68b7b1cb4570400d80de06bc1ee8a71001a0e2a179c5bd0015007e3fd863f003d0b6636182f305b2376a361ccff05b633ba360c22305e6391c674469f8bb21aca32ac9c70039191e30c828920ea0f7c32a446f8c323d4c23746119c5638bc3608e1c8c1f099407088990f4a1eba302c611173507761b3836d06e607722dec6bb1f3916be328917a8b3b018c030955f17f114760fa81f9267d130e2588678891b2a4c53c8a9115122a1c3b0870129d90d761ae8df485c30b846454469874a19e473d44419ade0f9a21ad459037d101606b80050241100628581208733301c5ff82f3181907ce0f983130e590d0e34f839b068509a60fc826908dd0da61d289de86871a7c1d28a0e861f02b4849860485ab2cdc17a42c38b221e6a160c3150e5901c60388952847b01c44c24211acde10120f9c2d51a0505ae5b28ba904f62e120a8c5910e5635bc0bd8f0f0586205436182552551051e1b6829280e301c43c18c0b129d01c64b6807112dd03161df8cb680e31e0c062807110f50316018894680e301c405a894f124a531a038c03105a603140a880d701a6253c4a68959028e25d41e38983018619b46598c5f0f0a32d41e381af1e8646840e882c12b665904929825f18ea01c4637823d12bd0546062895902a23d0c4b54151818a25643d18151077655444b04151867a03144ac894f035e0f1c2f380310f46051c16986770fd6059468740c583ae253a041c0d701a63192018c0310f0621ea018c983129e1e8c3d3801d2b62249403780b5209625acad2896112ee257c118816b13ad00ae0188e63005500c6015803100de3e6a018c1f30056011c28d90d103ea16f429085af0062054412f8469010613040568020806300c40f9802b0c4607d428f85650ace156c0a891410a3a18d436b8a2f1d621cf45e1403183e6146c01590d103ea147c2b285671f3601bc0628151006245042ef91350c6a0c3c36b8377080100c60158f9b00de00c2062c02b03e6011c28d8521018a097a0f9c51b005643442b2855b04aa572c23a84a91f3601bc0b341518a362e6c41684350919031604a81628063011c28d90d103ea14842ad882d02a22d9425580ad08820082015c0c500560844037803108fa059e0a88b648063159c2ad82110aca11b4239806f018a12345cd8167040a09545b28151006214720a8cba905022eea062c21100de059c2b2855b018a20b4a158399025a11ca062c5650ab611ccae2846c8057156c2b28473042200ac18380c500de18840b381f50b8215942b3855b2552095423687470c6a14740f740c5842201bc5d48bbb105a0a040628b6480631d1c31a402b978200ac062821100de059c2258b79175e225401888530fb620b406992b702220e6411c809302522d6451e8b70818b059c8cd402b8aca156c23982110896031443c851b14120b4c5b28bc116f22ebc44a802b1092213c3f487e103e605445d082c3174a0d0c4ff40c5818a21e401c861d0a3615a442d93d704150316108806f02ce0314261881716fe0da41408b6c8987146c5968a23141219b41cd8bdc818b146c3628369084203145964369902e2dfc1408b5f0a4a2daa062c51b0146031458783a516d1084628d855b09860da432380390a5a081c8ba80950c1e02d4108859d10b6007a362cb8116da06f45f046478ab61594239460f974a2de41798bc08987059c2b2855b1db6571c23941678a3614842b2855b0732142430784c3007e58fc76d8473012a059c43c84210565130e30785bd0aca16bc2ad84c322ea00e4239460f8732141c2de85af00de183c261848d2bbd183e1cc84b100de14243fb882c8c072e6c246cb6504ea2ea21ccc5650ab611b21b4c043290d0ace2e0856905ea52cc0e682f9266a02a4849402d8dba1b5c1b4802d1b6636d41598db886d300b413a8df51bf60acc6fb42ed99060bb41798c5c84e32e745c3827116cd030e3e88a190186253a17dc94d11310bde6418ddf04f63502172c2e10d8a37ec13d8d4e85c337d413d8d488467181462481411aaa1cb206bc67905f6035c3a686510cf6187411987bf0c320da472582e10e5a0b941bb831485cb035c328867b0c3a18641b483fe85c30b4c170838306ee3d5c41d801307310b8617082f705ca3742170cd3f05c2350a1b4c7d701690ace246860e8467035c47c80d70ca219ec30c861d05f6101491c8e4b078e009c3b980fd81fa09920b8c3c327325282080c647012a4aa206bc0d705f645ec3a6811b01ae19e417d81f50c3a19ec10c810129ba05c497e83ff078e08cc009826501c20acc0cc96350a8e10841b2c6f90e910ace30e820b03ea0bec03f80952a6e05b476a830503b655bc210423385f6035c3a686790c3a05c410583ff078e19ec08092fd269e014c10a417185f619e406b874d0c3a19ec08081f50236086401c8043033208cc18391b308121b740b84233808600e40cc80d70cf20bec20487a90dba08cc0b8c139042904063968e9d22ea4bf4004934b0e920ffc9c6810081af210c05a806f05f6180c1498171080e046c3a683c3078a0d941b483cf05c6035c8f282b312ee32945cc81b48c07210c05a806f0cf20bec3a683c71e86101c1e787bf23c905c6adc80b50526085420383c3078a05c430181b4908701bc33c82fb22ea1f3c01c8843042a) (q (ReplayFast.packedGroup 6 0x3de08c8e63060a3b3c87980f71651072608c80d70012072418281c1000210845f981da8393176497241c585920022016c00107fd002608c80d7038200047cd938f241608e400484d70e5a2fcc000874905da00b4b41400981ae04640e091750fb200249c78f9b00020b443b691750072482c428884a8383151c376830728ba3e6c2a14161a5160ffa0a3c657090217bc2e4918b0bb21c4c3df865482470e0c781411980020ffc1e38bf302fd030e00092311c96004c1ff82f7078e1cfa02cc0ad20f5002e3328dde80030ea402c801b01860cc406180b52c460ea400580590036070400080fd0cd20b9a061c059051a0ea4002806f1f36016400d81b7001607041fe80b51d3a030c08c80131566048c111806b01fa1084453826d0e02342c19c8ded1c920c7c3e9412380de410a08cc01b036e202c08c81412b6504660378f9b28a617c42f68e9d000a02d411181190d3e059208cc1c1016a03f43348d0b038a15842ae8373091601bc33b80b500d608540b2860d04da063441d946124a6335a061c043075200140378f9b03fa01640db800b03820ff405e806b2126113400981b102820594b1987c1101639dc07e8263050d01ae8418ab3242501661d48059000a1efc3de800b03821e8c03580c32066004c05a80fd107634c40c6866d06aa39a2061c3a900d6016400287bf0f7a002c0e083fd016a051c08c803f0026070407e883b031a122c336906f270101ae05a87a300160ea43de801500b200143df81c107fa01bc0618147023200fc3b780d3042a03f40709405064e10843e9806b1455046600286ef0169030e002806f1f36051481981c1016a0e4410a80fd01c21bec515811908422acc0698a1901861d7202cc00b038201640b08123042905861d4800b03820722091c1610752002c0e082930f7e1ef409184010349048e1668d5e80b30ea400981610016070414987bf0f7a0ff405a87a3002a048c07e80e1145601641a983290fa501661b6806f0cee0e440bd832d26fe067487c8145257a016408c858308420ad413383b0824702d43d1800b07521ef400a816103820a4c3df86e100260dcc33f80b507220db41ba80fd01c228ac09186fb21160514469811910463d3421082ff1e5a4d9c28d81b50b9628647e888f104b105861d4800b03820a4c3df87bd07fa01bc33b80b507221e8c32f80d702c2004c1b680fd01c2005437d877b118228ac7b094291f6a27c4500832d045605ec39785de82c30ea406b848b00160704038c7bf0f7a106a005c3a907fa02d403783910f4601c429d82af23523e947c98f4302c2590477e81650ac615a42b9804504c211cc1ab87bd0f7e002c1cc86dd0e3a262c69c8aa687330ea429d82af00e201bc1fe8fa523523bf40b28f930ad2058402285630ae65904239835704c246c47a181af0bce02d463283312c460dd444785370912307c20090a886af179c0db801b193e1764632941f0fe20772157c53b075201c40a280b500de0e441498375055e059428d83990bca1eec3de81b7003617640ee80fd107634c43e787db0cd2231c41282ff036a44946f48357067e2642157c3a907fa246c1d480130a760a4c1ba836d00e202d403785e50f761ef47db82af0b02006c07e80e109ee19a4218833f2d3a255229dc3a900e20ff40378f9b000a177429d8141208656cc55986c08bbb46a47d295b28a770ea41fe891b0a7602f403883a9008607f41fe806f0bca1dac3de82af0026520c73b826319b62654143c3910cd20a1c40c87da8a7701c41d49033000a01bc7cd87d707321eec3de853b156616045348a430cd238a229dc3a9000a01c481980b504460dd41b987d707321ef43dd806f1d3a0ff43d18165210614ec4b8869f04da15849bf94610cfe299c00e8a57149a296c2ee89928fb70ea43de87bb016a1e8c41d88fb0f9d0e661cc83a88faf0ea41fe86c1836e1ef448d45878762162c633407180e20a362c383a9003606dc05a806f01fa1f3c33487d7000a0a341b686c11f3619a401f9405061a10823ebc3a9016a0cc467047cf8fea0ea22c3c3a900361f3a038c0710b0e1f3e1d483fd016a1f3c19882e28f9f46c40378677016a0014377803f065e440a2c3c3a90f7a0e661fe891a864f066481a825527350726149836d02470b8c05a407187521efc3de80b500de1e8c36e8071064e07243d183a90f7a1efc36e807101ae0ff405a8cd3028e048c1b695b8828f0ea43de87a30f7e1b7403880b519a6051c1cc8214828f0ea47d2814687330ea43de87bf059a035a193c7a307521ef43df86dd00e202d419385871a2633fa193c0b500de07268f382e2824712e42528371039101c606b80b500de1f3c00291c122ea00e409c87d918160c9c3ed8c330732048c0384327864e1f5a3edd2d30322251a191c62d08860c8a201c82108051f5e38b894712ca4b644bd47d181462ba41d680510e86038c1dc881d13410d8605a806f1ed21ae467042e7816a37a40028dd705ae353216dcc3f24ba306a111c2e706c223fc16d82228f531af464847a785ea3f9ca59479b80de22a444b8efe891312fc24486e08f0b24bc1d8c15b07611dce05a806f11be0abc632474d85121e823a3c13f0b911c7609c832700e11bbe360836d05b30b646e146c1800a02d436088fe86630db41b780b500de319414996471f4a46847b58eff249a) (ReplayFast.packedGroup 6 0x2428e933f2b8200fc07b80c900260ffc0b081311a621a8c02e825e8263002400081c28203012c00080090a3a4cfc03295c1007e03dc00984ab00e758cc0e18d3080cb012c0048001267e570406985d900ca14fc2974065842a0024000933f2b8200fc28e83c70569012e00083ff078e0194009800107fe1084004933f2b82012c69887bb0f7e03f410d8669078a539c098845f21a20c32025c0010012012c032801308421be466d406580020194210800900e6038402586f901f9012e6fe804b1c5101ce00082150f7e229c5de8df901fa08542c895c1267e22440558a5f01a6108401f882d0a3a0e7c10283a718da05b40e2807280cb0004004933f084204041ff95c1256617b401f82070a3a05841e883cd0462052412081a30026054c5f1910300c9068e01f845f01ee42a20a4cf7102924c1c009941082c30004ae0933f256617b40da80fd02c2387c3548de9049a30dc1e295d282c300040b08277121a37dc32082431b0e49ec1e595d282c336b43bb8dba8203002400083ff267e398c1e380fd00e70c349918777009709dc6dd400980e6012c00083ff02024a2c91783c70ca2068c004821503fa07cc83a828c820304040d1800122f60ffc02580d7091600240b081a90f7a1efc05d818c835300240b0800122f6035c0b887bb02fa0f1409894e682e34d34698416180020b7410a41018002002416e81a300e6012c10a87390842035c2458001050e336c4b383648143251c1a5917280e701cc06b85d90096068c0048001014219440d481010cea4de483a946d283a3a8c72584290ac63e4c41d82ef2cba05c4ace4101814201cc8a040a180e6068c06b800122f6187405091750d3e1f642c4937d0ce9028606b81a3000245ec30e8bab00e6176428d804b0c0e0bfc10a80a1027204d401c8055066a38ea061cdb304ea322a050c0d7034600048bd804b05fe1764254853d0b12000406b848b001218c420d4073809600040d1860701ae122c00487bd0f7e1b7403982dd083501ce06b85d9091606a425e842b08360f1c458404b8142035c2ec81a30002012c297917b020201ca050c1a30002012c050917b0ca2030c83a87bf0e2d030e0d18001009602848bd80c30b221d641ff903524264a2a080c0b702c102868ba938f2a1101ce00081a301ae00248bd816b255a06a42e4837f07fd012e157959d0756004c32f804b0f7a01cc1e380fd01c2040421080a103d9040694580b701ae146c2ec85590a660dfc2b7882080e7035c02586710dae1b740d180010c0e00248bd810100e600e4954807f04aa0a4c2ec815d0a7e156438490350ae618d42ef4293800245ec36e86070012035c76796c702d901ce06b867122f604040cc8f892c6a056423e85471d9e097cb63860701ae1bcc2ef822702d9012e15781a300120004149815d12ce0c548a0968501ae00240d182af052605640ae8967062a450430e820b00023ba432683130472054c0c4860709160c7cb41832700e6012c0b6432784fe30b218fc4a911710c4e00086070e690a4e0d180010c0e002418981990072450430e820b1dd201fc14942af8346000430380090f7e4de41578313062e3dbc0cc87e7007245040bc8292855f1efc0d18001055e151c2d79074855f05640d185910f7e00043038009062a450430e820b1dd2319c149c64d02d907b63d78a2a8347002406b800109720a4c0d18013063e05fc0fa861d0da207b43df937903dd07b6149831f02fe068c00980d70972470400481f50da212dc299803f094a07b418b85950dd61f7a0f6c293063e05fc8e081a301ae004c25c80e1096e14cc210959d0756051415787bd01fa3cf43d781ec855f0a4c18f817f03464adc00980010b460cac157856f29f60c9c1948bda8657068c149831f02fe168c00980010ad200ac1938bd90653038431b88bc864f0a4c18f817f256e068ca7d80d7096212e42d180130da21e7c2c28ee8863f068c00980d709720c6642c86d1220629220d1c29303460bfe000800905b90bb6ad096330e1e3bf216ec3c70709068e06b8215052605fc95b861d007e07d416e84b1001200049bc8ee90c9a07bc0b681b100f604dc0d1825e85cf00049c442dd81ae122c3de87bf08360ade0008e5c856b440c19542af807e187443e429380024a3a146c31905b90a1e3de807483fb450436e8139026a00e40599175251656720fdc7bf0f7a122c0c680e083931ef4245807504290716182904283831b5c9dc85de80130024000837907fd03de1f2817c8013002408c80d70382199c25c928d096e18742108879038a0e3c3de80f6838b179407bc11901ae070400484b9094a18740e280f70f7e164c774864d26ea1d620e2c0d7001212c42528119238218742f181c527da137436b8730838b239401f81fb01520b1c01040f78232035c004803f256e000407b80a91ee2440c0be83ff24e2097a07bc0090232035c25891c1256e07ec07b80c9026e0b1c26840f781ee000460840f78012046406b81c10cce12e49468421096e00fc95b865f0002004c88187f70f821b5c89e80f707fe29240cc80e1075603f412a80a1056e1d944c240f7999a33242928cba801300b408c81c901ae12cc00080091dd245043268bab0c060de42014009838a046406b81c100120c140e48e63005a1b5c25484b303f6177c07b8f7b0a7e5a1c12a81391651))))) (q (q (q (ReplayFast.packedGroup 6 0x941838009029259f40298073190a32046398c5b064206e44f5407380e60a046c38dd119e60c84abf40739bf236346eb81bb064227aa029ce8f05360a0462b404b80020024012800b07fe018c0a4967d0cb60eac1e3837f07920df41e1815f0f7e03f40b086e10096014c009809501c201cc76784210452051479e81ec80e7004c01c851b0b92176492a858b2ade15043968073067e19b43e98a4a80a7057c004800107fe0f1c1e487bf0d76085406d80530b79012e005806302be0024012865b00020ffc0a483c706fe0f241be83c302c21b842ae85ad00960d7c7bc86b324aa07ec0ae81c880971b843df8171042a34c4025829c82e3178c2d68013012a23ac288416181fa1efc0058063007200041ff83ab004a002492986db026a0854070809502c215742d6856f09823b441af84210df21174287898482c3085407e967d02c2146c2c585c90bb23b442a0956f00e60e7c396866d022e0cfc4b4416188423b3c37c84bf17824e4a0afc00107fe0f2401283770016018c01c815f0cae075439d86b10c56005c10783170f8206cc11a816282bf057c005800107fe0f2400e8009138e00941e3865b042a025428a88bb10b9057e00083ff003a00941e383770012002c031801302be4cec9c4800101fa19a46fc83a12cba081418b84970b1248ba0afc07b079200744e383c706ee000401c851d0bde09ac10784d1062e057c29080fd02c219a45de859682c3007407e85db0cd213fc06e8e26829344fc3fb92bd078e004c3708147938e086a031c00107fe002c0128009023247d4056966f029204ec1be80630cb217fc00091f5006a02b42be888b028e03520a4c02500024e641ff4063862a355405682851fed002e005806304c1002e000800b004a018c08c800923ea02b4a6b813b9d8646ca005c1b5000200240318299001604ec13e8d41077a0e2209dcde9048e353206dcd31042a20ec66d916300e9018e00083ff00c60f1c12f8241036902861408c0480c700041ff80250276036c097800107fe009405082a3078e0854ae685970b6a04ec3fb83f100c617644bd813b075606647c48a49028a151c13281b301c23cf41e48984814315742f3856f0d9d018e06d802500020ffc09d812f00120fe403189c70dc2226a031c0db004a00041ff813b07e204bc004967d0546196c1fc85130f7e05241e38161267617dc11b806309c614444c094cb014105860078007046e4ea42f685111302083c050819925d258d4227414980022fda09dc3c3111d04c629885da81b7009400083ff054602b4b378ec30bee0df41e18237111e036c2ad855d14be04ec09b40db804a00041ff82a30786223cb3785f7046e0f1c1be80ad1d864ad41fc8c6701b604c42b3856d0277462c8cd4131804a00041ff83f905460f1c1e1888f2cde17dc11b92b518ce036c03180ad155a018400885ef224e0f241be82391d86196c8cd87f7091612bc25581110a1614f4a0880dd1d8a11943ee818b24a1036e0048137138e1b848b840738a8e083c39685f10742538c97d40659b6609dc6fa402580020ffc1e3802480970a1c33680fc804b000400495c1267e012c31092b32c7e036c009802500e6040410d87bd0f7e0b340324101814e065413b86c91b65029e5fd8df480e7009406d801300e6142c10d866919b501ce00080092b824cfc02580250c424accb1f80650f7e1532012c0db00e60004004933f00965704b1f862125660c1c01f851d004a4e4404980a70a12035486880ab00ca569c21f81ee814f0024000933f00965704b1f86212566024c1ff803f1afe04dc06a927100ba0ab499b83d3209d009606d80730002002499f804b2b8258fc183803f0a3a43a40808025025241bc02e85f302d900960048001267e012c2a395c12c7e1884959807301b6040412a8d2321d2004c0888239060e04c473e8dc71a3a38fc66a8e75189a07c4012813b014e102c22c804d0f9904c666d83a5131d040600095c121d2004c99f8621256658fc183803f0a3a097c03d812d1c2e05b410c85f3210259843df81810646086a06dc00100124cfcae0804b2c7e0c1c31092b3007e440c2a3821500e643cc06d90e9112202bc05580d308421bd428e87a301fa173c24c84bb09ca07bc1c690810ebe1efc2d18f6f0ef214542b988c909c6229433f929e81b70004ae0933f112202ac10a963f060e188428e8001114e1efc84081ee80e70004004933f00965704b1f83ff0c424acc2a38307007e1474387870901fa019424585d900e622448818215015e561481085592c6a12ac2b9841904aa13743c987c10dc21f1c08080db2a7e53944b040db874a09dc6c18dab198636a419080db12950406ae0933f007e440c6fc83a51b6e332c6c6828f0a8901ce00086310319019606982e70f7a014a025c10100020ffc00495c100e65984b4580650026012c416851d03860adc69887bf0b121f543ac854d030e15b42b8813104be4e4409681811c2d04c61e291d6820300041ff80092b824cfc01f807301aa02bc055906f00ca004c95981610bda17bc0e183d107aa0f340e682310ac615cc2ba875902e22a9cb2b86d880e70194009804b00020024ae0933f007e147407b81011f3601ca080c04b0bb20004004851d267e0194ae0803f01ee032400983ff0202058403d81c30d4634c2080c065020204dc02585d90002) (ReplayFast.packedGroup 6 0x22647d281d9297d006e037801b075202e401e8efd02ca3e14a419643091602f407b80db0be2061c0c540f780d600048fc87aa81b70ea405c801b00de3bfc0b28f851dfa590c14b803d290602f406d80010a161b94a9c815e81b71764035806f0cee02d42f285b70d861eac88485390a161cda05ec5d900de19dc0008ea30b1210dc3ad40b98752006c0378677000202d406d80b901ae19c425b84b90cde03dc2d880bd19a61e34a44815f2a7217e41e383c5078649844bb89d4817b035c25c84a5000201bc1b880bd06de1d5a07bc0db01ae19c40c3848b02be0f1c20d40b98752000405c80b480370ea40b08c650036035c338866f04e2181400080b501ee0b8c1b8836f03522084346875523c602fa07bc3a902c2319400d80d70ce2061c33795b900d602d4037816502e252f444c833d1ad62baa05ec5e901ad02be241905680d70ea40358013016a01bc05780d7024210140c4803f1f3601cc0e480d51f0a02fc2a09061107502be035801300de02bc05e91c101ee19c4337818d00de068c0b88164831b03dc05e8671030e02bc03580cb0916062e009806f0cee085c20d418780de19dc00083c90a4d03de17e80bd831601ac05780cb002601bc33b80b52c7e03dc039883b039102be0c48161000201bc63d818d000a3e6c9c787d90d6d01ae03581b5015e01ac05e8001030e06340218199128e06446224187817a000461d40af817a0004057811f187502be0358001192901ae06981b7017a01bc057963f1f3622440358198815f034cb2181b7002202f400080b500de070c8499209015e02ac2c585d921f206842b786f112ae061c0c541c3836e02f40cc41b7817a01bca5996431dfa08540db8001016a01bc68a8ce506de3dac92641b794be01bc33b91270ede00fc2f6820d057a551a0d1c001016a01bc0c58d1519ca12e42f440bd875202f40b0806f0cee000405a81b716de329c0d18c7118ca0bc416b80d7197232741b791e70fd60d1a0d1c1a3036f00040378035038658fca788f9b039206dc44880d300d6501405f41b7838601bcb1f91c103920004a7880350cee02d409680130dca06dc07b883a8393000471841c38316035c25c84b70386000405a8d150f36255a0e1c0d7000202d430c878d003619bc0d482911255062e0b08001031636f20d4c06f23ce05c4a3340bd835202f40dac161000231ea0d4c0bd034700e40c6c06f22ea06220c5c0012d7a354a0c4c161000238ac55b8c94830f01bc3c6837a8097012c3db4147828e38920b0c16107510606362909282e301bc33b8001103e162421a416186ce057e0008406829315ac49741479c561af471741439bea5b546fd413b8ac243f2098c4ab008247fa08cc39307422c3a08ac7fb05e5041630c944e81c3097c1108261040a086421d409b972206fa038c1e71bdd018e1b48a9080230004825807300de1ae4008403188ce2192008c7b10b220004a2c80e100c601bc1d48011209608c4039921f0136153c0388199000201bcb29921313b604148498b1f07e200c2008c0e100de01cc03183a9243e026c2c880010022516433b87050e1606fc10c81150332146c29b80b5023209ac0ee90931745046663292152c8e3c4c16b8b86822b177c06b40fd87ae55c204dc0e1013500c6018898481c30044ad2823a81371644000945900c62a140378c3d13b63e941d4407180021c9c79d90a505e9004603883a91e76018c0db801b1f4a01bc0398cbf003a038407e809b0022532cb298ef50a6e507a04dc06f00e606dc031801b01fa045401b8fa5197e164433b8001013630e41d88a1b209649ec08c84bf0c3e2fba08cc01d003606dc27d86af016a06d413281ff0cd208fc6be4115802e484c77a910681fb01cc0378677000200d4b218a5f066a48243858537086e4392070c07311260d8206dc001016a0bf405cc80d080d018e031872b000256c403883a9000201bc20383c529e25282039c0010ea901c67c4806380024392025cf9d0f463ea2016d6b515a10096338852680171e8c5f38f9d0dca4adc6c54009804a002c016864300020ffc000800923ea002c02592a90c4217bcb1e8e63005a009499d8411016602dc30a82df149255bc015806300e22d744ed40718bde4cec05c92e080c700048fa8e6313b6176c25f8507114e1aa2016c00107fe012c00080090a3a009401691f5001600e410b81b5255217bc009933b082202cc52381351fde14342a686a8805b012c005802500020024056812d005a59bc2f7865725520464b3c806307a204ea031c48b002601c40098146809700041ff83c50095014e35e8dfb05021ea2025c00b00c600e400083ff075608e401280090cb6012c37a852d078e0dfc1e4837d0786014c89f925302ce01cc06d8a1f0f7e038407e81150b96174c2eb84c1143104560008115022e0e944f889d314564b8c1409376822b26142f5894e81b700041ff83c7004a0dfc1e4837d078601cc004967d24a60b4c1f686db113603f49c482150cd21ce40c483631072200c6658df9191e04540dd81ea80e700940ea8017001e494c32b865b002604d40c392690db6178c27f86b10b9204c431584d280a7009400083ff0016018c02580390a5a151c1be83c7060e196c004851d00a602cc02a939724ea008409581430ae6136a029c00107fe002c0318255009600e429685470786)) (q (ReplayFast.packedGroup 6 0x21cc04e40f78002002c2a3807124720bdc03a868322f6194483a92310dae186433d92ad028a197c39681650e2e56a4a269213068e594c3a785f904da03f407b8077032e51dc22440f784c20ef454c848d152a237453f40758002042c03a80770016151c91882f7077a03da085c0010a8e002c8bd865120ea01c491c86dd0c3219ec0b592ad0c0e14e429b96c708e227743238077083e1f0a07bc54700ea01dc1308c5080ef00042a3800b22f60bd40d78607006e22c4a5983dd2252292203ac0010a8e002c8bd865120ea01c491c86d70c3205ac956860700ea00dc048922f02c60594136813d04d21f0c4d4830280eb00042a3800b22f6194483a86d70dba186433d92ad0c0e453c238813b18fe44a402284a1096603b41a8935706d501c60008547001645ec328861920ea009c3d186070c7e1cb417b80711ec601d41a18741246101d6161867280e300043d18607082a0342030c00105c1004e0008210801b0bac09b400b8002002c01e85470c32003433c85f520ea3bcc261929108a238f425b84b90c9a35c474f813f004201848b0801301ee4df43d583090c61004e00085470016003430c8ef3098638f483a864d2522114433c84b91e2617d401e8e9f096e35c409f802100c21364087801305da5042030c00108a24a4400480f70e9e1d44b35805b24660ef4130826f13c9002e000800b03f2151cb35806122c20fd420489228017000430c8547001601c401e800d252201d4326866f11c61e7203ac0010a8e01848b092910c32002c03881bf0dd601dc03a8709060619ecb358f03004e04fca08801306861d0491940779dce3c4a03ac0010e5a186400581bf0dd6151c0309161252201c401e867b1e06009ca4180130c7d01c6000851f08a207e432881be801700040308547001a046c8b084b1001620d437182591b161a5454f400b8002018408d84b10dc61a540068547106a458403882592d56002a038c6190bfa17dc2d885f9289a14d43ad4061821600042a3800d2522114403b807500e2186433d84b70dba442484085350282186403b867b001201820a0c00102ae05742fe8451252200f430581410c663c8423690c717f2060c0bf82f4828309646c590a88217000400685472522114403b807500e217f430c867b09721efc3a787510216050430580b905ea0c6477e41418002151c2289291027a3c84732825918a1042e2fe85f90382089c2ce4061888e17f42fc861921021f0c29a82890aee01840e040778c9a19bc48b40758a8e01dc004807480ef0024000800d0a8e59ac30c867b094a114425c9291037e1ba408586d70f864bdc03b83db294208c40f3874304a1042e01e87bf00ea06fc18186eb0e0a1d1c0b4407583ee52146c588f680e317dc0388001023612e425b85f90dae151c00686190b2a442429981572cd64f1c03a80a905760ae41e2810a80eb17f401e9093252a203a038c6190cf600042a393c7001a59ac2fe85f90dba148c0a687510f7e01c405c860b027a01d2038c5f9007a5134396806b019202a416a908280d717f401083b1027a05047a8834e801b00f42a3861903f2194408280ad175a19ec25b84b1094a12e400686d708de424c03585f900e21efc2918751029a4f1c010813d00ea5134752878480eb14843448e6518a101c62fc848b0f86165400980750a6a3a94698406b800202b4849800d091607e401e86a70fc620dc03587c323660b32035c001106e151c3df83030e0a1cb40b4863f1ab606c41b58bb5171e2f5c5ed887f179d003600081f9082a02b401e909302b61a9c3f186e900d60034181872d02d206040d8863f06d6009c5f2400d8002105401e85470e2e1a24006836b22660cd439e8185224601c44188ae91472277c5488a931512294c547406b8dd2147c29a87050e121cb4000806b05f62f12035c0ad212607e440480ed00d5056e34c8804829b08b40e04121a4a604da087c0010f8a3e748b040f780021f243db916081b71a6c3db40bf80020fdc6f840b98f7e0bd405f8a29000202fc05c870f0ea21efc3dc86f50f4652cc866817705f23dbc0a2854722f607e43f683ab141628840878a2a817f02e438787510f7e1ee437a87a30146194c0e7896f188e2c5c07d85cf03c6230446589ab1ec23fe40bb87ed1ede0eac0a290590a9614aa05cc7bf017202f61d281ce81731efc505839b145101ce000807323e902d60008d55058101ce000830f267d01be00083f680d7016c09b4011800247d2002d5c1000300441d48005000201cc07b40018172004406d800500de45d49c78001016a0ea406b87550fb201ac05f80bd0841036e0088005016a0ea406d82d900020c2a06dc3a900de00447cd80010dca036c77b801321de3e1206dc0010022001477185f100de058405a822329c6101a05cd5410751020eb3082d080d72264035401b84960b6a008c011003605841d480130105004600d801100d6058403786770172036c8f2871718ca47840ad85d90752004c7d280f714be0cd43078161000201bc1e491b71e3a18e473b40db8036058405a83a90026036cb23969126660dc41788b870ee5036e1d4801b002203dc05c806b02c202d40378671030e226406d83cf0786057c1d440db8752004c00880b500de12dcb2184b9112e108405f9209017b053467f40b9875217c400d801101ee004c0c3823d00d6) (q (ReplayFast.packedGroup 6 0x41d43e487c50ed206f20f6c00905e906f60048219009e05b4878892e836f002406d804b0cc60a140db87c90f8a45043a781410b2e07b40ea90fe836f0024025854701b60c1c3e29141036e1e541438071801201c40de8693074a0a320dec13b00a6323a038c28119f606f4038827c851b0024349839b14190a1e8a080750276014c00e42858012036c025862104321f241f387c481b71884016820f289e09a2025c5471f36012c06d85d90d6614bc1808563044b002469240db8a8e3e6c02580090a5a001c310802d22821c6450d871704d217e4392826d044a1f1415394608097001426b8543289900b600487b7005a414c386804a805b0024013863f0059012e00487a31f3a1c9c143947301b61924625828504fa1bd402583ab110a009c1d68b15074600b4383870f064a2c3458380e313421fe432285a121ca26aa143c00910de3e72142c0091ac90a0e181948a84fb0024505402d801200b42de4277801224ba138c49105020682137c00b016908c61188068849b00cc034c05f00d238aa0a1c7550eb61ca4181413d842a04f40ca824d02ad048e0918160800300040a1426b80020b3a080c0010201029e00080a684d30004422406580020192029c00100a5099e0008602831f00040c74265800211a212bc0012d090946000851c849700041374233800208ca0f9c00103e505ae000816a848f00042be423f80020b9211ec0010c5108ee0009682847300041414237800220b211ac001053108c600096b2845b000424c416d800205b2115c00108a108a6000842883b700040ed42278002167a111c00106b90886000881081a30004068421f80020e2210ec0010c11086e0008412843300043034217800235ea02fc00100bd045e0008116842b0004320421180022d5a04cc0010131083e0008386841b000491c42078002589a0ffc0012bf107f60008ea883f70004a9f41f18002103a0f7c00108a507b60008c5483d7000499641e7800237c20eec001255907460009290839f000444541c9800248c20e1c001246507060009226837f00043a441b780023f120dac001195506a60008d9e8347000465441a1800237ca0cbc0011bf506460008cf2831b00045d4418b80020e2a0c4c0011bed061e0008d86830b00046a14181800237d20bfc0011b2105c60008c8482d30004616416780020e320b2c0010709058e0008dde82c30004663415f800237fa0adc0011dd24504326864f1756180c2e44157986e09dc61340a1814230da0a6ce17000237d41408c8a828f19a403a41418002059a09fc6bf028d04f66d582771bd104ee00087628247332c13b8cc28237000471e410f81462c1a085c00122f612c499f40d7a9660c6417a40cf800245ea027c001110d00ce00080332472004c8b09679163e013c06b8c50810721cc175403380024584027882b24721b8c04180331bfd020e3a2850d026100ce000801324724584027882b0dc6033c35d865f1c264ce46a98e2f1876185c019925d0c4a37bc22c82e9100d013e000923922c21944b598013009e19ec30c80ad01ae034c06a89432971013e00091612472004c085804f019e096a027c001002648e48b086510e5a013cb59821d0cf617c4041410b800248e48b0810b0cfa1b8a085c0012d6647bc396804f22c2194491c8013021620dc000923922c21cb400980ad1e2e2272085d6792bc9013e000810a80270004337867124724584b598bc51786129425884b903f2046c02791ef06d606c4009800103f202b410f8021007a07ca009c04f0026095a027c001002648e48b08bc51786046c027810e8027000491c84b909621294b5986710cde004c000923922c207e45e280ad23de0dac7fb81b105d61fba08dc3810245013e000923922c2129434484b9002612c425b96b30ce219bc09d80010d1245840fc9239015a013c0d8811b04ba0332027c001051645840fc848b06d61a6441a8e131876354c70e8d8f009e38ba09dc0cb05664b843d3411b8002458491c80ad026e0332009c00101ae48e48b0866f0025043e000872d2416042e7c7800b1a41040e0008aec81fb000459d40f783a20bd204ec175033901de000933e804f00040134075800237e2038c001020501ae0fa90db2c6a395418289e680c700044a44059a28618bc213400b8016002600480010811002e0008547001645ec32886190cf641d40b592ad0c0e01c491c86dd00ea112c7d396c700c614d429b805913ba12f432385c50f861d3c382870f0c1a0bdc07b872d278e0534757806a80c7000403a844b1f4e151c005917b0ca241d403892390dae1b7430c867b255a018c13682690f861d3c3a880f7006e01dc04e947702ca51340b485f907c503de000923100c2116c22a8c3080c700042a3800b22f6194430c867b20ea01c491c86dd00ea112c7d382f7246202cc909809d04c20b3c1de914f00c602e41cd882e80b314e429b805880eb00042a3800b22f6194483a807124721b5c36e86190cf605ac956860700ea3e9cb6380f70a6e277425e805904d217143e1874f0e0a1c3c30682f70e5a4f1c0a683b1069e08ac1eb831a81ef000403a800b0a8e48c417b80f7013a09841de89e101462a1a04ec0010a8e002c038923900ea45ec32890750dae1b7430c816b255a181c01b8077013a44a409a409d84ce09a43e1874f0ea20c0c02d93c70042) (ReplayFast.packedGroup 6 0x1220eec00918d5072e00488b68383002445141bd801216a20d8c0090d2106be0048a34833f00243a1416f80121bf20b2c0091a11053e004814e82970024331414380122a2a082c009124503fe0048ace81ef002458640e180121f2206bc009161502e60048ad0816f00243e140b580121f12058c009139902ae0048a5080e700241f5406b80122ba202ec1f703ea011660f803384b604f2006c71f0df2173c3b092f92135002e00480330b6a17042dd85c700b2003425b84a90cde002c06780b7035e0e044ee81b105ea09dc17583af008a07ca005c00d0cde186c25480591f36398c0058ca3028616c424b86d70e1e0c0c767843f1e02095431a400b8012011c7318f9b001a19bc25b8059001600cc2e385bb0b8216d411081af13ba0cd41be827700fe0382006c009001600cc0068a8d0022142c2838f9b0c46011c219805d0f861cf4134405d80125bd4a59400d806600340d78276801b002402e80330016035c0358059008201dc0d78073038204f400681272b6a03f41f781b104ba0aec07f400d806612ac06b8059015606c4006407380ee17142dd85c10b6a4b82035c0090066035c02e84ab00820164035892f0296072c197406b80ee023c0b7813680bb00cc055804100ba02ec0048e631f3624bc047806a80bb02ac066400b806601640058e6300ba004403b84ab00e61a3c37040738b8e16ec2e085b513ba1a74370405d80b2002c7318033096e186c337805d019d016612884b70431002e004800b0cde1a3cb5680330b8e171432e80b7259217fc2f785bb0b8216d40d7838125c206c43d0857500b23e6c767819f125d0166004801105ea01042688433016a1c543c7892e801700cc2e385bb0b8216d400586710c46187c216807700e60cd489189dc801700cc02c805d016212dc0058047019d02c600284ab0dc9002e01985c7051201643cc8eb10a4e0de47c0805d096e002c0de8239051d0166019805d00b212dc03b8f9b01623ac43ca82c902c902c6019805d00b212dc25586e080bb171c2dd85c10b6a170c4ee4059851200cc2e38005019e12a436b80470f42016412f806303da09dc09a805d01620d449388ffb2261016603181ed011e09da019c00904b20b0c05c84a90c3619bc019821900b203dc0828f9b1946125c38783031d9e0b440498f0080b302e412c81dd04de033a019c0b90066016407bc0091f360b34331882080b300cc12c81dc806702e430d84a904b201640048219019e00cc371824105aa1cf202cc0b90966186c25482c304b20164a35800903ea16e416a80f71d9e09144098220848b07d4651875528b20ac207bc009012604cc92987b30441016605c84b30c3612a4161825901ee3b3c00481f50b7219bc12286e305aa088402c825f012a080a07bcf9b017212cc2548259001207d42dc85bf05261c3c38485df051e47bc11c91290b2e03da149c0090a7e52ca05cc009059e3e6c05c85071d9e096428584a7059a198c24d85c905a607d431196e304d21b7c14982d58f2e149a169c6231f36001432c82d319460b42169c009020b1dac3e140b984b20414372800905ea002405c80630f8502e600482cf0c463e6c1618259194602e424b8759090215c426085d91d9e5aeca5942cf84b20042161c2591cc60b0c25480108587398c12c82c303bb0774008816b10410b0e7318259019e09bc6504259896a12ac25b82c301ae198412c8e63059e398c25b861f00ee0e0c05a4259896e12ac169862300ee1b8433e825885a7035c25a84b70cc20b0c25582d3059f01dc3f182cf1d850b4e00484b701ae12d416184ab1f360b4c65182d485a700242dc85bf05a60b5637286e10f221f0a169c2510dc23ad424b870f060643a431691da85a302e424b42cf8d321b8206bc009096a035a161c4b70586091c166c51b00563b3a161c009096e128c25a85c90cc63e6c0e74227804e089a160c009188d0af604790db1f1213ba15dc3a505590ae600483ac856f002458b42b580122c0a159c009003a014434387d0855f024413842ad80122c52083c009020d0a9e1cd8074854711c4138429d80121f24107826922820832119c74f0b62188c119429b812a09c214cc76102e6442c3918516852f00249db429380121cf2148c47f21f609c2147c0091a350a3611386dd04d50a1ea7c8020821f00240878a06850b00244d542718012189a0dac0090f92017a0c1c4590369027e0048ab480db00d401c8010806301b422585e7031a05a4138809f03061cac2c881630062092401c818484e3179c0c68169013e16440bb816304861e1c0c3426f870609bc0f942418012090400880d10065090600480110ce207e43b38eb10f722014a4f82f48417002450384f11419052600481488413002448941b7836e40b2101c009296506deacd859104ed06963938440827b0024628402982d204440c480750dc2065c28681291da205840d0804d0052116409e9195018d04160d2800481b7002448580110916123c13891d9029901c6004890a803f002400f4053801215e2027c0090f59012e004802d01b6151c310804b2552014c10787c5009e3262029c02d00a6041413440538012036c310804b0416001c10492a90a8e1f243e29141036e211c0ea813b04822794038805300e906de10c83e681b7033c0828010809700242a3804b060e080c06d81b7000a)))) (q (q (ReplayFast.packedGroup 6 0x61c0ec8255009e0ac413b80910369013e35d817f0a9a0ac414580a30376067c0a18187009e179401381cb04e2064431d86d5113e228441488610c8a3d347f18277051e16440b7851b13de2fe405c83a3035105be13880a3056a009c07b816f22da06e49fa41bb84ee061c0ec8255011e06d4158417f8396061c35d828b03060a3c158827703da05fc04781b5874a00ba0bfc1ed04ee028c0a1819f0566013427f9055045e028c08282b1036a02e41d1833b02fd06d627f905529f2182c0dd418783960a2c05181eb027a084c05881b50eea061a0ddc187037631ca0f5c1ed04ee023c0dac0a3016200ba027c2b9051601cc01381cb0146069c0b983b9036a073c77688d90ffe013c13b81ed038e0a3c06c80e3009a11fc75684ff2356137413893a90ae654b40a1819f0c76368a0e7c0a3056d06d605182b70772009c35d828b0d0a02d42a68e8b1d1256f486440a7814e01d2099c13304a906560ca81888187030c0c0402b805609c42e085bf175e2ecc22a84648343009c126405f88e209c40da847104e20684618845b00bd068622a8459186500b60d0802d191106d670a8c3508ae3832050c0a1005d06c608d81c308aa0aacb468d46835f3a4c62984591d1906ae00e84e90569068e0d08c890502383a0cbc4f500e1064613884f300e101960328e16830b028c07b4183804e013a086c10d1ec21e2c3c4867f0aae15440e3900d0b5505a64fe83328253218c138412582ee53e47538f6f006e1ff206dc01f005d01be41e8004805b09ec6a3402780de00b401383a5035d035608881ec81a3163c138402d805a06dc068406f80de0ab204dc3030b62026a00dc261027a006c1de96311869020ea7c8591299a0082034c01100d208d403b80ad1fee3dc495e967904a206ac041827681a718dc147406980ce00440348077015a010406a84ab0016007403b8011008a19f44e3406980ce07ac06d81250296091c03b8011008a46bc23880d3093e142425787f300d22c840f640d380ee004405680d31e2e035409492d70263415c13b412580ce07ac06d801108e2143428380d281fb013c14740db84e2116410f4069805a02d403440c789ce013205ec00b2d8d02c60d883a50161026622c825680bf382c22c8e14807b018c13b40338b7e16e45a2402f817a00bc01e8041096e034c06a86791afe00cc017404d821e028c50e403d817a00f401784c304d500f601e802f004e0a34138850d04d500f612a8125005e4eb405e40338dba017a017c03d04aa026405e802f007e00f4881402f80ee02f4019867d032e036c01e8131034206140568235039e091c03a80d32cc6424c25787f3032205840268243043e084401780c6806703f401941218b6e052c12940db807a049412a403d81b6007403a803d014d036e01e80db001609aa06dc03d0dc2036c03b803d0241036e06d803d04d641c473140db807a036c76882a681b709c411a822308b6087a01ec03d0a16143405e82a700823b44161403d807a017c15f8276807b02f4094807504a2017c3d1802901b614242c782bd2d16598400e828f0cd6053c1208031007a1bfa06dc0bd04e2036c255824281b709c400e80db1da2090a06dc07700ea02f410f82490d8e19f4103815e817b085405e807502d206d411382710576502406d818303450aee05e8075003a19a4158c7210559089e10a8139017a01d410a850d0a1215320dac0bd00ea001410a8227036a143400e824924a601b2113c0bd00223b4476785d900163e6c10a804b0a7e09dc031817c817b02f406781b5044e2abc11382a7848609c2113c1b5042a14342848678836b04e410a40bd817a017c113804b016a06d43938063036609da113c679017b085405e82a70a1a089c1388027049a3b4414642a78266494c37140bd842a1b74135800b017908560b4821504a9089e25486dd044d0a962838270844f141c113827084930a9c0cb424382d20ac40c44215823e05c205ec133017a186c5f6420784be00a2101c597040d04be36e80b480db04bc036411dac220a94036c3f104a900c60bb8288805300c4014806d1cc608540968091055609c2036c031027a01b415d824900ee02b406a850b00ee040c41586e0806300a40f68177042a00d409e82bb049209441018fb30062062499085070dc2498c1218162806305dc09e825505120204138811d031200c431e828e823b060408e8160842b085409e4203801e02a41444029840604f40368028843702bc13b40bb851209da036c24900da00fc1084029849202ec164968b04a20aec06a906f015a01dc10d8237029609dc14485630ae615d4166812d0db600a2166cd7f08da333a164ce6300820b0e7fa807681770aec12482030192032c28582770016302405d813d04a201dc24181cd1ee256d407e42438486061a15dc2bb03da0afe03180b4857700741248075027a085409680a6856311640d04125830204940b44249a56e06140c4813d0492058a155c181031211540d042a78d7a0622135c47104d609c2149c50d04e10a26983850284f310f4138425592da0952137c669054d097615580ce817b1b8492980048013002405e425b80123e7208ac00902290466004811884b300244334255801225ba122c0090b4d01460048050848300242654239801209e2110c009057d07ce004822081a3002406840498012) (q (ReplayFast.packedGroup 6 0x28c07b81e3022a02443b580a3017217942c5851b00a20ac41d180751e120574393818f286e05541ef81f100b600ba0c7c0a3020a1254028415d822a024405180b905620e8c028828f01c20a5c035833f031d01d605180b905620e8c2a6867900e90246158815d022a162c051810500a20f7c55182210d5a249c08787b50e2206ac2a6854104ca4a4c048411583d60ae408a80b52dc603f208ac115003907ae029805083c7028c07b805103d65bd40f141eb8146014405c801503c70a3c0c181d780a60ae200ac051004e1e0400a40ff81e240f2004c1e303ae0ae4051800901e2075c15c80a3207a002206bc0d707360e8407f40d781ae0e4c56e413f827e1b7c00e41e58ac615cc06f400983ba002413e41d383ba084c0e541cf874a0e6c13e41c781e604da0a9c077096e033a04ec153013907060ab801c8377271c370801c837321dc00e41b7804e50fc158417f88fe05fa0c6c0f1031a0fa483541a98052057a0c3c187003905f60be82a2834b05f400e418d87d206320c8c173026d063607881d2830f031413c80de830b023c13c80e282ff09e426e411182221c6a066c1110199025e08880968213044408441398272095209ac13504a904de09b8254812b025412a4089811209520bec29304a9024e049825480fb01f412a4173855e0952065c0cb04a905be285825482d313fc12a41578a0a0952095c12b04a904b60968254810f021c12a40f581ea0952078c0f104a901ee03d8254824f049c12a40eb81d60952076c0ed04a903be077825481e703cc12a40e581ca0952064c0c904a901e603c8254810b021412a40e981d20952073c0e704a905463b881a4829f179410141018cbe0402090c5ad024100ce2d980328287009c118412982ae00ba086c1f91161040e13f802e81f707bc10e40518012014207cc44b0865038e23a827081bf11b413840c58a0209c2060c42304e102562848270811302241384093812609c2048c42504e101f603e827081030204138408d811a09c2047c58d04e1020e11c827c809f0e6c017401788861aaa006c2c70459002602780a30156005c00680a301220adc04780270012053c206828e801b013c0f680a301ee002404882b70e660414047817b001a009c145814f051e16440db8f69209254b4a668fbd003a05140338037027a09c431d8463056a13fc06094f90106131427092cb0aca0252060cf690b2205a4a6d409582f616444dd87330d420c0c3ac409181460024047817b009e03f4048809524ce03dc2bd82711f7a07b204ac783004e0642048c783004e028c0c38009011e03f41df80a3001a069c027926701ee174404882b1018221c404a86f5249103063b085e1004e043428281ec812b002407e80a3011e05ec93380f70ba255b429540918146023c07e800924ce03dc2e88783003a0ac405a8ecd1f32234c37a86450a5605140a8408f809e09da039c6bb01c10036026800d002f013c0f6400d801a0a3c00b8008801b00247a180a30156003400e8027001209dc0bd8591263a3ef409e86d304e10036051800d011e01cc055408fa25e0022006c00d04e210e401380090516028c08282b7009e02ac0d3818304ee0a3c0bd8591263a3da43959049027a00dc15887530ec21cb406290b501060ad427280c9074a209c0c6824f0205013e7a18008802f060c7a182b8801b0ac405182b7001a061401380090ec21d4c3968017111a0a3c0be96a6802f00248108276801b009c00480a3039e003400b857f050a1d4c0bd80911d66492439683110035005e2c68761004e002443a872d0faa1bd400b94331eba028c05540178bae009c46986451e9a14ac0dc80fa801b1a2c14780b7001a197c9f9400d8f4a0032004c0c10352009c004816f0146041415c80df056e0eec02788d511ae22247ef8017027a09cc12a808f051e10bc0c8408fa1ba04a200bc16f01820ae40bb80a3020a06a40138017012a0954abc808f20ae3d2c14780eb0efa03dc0f2872d1066503c23540958012009c0d480a301be0adc1dd804f11ae21b400b816f05161804266807104e2141c04a884d08ee097a06fc0c105723cac0b740c1834e072c0138017014600241dc80e302e6071c40088db009e0adc039c1b701f9013e3458f82802f013c00e4009809e0074004827102fe01340b793e1027a009c2c7828b0352084c00b807302862fa405b843d23d607b200bc16f27c204f4109843d0a021214013858f0516028c16082b709be1c8c1dd825501be01c40dd80c1051e3084a8180f900761dd400b852123a61f2c1198c7881bf009c99b80df0cfe1a5a0ddc16f27c2028c15b85e30b1e04f41a487390776084c013828b01460ac405b8fb101ee146c5fc8d8e82ff05bc0048271009a05fc79582b88353028c035417f859603f60c1828e801300240e7817f004e013c05180ab003a06dc07e419f811e0952004c0090099064647782b08013013c00e80a300d60eec013800905621d8486988d31e9a460403884fd00160aaa0c3c2b10ea602e20b7c02702de09dc0bfc0a300c60ada0b7c2b104ee028c0b78255009e1e0c00e806b07761d4c3b090d30e5a05f64698f4d0bae00248c0877f00e2197c0be806882df028c0f1828482870eec1dc81c081bf028c06c80df1d5a043a027c1cb004e028c02782b71dda234c7a680a3056e23cc158404f80c6) (ReplayFast.packedGroup 6 0x6b406a4001800202540b7801d001a04f431d806f045204b4012400d801a00b400d8001004e05bc00c801f053900b600d800d056200040b784b1025a00f406d82510059006600d800d056200040b7818d04ee067c02e8019007a036c016cd6901c100660cf801b001a00040b78019005a038498c40198032011200fc219003e01b4078825d005a09da00fc19f010e491413b401b856200040b780b5007a009c0b4801b02a2007a01ec00102de00740138095095612c40968669035d007e0138e2e8037009c00f400d800205bc0138169001a1ad406e80b51c5d003602c800d0036067c01e400d800202540b4816f003a04f4272863b00190166000816f003a025402c813d0c7601440c483f31bcd0166000816f003a05a404a84e500b20a3c31b800c80b300f4016c727033e206c0d9402584ae450409d401f83ce0292009c3110021003601382b10cd21b5444f886903ba01340e784390d0e13242cc86cc8003007c000800d0026096c00e80b5004a1844084811c804b004c00080b5001a096c0a8401f801a12fc000801304b6007c03c80b5041d004e000800d0432007c00980bd00b2002c25f805f028e00e4b28922500f604d40729129004207cc55f89b9038a05b2000c00d0432000405e800b097e19c4337802d004a1b5c3a6402d87c200b203ec08504ed00b602c80018002003400f801300de01f425f8011005a425431185d901f101f600e8079019e187426a80332d4a034c12b40798ca24504a05814680b3007c006800b097e051c0ac805e800300340008027053a05446114001803a1e5415881cf000100b60998004803f0034009801f001612fc01680cf225204d2016c01f001a002c060817d0126209a00fc2b1001a004c00e801f005a0004148839b013e32447108275047e45046dc402d8026003400f93792b921354325817f019e03a4136401f801a12fc00880050376398c929810e802f0ac4027839b012606a2006c01300f200741588669005a0324065801f001a12d402c84b702a6005c70f8e171cc6188c31b845b01f20a3c094807b0d45003600980c9003e00b4155800d00bd007e5d681d5037500361588079003a19a4016801f073604140d8800d027a4adc31d8e1e801b052c06480cb00f6081401083350a420b1c00681671c7646d203cc00b00be3dc40058013019201f402f82b1019601e40cf809b0736041410d409b80f6063c983802103ee07ec48a407d975a0754370407980be0ac40ae8029003e0e6c08280af04ee01e41d9402d805a002c0be81e51ee205cc098402d805a024c037c157056100b6065806f0bea12dc02f81e51ee201f4016406f80260ac400e86690192032c0dd8e1f1c2e05540ea86cb2566085cade85fb0e7603ec077817e805b05cc05d40138562055c0518013001612fc01680930332051a016d22503920184016845503ca05cc1124013814601bc06480130dca094415880ff02ad004e06480a300de19c4337801303ea4adc8e0809b23de03fca2840138192028c013800b00de004c02f86d71ee253bc07fc149033e01e40148091003d02c605a8216815701848a080c281470ac40e7801d014e000477984d50c36060405581c904ba00b40b880a302c102ae00e80a70bea00bc065802702be02d40149245031d01be15880ab01fe009c147806f053a3dc4058406f856202c47b88149033e05cc09e863d00de48940e440b1805e013c0c180b0833305240cf922482b3063c91240ab81fe0a3c1588159026e04d40a4819f02ba00a40c1839b015505661478159027a04dc0c7c19f04ed0576372922503410566013801d01c2495a0abc04f00a10556034801f002e007401481a082a309a426a820c828f01840168455039104ce32d84c0823b513c10740c1811203041514115888a03bc26e40978522013202bc05702ee025a087c0930265042630d81ba813f027c343810e8033047406740078032001c007820900620352059c0b300aa0422089c0270225041e3aa8f0b01690316062801c81ef02b406640098012082a05cc0090489020e0048082814b00240de40a38012029203ac0091441016e004898e80a3002413e4049801228aa00bc2b1003e051a00ac29b0411002600a82b1001207ac15c81d902e606d200ac05b0af60ac40048051004e028c00b80d90092039c07a80ed00ea0a3c082810f0122041c6318875002a21c42d2801d10d20f02048d4f900420564042819880eb014400b804901e201ae0c182b880930244028401780a2014c051810500d60ad400482b9030607641478017003a00540b78135026e012406580c900f20a1a00bc2b903060a3c0ec80a3020a01ac15a82b10012014401386bb00ea043c23f8169002e41fc9f684dd0ea602d435285710506012203ac2b1036a10e427682b903060a3c0ec80a3020a016c2bd82b1001201440138067033e04f431d846110aa215c8488645056e318c393804903661c341f3406b89160ac4004805b00a2009c05181eb0572060c147859100d60adc3c0801d0a9a01d427985290b4a419c0a2815080d7002415c8183051e07640d3805b0af60ac42e8851900a2009c0518761228a14a4024801d25761d843c185e1004e01ac12c8fb52216234c21c8883021e11e40ab8298813b03440468081013a0082048c1d903ad002600480a30509016e00480a3050a))) (q (ReplayFast.packedGroup 6 0x13400c800b000e0a3c0028279001a003c02483b5004e038c05b829b027a0d6c1ec8e60800f00040bd82790bc6001c0c2872b0faa00ec58e86810739006600180d10071005600a8011001e009c05b8e1c802b006402682790022000c0478007030a00ec00a800d0516000c00880d51766179c09e80570aee48d439581cb03a60d046ca4019800200340078049076a01c4013801900050046000800d001e01241da8071004e000c2728011018a013400cc68b072a154c00e401180060824000801100060444009c001051e0ac403882c1001e0124013800301aa05dc8898019072e004c37b834d00ea3dbc2c3813c8033000c06a8177051e1644160800d0516003c2de8ea71ede53e409287ed006e05943958336802700042c8800f00920ac403885d5001a0ed4013839707f620fc4208f611e9a3d6479781cb0dea1f52008c00d001e01241da801120b60ac2008c00109ca01c446988611e9a0042006c1dd001a000a008c0270006166c158400f80c60012005c2090005001606a800380060014005801900d60a3a005c0bf00a100160318003801e09dc00782b901fa0014001800b00a2012400782b9076e004400981dd002e03bc16080e90042411c03a904901220ac40e588dd0b79005e0008071009a031c21c868b0039004e0008005000600440288049001e0ae41db82c100e2002c06c80f501ce03b402680c7004211ec21c894102ea411c00e886b00ea19fc43086450b9a45b420b81450926066c32f8591016e04fa002c001002201c4005812b024e004c0ee80f5018e0012009c0010092003c15c8013033e04f40c1828f05621d840058055002201441db82c100e2009c873804d01d202440fe85bc8027003c13b4003801e01f4000801100a2012400782b900e2002c06c8013038201344a0886d11ae077c02d82b100063d641479049039500460d280110112004e09c804100bd004600081a5001e0ae4005805127d641bc0b98138801f00040388049004e002c06c805101e603c402681dd08f60ed434581b711aa235c3f2886d1fbe0804267894109ca15542a4801701e6013402480f103ba1a2c1da80eb01ca0b0406c813900ce05cc049808900b604f40108359053e064c1318145157e07fa005c049004e003c81e800100a20b04005804d010601c40ee82b10ec2439c0d280170269002e0e0800b026a00d4490801b039a171408a400f856209dc000805105721d8400881dd076e01c4013800f21ce01340e08135026e067c028802703ce073c014401180a20ae49f582b10022067c02740118002014403882b9076e009c9f58183051e007c026800f0872031c00e867f0562164409e8023009e04b40128341069a079c0e585bd00223da400987d4804b0144158839b02c5008e09a8e1d00520fcc263401f800207040dc8135026e121cb2f401d9ece06da00dc9210511003e0d28190801707040e34009809e0ac2003c08f030d001600080c300c21d2c0a640018012001c002800b054600b414d80810002003c16080d500623dc425f8827019e0aa48944009856200140058007039e0aaa002c001003613e400380050012088c01f80f700c9006e00280010036010407b80050036001c00480a70002019400e803d056100760208007000200bc0bf401b800e00240dd80a7000217cc604801b032a019403b81010d9613c4715801f0abe15c413c80d70316059c3ca83070eb25b3200dc009000e000402f909501ee0012004c005000e000425b805f006a03dc0028007000212dc02f80350972006c00e823d03620744115811b0386092c00f8279004a1e44004401f800e037c0478072803b00140038001096e017c01a84a50972007c090802b0c9a002674f80cc800b001c00082b1003a029c0dd814d000a0e6c27c925302fe002200ec2b1000e000400e84f90066008c067925302fe045c01ec39b001100e60f4805a8067000427c84f1000e025a017c0a9019900b61048000804b1aec541401d8d7602aa005c00b0039002635d800880471aec26a401f8d763ba200dc6bb26f100663dc801c80231b7400e400f811a0822003c0070002003602980d4800f006400381f50019001e00c8007005e008c0238043007e003c002861d095a08ec2458027041e1b74097803301c2056c26a804b0e725a94b1981bf03b6184c08c841d109e22ac38186e706f20a82007c019007e011c003800f003e00441524019800e042c00c84b1225201b200cc00700d2036a006c00d0032006c00fc00f000e0284000801d056219a408f8c8e803703dc0004019801e001c00082a5001603dc008c0a10346116409d400f800e0004258914122521b74089400d800e003425484b1020608ec00780990549003e0068007096212b4000815b004e0a7419a820902f23a9a006c005095e08dc00380010562036c066804f029602a474f81230ed602e427e80270161001e006803903ea001a006c10b257a00440b584ad0ca2053c0978142800f0004003810b257a00440078f62800f001c00c84fd004e003400080d50412179c00d801f04d2083c256849d25c2043200fc6dd000a02dc0598b20803705dc2c8819d0a8e1d5482b86dd0166001200cc0270002012c14e81070411001e00080cd1ee2001a006c521000200340108019015a12c411b40198282099c007d129000d00362e0800f00aa) (q (ReplayFast.packedGroup 3 0xcae7826e8007014400182090002000c00281970022060400385bd072e0ac2003c0090002000c00281970022001c00581cb001a0d146f2400d800a00340078049076a004c00b400b811601fc0088003000a0354006800f00920ed400b82c1058a1ff400d4007800a00340078049076a005c09e800706b6004a003c0010022000c002819701aa00340078049076a001c0e583d91cb1001e000813d000600140cb8011001a0a2c18e82130eea3652002c00100220034007804900e20b04001801509d6013413c8019001600140e580e305620a6c09e81e1052a0ae42de817722260272002c001002201c4001801509d6) (ReplayFast.packedGroup 0 0x2882b10002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37233 : (runProg 6 (evenMask 217) (s37233,get4 s37233 0) p37233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h24 h48 h78 h88 h92 h93 h112 h116 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37233 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z907,(R (R (R Z5133 u48 48) u78 78) u112 112),Z907,Z907⟩,⟨(R (R Z1673 u88 88) u92 92),Z6716,(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u113 Z2516 113),(R (R Z7660 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z176,Z3719,Z176,Z176⟩,⟨(R u22 Z1115 22),(R (R Z5358 u48 48) u112 112),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u109 Z1924 109),(R (R Z6971 u24 24) u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2789,Z7792,Z2789,Z2789⟩⟩,⟨⟨Z345,(R (R (R Z4172 u48 48) u78 78) u112 112),Z345,Z345⟩,⟨Z1339,(R Z5759 u126 126),Z1339,Z1339⟩,⟨Z2081,(R (R Z7237 u24 24) u88 88),Z2081,Z2081⟩,Z2965⟩,⟨⟨(R u107 Z556 107),(R (R Z4895 u48 48) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1509 93),Z6226,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u43 Z2250 43),Z7488,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3184⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3553,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R (R (R Z5178 u48 48) u78 78) u112 112),Z969,Z969⟩,⟨Z1769,(R (R Z6794 u24 24) u88 88),Z1769,Z1769⟩,⟨(R u113 Z2557 113),(R (R (R Z7679 u24 24) u88 88) u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z193,Z3827,Z193,Z193⟩,⟨(R Z1173 u24 24),Z5402,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1975,(R Z6993 u92 92),Z1975,Z1975⟩,Z2827⟩,⟨⟨Z366,(R (R Z4569 u48 48) u112 112),Z366,Z366⟩,⟨Z1362,(R (R Z5802 u48 48) u112 112),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7264,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4974 u48 48) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u22 Z1537 22),(R (R Z6450 u24 24) u88 88),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u45 Z2307 45),Z7536,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z997,Z5234,Z997,Z997⟩,⟨(R u107 Z1819 107),(R Z6844 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2650,Z7702,Z2650,Z2650⟩⟩,⟨⟨Z262,Z3873,Z262,Z262⟩,⟨(R Z1279 u29 29),(R (R Z5577 u48 48) u112 112),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z1993,Z7092,Z1993,Z1993⟩,Z2843⟩,⟨⟨(R u65 Z440 65),(R (R Z4705 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1418,(R (R Z5853 u48 48) u112 112),Z1418,Z1418⟩,⟨Z2205,(R (R (R Z7424 u24 24) u88 88) u92 92),Z2205,Z2205⟩,Z3070⟩,⟨⟨Z724,(R (R (R Z5049 u48 48) u112 112) u126 126),Z724,Z724⟩,⟨(R Z1593 u29 29),(R (R Z6486 u24 24) u88 88),(R Z1593 u29 29),(R Z1593 u29 29)⟩,⟨(R u109 Z2324 109),Z7587,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1041 u88 88) u92 92) u116 116),Z5300,(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,⟨Z1862,Z6915,Z1862,Z1862⟩,⟨Z2736,(R Z7747 u92 92),Z2736,Z2736⟩⟩,⟨⟨Z314,Z3988,Z314,Z314⟩,⟨Z1314,(R (R Z5643 u48 48) u112 112),Z1314,Z1314⟩,⟨Z2047,Z7198,Z2047,Z2047⟩,(R (R Z2889 u88 88) u116 116)⟩,⟨⟨(R Z506 u78 78),(R (R Z4821 u48 48) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1435,Z6036,Z1435,Z1435⟩,⟨(R u107 Z2229 107),(R Z7444 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u16 Z785 16),(R Z5079 u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1614 93),Z6594,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7644 u24 24) u88 88) u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z931 u86 86),(R Z5151 u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),Z6722,(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2520 113),(R (R Z7665 u24 24) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z180,Z3735,Z180,Z180⟩,⟨(R (R u22 Z1121 22) u24 24),Z5376,(R (R u22 Z1121 22) u24 24),(R (R u22 Z1121 22) u24 24)⟩,⟨Z1939,(R (R Z6975 u24 24) u88 88),Z1939,Z1939⟩,⟨Z2801,Z7814,Z2801,Z2801⟩⟩,⟨⟨Z349,(R (R Z4236 u48 48) u112 112),Z349,Z349⟩,⟨Z1343,Z5771,Z1343,Z1343⟩,⟨Z2088,Z7246,Z2088,Z2088⟩,Z2982⟩,⟨⟨Z565,(R Z4908 u78 78),Z565,Z565⟩,⟨(R u93 Z1515 93),Z6308,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u107 Z2271 107),(R (R Z7504 u24 24) u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3234⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,(R (R (R (R Z5185 u48 48) u78 78) u112 112) u126 126),Z979,Z979⟩,⟨Z1774,(R (R Z6818 u24 24) u88 88),Z1774,Z1774⟩,⟨(R u49 Z2588 49),(R (R Z7683 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3831,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1188,(R (R (R Z5410 u48 48) u112 112) u126 126),Z1188,Z1188⟩,⟨Z1981,Z7002,Z1981,Z1981⟩,Z2831⟩,⟨⟨Z383,(R (R Z4604 u48 48) u112 112),Z383,Z383⟩,⟨Z1385,(R (R Z5810 u48 48) u112 112),Z1385,Z1385⟩,⟨Z2177,Z7291,Z2177,Z2177⟩,(R u107 Z3033 107)⟩,⟨⟨(R u45 Z627 45),Z4999,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R Z6458 u24 24) u88 88),(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126)⟩,⟨(R u45 Z2311 45),(R (R Z7567 u24 24) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3268⟩⟩,⟨⟨⟨Z87,Z3632,Z87,Z87⟩,⟨Z1004,(R Z5245 u126 126),Z1004,Z1004⟩,⟨Z1833,Z6850,Z1833,Z1833⟩,⟨(R u49 Z2694 49),Z7728,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z277,Z3877,Z277,Z277⟩,⟨(R u93 Z1287 93),Z5590,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2017,(R (R Z7111 u24 24) u88 88),Z2017,Z2017⟩,Z2852⟩,⟨⟨Z472,(R Z4754 u78 78),Z472,Z472⟩,⟨Z1422,(R (R Z5863 u48 48) u112 112),Z1422,Z1422⟩,⟨(R u43 Z2212 43),(R (R Z7428 u24 24) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3076⟩,⟨⟨Z761,(R Z5060 u78 78),Z761,Z761⟩,⟨(R u93 Z1602 93),Z6520,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 Z2328 109),Z7617,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨⟨Z158,Z3680,Z158,Z158⟩,⟨(R u93 Z1083 93),(R (R (R Z5305 u48 48) u112 112) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1876,(R Z6936 u92 92),Z1876,Z1876⟩,⟨(R u22 Z2749 22),(R Z7764 u92 92),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z330,(R Z4052 u78 78),Z330,Z330⟩,⟨Z1318,(R (R Z5667 u48 48) u112 112),Z1318,Z1318⟩,⟨Z2052,(R (R Z7215 u24 24) u88 88),Z2052,Z2052⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z510 u78 78),Z4841,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1495 93),Z6066,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2234 107),(R Z7450 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u16 Z794 16),(R (R Z5086 u78 78) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1618,Z6626,Z1618,Z1618⟩,⟨(R u49 Z2490 49),(R (R (R Z7648 u24 24) u88 88) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,(R (R Z5155 u78 78) u126 126),Z936,Z936⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6739,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z7671 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z185,Z3769,Z185,Z185⟩,⟨Z1161,(R Z5380 u126 126),Z1161,Z1161⟩,⟨Z1962,(R (R Z6979 u24 24) u88 88),Z1962,Z1962⟩,⟨Z2816,Z7832,Z2816,Z2816⟩⟩,⟨⟨Z353,(R (R Z4294 u48 48) u112 112),Z353,Z353⟩,⟨Z1353,(R (R Z5779 u48 48) u112 112),Z1353,Z1353⟩,⟨(R Z2097 u112 112),(R Z7253 u92 92),(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z2992⟩,⟨⟨(R u16 Z582 16),Z4925,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1519,(R Z6332 u116 116),Z1519,Z1519⟩,⟨(R u107 Z2278 107),(R Z7522 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3239⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z984,(R (R Z5190 u78 78) u126 126),Z984,Z984⟩,⟨Z1780,(R (R Z6822 u24 24) u88 88),Z1780,Z1780⟩,⟨(R u113 Z2616 113),(R (R Z7687 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3859,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1193,(R (R Z5516 u48 48) u112 112),Z1193,Z1193⟩,⟨Z1985,Z7008,Z1985,Z1985⟩,Z2835⟩,⟨⟨(R Z401 u80 80),(R (R Z4674 u48 48) u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1409 u92 92),(R (R Z5829 u48 48) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2193,(R Z7406 u116 116),Z2193,Z2193⟩,(R u107 Z3042 107)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5024 u48 48) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1579,(R (R Z6468 u24 24) u88 88),Z1579,Z1579⟩,⟨(R u109 Z2315 109),(R (R Z7571 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3275⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1014 u24 24),(R (R Z5272 u48 48) u112 112),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1843,Z6867,Z1843,Z1843⟩,⟨(R u113 Z2714 113),(R Z7737 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3881,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1304,(R (R Z5612 u48 48) u112 112),Z1304,Z1304⟩,⟨Z2022,Z7125,Z2022,Z2022⟩,(R Z2864 u24 24)⟩,⟨⟨Z485,(R Z4765 u78 78),Z485,Z485⟩,⟨Z1426,(R (R Z5867 u48 48) u112 112),Z1426,Z1426⟩,⟨(R u43 Z2217 43),(R (R Z7432 u24 24) u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3090⟩,⟨⟨(R Z774 u80 80),(R Z5066 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1606,(R Z6564 u92 92),Z1606,Z1606⟩,⟨(R u45 Z2336 45),(R (R Z7634 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3337⟩⟩,⟨⟨⟨Z164,Z3707,Z164,Z164⟩,⟨(R u22 Z1101 22),Z5333,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z1886 u116 116),Z6945,(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨Z2772,Z7776,Z2772,Z2772⟩⟩,⟨⟨Z334,(R (R Z4102 u48 48) u112 112),Z334,Z334⟩,⟨Z1322,(R (R Z5688 u48 48) u112 112),Z1322,Z1322⟩,⟨Z2059,(R (R (R Z7228 u24 24) u88 88) u92 92),Z2059,Z2059⟩,(R u113 Z2937 113)⟩,⟨⟨(R u43 Z522 43),Z4865,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1499 93),(R (R Z6122 u24 24) u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u107 Z2238 107),Z7457,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3169⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5110 u48 48) u78 78) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u16 Z1631 16),(R Z6680 u116 116),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2508 113),(R (R Z7652 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3534,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,(R (R (R Z5167 u48 48) u78 78) u112 112),Z958,Z958⟩,⟨Z1754,(R (R Z6781 u24 24) u88 88),Z1754,Z1754⟩,⟨(R u113 Z2553 113),(R (R Z7675 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z189,Z3800,Z189,Z189⟩,⟨Z1166,Z5389,Z1166,Z1166⟩,⟨Z1969,Z6984,Z1969,Z1969⟩,⟨Z2820,Z7852,Z2820,Z2820⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4450 u48 48) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1358,(R Z5784 u126 126),Z1358,Z1358⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7258,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2997 u126 126)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4942,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u22 Z1533 22),(R (R Z6356 u24 24) u88 88),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u45 Z2299 45),(R Z7527 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3586,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,Z5198,Z989,Z989⟩,⟨(R u43 Z1789 43),(R (R Z6826 u24 24) u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2646,(R Z7694 u92 92),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z239 65),Z3863,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1198 u88 88),(R (R Z5561 u48 48) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1989,Z7036,Z1989,Z1989⟩,Z2839⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4698 u48 48) u112 112),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1414,(R (R Z5843 u48 48) u112 112),Z1414,Z1414⟩,⟨Z2201,Z7412,Z2201,Z2201⟩,Z3052⟩,⟨⟨(R u16 Z683 16),(R (R Z5037 u48 48) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1589,(R (R (R Z6476 u24 24) u88 88) u116 116),Z1589,Z1589⟩,⟨(R u109 Z2320 109),(R (R Z7575 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3295⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3654,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R Z5287 u48 48) u112 112),(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,⟨Z1853,Z6892,Z1853,Z1853⟩,⟨(R u113 Z2725 113),(R Z7742 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨Z1310,(R Z5630 u126 126),Z1310,Z1310⟩,⟨Z2041,(R (R Z7190 u24 24) u88 88),Z2041,Z2041⟩,Z2869⟩,⟨⟨Z499,(R (R Z4779 u48 48) u112 112),Z499,Z499⟩,⟨Z1430,(R (R Z5982 u24 24) u88 88),Z1430,Z1430⟩,⟨(R u43 Z2225 43),Z7440,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z3102 u92 92) u116 116)⟩,⟨⟨(R u16 Z779 16),(R Z5072 u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1610 93),(R Z6582 u116 116),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 Z2360 109),(R (R Z7640 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3357⟩⟩,⟨⟨⟨Z172,Z3713,Z172,Z172⟩,⟨(R u22 Z1105 22),Z5342,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1890,Z6958,Z1890,Z1890⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7782 u116 116),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨Z341,(R Z4152 u78 78),Z341,Z341⟩,⟨Z1326,(R (R (R Z5700 u48 48) u112 112) u126 126),Z1326,Z1326⟩,⟨Z2068,(R (R (R Z7233 u24 24) u88 88) u116 116),Z2068,Z2068⟩,Z2958⟩,⟨⟨(R u107 Z547 107),(R (R Z4884 u48 48) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1504 93),(R (R Z6186 u24 24) u88 88),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨Z2242,Z7464,Z2242,Z2242⟩,Z3179⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5122 u48 48) u78 78) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1644 16),Z6708,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2512 113),(R (R Z7656 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3473,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z923,(R Z5135 u78 78),Z923,Z923⟩,⟨(R (R Z1674 u80 80) u92 92),Z6718,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2517 113),(R (R Z7661 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z177,Z3721,Z177,Z177⟩,⟨(R (R u22 Z1116 22) u24 24),Z5360,(R (R u22 Z1116 22) u24 24),(R (R u22 Z1116 22) u24 24)⟩,⟨(R u109 Z1925 109),(R (R (R Z6972 u24 24) u88 88) u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2795,Z7795,Z2795,Z2795⟩⟩,⟨⟨Z346,(R (R Z4233 u48 48) u112 112),Z346,Z346⟩,⟨Z1340,(R (R Z5763 u48 48) u112 112),Z1340,Z1340⟩,⟨Z2082,(R Z7238 u92 92),Z2082,Z2082⟩,Z2970⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4896 u48 48) u112 112) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1510 93),Z6230,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u43 Z2251 43),(R (R Z7489 u24 24) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3211⟩⟩,⟨⟨⟨Z35,Z3564,Z35,Z35⟩,⟨Z970,(R (R Z5181 u78 78) u126 126),Z970,Z970⟩,⟨Z1770,Z6797,Z1770,Z1770⟩,⟨(R u113 Z2558 113),(R (R (R Z7680 u24 24) u88 88) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z194,Z3828,Z194,Z194⟩,⟨Z1185,(R (R Z5403 u48 48) u112 112),Z1185,Z1185⟩,⟨Z1976,(R Z6997 u92 92),Z1976,Z1976⟩,Z2828⟩,⟨⟨(R u16 Z368 16),(R (R Z4570 u48 48) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1365,(R (R Z5807 u48 48) u112 112),Z1365,Z1365⟩,⟨Z2155,Z7271,Z2155,Z2155⟩,(R u43 Z3018 43)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4986 u48 48) u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1538,(R (R Z6452 u24 24) u88 88),Z1538,Z1538⟩,⟨(R u45 Z2308 45),(R Z7541 u116 116),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z998,Z5241,Z998,Z998⟩,⟨(R u107 Z1827 107),(R Z6846 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2651,Z7703,Z2651,Z2651⟩⟩,⟨⟨(R u22 Z263 22),Z3874,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u93 Z1281 93),(R (R Z5578 u48 48) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1994,(R (R Z7095 u24 24) u88 88),Z1994,Z1994⟩,Z2845⟩,⟨⟨Z455,(R (R Z4706 u48 48) u112 112),Z455,Z455⟩,⟨Z1419,(R (R Z5854 u48 48) u112 112),Z1419,Z1419⟩,⟨Z2206,(R (R Z7425 u24 24) u88 88),Z2206,Z2206⟩,Z3073⟩,⟨⟨(R u16 Z726 16),(R (R Z5050 u48 48) u112 112),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u93 Z1599 93),(R (R Z6490 u24 24) u88 88),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 Z2325 109),(R Z7593 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3313 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3674,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1042,(R Z5301 u126 126),Z1042,Z1042⟩,⟨Z1863,Z6932,Z1863,Z1863⟩,⟨(R u22 Z2743 22),(R Z7752 u92 92),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨Z320,Z4012,Z320,Z320⟩,⟨Z1315,(R (R Z5644 u48 48) u112 112),Z1315,Z1315⟩,⟨Z2048,Z7200,Z2048,Z2048⟩,(R (R Z2891 u88 88) u116 116)⟩,⟨⟨(R Z507 u78 78),(R (R Z4833 u48 48) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1439,Z6044,Z1439,Z1439⟩,⟨(R u107 Z2230 107),(R Z7445 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u16 Z788 16),(R (R (R Z5083 u48 48) u78 78) u112 112),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1615,Z6596,Z1615,Z1615⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7645 u24 24) u88 88) u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z932 u86 86),(R (R (R Z5152 u48 48) u78 78) u112 112),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6727,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z7667 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z181,Z3756,Z181,Z181⟩,⟨Z1148,(R (R Z5377 u48 48) u112 112),Z1148,Z1148⟩,⟨Z1943,(R (R Z6976 u24 24) u88 88),Z1943,Z1943⟩,⟨Z2807,Z7816,Z2807,Z2807⟩⟩,⟨⟨Z350,Z4274,Z350,Z350⟩,⟨Z1350,(R Z5772 u126 126),Z1350,Z1350⟩,⟨Z2091,Z7247,Z2091,Z2091⟩,Z2986⟩,⟨⟨(R u16 Z576 16),(R Z4909 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1516 93),(R Z6310 u92 92),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u107 Z2272 107),(R (R (R Z7507 u24 24) u88 88) u116 116),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3235⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R (R (R Z5186 u48 48) u78 78) u112 112),Z980,Z980⟩,⟨Z1775,(R (R (R Z6819 u24 24) u88 88) u92 92),Z1775,Z1775⟩,⟨(R u113 Z2612 113),(R (R Z7684 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3847,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1190,(R (R Z5411 u48 48) u112 112),Z1190,Z1190⟩,⟨Z1982,(R Z7004 u116 116),Z1982,Z1982⟩,Z2832⟩,⟨⟨Z386,(R (R Z4632 u48 48) u112 112),Z386,Z386⟩,⟨Z1397,(R (R Z5818 u48 48) u112 112),Z1397,Z1397⟩,⟨Z2178,Z7292,Z2178,Z2178⟩,(R u107 Z3035 107)⟩,⟨⟨(R u109 Z657 109),(R (R Z5016 u48 48) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1572,(R (R Z6460 u24 24) u88 88),Z1572,Z1572⟩,⟨(R u45 Z2312 45),(R (R (R Z7568 u24 24) u88 88) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3269⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨Z1005,Z5250,Z1005,Z1005⟩,⟨Z1837,(R Z6851 u116 116),Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z7732,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z286,Z3878,Z286,Z286⟩,⟨Z1290,(R (R Z5593 u48 48) u112 112),Z1290,Z1290⟩,⟨Z2018,(R (R Z7114 u24 24) u88 88),Z2018,Z2018⟩,Z2857⟩,⟨⟨Z475,(R Z4756 u78 78),Z475,Z475⟩,⟨Z1423,(R (R (R Z5864 u48 48) u112 112) u126 126),Z1423,Z1423⟩,⟨(R u43 Z2213 43),(R (R (R Z7429 u24 24) u88 88) u116 116),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3077⟩,⟨⟨Z764,(R Z5061 u78 78),Z764,Z764⟩,⟨Z1603,Z6528,Z1603,Z1603⟩,⟨Z2329,Z7622,Z2329,Z2329⟩,Z3317⟩⟩,⟨⟨⟨Z159,Z3682,Z159,Z159⟩,⟨(R u93 Z1088 93),(R (R Z5306 u48 48) u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1878,Z6937,Z1878,Z1878⟩,⟨(R u22 Z2750 22),(R Z7765 u92 92),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z331,Z4060,Z331,Z331⟩,⟨Z1319,Z5669,Z1319,Z1319⟩,⟨Z2053,Z7223,Z2053,Z2053⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z511 u78 78),(R (R Z4844 u48 48) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1496 93),Z6074,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u107 Z2235 107),(R Z7451 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R u16 Z803 16) u48 48),(R Z5103 u78 78),(R (R u16 Z803 16) u48 48),(R (R u16 Z803 16) u48 48)⟩,⟨Z1623,Z6628,Z1623,Z1623⟩,⟨(R u49 Z2505 49),(R (R (R Z7649 u24 24) u88 88) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z941,(R Z5156 u78 78),Z941,Z941⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6752 u24 24) u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7672 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z186,Z3773,Z186,Z186⟩,⟨Z1163,Z5381,Z1163,Z1163⟩,⟨Z1964,(R (R Z6980 u24 24) u88 88),Z1964,Z1964⟩,⟨Z2817,(R Z7845 u116 116),Z2817,Z2817⟩⟩,⟨⟨Z354,(R (R Z4296 u48 48) u112 112),Z354,Z354⟩,⟨(R Z1354 u92 92),(R (R Z5780 u48 48) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2099 u112 112),(R Z7255 u92 92),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(R Z2993 u126 126)⟩,⟨⟨Z589,(R (R Z4932 u48 48) u112 112),Z589,Z589⟩,⟨(R u22 Z1530 22),Z6336,(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R Z2294 u112 112),(R Z7523 u92 92),(R Z2294 u112 112),(R Z2294 u112 112)⟩,Z3241⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3581,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z985,Z5194,Z985,Z985⟩,⟨Z1781,(R (R Z6823 u24 24) u88 88),Z1781,Z1781⟩,⟨(R u113 Z2617 113),(R Z7688 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),(R (R Z5527 u48 48) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1986,Z7012,Z1986,Z1986⟩,Z2836⟩,⟨⟨(R Z402 u88 88),(R (R Z4676 u48 48) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1410 u92 92),(R (R (R Z5830 u48 48) u112 112) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2195,Z7407,Z2195,Z2195⟩,(R u107 Z3044 107)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5031 u48 48) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1580,(R (R Z6470 u24 24) u88 88),Z1580,Z1580⟩,⟨(R u109 Z2316 109),(R (R Z7572 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1015 u24 24),(R Z5275 u126 126),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1847,Z6880,Z1847,Z1847⟩,⟨(R u113 Z2718 113),(R Z7738 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3882,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1307,(R Z5615 u126 126),Z1307,Z1307⟩,⟨Z2028,(R Z7134 u92 92),Z2028,Z2028⟩,(R Z2865 u24 24)⟩,⟨⟨Z488,(R Z4767 u78 78),Z488,Z488⟩,⟨Z1427,(R (R (R Z5868 u48 48) u112 112) u126 126),Z1427,Z1427⟩,⟨(R u43 Z2222 43),(R (R Z7433 u24 24) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3099 u116 116)⟩,⟨⟨(R Z775 u80 80),(R (R (R Z5068 u48 48) u78 78) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1607,(R Z6568 u92 92),Z1607,Z1607⟩,⟨(R u45 Z2337 45),(R (R Z7636 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3339⟩⟩,⟨⟨⟨Z165,Z3708,Z165,Z165⟩,⟨(R u22 Z1102 22),(R (R Z5335 u48 48) u112 112),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z1887 u116 116),(R (R Z6947 u24 24) u88 88),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨(R Z2781 u126 126),(R Z7777 u116 116),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z335,(R (R Z4103 u48 48) u112 112),Z335,Z335⟩,⟨Z1323,(R (R Z5693 u48 48) u112 112),Z1323,Z1323⟩,⟨Z2061,(R (R Z7229 u24 24) u88 88),Z2061,Z2061⟩,Z2942⟩,⟨⟨(R u43 Z531 43),(R (R Z4871 u48 48) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1500 93),(R (R Z6124 u24 24) u88 88),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u107 Z2239 107),Z7458,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3171⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5114 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1637 16),Z6694,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2509 113),(R (R Z7653 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3539,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z959,(R Z5169 u78 78),Z959,Z959⟩,⟨Z1755,(R Z6783 u92 92),Z1755,Z1755⟩,⟨(R u113 Z2554 113),(R (R Z7676 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z190,Z3823,Z190,Z190⟩,⟨Z1167,(R (R Z5392 u48 48) u112 112),Z1167,Z1167⟩,⟨Z1970,Z6988,Z1970,Z1970⟩,Z2821⟩,⟨⟨Z360,(R (R Z4452 u48 48) u112 112),Z360,Z360⟩,⟨(R Z1359 u92 92),(R Z5786 u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7260 u116 116),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2998 u126 126)⟩,⟨⟨(R Z613 u80 80),(R (R Z4947 u48 48) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u22 Z1534 22),(R (R Z6402 u24 24) u88 88),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u45 Z2300 45),(R Z7528 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3608,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z991,(R (R Z5203 u48 48) u112 112),Z991,Z991⟩,⟨(R u43 Z1792 43),(R (R Z6828 u24 24) u88 88),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2647,(R Z7695 u92 92),Z2647,Z2647⟩⟩,⟨⟨Z244,Z3864,Z244,Z244⟩,⟨(R Z1199 u88 88),(R (R Z5567 u48 48) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1990,(R (R Z7041 u24 24) u88 88),Z1990,Z1990⟩,Z2840⟩,⟨⟨(R u1 Z414 1),(R (R Z4700 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1415,(R (R Z5844 u48 48) u112 112),Z1415,Z1415⟩,⟨Z2202,(R Z7413 u92 92),Z2202,Z2202⟩,Z3063⟩,⟨⟨(R u16 Z685 16),(R (R Z5042 u48 48) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1590,(R (R Z6478 u24 24) u88 88),Z1590,Z1590⟩,⟨(R u109 Z2321 109),(R (R Z7576 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3656,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R (R Z5293 u48 48) u112 112),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1856,(R (R Z6905 u24 24) u88 88),Z1856,Z1856⟩,⟨(R u113 Z2726 113),(R Z7744 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z308,Z3886,Z308,Z308⟩,⟨Z1311,(R (R Z5633 u48 48) u112 112),Z1311,Z1311⟩,⟨Z2043,Z7191,Z2043,Z2043⟩,Z2874⟩,⟨⟨Z500,Z4785,Z500,Z500⟩,⟨Z1431,(R (R Z5984 u24 24) u88 88),Z1431,Z1431⟩,⟨(R u107 Z2226 107),Z7441,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3103 u92 92) u116 116)⟩,⟨⟨(R u16 Z780 16),(R Z5075 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1611 93),(R Z6584 u116 116),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R Z7641 u24 24) u88 88),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,Z3359⟩⟩,⟨⟨⟨Z173,Z3715,Z173,Z173⟩,⟨(R u22 Z1112 22),(R (R Z5347 u48 48) u112 112),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u45 Z1892 45),(R (R Z6959 u24 24) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2785 u86 86) u126 126),Z7783,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z342,(R (R (R Z4169 u48 48) u78 78) u112 112),Z342,Z342⟩,⟨Z1327,(R (R Z5701 u48 48) u112 112),Z1327,Z1327⟩,⟨Z2076,(R (R Z7234 u24 24) u88 88),Z2076,Z2076⟩,Z2959⟩,⟨⟨(R u107 Z548 107),(R (R Z4889 u48 48) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1505 93),(R (R Z6188 u24 24) u88 88),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u43 Z2244 43),Z7475,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3180⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5124 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1647 u24 24),Z6710,(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u113 Z2513 113),(R (R Z7657 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,(R (R Z5136 u78 78) u126 126),Z924,Z924⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R Z6719 u24 24) u88 88),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R (R (R Z7662 u24 24) u88 88) u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z178,Z3722,Z178,Z178⟩,⟨(R (R u22 Z1119 22) u24 24),Z5362,(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨(R u109 Z1930 109),(R (R Z6973 u24 24) u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2796,Z7796,Z2796,Z2796⟩⟩,⟨⟨Z347,(R (R Z4234 u48 48) u112 112),Z347,Z347⟩,⟨Z1341,Z5765,Z1341,Z1341⟩,⟨Z2085,Z7239,Z2085,Z2085⟩,Z2975⟩,⟨⟨(R u107 Z558 107),(R (R Z4897 u48 48) u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1513 93),(R (R Z6302 u24 24) u88 88),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u43 Z2252 43),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3220⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,(R (R (R Z5183 u48 48) u78 78) u112 112),Z971,Z971⟩,⟨Z1771,(R Z6801 u116 116),Z1771,Z1771⟩,⟨(R u49 Z2576 49),(R (R (R Z7681 u24 24) u88 88) u116 116),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3829,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1186,(R (R Z5408 u48 48) u112 112),Z1186,Z1186⟩,⟨Z1979,(R Z6999 u92 92),Z1979,Z1979⟩,Z2829⟩,⟨⟨(R u16 Z371 16),(R (R Z4572 u48 48) u112 112),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1371,(R (R Z5808 u48 48) u112 112),Z1371,Z1371⟩,⟨Z2175,Z7279,Z2175,Z2175⟩,(R u107 Z3028 107)⟩,⟨⟨Z618,Z4992,Z618,Z618⟩,⟨(R u22 Z1539 22),(R (R (R Z6454 u24 24) u88 88) u92 92),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u45 Z2309 45),Z7545,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z999,(R (R Z5242 u48 48) u112 112),Z999,Z999⟩,⟨(R u107 Z1828 107),(R Z6847 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2653,Z7704,Z2653,Z2653⟩⟩,⟨⟨(R u22 Z267 22),Z3875,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1283,(R (R (R Z5579 u48 48) u112 112) u126 126),Z1283,Z1283⟩,⟨Z1995,(R (R (R Z7108 u24 24) u88 88) u92 92),Z1995,Z1995⟩,Z2846⟩,⟨⟨Z459,(R (R Z4708 u48 48) u112 112),Z459,Z459⟩,⟨Z1420,(R (R (R Z5855 u48 48) u112 112) u126 126),Z1420,Z1420⟩,⟨(R u43 Z2210 43),(R (R Z7426 u24 24) u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3074⟩,⟨⟨(R u16 Z732 16),(R Z5052 u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1600 93),(R (R Z6492 u24 24) u88 88),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u109 Z2326 109),(R Z7596 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨⟨Z139,Z3675,Z139,Z139⟩,⟨(R Z1068 u29 29),(R (R Z5303 u48 48) u112 112),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1867,(R (R Z6934 u24 24) u88 88),Z1867,Z1867⟩,⟨Z2745,(R Z7755 u92 92),Z2745,Z2745⟩⟩,⟨⟨Z328,(R (R Z4030 u48 48) u112 112),Z328,Z328⟩,⟨Z1316,(R (R (R Z5645 u48 48) u112 112) u126 126),Z1316,Z1316⟩,⟨Z2049,Z7201,Z2049,Z2049⟩,(R (R Z2892 u88 88) u116 116)⟩,⟨⟨(R Z508 u78 78),Z4835,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1493 93),(R (R Z6054 u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2232 107),(R (R Z7448 u92 92) u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u16 Z789 16),(R Z5084 u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1616,Z6600,Z1616,Z1616⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7646 u24 24) u88 88) u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,(R Z5153 u78 78),Z933,Z933⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6729,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2523 49),(R (R (R Z7668 u24 24) u88 88) u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z182,Z3763,Z182,Z182⟩,⟨Z1159,Z5378,Z1159,Z1159⟩,⟨Z1956,(R (R (R Z6977 u24 24) u88 88) u116 116),Z1956,Z1956⟩,⟨Z2809,Z7829,Z2809,Z2809⟩⟩,⟨⟨Z351,Z4276,Z351,Z351⟩,⟨Z1351,(R (R Z5774 u48 48) u112 112),Z1351,Z1351⟩,⟨Z2094,(R Z7248 u92 92),Z2094,Z2094⟩,Z2987⟩,⟨⟨(R u16 Z577 16),(R Z4911 u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1517 93),(R Z6312 u92 92),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u107 Z2276 107),(R (R Z7508 u24 24) u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3236⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z981,(R (R Z5188 u78 78) u126 126),Z981,Z981⟩,⟨Z1776,(R (R Z6820 u24 24) u88 88),Z1776,Z1776⟩,⟨(R u113 Z2613 113),(R (R Z7685 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1191,Z5414,Z1191,Z1191⟩,⟨Z1983,Z7005,Z1983,Z1983⟩,Z2833⟩,⟨⟨Z392,(R (R Z4654 u48 48) u112 112),Z392,Z392⟩,⟨(R Z1407 u92 92),(R (R Z5823 u48 48) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2179,(R (R Z7399 u24 24) u88 88),Z2179,Z2179⟩,(R u107 Z3037 107)⟩,⟨⟨(R u109 Z659 109),Z5018,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1577,(R (R Z6464 u24 24) u88 88),Z1577,Z1577⟩,⟨(R u109 Z2313 109),(R (R Z7569 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3271⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1009,(R (R Z5253 u48 48) u112 112),Z1009,Z1009⟩,⟨Z1840,Z6852,Z1840,Z1840⟩,⟨(R u113 Z2712 113),(R Z7735 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3879,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u93 Z1292 93),(R Z5596 u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2020,(R (R Z7116 u24 24) u88 88),Z2020,Z2020⟩,Z2861⟩,⟨⟨Z478,(R Z4758 u78 78),Z478,Z478⟩,⟨Z1424,(R (R Z5865 u48 48) u112 112),Z1424,Z1424⟩,⟨(R u43 Z2214 43),(R (R Z7430 u24 24) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3078⟩,⟨⟨(R Z772 u80 80),(R Z5063 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1604,Z6532,Z1604,Z1604⟩,⟨(R u45 Z2334 45),(R Z7626 u116 116),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3319⟩⟩,⟨⟨⟨Z160,Z3684,Z160,Z160⟩,⟨(R Z1091 u86 86),(R Z5310 u126 126),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R Z1884 u116 116),Z6938,(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨(R u22 Z2754 22),(R Z7767 u92 92),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z332,Z4084,Z332,Z332⟩,⟨Z1320,(R (R Z5675 u48 48) u112 112),Z1320,Z1320⟩,⟨Z2055,Z7225,Z2055,Z2055⟩,(R u113 Z2928 113)⟩,⟨⟨Z512,Z4860,Z512,Z512⟩,⟨(R u93 Z1497 93),Z6094,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2236 107),(R Z7452 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5105 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1625,Z6638,Z1625,Z1625⟩,⟨(R u113 Z2506 113),(R (R (R Z7650 u24 24) u88 88) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3528,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z954,(R (R (R Z5160 u48 48) u78 78) u112 112),Z954,Z954⟩,⟨Z1731,Z6755,Z1731,Z1731⟩,⟨(R u49 Z2531 49),(R (R (R Z7673 u24 24) u88 88) u116 116),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z187,Z3794,Z187,Z187⟩,⟨Z1164,Z5384,Z1164,Z1164⟩,⟨Z1965,(R (R Z6981 u24 24) u88 88),Z1965,Z1965⟩,⟨Z2818,Z7850,Z2818,Z2818⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4402 u48 48) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1355 u92 92),(R (R (R Z5781 u48 48) u112 112) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2100 u112 112),(R Z7256 u92 92),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(R Z2994 u126 126)⟩,⟨⟨Z593,Z4933,Z593,Z593⟩,⟨Z1531,Z6344,Z1531,Z1531⟩,⟨(R u45 Z2297 45),(R Z7525 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3582,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z986,Z5195,Z986,Z986⟩,⟨Z1782,(R (R (R Z6824 u24 24) u88 88) u116 116),Z1782,Z1782⟩,⟨(R Z2626 u116 116),(R Z7689 u92 92),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),(R (R Z5546 u48 48) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1987,Z7031,Z1987,Z1987⟩,Z2837⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4694 u48 48) u112 112),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1411 u92 92),(R (R Z5831 u48 48) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2197,Z7408,Z2197,Z2197⟩,(R u107 Z3045 107)⟩,⟨⟨(R u16 Z672 16),Z5032,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1581,(R (R Z6472 u24 24) u88 88),Z1581,Z1581⟩,⟨(R u109 Z2317 109),(R (R (R Z7573 u24 24) u88 88) u116 116),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3279⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3652,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,Z5276,Z1018,Z1018⟩,⟨Z1849,Z6883,Z1849,Z1849⟩,⟨(R u113 Z2719 113),(R Z7739 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3883,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1308,(R (R Z5620 u48 48) u112 112),Z1308,Z1308⟩,⟨Z2032,Z7141,Z2032,Z2032⟩,(R Z2866 u24 24)⟩,⟨⟨Z489,Z4772,Z489,Z489⟩,⟨Z1428,(R Z5872 u126 126),Z1428,Z1428⟩,⟨(R u43 Z2223 43),(R Z7434 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3100 u92 92) u116 116)⟩,⟨⟨Z776,(R Z5069 u78 78),Z776,Z776⟩,⟨Z1608,Z6574,Z1608,Z1608⟩,⟨(R u45 Z2338 45),(R (R (R Z7638 u24 24) u88 88) u116 116),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3352⟩⟩,⟨⟨⟨Z166,Z3710,Z166,Z166⟩,⟨(R u22 Z1103 22),Z5336,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R Z1888 u116 116),Z6955,(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨(R (R Z2782 u86 86) u126 126),Z7778,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z336,(R (R Z4104 u48 48) u112 112),Z336,Z336⟩,⟨Z1324,(R (R Z5698 u48 48) u112 112),Z1324,Z1324⟩,⟨Z2062,(R (R Z7231 u24 24) u88 88),Z2062,Z2062⟩,Z2946⟩,⟨⟨(R u107 Z542 107),(R (R Z4878 u48 48) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1501 93),Z6156,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u107 Z2240 107),Z7459,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3173⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5115 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1638,Z6696,Z1638,Z1638⟩,⟨(R u113 Z2510 113),(R (R Z7654 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3540,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z967,(R (R (R Z5173 u48 48) u78 78) u112 112),Z967,Z967⟩,⟨Z1756,Z6784,Z1756,Z1756⟩,⟨(R u113 Z2555 113),(R (R Z7677 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z191,Z3825,Z191,Z191⟩,⟨(R Z1169 u24 24),(R (R Z5398 u48 48) u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1972,Z6991,Z1972,Z1972⟩,Z2822⟩,⟨⟨(R u16 Z362 16),(R (R Z4494 u48 48) u112 112),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1360,(R (R Z5791 u48 48) u112 112),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7261,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2999⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4949,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1535,(R (R Z6404 u24 24) u88 88),Z1535,Z1535⟩,⟨(R u45 Z2301 45),(R Z7530 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z992,Z5207,Z992,Z992⟩,⟨(R u107 Z1815 107),(R Z6839 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2648,(R Z7696 u92 92),Z2648,Z2648⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1254,Z5571,Z1254,Z1254⟩,⟨Z1991,(R (R Z7070 u24 24) u88 88),Z1991,Z1991⟩,Z2841⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4702 u48 48) u112 112) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1416,(R (R (R Z5845 u48 48) u112 112) u126 126),Z1416,Z1416⟩,⟨Z2203,Z7422,Z2203,Z2203⟩,Z3065⟩,⟨⟨Z688,(R (R Z5047 u48 48) u112 112),Z688,Z688⟩,⟨Z1591,(R (R Z6480 u24 24) u88 88),Z1591,Z1591⟩,⟨(R u109 Z2322 109),(R (R Z7577 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3665,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1039 u92 92) u116 116),Z5297,(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨Z1858,Z6908,Z1858,Z1858⟩,⟨Z2731,(R Z7745 u92 92),Z2731,Z2731⟩⟩,⟨⟨Z309,Z3976,Z309,Z309⟩,⟨Z1312,(R Z5636 u126 126),Z1312,Z1312⟩,⟨Z2044,(R Z7192 u92 92),Z2044,Z2044⟩,Z2880⟩,⟨⟨Z501,Z4786,Z501,Z501⟩,⟨Z1432,(R Z6012 u116 116),Z1432,Z1432⟩,⟨(R u107 Z2227 107),Z7442,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z3104 u92 92) u116 116)⟩,⟨⟨(R u16 Z782 16),(R Z5076 u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1612 93),Z6586,(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7642 u24 24) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3375⟩⟩,⟨⟨⟨Z174,Z3716,Z174,Z174⟩,⟨(R u22 Z1113 22),Z5353,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1913,Z6960,Z1913,Z1913⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7787 u116 116),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z343,(R (R (R Z4170 u48 48) u78 78) u112 112),Z343,Z343⟩,⟨Z1330,(R Z5707 u126 126),Z1330,Z1330⟩,⟨Z2078,(R (R Z7235 u24 24) u88 88),Z2078,Z2078⟩,Z2962⟩,⟨⟨(R u107 Z551 107),Z4891,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1506 93),Z6198,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u43 Z2245 43),(R Z7479 u116 116),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3181⟩,⟨⟨Z883,(R (R Z5125 u78 78) u126 126),Z883,Z883⟩,⟨Z1655,Z6712,Z1655,Z1655⟩,⟨(R u113 Z2514 113),(R (R Z7658 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z930 u86 86),(R Z5150 u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z6721 u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2519 113),(R (R Z7663 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z179,Z3733,Z179,Z179⟩,⟨(R u22 Z1120 22),Z5373,(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨(R u109 Z1931 109),(R (R Z6974 u24 24) u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2797,Z7813,Z2797,Z2797⟩⟩,⟨⟨Z348,(R (R Z4235 u48 48) u112 112),Z348,Z348⟩,⟨Z1342,(R (R Z5769 u48 48) u112 112),Z1342,Z1342⟩,⟨Z2087,Z7244,Z2087,Z2087⟩,Z2976⟩,⟨⟨Z559,(R Z4901 u126 126),Z559,Z559⟩,⟨(R u93 Z1514 93),(R (R Z6304 u24 24) u88 88),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u107 Z2270 107),(R (R Z7503 u24 24) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3232⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z972,(R (R (R Z5184 u48 48) u78 78) u112 112),Z972,Z972⟩,⟨Z1772,(R (R Z6806 u24 24) u88 88),Z1772,Z1772⟩,⟨(R u49 Z2579 49),(R (R Z7682 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3830,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1187,(R (R Z5409 u48 48) u112 112),Z1187,Z1187⟩,⟨Z1980,(R Z7000 u92 92),Z1980,Z1980⟩,Z2830⟩,⟨⟨Z380,(R (R Z4602 u48 48) u112 112),Z380,Z380⟩,⟨Z1383,(R (R (R Z5809 u48 48) u112 112) u126 126),Z1383,Z1383⟩,⟨Z2176,Z7288,Z2176,Z2176⟩,(R u107 Z3031 107)⟩,⟨⟨(R u45 Z622 45),(R (R Z4997 u48 48) u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1546 93),(R (R (R Z6456 u24 24) u88 88) u92 92),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u45 Z2310 45),Z7565,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3266⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1003,Z5244,Z1003,Z1003⟩,⟨(R u107 Z1830 107),Z6849,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2654,Z7708,Z2654,Z2654⟩⟩,⟨⟨Z269,Z3876,Z269,Z269⟩,⟨(R u93 Z1286 93),(R (R Z5580 u48 48) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2006,(R (R Z7109 u24 24) u88 88),Z2006,Z2006⟩,Z2851⟩,⟨⟨Z471,(R (R Z4746 u48 48) u112 112),Z471,Z471⟩,⟨Z1421,(R (R Z5856 u48 48) u112 112),Z1421,Z1421⟩,⟨(R u43 Z2211 43),(R (R Z7427 u24 24) u88 88),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3075⟩,⟨⟨Z750,(R Z5059 u78 78),Z750,Z750⟩,⟨(R u93 Z1601 93),(R Z6496 u92 92),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 Z2327 109),Z7601,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3315 u112 112)⟩⟩,⟨⟨⟨Z141,Z3677,Z141,Z141⟩,⟨(R u93 Z1082 93),(R (R Z5304 u48 48) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1870,Z6935,Z1870,Z1870⟩,⟨Z2748,(R (R Z7762 u92 92) u116 116),Z2748,Z2748⟩⟩,⟨⟨Z329,(R (R Z4032 u48 48) u112 112),Z329,Z329⟩,⟨Z1317,(R (R Z5646 u48 48) u112 112),Z1317,Z1317⟩,⟨Z2050,Z7206,Z2050,Z2050⟩,(R u49 Z2902 49)⟩,⟨⟨Z509,(R Z4836 u126 126),Z509,Z509⟩,⟨(R u93 Z1494 93),(R (R Z6056 u24 24) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2233 107),(R Z7449 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u16 Z791 16),(R Z5085 u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1617,Z6620,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R (R Z7647 u24 24) u88 88) u92 92) u116 116),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3510,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z934 u86 86),(R Z5154 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6736 u24 24) u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z7669 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z184,Z3767,Z184,Z184⟩,⟨Z1160,Z5379,Z1160,Z1160⟩,⟨Z1959,(R (R Z6978 u24 24) u88 88),Z1959,Z1959⟩,⟨Z2815,Z7831,Z2815,Z2815⟩⟩,⟨⟨Z352,Z4280,Z352,Z352⟩,⟨Z1352,(R Z5777 u126 126),Z1352,Z1352⟩,⟨(R Z2096 u112 112),(R Z7249 u92 92),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2988⟩,⟨⟨Z579,(R (R (R Z4916 u48 48) u78 78) u112 112),Z579,Z579⟩,⟨(R u93 Z1518 93),Z6316,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u107 Z2277 107),(R (R Z7511 u24 24) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z983,(R Z5189 u78 78),Z983,Z983⟩,⟨Z1779,(R (R Z6821 u24 24) u88 88),Z1779,Z1779⟩,⟨(R u113 Z2614 113),(R (R Z7686 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1192,(R Z5417 u126 126),Z1192,Z1192⟩,⟨Z1984,Z7007,Z1984,Z1984⟩,Z2834⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4656 u48 48) u112 112),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1408 u92 92),(R (R Z5828 u48 48) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2180,Z7402,Z2180,Z2180⟩,(R u107 Z3041 107)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5022,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1578,(R (R Z6466 u24 24) u88 88),Z1578,Z1578⟩,⟨(R u109 Z2314 109),(R (R Z7570 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3273⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1012 u24 24),Z5269,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1841,Z6855,Z1841,Z1841⟩,⟨(R u113 Z2713 113),(R (R Z7736 u92 92) u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3880,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1293 93),Z5610,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2021,(R (R Z7117 u24 24) u88 88),Z2021,Z2021⟩,(R Z2862 u24 24)⟩,⟨⟨Z480,(R (R (R Z4763 u48 48) u78 78) u112 112),Z480,Z480⟩,⟨Z1425,(R (R (R Z5866 u48 48) u112 112) u126 126),Z1425,Z1425⟩,⟨(R u43 Z2216 43),(R (R Z7431 u24 24) u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3079⟩,⟨⟨(R Z773 u80 80),(R Z5065 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1605,(R Z6536 u92 92),Z1605,Z1605⟩,⟨(R u45 Z2335 45),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3322⟩⟩,⟨⟨⟨Z161,Z3686,Z161,Z161⟩,⟨(R u22 Z1100 22),Z5328,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1885,Z6942,Z1885,Z1885⟩,⟨Z2763,(R Z7768 u92 92),Z2763,Z2763⟩⟩,⟨⟨Z333,(R (R Z4101 u48 48) u112 112),Z333,Z333⟩,⟨Z1321,(R (R Z5682 u48 48) u112 112),Z1321,Z1321⟩,⟨Z2056,(R (R Z7227 u24 24) u88 88),Z2056,Z2056⟩,(R u113 Z2930 113)⟩,⟨⟨(R u43 Z519 43),(R (R Z4863 u48 48) u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1498 93),Z6100,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u107 Z2237 107),(R Z7456 u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5108 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1628 16),Z6650,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2507 113),(R (R (R Z7651 u24 24) u88 88) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3531,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z957,(R (R Z5163 u78 78) u126 126),Z957,Z957⟩,⟨Z1742,Z6760,Z1742,Z1742⟩,⟨(R u49 Z2532 49),(R (R Z7674 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z188,Z3799,Z188,Z188⟩,⟨Z1165,(R (R Z5385 u48 48) u112 112),Z1165,Z1165⟩,⟨Z1967,Z6983,Z1967,Z1967⟩,⟨Z2819,Z7851,Z2819,Z2819⟩⟩,⟨⟨Z357,(R (R Z4404 u48 48) u112 112),Z357,Z357⟩,⟨(R Z1356 u92 92),(R (R Z5782 u48 48) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2101 u112 112),Z7257,(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R Z2995 u126 126)⟩,⟨⟨Z606,Z4940,Z606,Z606⟩,⟨Z1532,Z6348,Z1532,Z1532⟩,⟨(R u45 Z2298 45),(R (R Z7526 u92 92) u116 116),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z988,Z5196,Z988,Z988⟩,⟨Z1784,(R (R Z6825 u24 24) u88 88),Z1784,Z1784⟩,⟨Z2645,(R Z7693 u92 92),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z237 65),Z3862,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1197 u88 88),(R (R Z5554 u48 48) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1988,Z7032,Z1988,Z1988⟩,Z2838⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4696 u48 48) u112 112),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1412,(R (R Z5838 u48 48) u112 112),Z1412,Z1412⟩,⟨Z2200,(R (R Z7411 u24 24) u88 88),Z2200,Z2200⟩,Z3047⟩,⟨⟨(R u16 Z682 16),(R Z5034 u126 126),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1582,(R (R (R Z6474 u24 24) u88 88) u116 116),Z1582,Z1582⟩,⟨(R u109 Z2319 109),(R (R Z7574 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3282⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3653,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5280 u48 48) u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1850,(R (R Z6889 u24 24) u88 88),Z1850,Z1850⟩,⟨(R u113 Z2720 113),(R Z7740 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3884,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1309,(R (R Z5627 u48 48) u112 112),Z1309,Z1309⟩,⟨Z2038,Z7168,Z2038,Z2038⟩,Z2868⟩,⟨⟨Z495,Z4774,Z495,Z495⟩,⟨Z1429,Z5972,Z1429,Z1429⟩,⟨(R u43 Z2224 43),Z7435,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3101 u92 92)⟩,⟨⟨(R u16 Z778 16),(R (R Z5071 u78 78) u126 126),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1609 93),Z6576,(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u45 Z2339 45),(R (R Z7639 u24 24) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3355⟩⟩,⟨⟨⟨Z167,Z3712,Z167,Z167⟩,⟨(R u22 Z1104 22),Z5339,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R Z1889 u116 116),Z6956,(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨(R Z2783 u86 86),Z7781,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z340,(R Z4126 u78 78),Z340,Z340⟩,⟨Z1325,(R (R Z5699 u48 48) u112 112),Z1325,Z1325⟩,⟨Z2065,(R (R Z7232 u24 24) u88 88),Z2065,Z2065⟩,Z2952⟩,⟨⟨(R u107 Z545 107),Z4880,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1503 93),Z6160,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2241 107),Z7460,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3176⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5117 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1641 16),Z6700,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2511 113),(R (R (R Z7655 u24 24) u88 88) u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3542,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z968,(R Z5177 u78 78),Z968,Z968⟩,⟨Z1768,(R Z6788 u116 116),Z1768,Z1768⟩,⟨(R u113 Z2556 113),(R (R (R Z7678 u24 24) u88 88) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z192,Z3826,Z192,Z192⟩,⟨(R Z1172 u24 24),Z5399,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1973,(R Z6992 u92 92),Z1973,Z1973⟩,Z2823⟩,⟨⟨(R u16 Z364 16),(R (R Z4496 u48 48) u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1361,(R (R Z5797 u48 48) u112 112),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7263,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z615 u92 92),Z4967,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u22 Z1536 22),Z6448,(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u45 Z2306 45),(R Z7534 u116 116),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z993,(R (R Z5230 u48 48) u112 112),Z993,Z993⟩,⟨(R u107 Z1818 107),(R (R Z6843 u92 92) u116 116),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2649,Z7701,Z2649,Z2649⟩⟩,⟨⟨(R u22 Z261 22),Z3868,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1258,(R (R Z5572 u48 48) u112 112),Z1258,Z1258⟩,⟨Z1992,Z7078,Z1992,Z1992⟩,Z2842⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4704 u48 48) u112 112) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1417,(R (R Z5846 u48 48) u112 112),Z1417,Z1417⟩,⟨Z2204,(R (R Z7423 u24 24) u88 88),Z2204,Z2204⟩,Z3067⟩,⟨⟨Z696,(R (R Z5048 u48 48) u112 112),Z696,Z696⟩,⟨Z1592,(R (R Z6484 u24 24) u88 88),Z1592,Z1592⟩,⟨(R u109 Z2323 109),Z7584,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3671,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R Z5298 u48 48) u112 112),(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,⟨Z1859,Z6913,Z1859,Z1859⟩,⟨Z2734,(R Z7746 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z310,(R Z3980 u78 78),Z310,Z310⟩,⟨Z1313,(R (R Z5638 u48 48) u112 112),Z1313,Z1313⟩,⟨Z2046,Z7193,Z2046,Z2046⟩,(R (R Z2888 u88 88) u116 116)⟩,⟨⟨Z505,(R (R Z4794 u48 48) u112 112),Z505,Z505⟩,⟨Z1433,Z6034,Z1433,Z1433⟩,⟨(R u107 Z2228 107),Z7443,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3105⟩,⟨⟨(R u16 Z783 16),(R Z5078 u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1613 93),Z6588,(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7643 u24 24) u88 88) u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3412⟩⟩,⟨⟨⟨Z175,Z3718,Z175,Z175⟩,⟨(R u22 Z1114 22),Z5354,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u109 Z1918 109),(R Z6961 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2787,(R Z7790 u116 116),Z2787,Z2787⟩⟩,⟨⟨Z344,(R (R (R Z4171 u48 48) u78 78) u112 112),Z344,Z344⟩,⟨Z1333,(R (R Z5756 u48 48) u112 112),Z1333,Z1333⟩,⟨Z2079,(R (R Z7236 u24 24) u88 88),Z2079,Z2079⟩,Z2963⟩,⟨⟨(R u107 Z554 107),(R (R Z4894 u48 48) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1507 93),Z6218,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u43 Z2246 43),Z7484,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3182⟩,⟨⟨(R u22 Z894 22),(R Z5132 u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),Z6714,(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2515 113),(R (R Z7659 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3465⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37233 ok37233)
