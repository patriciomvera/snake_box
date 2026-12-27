import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s37872 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 57349) (lf 57349)) (node (lf 319523) (lf 6442827804) (lf 319523) (lf 319523)) (node (lf 138551150198964) (lf 1099000915765919782) (lf 138551150198964) (lf 138551150198964)) (node (lf 1990885) (lf 6936777493816350752788) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869320014209030) (lf 3244369) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055131661) (lf 13422362664) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147973) (lf 1153052360651571310) (lf 128106595147973) (lf 128106595147973)) (node (lf 1126030764498567338) (lf 8560145024297365651492) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 711647915559436422) (lf 10939990040) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16107577516) (lf 139650057355316) (lf 16107577516) (lf 16107577516)) (node (lf 53331750395977) (lf 8781496930589865377800) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443416757) (lf 9445777892120896274470) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230218758660702340) (lf 9664004112) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512780695877238806) (lf 14161084424) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288921) (lf 127552744914956) (lf 6510288921) (lf 6510288921)) (node (lf 115457138711704186634616894) (lf 8560136024794692288562) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1335443) (lf 3440943) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 16912449564) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200551866527) (lf 1071979318672736304) (lf 140200551866527) (lf 140200551866527)) (node (lf 7047258149) (lf 127553281785876) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033271307) (lf 3440993) (lf 5033271307) (lf 5033271307)) (node (lf 97318390243469) (lf 100067101294636) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 78074452492296) (lf 13758980235) (lf 13758980235)) (node (lf 1080995317913796814) (lf 140748495257636) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 44533509398543) (lf 1597480) (lf 44533509398543) (lf 44533509398543)) (node (lf 133603213631667) (lf 12483035194) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728707) (lf 140746616209416) (lf 1728707) (lf 1728707)) (node (lf 2023669) (lf 8560136020396645777450) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 9664462864) (lf 1253401) (lf 1253401)) (node (lf 12215287960) (lf 1004406080526581774) (lf 12215287960) (lf 12215287960)) (node (lf 1827037) (lf 6936768483318561112078) (lf 1827037) (lf 1827037)) (node (lf 70927023841393) (lf 9445804920315730313266) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11074084997) (lf 3408183) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981061849222) (lf 94568603549726) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115943859833552900) (lf 1071979319478042684) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 8781397866791225835556) (lf 16577798375) (lf 16577798375))) (node (node (lf 80999653353768227677749252) (lf 3457393) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637904994319) (lf 12482723886) (lf 34637904994319) (lf 34637904994319)) (node (lf 112713499443340) (lf 6272640657369000624136) (lf 112713499443340) (lf 112713499443340)) (node (lf 13577312605488242360368) (lf 96768163708966) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 792713258540826760) (lf 13087752250) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64325524299797) (lf 138552156323916) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002017000365523092) (lf 738667310071709708) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523833403) (lf 140748897910826) (lf 8523833403) (lf 8523833403))) (node (node (lf 12550660251) (lf 10200875032) (lf 12550660251) (lf 12550660251)) (node (lf 105016045559979) (lf 1071979316793688084) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810525) (lf 140747018862606) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 130854501072956) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 13355786375) (lf 13355786375)) (node (lf 58827831894059) (lf 10603986974) (lf 58827831894059) (lf 58827831894059)) (node (lf 15503794375) (lf 14161576004) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960214593576) (lf 6936777502612443775012) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 918828891648401540) (lf 3383707) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 1135020364117164078) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 7010555456314998652936) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662515) (lf 9445579733737291612198) (lf 16443662515) (lf 16443662515))) (node (node (lf 46730922074117) (lf 16913031292) (lf 46730922074117) (lf 46730922074117)) (node (lf 12685058197) (lf 139654889193596) (lf 12685058197) (lf 12685058197)) (node (lf 1777815) (lf 792710505600253964) (lf 1777815) (lf 1777815)) (node (lf 14020102025499227422780) (lf 9002866888664269963312) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 105014031999119) (lf 86864103194652) (lf 105014031999119) (lf 105014031999119)) (node (lf 33539064504365) (lf 1153037514090479652) (lf 33539064504365) (lf 33539064504365)) (node (lf 778319) (lf 747678907372978196) (lf 778319) (lf 778319)) (node (lf 3490073) (lf 1071984262045827152) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3375401) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 98962489376796) (lf 1368227) (lf 1368227)) (node (lf 34638576148527) (lf 1004407181917274154) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892547) (lf 9445534687845413175316) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370119) (lf 3424597) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538393350181) (lf 786472) (lf 33538393350181) (lf 33538393350181)) (node (lf 119310502109321) (lf 5239505895649074839560) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856700463) (lf 882795692287361060) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 927828394321764486) (lf 107214866432028) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1466419) (lf 109963377180726) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 104462731952136) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298262528114529304756) (lf 9445804913718660546598) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3691192343) (lf 94567664025616) (lf 3691192343) (lf 3691192343)) (node (lf 12282388631) (lf 1004380791624548364) (lf 12282388631) (lf 12282388631)) (node (lf 14564368537) (lf 140746884644876) (lf 14564368537) (lf 14564368537)) (node (lf 141304358985967) (lf 9445579740334361378866) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 872488965) (lf 3178801) (lf 872488965) (lf 872488965)) (node (lf 1026919682631049378) (lf 954875276826345500) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1144019321196298398) (lf 846774592856358962) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16443580645) (lf 134150351650836) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 3539297) (lf 11476770955) (lf 11476770955)) (node (lf 846773498580123812) (lf 113261241024556) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1679437) (lf 7231790284410349322248) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 6567806593440074252326) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 107214597963822) (lf 3288473613) (lf 3288473613)) (node (lf 8929043885775664726162) (lf 1135009369001033786) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 6936615359831718608908) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105589) (lf 855777393057972266) (lf 2105589) (lf 2105589))) (node (node (lf 10268893333) (lf 7527172381168909221904) (lf 10268893333) (lf 10268893333)) (node (lf 33539064487979) (lf 14966439950) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810587) (lf 97866064740366) (lf 1810587) (lf 1810587)) (node (lf 17249067261) (lf 9445588753031174275132) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 954849988058660894) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377215173) (lf 1153044112770859068) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 6936741473815424745508) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017453136398098436) (lf 3252619) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 25841409253391) (lf 13825065006) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 8560036922513145774088) (lf 1695823) (lf 1695823)) (node (lf 141303419363561) (lf 7010564480006927826982) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3422724115) (lf 13691805772) (lf 3422724115) (lf 3422724115)) (node (lf 11363716799950764785684) (lf 131955220676686) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 729111) (lf 6567788564747913576460) (lf 729111) (lf 729111)) (node (lf 16980599019) (lf 97868346441776) (lf 16980599019) (lf 16980599019))) (node (node (lf 4093878299) (lf 10200924184) (lf 4093878299) (lf 4093878299)) (node (lf 103916399648923) (lf 950356289404665892) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321693) (lf 6936714443421567451156) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 9445831947411052724284) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3490121) (lf 11208417415) (lf 11208417415)) (node (lf 90068884532267569981440010) (lf 8855364983772758523934) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15503777927) (lf 1826896) (lf 15503777927) (lf 15503777927)) (node (lf 16175145189) (lf 97867541135396) (lf 16175145189) (lf 16175145189))) (node (node (lf 43433863553039) (lf 3506559) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189333009) (lf 1135039055815114798) (lf 26941189333009) (lf 26941189333009)) (node (lf 1071978770998018190) (lf 96766150443016) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 104464745218086) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840614172431630340) (lf 1135017070347386952) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16443154581) (lf 1135019264605683788) (lf 16443154581) (lf 16443154581)) (node (lf 1827015) (lf 97865930522636) (lf 1827015) (lf 1827015)) (node (lf 141304224719069) (lf 107763951239216) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 999903581552427150) (lf 86867861291036) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723570860077) (lf 950356289538883622) (lf 68723570860077) (lf 68723570860077)) (node (lf 2089183) (lf 9445480644649884631060) (lf 2089183) (lf 2089183)) (node (lf 3440925) (lf 17180917840) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 954865381221548060) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216705583) (lf 1153044111562899498) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925283) (lf 9002857866071852417044) (lf 1925283) (lf 1925283))) (node (node (lf 110511187435657) (lf 3359063) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068316686594672508940) (lf 918844280247222312) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1044945627757707400) (lf 6936606350433440595976) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507192090831) (lf 11006509092) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1140973581) (lf 1597468) (lf 1140973581) (lf 1140973581)) (node (lf 92487031319406406334308386) (lf 12214599734) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62127843385361) (lf 1044909887320621064) (lf 62127843385361) (lf 62127843385361)) (node (lf 2089207) (lf 96768432144426) (lf 2089207) (lf 2089207))) (node (node (lf 10268893319) (lf 1143993478645399568) (lf 10268893319) (lf 10268893319)) (node (lf 12282290327) (lf 14161117196) (lf 12282290327) (lf 12282290327)) (node (lf 761931) (lf 6936714440123032567822) (lf 761931) (lf 761931)) (node (lf 140204578824383) (lf 882803388868755506) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1409392645) (lf 3227955) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 1144027563506122780) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 1153037515030003762) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 6494001601647080685604) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476885643) (lf 3211625) (lf 11476885643) (lf 11476885643)) (node (lf 846773498580074636) (lf 138550008840236) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12248998395249496195084) (lf 6567779555349635563528) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 70926084202577) (lf 8560054953404329705510) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 44533509398537) (lf 1597486) (lf 44533509398537) (lf 44533509398537)) (node (lf 33538661834789) (lf 13422559304) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974726246480931749908) (lf 6936642381429482881036) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105577) (lf 8560172049193664806954) (lf 2105577) (lf 2105577))) (node (node (lf 14563877001) (lf 927820694518611984) (lf 14563877001) (lf 14563877001)) (node (lf 67624059232299) (lf 1004392886789505044) (lf 67624059232299) (lf 67624059232299)) (node (lf 1826971) (lf 103363622961166) (lf 1826971) (lf 1826971)) (node (lf 141304291885296) (lf 1044938474622943292) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 7231862348606289805445) (lf 3506491) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 6863008537417445982238) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172896167502018) (lf 1044957721847988286) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870068535266164902) (lf 6567833613938326896676) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95117487743109) (lf 3375485) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049810447) (lf 16912449582) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465414) (lf 6494019600652427411464) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140753663541480) (lf 9445534697741017825318) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013723795) (lf 14228676692) (lf 12013723795) (lf 12013723795)) (node (lf 12148170901) (lf 131955623329876) (lf 12148170901) (lf 12148170901)) (node (lf 974919) (lf 91268860657676) (lf 974919) (lf 974919)) (node (lf 17114816699) (lf 7231970450385677025328) (lf 17114816699) (lf 17114816699))) (node (node (lf 4093878285) (lf 109961363914776) (lf 4093878285) (lf 4093878285)) (node (lf 138001528610987) (lf 1004406082002976804) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389369933) (lf 90169885884436) (lf 8389369933) (lf 8389369933)) (node (lf 3293453) (lf 9445831948510564352062) (lf 3293453) (lf 3293453)))) (node (node (node (lf 22541129293831) (lf 3490125) (lf 22541129293831) (lf 22541129293831)) (node (lf 837764100167843978) (lf 113254932529192) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535120437257) (lf 15570985064) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 7231970443788607258660) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 81605370723237347941498886) (lf 878288798419763216) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695672361) (lf 837768493180338228) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434573) (lf 97865662087176) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443662549) (lf 107763280150566) (lf 16443662549) (lf 16443662549))) (node (node (lf 117110136283283) (lf 79167521783824) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322458773) (lf 1004392885984198664) (lf 134702322458773) (lf 134702322458773)) (node (lf 1630359) (lf 8560136003903971360780) (lf 1630359) (lf 1630359)) (node (lf 1153060609606975708) (lf 1153018270220681264) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6509813789) (lf 327708) (lf 6509813789) (lf 6509813789)) (node (lf 68723570810909) (lf 1004406082137194534) (lf 68723570810909) (lf 68723570810909)) (node (lf 8657838161) (lf 6567833605142233874452) (lf 8657838161) (lf 8657838161)) (node (lf 3359007) (lf 134155988795496) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3326251) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 13825064988) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216672799) (lf 116010288545840) (lf 69823216672799) (lf 69823216672799)) (node (lf 8929278100447367282850) (lf 9445588731040941719572) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900803498022609030) (lf 3490139) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390292621) (lf 113256140750888) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 6272532570977943535624) (lf 1663051) (lf 1663051)) (node (lf 140203773485263) (lf 9003056033251550101540) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 26939175854089) (lf 138551552344092) (lf 26939175854089) (lf 26939175854089)) (node (lf 133602945179827) (lf 109963645616186) (lf 133602945179827) (lf 133602945179827)) (node (lf 101553901350691461298454544) (lf 8781695088973470040072) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577880247) (lf 97867943788586) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546503) (lf 109960827043856) (lf 10671546503) (lf 10671546503)) (node (lf 12282405017) (lf 1004393985898496014) (lf 12282405017) (lf 12282405017)) (node (lf 1007691) (lf 91268994875406) (lf 1007691) (lf 1007691)) (node (lf 9445881521099197104318) (lf 127555295051826) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 819741997224230942) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 116011093852220) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 7231871364596804927524) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957921293) (lf 3342703) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026184060971) (lf 837769590141796398) (lf 61026184060971) (lf 61026184060971)) (node (lf 112713566560397) (lf 90169080578056) (lf 112713566560397) (lf 112713566560397)) (node (lf 70926084153393) (lf 6936768496512700645414) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 97316511015049) (lf 13087703092) (lf 97316511015049) (lf 97316511015049)) (node (lf 64324987412517) (lf 113263388508236) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 6125057699778824273932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056315) (lf 127554758180906) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 10200776728) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665770) (lf 950362885400789012) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2056395) (lf 1071934784022380558) (lf 2056395) (lf 2056395)) (node (lf 3293443) (lf 127555966140476) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 2617368583) (lf 2617368583)) (node (lf 10920940892388331929636) (lf 109961766567966) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8412670172895966150788) (lf 1153037515835310142) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282160193960349040680) (lf 8560081973902582349860) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 774698310208405636) (lf 3473789) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61027123585039) (lf 927853678659469358) (lf 61027123585039) (lf 61027123585039)) (node (lf 100949364644899552838074382) (lf 765686708812726280) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1153054011731804336) (lf 8560136018197622521894) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 46730922074131) (lf 1597536) (lf 46730922074131) (lf 46730922074131)) (node (lf 99517816152213) (lf 16912449632) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777875) (lf 93467883945996) (lf 1777875) (lf 1777875)) (node (lf 70926889558077) (lf 8781496952580097933360) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 4228112399) (lf 10201333784) (lf 4228112399) (lf 4228112399)) (node (lf 9224227824150619963546) (lf 14161313828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353237) (lf 6567788569145960087572) (lf 16980353237) (lf 16980353237)) (node (lf 3178773) (lf 130855037943876) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40134926082057) (lf 3457359) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944578863022218) (lf 12214255656) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135754527527676485877828) (lf 16376291444) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943819) (lf 8781496945983028166692) (lf 16040943819) (lf 16040943819))) (node (node (lf 113809185431687) (lf 9664225296) (lf 113809185431687) (lf 113809185431687)) (node (lf 11216124826914795126800) (lf 116560312827956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 44535523123217) (lf 7231970428395444469768) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980549845) (lf 1098969576328790054) (lf 16980549845) (lf 16980549845))) (node (node (lf 117110136283269) (lf 9663905808) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307581975) (lf 950367282642059272) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288981) (lf 9445588726642895208460) (lf 6510288981) (lf 6510288981)) (node (lf 1139548161054572732) (lf 140749300564016) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6509797401) (lf 918828887084204060) (lf 6509797401) (lf 6509797401)) (node (lf 139100906021045) (lf 1044957720237375526) (lf 139100906021045) (lf 139100906021045)) (node (lf 876611) (lf 8560081965106489327636) (lf 876611) (lf 876611)) (node (lf 3522847) (lf 134156391448686) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 90117) (lf 90117)) (node (lf 352291) (lf 131948911902748) (lf 352291) (lf 352291)) (node (lf 138551150198956) (lf 1153037514224697382) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876163) (lf 7010564470111323176980) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605869320014209028) (lf 3342673) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 33538124898341) (lf 13690830888) (lf 33538124898341) (lf 33538124898341)) (node (lf 110514274869385) (lf 1153052361456877678) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 104464611000356) (lf 1957999) (lf 1957999))) (node (node (lf 7600770206283894702214) (lf 13087473688) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131953275011216) (lf 1135006070466150452) (lf 131953275011216) (lf 131953275011216)) (node (lf 62127843418185) (lf 9002857859474782650376) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104664461525) (lf 134151559610406) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954862087049461892) (lf 900799095143464976) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503480342) (lf 14966390792) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973286937) (lf 9445777877827245113356) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186097745982) (lf 103366038880306) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1597587) (lf 3457327) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 17046683676) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200551833759) (lf 1153037514895786032) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852564549) (lf 9003056024455457079316) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 3473761) (lf 2885804043) (lf 2885804043)) (node (lf 103915728511117) (lf 102266124582956) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772278987) (lf 8781289765007005958152) (lf 15772278987) (lf 15772278987)) (node (lf 1144046262788374734) (lf 9445804912619148918820) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1140957193) (lf 10939531304) (lf 1140957193) (lf 1140957193)) (node (lf 133602945163411) (lf 131953878499386) (lf 133602945163411) (lf 133602945163411)) (node (lf 1990867) (lf 9445804897225986129928) (lf 1990867) (lf 1990867)) (node (lf 2105591) (lf 103365502009386) (lf 2105591) (lf 2105591))) (node (node (lf 1677893641) (lf 131951059927056) (lf 1677893641) (lf 1677893641)) (node (lf 1531963) (lf 1004407180038225934) (lf 1531963) (lf 1531963)) (node (lf 1810643) (lf 96766553096206) (lf 1810643) (lf 1810643)) (node (lf 70927023841377) (lf 9445831941913494585394) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 819741997224280094) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747322053) (lf 1098994320172548156) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 9002758795676143108132) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 61027123601455) (lf 1144016568389681198) (lf 61027123601455) (lf 61027123601455)) (node (lf 120960038027404) (lf 6494001586253917896712) (lf 120960038027404) (lf 120960038027404)) (node (lf 13577380161132323012656) (lf 8781442903887011250214) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 96766755192972) (lf 13423108168) (lf 96766755192972) (lf 96766755192972)) (node (lf 64324987297813) (lf 139651667968076) (lf 64324987297813) (lf 64324987297813)) (node (lf 729171) (lf 90169349013516) (lf 729171) (lf 729171)) (node (lf 8255266875) (lf 9445831937515448074282) (lf 8255266875) (lf 8255266875))) (node (node (lf 12550627475) (lf 83569326489624) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559963) (lf 1153037513016737812) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321749) (lf 6125057704176870785044) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 134153036005436) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3375433) (lf 10134610055) (lf 10134610055)) (node (lf 90067113590792198824411146) (lf 131951999451166) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512007) (lf 1153037516237963332) (lf 13490512007) (lf 13490512007)) (node (lf 16175145191) (lf 7010564478907416199204) (lf 16175145191) (lf 16175145191))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 26941189365801) (lf 1144027563506122798) (lf 26941189365801) (lf 26941189365801)) (node (lf 1071978770998051014) (lf 7231916385199915925512) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 7231979452087373643814) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801155093) (lf 17046986878) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443220149) (lf 927853679867445324) (lf 16443220149) (lf 16443220149)) (node (lf 1728711) (lf 96766418878476) (lf 1728711) (lf 1728711)) (node (lf 14020102025498824769596) (lf 9445588746434104508464) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 999886538786652302) (lf 86864505847836) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 33539064504349) (lf 1153011673151037476) (lf 33539064504349) (lf 33539064504349)) (node (lf 1040479) (lf 8560036929110215540756) (lf 1040479) (lf 1040479)) (node (lf 3522841) (lf 1153049056546455632) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138821) (lf 3457321) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 12214255644) (lf 1400995) (lf 1400995)) (node (lf 34638576148511) (lf 14161362986) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892515) (lf 7231970434992514236436) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432581) (lf 3473749) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055082509) (lf 16107044904) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 6051162634893771505672) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438094895) (lf 107763145932836) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 927828394254614662) (lf 286748) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 32439284441139) (lf 112162400469046) (lf 32439284441139) (lf 32439284441139)) (node (lf 62127843418129) (lf 9445588724443871952904) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523800679) (lf 9445831935316424818726) (lf 8523800679) (lf 8523800679))) (node (node (lf 3691241495) (lf 837748699420803088) (lf 3691241495) (lf 3691241495)) (node (lf 16577388723) (lf 950362884863918092) (lf 16577388723) (lf 16577388723)) (node (lf 1777865) (lf 9445804899425009385484) (lf 1777865) (lf 1777865)) (node (lf 141304358985919) (lf 104465550524466) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 1080976068271767580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 139650796044446) (lf 1004407182454145074) (lf 139650796044446) (lf 139650796044446)) (node (lf 15638241477) (lf 140747421515796) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3162467) (lf 13624254603) (lf 13624254603)) (node (lf 792728653582860428) (lf 116559775957036) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388872717) (lf 81372987424776) (lf 44535388872717) (lf 44535388872717)) (node (lf 70926084202601) (lf 6936741474914936373286) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 5435957261) (lf 102259078152238) (lf 5435957261) (lf 5435957261)) (node (lf 8929061900174174208146) (lf 112163608428616) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102762974726248130400632900) (lf 78074720927756) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443580633) (lf 104465013653546) (lf 16443580633) (lf 16443580633))) (node (node (lf 10268893321) (lf 7600977371862391160848) (lf 10268893321) (lf 10268893321)) (node (lf 33539064487963) (lf 1071979316391034894) (lf 33539064487963) (lf 33539064487963)) (node (lf 1827027) (lf 7010609502809062080526) (lf 1827027) (lf 1827027)) (node (lf 141304359002353) (lf 882808886426894396) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 1134993975837835294) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111478853765) (lf 1004410481794383934) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 7010528450110397169700) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743115) (lf 3449251) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049810471) (lf 14227767342) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523139599) (lf 91268592222216) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507192074417) (lf 801731998506172454) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10134659219) (lf 13825761358) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950764670996) (lf 138552290541646) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 680007) (lf 6936723446222775697420) (lf 680007) (lf 680007)) (node (lf 16980598971) (lf 9002812845468741419056) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944730714125) (lf 98966247473176) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399583387) (lf 1004399484933111844) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241820749) (lf 7010501419716539875348) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 9445777905315035807806) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3375437) (lf 13356032135) (lf 13356032135)) (node (lf 102815948431499) (lf 9298086841542593069086) (lf 102815948431499) (lf 102815948431499)) (node (lf 8486430125394151096454) (lf 130856044576848) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 9002812838871671652388) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 43433863536651) (lf 3539327) (lf 43433863536651) (lf 43433863536651)) (node (lf 62125695688745) (lf 1144052852273938478) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781650092016033906830) (lf 9445525674049088651272) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329169461) (lf 9002866883166711824422) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840616371454885892) (lf 116561319559252) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103915996881045) (lf 954876377143345230) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023647) (lf 9445534683447366664204) (lf 2023647) (lf 2023647)) (node (lf 141304224719037) (lf 1044931877553176624) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8191210140077751713934) (lf 3087335452) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570860061) (lf 1004399485067329574) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826975) (lf 6494019607249497178132) (lf 1826975) (lf 1826975)) (node (lf 3473693) (lf 1153052355081388112) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3195179) (lf 1138823) (lf 1138823)) (node (lf 29139809902597) (lf 102261024309276) (lf 29139809902597) (lf 29139809902597)) (node (lf 69823216705567) (lf 950362887279837232) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990851) (lf 9445579723841686962196) (lf 1990851) (lf 1990851))) (node (node (lf 684626317392527492) (lf 3490135) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068316686594672459788) (lf 927851479636181032) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8560262138234951729288) (lf 76974940848136) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140203907735783) (lf 1153011673150914596) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 26939175854093) (lf 116559171977244) (lf 26939175854093) (lf 26939175854093)) (node (lf 92487031301390908245950482) (lf 131953610063926) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62128917192721) (lf 9127460872) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023655) (lf 9445525692740786323498) (lf 2023655) (lf 2023655))) (node (node (lf 12282175639) (lf 98965710602256) (lf 12282175639) (lf 12282175639)) (node (lf 16577388711) (lf 1071979316256817164) (lf 16577388711) (lf 16577388711)) (node (lf 1007709) (lf 90169483231246) (lf 1007709) (lf 1007709)) (node (lf 140204310388927) (lf 107764085456946) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2483134469) (lf 3309875) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 138546787385372) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 1153044112099770418) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 6567788577942053109796) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624500363) (lf 3309929) (lf 13624500363) (lf 13624500363)) (node (lf 26941189349415) (lf 139649520484396) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249052440094493458444) (lf 6936714436824497684488) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 70926084202545) (lf 93469628776486) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 5436219409) (lf 109964249595950) (lf 5436219409) (lf 5436219409)) (node (lf 33538661834773) (lf 131954818023496) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704738771141) (lf 666609716033650700) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105561) (lf 107763548586026) (lf 2105561) (lf 2105561))) (node (node (lf 972861642219094152) (lf 8855364976076177129488) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576115755) (lf 1004393986301149204) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728715) (lf 8781496933888400261134) (lf 1728715) (lf 1728715)) (node (lf 3162371) (lf 12617121852) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3522875) (lf 1105927) (lf 1105927)) (node (lf 57727649128485) (lf 100066161770526) (lf 57727649128485) (lf 57727649128485)) (node (lf 7822338331541218279556) (lf 14966833214) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 6936768495413189017636) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787525) (lf 3391869) (lf 112709673787525) (lf 112709673787525)) (node (lf 34637770711055) (lf 17046683694) (lf 34637770711055) (lf 34637770711055)) (node (lf 100948774286038799349235726) (lf 6936741458422261956616) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1153054011731804336) (lf 7010609516003201613862) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 12013756563) (lf 786467) (lf 12013756563) (lf 12013756563)) (node (lf 16443154611) (lf 138552693194836) (lf 16443154611) (lf 16443154611)) (node (lf 581655) (lf 9445480640251838119948) (lf 581655) (lf 581655)) (node (lf 16846315707) (lf 846773492338098224) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537050976269) (lf 112160387203096) (lf 33537050976269) (lf 33537050976269)) (node (lf 7010609527555859234970) (lf 950363985986175012) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241755165) (lf 9002749779680795328532) (lf 6241755165) (lf 6241755165)) (node (lf 3162383) (lf 13153992772) (lf 3162383) (lf 3162383)))) (node (node (node (lf 22541666164743) (lf 3359055) (lf 22541666164743) (lf 22541666164743)) (node (lf 1053944578930204834) (lf 6442827816) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729259970569) (lf 15571083368) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 846766895268331556) (lf 1925227) (lf 1925227))) (node (node (lf 87420906365067) (lf 89619861667856) (lf 87420906365067) (lf 87420906365067)) (node (lf 62125695672337) (lf 109963242962996) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523155985) (lf 9002812823478508863496) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443662517) (lf 1044926379995037734) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516071190661) (lf 79167924437008) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 1004393985495842824) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023575) (lf 103363488743436) (lf 2023575) (lf 2023575)) (node (lf 1153060609606975676) (lf 127555160834096) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6509813785) (lf 113254932480028) (lf 6509813785) (lf 6509813785)) (node (lf 68723570745373) (lf 1004407181648838694) (lf 68723570745373) (lf 68723570745373)) (node (lf 106390194929471084095537232) (lf 6936768486617095995412) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3408159) (lf 140753058660456) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3457325) (lf 1204363) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 14227767324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216607263) (lf 1044957720908464176) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876069) (lf 107762072190996) (lf 1876069) (lf 1876069))) (node (node (lf 900803498022609028) (lf 3318163) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103915460059301) (lf 1080977167783411752) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302231115) (lf 6493893499862860808200) (lf 5302231115) (lf 5302231115)) (node (lf 140203773452495) (lf 9445777891021384646692) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44531361898505) (lf 10940039198) (lf 44531361898505) (lf 44531361898505)) (node (lf 102816485367955) (lf 112162668904506) (lf 102816485367955) (lf 102816485367955)) (node (lf 101553901350691461164236816) (lf 9445777875628221857800) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114783975) (lf 9445534699940041080874) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282224791) (lf 112159850332176) (lf 12282224791) (lf 12282224791)) (node (lf 1499317) (lf 1004396184921784334) (lf 1499317) (lf 1499317)) (node (lf 614427) (lf 6936741461720796839950) (lf 614427) (lf 614427)) (node (lf 9445881518900173848766) (lf 9445777898717966041138) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4630814725) (lf 3506485) (lf 4630814725) (lf 4630814725)) (node (lf 100066766635142) (lf 837756396002148382) (lf 100066766635142) (lf 100066766635142)) (node (lf 46734412161093) (lf 1044951124644003900) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 747687703466000420) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143965709) (lf 3375473) (lf 42333143965709) (lf 42333143965709)) (node (lf 34637904994343) (lf 12214255662) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793800333) (lf 8781388844198808289288) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454063665) (lf 7231916401692590342182) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 97316510998665) (lf 12215148598) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987412501) (lf 116561923440716) (lf 64324987412501) (lf 64324987412501)) (node (lf 8117540287063797563540) (lf 6272631652368769122316) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523849851) (lf 9445777894319919530026) (lf 8523849851) (lf 8523849851))) (node (node (lf 3959676955) (lf 83569326391320) (lf 3959676955) (lf 3959676955)) (node (lf 94905178124558541550665754) (lf 1004407180440879124) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1663131) (lf 8781695092272004923406) (lf 1663131) (lf 1663131)) (node (lf 3318163) (lf 8781695117560772362300) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 10920940892388331929608) (lf 112160789856286) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1630279) (lf 1153044112905076798) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 96768029491236) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 918813498284261508) (lf 3506557) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943850287122169894) (lf 112156629106734) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405532717255) (lf 8560054936911655288840) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663492272) (lf 103365233573926) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 29139004465171) (lf 16107462768) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322573477) (lf 17046683744) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827033) (lf 6567833600744187363340) (lf 1827033) (lf 1827033)) (node (lf 14020102025499227619420) (lf 9445579739234849751088) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 86441664369572064459407374) (lf 131951596797976) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224218816401005428890) (lf 14966620196) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980353229) (lf 6936723450620822208532) (lf 16980353229) (lf 16980353229)) (node (lf 3293461) (lf 134153572876356) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79791760533807327459983364) (lf 3490127) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 100062001020968) (lf 1417261) (lf 1417261)) (node (lf 99135164195684672269221896) (lf 16376389748) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943787) (lf 9002857874867945439268) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124972175) (lf 13087408144) (lf 113810124972175) (lf 113810124972175)) (node (lf 11216124826914795094032) (lf 12080382004) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192783) (lf 846751502105542664) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549813) (lf 1153012772662542374) (lf 16980549813) (lf 16980549813))) (node (node (lf 810731505810817156) (lf 918813493921284112) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437260579116744491030) (lf 116007604191240) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973385289) (lf 107761535320076) (lf 5973385289) (lf 5973385289)) (node (lf 1153060609204125884) (lf 9445831940813982957616) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6509797393) (lf 376860) (lf 6509797393) (lf 6509797393)) (node (lf 139100906021037) (lf 14161330214) (lf 139100906021037) (lf 139100906021037)) (node (lf 106994141370981130044981282) (lf 96766955749396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 140753461313646) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 90119) (lf 90119)) (node (lf 417827) (lf 139646432821276) (lf 417827) (lf 417827)) (node (lf 138551150149804) (lf 1004399485335765034) (lf 138551150149804) (lf 138551150149804)) (node (lf 1925351) (lf 97866467393556) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432583) (lf 3375445) (lf 84122371432583) (lf 84122371432583)) (node (lf 24741897609229) (lf 13825065000) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 1153055659186454644) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826572574799) (lf 9002866882067200196644) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927820697673220230) (lf 10939072540) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16107577488) (lf 102266795671606) (lf 16107577488) (lf 16107577488)) (node (lf 44535388905489) (lf 9445579717244617195528) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104664461493) (lf 140748629475366) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 954862087250813060) (lf 927820693310341136) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819292339) (lf 1153037512211431432) (lf 12819292339) (lf 12819292339)) (node (lf 14564368585) (lf 130851279847436) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711701987074490430) (lf 8781496953679609561138) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 918844280247222300) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015844192414) (lf 846774592051052594) (lf 105015844192414) (lf 105015844192414)) (node (lf 7852564517) (lf 9445777882225291624468) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 3490145) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 109962706092076) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893197963) (lf 6051198663690790535176) (lf 13893197963) (lf 13893197963)) (node (lf 1144046262788341966) (lf 9445831934216913190948) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 26939175837705) (lf 11544059948) (lf 26939175837705) (lf 26939175837705)) (node (lf 6863008549520194945170) (lf 138550948364346) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728659) (lf 9445831918823750402056) (lf 1728659) (lf 1728659)) (node (lf 2023657) (lf 8781496949281563050026) (lf 2023657) (lf 2023657))) (node (node (lf 10330573011789929414664) (lf 138548129792016) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638710399027) (lf 122605076611086) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810635) (lf 9445525677347623534606) (lf 1810635) (lf 1810635)) (node (lf 70927023743073) (lf 8560145037491505184828) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 10000375941) (lf 3473719) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 837756396002197534) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907840344261) (lf 1153024867290472508) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 9445480653445977653284) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017446539126980612) (lf 3506545) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026184060943) (lf 13422362670) (lf 61026184060943) (lf 61026184060943)) (node (lf 990904631520952460) (lf 6567788562548890320904) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 111225898279995991730552880) (lf 9445525690541763067942) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 96766755192968) (lf 13423370312) (lf 96766755192968) (lf 96766755192968)) (node (lf 11363464594523139899412) (lf 116562057658446) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 729159) (lf 9445471633052583362572) (lf 729159) (lf 729159)) (node (lf 17114833147) (lf 6936777509209513541680) (lf 17114833147) (lf 17114833147))) (node (node (lf 12550627467) (lf 94568200896536) (lf 12550627467) (lf 12550627467)) (node (lf 138001528627387) (lf 1153044110086504468) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510321741) (lf 6493992585651732906004) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 140750105870396) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3408201) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 138549069316126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503843527) (lf 127557509644368) (lf 15503843527) (lf 15503843527)) (node (lf 132506789404873) (lf 801730898994544676) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 25840603766799) (lf 3441023) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189365777) (lf 116554675683374) (lf 26941189365777) (lf 26941189365777)) (node (lf 999912930287337614) (lf 792708306576998408) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315699) (lf 855775194034716710) (lf 16846315699) (lf 16846315699))) (node (node (lf 46732801187861) (lf 17047249022) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148056213) (lf 8855365009061525962828) (lf 12148056213) (lf 12148056213)) (node (lf 2023635) (lf 9002803818478277361676) (lf 2023635) (lf 2023635)) (node (lf 141304224768189) (lf 882802289357127728) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 999903581552459926) (lf 10603446300) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723570860085) (lf 1153044111160246308) (lf 68723570860085) (lf 68723570860085)) (node (lf 778271) (lf 91269397528596) (lf 778271) (lf 778271)) (node (lf 3375389) (lf 15972810832) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3506473) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 100062001020956) (lf 1466531) (lf 1466531)) (node (lf 69823216705591) (lf 14966669354) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990891) (lf 8560136008302017871892) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499205) (lf 3490133) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538393350157) (lf 16912449576) (lf 33538393350157) (lf 33538393350157)) (node (lf 1044953874296258756) (lf 6493884492663606050824) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 110620845065368920025317422) (lf 9445615761434799013924) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187857) (lf 1335324) (lf 1187857) (lf 1187857)) (node (lf 32439150206995) (lf 113261912113206) (lf 32439150206995) (lf 32439150206995)) (node (lf 62128917192777) (lf 882780299124572168) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800631) (lf 6936768498711723900970) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893331) (lf 9664053264) (lf 10268893331) (lf 10268893331)) (node (lf 12819292327) (lf 950363984375562252) (lf 12819292327) (lf 12819292327)) (node (lf 14564270233) (lf 9445831921022773657612) (lf 14564270233) (lf 14564270233)) (node (lf 141304358953151) (lf 9002866889763781591090) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682161262724) (lf 113256140750876) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 139650796011678) (lf 14161428530) (lf 139650796011678) (lf 139650796011678)) (node (lf 15638241445) (lf 9445831925420820168724) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3309923) (lf 11476787339) (lf 11476787339)) (node (lf 846773498580123788) (lf 11543511084) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12249052440094493458500) (lf 6125057697579801018376) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 62129856913489) (lf 7010528451209908797478) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288473609) (lf 1335342) (lf 3288473609) (lf 3288473609)) (node (lf 8929061901273685835922) (lf 113263120072776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762089264516544363790356) (lf 6124985642184786214924) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007273) (lf 9445588743135569625130) (lf 2007273) (lf 2007273))) (node (node (lf 10268876937) (lf 918813495263854608) (lf 10268876937) (lf 10268876937)) (node (lf 67624059232307) (lf 1153044109683851278) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827019) (lf 846754800640425998) (lf 1827019) (lf 1827019)) (node (lf 17249067249) (lf 8560172059089269456956) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 1144001175226794014) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377247941) (lf 104459175329854) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 93469494558756) (lf 16577781927) (lf 16577781927))) (node (node (lf 112709673787531) (lf 3187075) (lf 112709673787531) (lf 112709673787531)) (node (lf 34637770743823) (lf 786478) (lf 34637770743823) (lf 34637770743823)) (node (lf 61028331806735) (lf 8781397851398063046664) (lf 61028331806735) (lf 61028331806735)) (node (lf 141303419363505) (lf 8560090982201348735014) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403094675) (lf 13826023502) (lf 10403094675) (lf 10403094675)) (node (lf 12685058227) (lf 139651802185806) (lf 12685058227) (lf 12685058227)) (node (lf 974931) (lf 7010510422517748121612) (lf 974931) (lf 974931)) (node (lf 17114816755) (lf 9445534703238575964208) (lf 17114816755) (lf 17114816755))) (node (node (lf 1946329101) (lf 100065759117336) (lf 1946329101) (lf 1946329101)) (node (lf 105015911276715) (lf 950357388916310052) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369941) (lf 7231862348601457147924) (lf 8389369941) (lf 8389369941)) (node (lf 3195149) (lf 134153170223166) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129205167038635) (lf 11543085096) (lf 129205167038635) (lf 129205167038635)) (node (lf 1646665) (lf 140751649374288) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 9445534696641506197540) (lf 15638241481) (lf 15638241481))) (node (node (lf 43433863536647) (lf 878285499884830736) (lf 43433863536647) (lf 43433863536647)) (node (lf 62125695688721) (lf 100067638165556) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535523156041) (lf 6936777487219280986120) (lf 44535523156041) (lf 44535523156041)) (node (lf 112434676543674628493180980) (lf 9445588740936546369574) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 99516071190675) (lf 138551552344160) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460773) (lf 1080977167783559246) (lf 134702859460773) (lf 134702859460773)) (node (lf 1826967) (lf 7231970430594467725324) (lf 1826967) (lf 1826967)) (node (lf 141304224522429) (lf 11811815472) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2080612377) (lf 100059182333980) (lf 2080612377) (lf 2080612377)) (node (lf 33538661785629) (lf 1004400584578973734) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510288977) (lf 93468420816916) (lf 6510288977) (lf 6510288977)) (node (lf 3490077) (lf 1153055653616320592) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 13422362652) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638307647519) (lf 1004406082808283184) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990819) (lf 8560145015501272629268) (lf 1990819) (lf 1990819))) (node (node (lf 900799099506311300) (lf 3359067) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292645) (lf 954873077803057192) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044953874296258696) (lf 9002641686692668473352) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507192058063) (lf 127554355527716) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 44531361898509) (lf 116561319460892) (lf 44531361898509) (lf 44531361898509)) (node (lf 92487031319405306755432466) (lf 138550679928886) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 101553901283135817486237712) (lf 1152996279988125704) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023607) (lf 6936777505910978658346) (lf 2023607) (lf 2023607))) (node (node (lf 10671546515) (lf 100065222246416) (lf 10671546515) (lf 10671546515)) (node (lf 105015642742935) (lf 1153044109549633548) (lf 105015642742935) (lf 105015642742935)) (node (lf 680011) (lf 8781388847497343172622) (lf 680011) (lf 680011)) (node (lf 9445881521099734106334) (lf 11946033202) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630618117) (lf 3375413) (lf 4630618117) (lf 4630618117)) (node (lf 30239724199943) (lf 139646433230876) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630403) (lf 1004407183125233724) (lf 1630403) (lf 1630403)) (node (lf 1099005867796758692) (lf 6936723459416915230756) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994347) (lf 918828888426643500) (lf 34637904994347) (lf 34637904994347)) (node (lf 12249052438445024641036) (lf 7231862342004387381256) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129856716849) (lf 9445498668943998795814) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 79724190736521) (lf 131954482479150) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325524299827) (lf 138551887888456) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311307415701) (lf 81373255860236) (lf 119311307415701) (lf 119311307415701)) (node (lf 1908953) (lf 1044928579018293290) (lf 1908953) (lf 1908953))) (node (node (lf 1269787) (lf 1080943082923098128) (lf 1269787) (lf 1269787)) (node (lf 67623924949035) (lf 950357387842568212) (lf 67623924949035) (lf 67623924949035)) (node (lf 2056403) (lf 9445579720543152078862) (lf 2056403) (lf 2056403)) (node (lf 3187075) (lf 1071960072789819452) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3244349) (lf 1006706695) (lf 1006706695)) (node (lf 57727112224777) (lf 102265185058846) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 1071979319612260414) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243881) (lf 7010555471708161441828) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 112711552868493) (lf 3416479) (lf 112711552868493) (lf 112711552868493)) (node (lf 61027123585063) (lf 918844280247222318) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929465358) (lf 7010528434717234380808) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507124957360) (lf 7231970444888118886438) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 7748434236364146507923) (lf 1335392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996995749) (lf 139652204838996) (lf 103915996995749) (lf 103915996995749)) (node (lf 974871) (lf 6494019602851450667020) (lf 974871) (lf 974871)) (node (lf 16846250171) (lf 8560136023695180660784) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663780156267462668) (lf 113259898847256) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150620029098) (lf 1004407181514620964) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369885) (lf 9445471637450629873684) (lf 8389369885) (lf 8389369885)) (node (lf 3293455) (lf 1153029265336959044) (lf 3293455) (lf 3293455)))) (node (node (node (lf 22541666230281) (lf 3408207) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053936882281627786) (lf 12080021544) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729796874249) (lf 1071984269629177960) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960491) (lf 8560136017098110894116) (lf 7449960491) (lf 7449960491))) (node (node (lf 113809185431691) (lf 878304191582781456) (lf 113809185431691) (lf 113809185431691)) (node (lf 62125695639569) (lf 112162266251316) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750412361) (lf 9445534681248343408648) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664576181) (lf 11140726822) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117108257235077) (lf 819734300642738192) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 1004399483054063624) (lf 1499191) (lf 1499191)) (node (lf 9076798002143725928598) (lf 9445579719443640451084) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445872513900345000124) (lf 130853695766576) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6509813777) (lf 6442778652) (lf 6509813777) (lf 6509813777)) (node (lf 11658900734477227950124) (lf 950367284655325222) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 843877) (lf 7010555462912068419604) (lf 843877) (lf 843877)) (node (lf 3473695) (lf 9445804950002544263272) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335435) (lf 3506477) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 786460) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015911309471) (lf 14161412144) (lf 105015911309471) (lf 105015911309471)) (node (lf 7852597349) (lf 9932767252) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3375457) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 11543101484) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 6936615357632695353352) (lf 13893214411) (lf 13893214411)) (node (lf 9372026984762366017742) (lf 130852890460196) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3288473615) (lf 13087522846) (lf 3288473615) (lf 3288473615)) (node (lf 133603213615283) (lf 113262180548666) (lf 133603213615283) (lf 133603213615283)) (node (lf 696403) (lf 130851011411976) (lf 696403) (lf 696403)) (node (lf 17114783927) (lf 7010609518202224869418) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282159239) (lf 113259361976336) (lf 12282159239) (lf 12282159239)) (node (lf 1499289) (lf 1004399483456716814) (lf 1499289) (lf 1499289)) (node (lf 1007643) (lf 93468018163726) (lf 1007643) (lf 1007643)) (node (lf 9408965512754617893054) (lf 134152364916786) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9463472261) (lf 3522869) (lf 9463472261) (lf 9463472261)) (node (lf 126456052375714) (lf 10603528222) (lf 126456052375714) (lf 126456052375714)) (node (lf 97926681079912863791333380) (lf 14161510460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 8560036937906308562980) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217707533) (lf 3408241) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189316623) (lf 1135007169977434158) (lf 26941189316623) (lf 26941189316623)) (node (lf 120960038027460) (lf 9002749773083725561864) (lf 120960038027460) (lf 120960038027460)) (node (lf 70926083956785) (lf 792724799251415078) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 792713258540826760) (lf 13087719478) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 33538661720085) (lf 13690994764) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002018649834406036) (lf 6493992581253686394892) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389615723) (lf 130853293113386) (lf 8389615723) (lf 8389615723))) (node (node (lf 10671579283) (lf 711652306692849688) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124558541550600218) (lf 14161182740) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056347) (lf 130851414065166) (lf 2056347) (lf 2056347)) (node (lf 3514795) (lf 9003056046445689634876) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 113260301500446) (lf 1400875) (lf 1400875)) (node (lf 5302198343) (lf 116011630723140) (lf 5302198343) (lf 5302198343)) (node (lf 13282128667113555558440) (lf 9002803831672416895012) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 918828891648401546) (lf 3539325) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 91277957943850287122137102) (lf 1080976068271767598) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 113813078204559) (lf 93467615510536) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255348851) (lf 8781496947082539794470) (lf 8255348851) (lf 8255348851))) (node (node (lf 29139004497941) (lf 16107724912) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573461) (lf 138554572243056) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777863) (lf 6936768482219049484300) (lf 1777863) (lf 1777863)) (node (lf 14020102025499227619388) (lf 855780691592855600) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 87421577519247) (lf 138548666662936) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227823600260169882) (lf 1071979317867429924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553297895628) (lf 7010510426915794632724) (lf 138553297895628) (lf 138553297895628)) (node (lf 3408153) (lf 140750642741316) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79791760605864921497911300) (lf 3539279) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 12482723880) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527523827993837576) (lf 17181597824) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16846250155) (lf 9445579732637779984420) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955787) (lf 107212584632344) (lf 113810124955787) (lf 113810124955787)) (node (lf 132503030833297) (lf 131953475846196) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750412305) (lf 8560136001704948105224) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443547861) (lf 127554489745446) (lf 16443547861) (lf 16443547861))) (node (node (lf 954846693886673028) (lf 927820693310242832) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512784544503578662) (lf 1044951121154342920) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973385241) (lf 9395896332) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 7010609522600271380530) (lf 2089087) (lf 2089087))) (node (node (lf 6509764625) (lf 113254932529180) (lf 6509764625) (lf 6509764625)) (node (lf 139100905971885) (lf 14966636582) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892581) (lf 9002803822876323872788) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 140753863966836) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 12080021532) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 1004406082405629994) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 9002812830075578630164) (lf 1990887) (lf 1990887))) (node (node (lf 110510650499207) (lf 3391829) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538124898317) (lf 14227767336) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107668906181) (lf 1153055659991761012) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826572574767) (lf 9445588739837034741796) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 927828394321764490) (lf 4496670748) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 131953275011216) (lf 9371783759039157452854) (lf 131953275011216) (lf 131953275011216)) (node (lf 62128917192781) (lf 8560145008904202862600) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104664330421) (lf 9003083055948826001446) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1237015) (lf 79171279978512) (lf 1237015) (lf 1237015)) (node (lf 12282388647) (lf 1153044109281198088) (lf 12282388647) (lf 12282388647)) (node (lf 1777877) (lf 134149814779916) (lf 1777877) (lf 1777877)) (node (lf 115457101795695841518534718) (lf 9002857882564526833714) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1089541) (lf 3522863) (lf 1089541) (lf 1089541)) (node (lf 810742502000967812) (lf 927853678659469340) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 139650796044470) (lf 950362887414054962) (lf 139650796044470) (lf 139650796044470)) (node (lf 6778560549) (lf 130851816718356) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403029131) (lf 3514795) (lf 10403029131) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 112161729380396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8634004080183119200394) (lf 6124985639985762959368) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1144045712696983758) (lf 6494019617145101828134) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 44531361882121) (lf 13087637548) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929061901273753084066) (lf 139650460008506) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1744981) (lf 6493893502061884063756) (lf 1744981) (lf 1744981)) (node (lf 17248985321) (lf 9445579735936314867754) (lf 17248985321) (lf 17248985321))) (node (node (lf 84122774184073) (lf 139647641436176) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638710399019) (lf 1044957718626762766) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056413) (lf 6936777490517815869454) (lf 2056413) (lf 2056413)) (node (lf 70926889525345) (lf 104466221613116) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 11074117765) (lf 3506487) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 10603577374) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713432342661) (lf 1153037515701092412) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577847527) (lf 6494019616045590200356) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017453136398098442) (lf 3309941) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 34637770743847) (lf 13690830894) (lf 34637770743847) (lf 34637770743847)) (node (lf 120960037978252) (lf 6936723444023752441864) (lf 120960037978252) (lf 120960037978252)) (node (lf 13577380161131920359472) (lf 6936777503711955402790) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 96766755176584) (lf 13691543628) (lf 96766755176584) (lf 96766755176584)) (node (lf 11363716799950764785700) (lf 13825212494) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 974937) (lf 6494001588452941152268) (lf 974937) (lf 974937)) (node (lf 16980599027) (lf 8560090987698906873904) (lf 16980599027) (lf 16980599027))) (node (node (lf 837756402512576650) (lf 7527046284777389129752) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399648939) (lf 1004393987374891044) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389402717) (lf 6567779561946705330196) (lf 8389402717) (lf 8389402717)) (node (lf 3293449) (lf 9445804925813288452156) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3424585) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 139648580960286) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893165191) (lf 1728592) (lf 13893165191) (lf 13893165191)) (node (lf 15638257865) (lf 8560090981101837107236) (lf 15638257865) (lf 15638257865))) (node (node (lf 43432789811215) (lf 3473791) (lf 43432789811215) (lf 43432789811215)) (node (lf 62125695688749) (lf 131948912312366) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071978770998050958) (lf 8560081958509419560968) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9224480056519836713138) (lf 8560145025396877279270) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980732527781374738436) (lf 954873085252239432) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16443154597) (lf 1080976068271931468) (lf 16443154597) (lf 16443154597)) (node (lf 1728663) (lf 9445525676248111906828) (lf 1728663) (lf 1728663)) (node (lf 139105067245757) (lf 8560172052492199690288) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 999903581552459918) (lf 927828389891653660) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 33539064438813) (lf 1004396186532397094) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827023) (lf 8781397857995132813332) (lf 1827023) (lf 1827023)) (node (lf 3391773) (lf 16375513168) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3522857) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 12482723868) (lf 1351717) (lf 1351717)) (node (lf 34638576082975) (lf 1071979318270083114) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925315) (lf 103364025614356) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370117) (lf 3539285) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538124849165) (lf 17046683688) (lf 33538124849165) (lf 33538124849165)) (node (lf 972888033719779464) (lf 6567671468958578475016) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140203907735787) (lf 1044925280483409956) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9346855575561) (lf 548892) (lf 9346855575561) (lf 9346855575561)) (node (lf 63225878454323) (lf 116560447045686) (lf 63225878454323) (lf 63225878454323)) (node (lf 53331750363153) (lf 107761266884616) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023667) (lf 792726998274670634) (lf 2023667) (lf 2023667))) (node (node (lf 10671562903) (lf 927820693310390288) (lf 10671562903) (lf 10671562903)) (node (lf 12819292311) (lf 1004407179904008204) (lf 12819292311) (lf 12819292311)) (node (lf 1777817) (lf 81373390077966) (lf 1777817) (lf 1777817)) (node (lf 141304358887615) (lf 9445588747533616136242) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 1080977167783411740) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1144019321196298398) (lf 14966734898) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16443547845) (lf 6272640672762163413028) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3178857) (lf 13624270987) (lf 13624270987)) (node (lf 846771849111306380) (lf 131952938975276) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344237589254090412032012) (lf 6493992579054663139336) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856913457) (lf 765703201487142950) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5435957257) (lf 548910) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 116561655005256) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 6493920523659648335884) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007257) (lf 882798990822244394) (lf 2007257) (lf 2007257))) (node (node (lf 14563877013) (lf 8855355968876922372112) (lf 14563877013) (lf 14563877013)) (node (lf 33539064422427) (lf 950349691261059092) (lf 33539064422427) (lf 33539064422427)) (node (lf 2056415) (lf 8560136005003482988558) (lf 2056415) (lf 2056415)) (node (lf 17249050865) (lf 107764756545596) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221798021) (lf 3440955) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 98966650126366) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747289221) (lf 122608297836606) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 9445498667844487168036) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835723) (lf 3219847) (lf 112711552835723) (lf 112711552835723)) (node (lf 61027123585067) (lf 16107044910) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028197556239) (lf 9445480638052814864392) (lf 61028197556239) (lf 61028197556239)) (node (lf 141303419314353) (lf 97867675353126) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12013707411) (lf 14228414548) (lf 12013707411) (lf 12013707411)) (node (lf 12148170917) (lf 14227865684) (lf 12148170917) (lf 12148170917)) (node (lf 679959) (lf 747674509326467084) (lf 679959) (lf 679959)) (node (lf 17114816747) (lf 7010609521500759752752) (lf 17114816747) (lf 17114816747))) (node (node (lf 4093878293) (lf 102264782405656) (lf 4093878293) (lf 4093878293)) (node (lf 105015911211163) (lf 950362886474530852) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820701) (lf 8560027921910960783380) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 140750240088126) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 129205167022219) (lf 376872) (lf 129205167022219) (lf 129205167022219)) (node (lf 57729796874309) (lf 140752454680656) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145161) (lf 7010609514903689986084) (lf 16175145161) (lf 16175145161))) (node (node (lf 43433863667727) (lf 107212047613968) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941055115281) (lf 102266661453876) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750412365) (lf 8560090965708674318344) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980549875) (lf 882796791798988838) (lf 16980549875) (lf 16980549875))) (node (node (lf 117108257235091) (lf 83572547584016) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460757) (lf 1135020364117311566) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023623) (lf 846753701128798220) (lf 2023623) (lf 2023623)) (node (lf 139104664395965) (lf 1071953475720052784) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2080612369) (lf 102258474024988) (lf 2080612369) (lf 2080612369)) (node (lf 68723570810925) (lf 950362886608748582) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657838169) (lf 9445498659048394145812) (lf 8657838169) (lf 8657838169)) (node (lf 3522845) (lf 130857453863016) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1335431) (lf 1335431)) (node (lf 29140078338053) (lf 13690830876) (lf 29140078338053) (lf 29140078338053)) (node (lf 69823216672815) (lf 1004407182319927344) (lf 69823216672815) (lf 69823216672815)) (node (lf 1597603) (lf 9002866873271107174420) (lf 1597603) (lf 1597603))) (node (node (lf 900803497552822404) (lf 3391835) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915728511147) (lf 109957605818408) (lf 103915728511147) (lf 103915728511147)) (node (lf 1044953874296242312) (lf 9445363544462503018504) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 140203907735759) (lf 8781695104366632828964) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1140973577) (lf 13087014940) (lf 1140973577) (lf 1140973577)) (node (lf 102816619602099) (lf 139650191573046) (lf 102816619602099) (lf 102816619602099)) (node (lf 101553901350691461298487312) (lf 127552476479496) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17114783987) (lf 801734197529428010) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282159251) (lf 102264245534736) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 1004392886386851854) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007699) (lf 6936723447322287325198) (lf 1007699) (lf 1007699)) (node (lf 9445881521099733975230) (lf 1153019369732309042) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483200005) (lf 3391797) (lf 2483200005) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 1144046255204073500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 950367286131720252) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 7010510435711887654948) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3162479) (lf 1155085) (lf 1155085)) (node (lf 26941189349391) (lf 12080021550) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249052440094493409292) (lf 8560027915313891016712) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 70926084153425) (lf 6567833615037838524454) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 97316511015053) (lf 12080930868) (lf 97316511015053) (lf 97316511015053)) (node (lf 29140480991253) (lf 139651399532616) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 9445399575458545303564) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153056760913527000) (lf 11409162282) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 2080612379) (lf 83565568294936) (lf 2080612379) (lf 2080612379)) (node (lf 94902964506261946789871642) (lf 846758099376635924) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1728667) (lf 107761669537806) (lf 1728667) (lf 1728667)) (node (lf 3227907) (lf 1153024867290447932) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128457) (lf 9371783745845017919518) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670170696942895236) (lf 1099000917376532542) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129453998121) (lf 792723699739787300) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112711552835717) (lf 3441021) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049777679) (lf 927851479636181038) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 7231889363602151653384) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541424) (lf 846767994779959334) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1220629) (lf 786499) (lf 1220629) (lf 1220629)) (node (lf 134702859460787) (lf 16107044960) (lf 134702859460787) (lf 134702859460787)) (node (lf 103367511432038938879508502) (lf 6936741460621285212172) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2072701) (lf 103365904662576) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 116558433779736) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 1044957720103157796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832804045) (lf 6494001592850987663380) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 127556503011396) (lf 3326223) (lf 3326223)))) (node (node (node (lf 40134926016521) (lf 3440975) (lf 40134926016521) (lf 40134926016521)) (node (lf 8633913990596238000266) (lf 98962489376808) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57730333745161) (lf 1153049062921994344) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846282987) (lf 103365099356196) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365063) (lf 10939924496) (lf 87420906365063) (lf 87420906365063)) (node (lf 91882494582086001678942224) (lf 113261777895476) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843434569) (lf 7010609499510527197192) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980549861) (lf 1071947978161913894) (lf 16980549861) (lf 16980549861))) (node (node (lf 117110136316053) (lf 837748699420655632) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307680295) (lf 1004407179635572744) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 104463000387596) (lf 1777753) (lf 1777753)) (node (lf 1153060609606779068) (lf 134152230699056) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1946361873) (lf 11543085084) (lf 1946361873) (lf 1946361873)) (node (lf 103916399665325) (lf 116009617457190) (lf 103916399665325) (lf 103916399665325)) (node (lf 876645) (lf 7231916391796985692180) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 9445831971600308535400) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597579) (lf 3359023) (lf 1597579) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 16107044892) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866551) (lf 14966718512) (lf 140200551866551) (lf 140200551866551)) (node (lf 7047258181) (lf 1153002877057892372) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885787659) (lf 3408225) (lf 2885787659) (lf 2885787659)) (node (lf 103915728511141) (lf 98967589650476) (lf 103915728511141) (lf 103915728511141)) (node (lf 15772262603) (lf 7010402333927667777544) (lf 15772262603) (lf 15772262603)) (node (lf 1144046262788374758) (lf 134151425392676) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5435957263) (lf 1335336) (lf 5435957263) (lf 5435957263)) (node (lf 133602810945683) (lf 116560715481146) (lf 133602810945683) (lf 133602810945683)) (node (lf 1745107) (lf 134149546344456) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 846770193803214890) (lf 16577781943) (lf 16577781943))) (node (node (lf 6715326495144419672198) (lf 116557896908816) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1482905) (lf 950362884998135822) (lf 1482905) (lf 1482905)) (node (lf 104576584825608356753915930) (lf 9445498655749859262478) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2105473) (lf 140749434781746) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 10000343173) (lf 10000343173)) (node (lf 126455045701766) (lf 86867861372958) (lf 126455045701766) (lf 126455045701766)) (node (lf 97926681115941660810297348) (lf 14966816828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 91270471270436) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217805837) (lf 3441009) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060967) (lf 1144014369366392878) (lf 61026184060967) (lf 61026184060967)) (node (lf 990904631520952460) (lf 9445471630853560107016) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577380161132323209296) (lf 8560081975002093977638) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 79724123619464) (lf 12483584058) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325524299813) (lf 131955086458956) (lf 64325524299813) (lf 64325524299813)) (node (lf 9002984002601856041108) (lf 6936714439023520940044) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389615675) (lf 134151828045866) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671579275) (lf 86871619387416) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559987) (lf 14966489108) (lf 105016045559987) (lf 105016045559987)) (node (lf 9224371956932425629850) (lf 134149948997646) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3547567) (lf 9445777904215524180028) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 32438747504683) (lf 116558836432926) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893181639) (lf 1044951125180874820) (lf 13893181639) (lf 13893181639)) (node (lf 13282160193960348811304) (lf 9445525689442251440164) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 918828891447050372) (lf 3359103) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943849737030778894) (lf 1080977167783411758) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405532717199) (lf 6936768480020026228744) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679219) (lf 9002857875967457067046) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190542357) (lf 16912769148) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058213) (lf 139654083887216) (lf 12685058213) (lf 12685058213)) (node (lf 2023641) (lf 7231916387398939181068) (lf 2023641) (lf 2023641)) (node (lf 114852675792889672658288700) (lf 104465416306736) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 105014032031887) (lf 139648178307096) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548349) (lf 1153011673150939172) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 7231871355800711905300) (lf 794719) (lf 794719)) (node (lf 3424537) (lf 15570108496) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79791760605869319544422404) (lf 3211601) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538393350187) (lf 102261024309288) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135754527527676485877768) (lf 17181696128) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15772246187) (lf 7231979450987862016036) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124955783) (lf 878301993096364056) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879678096) (lf 138550545711156) (lf 11879678096) (lf 11879678096)) (node (lf 62127843434513) (lf 103363220307976) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443547829) (lf 8781695105466144456742) (lf 16443547829) (lf 16443547829))) (node (node (lf 954862087250813074) (lf 86871082516496) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11437512784544503578646) (lf 1044957718224109576) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288969) (lf 1152998479011381260) (lf 6510288969) (lf 6510288969)) (node (lf 115457138711704186634747998) (lf 846774591849726002) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 303139) (lf 116553870065692) (lf 303139) (lf 303139)) (node (lf 103916332548268) (lf 1071979318001647654) (lf 103916332548268) (lf 103916332548268)) (node (lf 1925349) (lf 9445525680646158417940) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 9445831974898843418734) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p37872 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aac0b2852f067238fa5fbc7370cde198c2358bf70ae944ce37486f922662aaa8aec1fb1311211e4238a4122b71d2c21091588a73112429c51598bd21ea43888796a2af45548a147bf8a3e176438387bea2ab10842f490ae908f211c55951098df244228a9c7af0dad45462f590aea29f17ac80541778a3e17640bb484794da2ab452081c10bd61d2c0fc81fb217a27144c48aa1031e42bc0f1840701c603ec54e8aa90466211c27d84ef155e2a9c43dc7af2195211e345870d0bc6210c1be83830612154c1ed84d704ba21f416f882790b2209a421c5e3108e210c45388cb10f6239426a85990f0d45361198382a2971a2c3c2914985ba451e47391459186208a8a1c1f91389450628f8176a27f05e40b88024a27b17ac0cd81c103d544ee2ec8778a27312742df513787ca1d7a89ac5a70b520f5a899c1650a5d42f62f590bca14f107c853513181160214012512f877644b6420912b91aa2132894c73b219120fe470883ea24f1174448c8e11122155a892c7170e36186229ec5890a79448e4738879918621e2890c7070bb21dd288fc30b202144762f58421201505de0bb853ca23715fc28685f2a23303ec80f51178a4616fa88ac6450ce1444e8038024a20b1e0427a9104a22319a430c910f8e921dc2886c62d0451442e0de8024a213176429e47f990b21fe2883c5ff0ce1441686885f2a20716f43ba5101867e39b287fc37f21fb232c42150fb91421f7e46587dea1f31c4c3878618a1ef1a5c27150f58e9e1d3430c50f3808a05ec00d80dea1e3148c3a686e68fb7147c3ed50ef85a23d62876c5e90ea210843ce50eb81f61392874c51f0bae14f2873c51f0a7943962218538a1c7147c29c48a5914e2292870c14f0649437e0cc809b88c615d204cc0990012026a85ac669216943761858f888de71bcc37f8618a1af1eb438885e90dde1bdc3a290d6a1b70c5c1e950d9862e0f5a86bc79521ab1a3c3498618a1a706fc07981e29093216442450d1913a433e47088dea19b1d2c865c5db0eed43262f1870d08321e02863c45f09294316811875e91a7235446948d791ae42fc297488991121d7c46588d6a187221c860c8d510c942fe4658888a17b10740cd900aa177234c85cc8d511c51f7644388d50fb942de31f8794a047408c46950b58e2217a433186190e9e1a3c3ca50b38dde1bdc30c47f7914e1fda3f3c8d50fcd42c639d875ea15f063c80550ad837e079210ec03b0439200e2eb84430a751fc605487f08f8301f440188cd0f8142ae1af8226a15319ec34f50a78ea2429638e8796848308243278240a113082485283930aea193c84450a5841208f4833c71320cd428e308860500be08fa850c04501bd1f8645387e0a13f02a406c509d808a401c06c509b8f761fea84cc13701b14256322909481c302c42df40dd81ba002c07050978b1615d284ac0650485422e106908aa12719d416880a304c942463229060a11f018c2ba508d83f626e2845c14f06ba373a844c06b047d421e0568274a10b01340c150838b7e401c25c80dea10308341a986e1065141fe82b87faa0fb06841d0507b88c2125283cc14f20ef01140bd50758c761972839c299015209c2838c463004941be2188529087d41b60d483a0a0d716142ba5069a07e19c2120c06b0481419e3278574a05b013481648c7838a070c01247cd919e1f323d9c7b3000d20be0e183d68fc719f42df42fba0a20bea220c4310c4614a422047bf8b0a14f2152c35f05491eee466882e8ef71efc3f146ed8b72130a0b5c6ed02d61eec46347738ee6169c3bd445988661162832c06b0ae9418e31f8670854b081c02382a5044d4186032823ea0bf08ec11e80130c0a09e282ec631040e0d9c114505b802a060a82cc4e10ae9415e4668802a0ab081c027863304591ed63da8802a0a710d403384e10c9211aa828c803119a20a2827c01b04d60caa826c82905ed204e4678812898f081c825822b0bfa17fc263504b8012002c11f860504e94126219804f0c661152823c433009e18cc22b47db8b0e14fa3ddc7bb0fb520464668810898f08fc00982748983131c2d284c0a08b128426147d191361f42821c7cf10bf232442f4dcf8dc20caa670c207009e18cc11547fd91921ff2457c67f016609da3dac7b5115e19623f8c67b04e9042647087f0820f041c009810899ab33546e783411ce9335619f83431c19334602b863b046d327e05985be9933334464c8cd5056e327a64cc2c1056a3262668cce119360b346684cb7849a091465b501d8bce4072820c0a90532036281fc487090215d25c7c67b0d412e365c68b8f0ae940f63c986a2a07719f413a50398bd210b45ea5037a0561a7281ac3db20671d543a98618a06340340f5902f837e009224bc46108c6090a248c4970aba1242816c4330a6e18bc22c502b8cf219dc2df5029913e198646a88868cbf19842fa865ea04f06fc05a50259112232c3f4502391aa227a810c49b095d1ef63de887aa03f179c22f849d09c9407622f84e8a0371d443cc50198e961de280bc49d09791a9633d82788d471a9430286a2a02b1c7421550138fee229c474501183720f8c1dd487f8cfe16fa1eac85d119e21fa1e9c3d50b7a0f4a807c6390cea1a32806c195037a07aa805c1c103c940263568fb8a00f029c05585bea00b053c194500383fe0872800c04501b5) (ReplayFast.packedGroup 6 0x14940aa4229840e08a2115c2070455089e1038226848708241214271841609c211fc209047d08f6104823c8477082411d45418a3e150229dc51f0a7514fe28f853e894f10dc25344538866114a857c0a720011156219845489cb179c272446b886a11aa13cc20b04f14246105827284ef082c13b4275841609d2273c5e709cd138e2f384e289d3179c27444eb8bce13aa3cec5e90f391e562f487948f3317a43cc432b841a0caa196c20d06590ca61068328864b08341924327841a0c9a802c20d200907a62f581e883c717ac0f141e58bd607923cbc5e90f2d1e6e2f4879aa01b107489e4ab38e8a4562558c71721e12abe1049090915f082c45744c7852a131a556c5eb20192aa60c681b2954b010c04941eb8bd607aa551c4610ae92a8629481a4953f42f41d04a9d8a0e3fa20c0c015030129b624e84c29483162c3d789c58cde1cda4c4caab0049079e2f581e6924f00f404945398a3e1c0c29c49258e3642da443c5e708be15d22a7caad110e161c28f854f1562249449381f903f607c44e28989148217ac0c78aab073e0e745368405153e2a8455283f1217205bc0ba802501ee437c0f187230e221c3c0e08ab3064e2a8c3d190dc94db15fc0fc89c503e229040fd89890bbe153c55885d5073e0e7454f8aa107e229b455787a7223642bc44e8aa311c206e439f830b10960eec2048a9c94db153c55881f9138a0e7c54f83f1073a2a8420281f11482063c2f581fb1312221c2c3851f0baa29b454e908904662aa48b5900b8be23b5a554c57f0f3e1eb48578ab30e762aa2555c5eb21a5235e21c848e917f12142ba488d8dd6235a443c8bf1556153c5588aad0af2177c2c5851d0baa07e40fd81f1138a262452085eb031e42e41ce815715420e7c54f83f10dd614bc443888d11aa229c471883b06920c2c551915520162acc203873b0f4645ba45fd17d1555219e36288bf10cd21c6453887091af14742ea83f111ad462e66688daa1831174810847b218221b28becaad03f245f28c4c62d0ce145f64e28aad154a153c558918b0af614742ea81fb03e2262452090af15460fac39f839f23122a7c46bc75f02ca235a8b5cc47153a29b41ce9089154244161198ee095532a8c2ef8ab322fa45ac55484f50d1617cc8688782a15f063c2f585df22aa42bc0e090bd1566101c0f18aa10e7603ec38691051551462e55887a315660e7c54f816523120fc428e857b0baa14bc44688a710760d240f88a4122aa0e74551830b15414626375839f153d430e8618478a30f03cc8c2c0f70049460e1b083a0a2ff13d423f510d840e44328bbc7490e8e18628aec5a90b7a1de28a1c8cb10cd1fbe42c87eea173063c04881b29e8b0d841ff4aa78dea1c1486a48df91c2178c46f878090632324418454f955a450c55690b90e8a1ea4553854f22ee17a438890a522ba29b45578a9d05d60c04550818f0b1e2a8c492917f012206cc1cf90e107fe2a7c1f1830b1e8945fe5368aa1153a08cc55782eb06022a942868c191d7a09042ba50b995662ab42a78aa3154e42e4557517b8e82178c206916f8e1a1e0285cc7a5073a0e7c5508a9f0e1a442c8b7884da1722132553c925124e153c8bd8aa7155945ee3d790d7073e0ffc3b94aa78a9e07ec4c48aa722ed442e3a0840d223d2a9e0c785eb0b1e24944938aa70cde02442488495073a06cc0268463084e42b488581e4954f45ec0c78aa5154e0e748bf51818a4a15d28bfcaa115462acc8b5818f0bd624945368a9d084e08cc0f48ee501ee08ea8bec18f0bd603ec8bc81e8a2f7063c2f585a903ca45e61ce8426a2ef07c452051758bd21a5c3ca87990e3a1092875c5eb08be43aa0bbc58902ed42962f58423214945ce2f5869701f61e542b784e8a2e321cc431516f8e82178c8b58780954f17ac49289270a0213d45538aa901f612740f184e5098606f40df846722db034c012452d8a3a14b28b5c411153911fe22e847e9047230c41182dc917f232c45f51098b0e44223dcc00711361ee20bbc70702ed14f628f85d90a7945a60e284a10b7d429e2f490a68a9f2ab40f8854ea1ef117c87b51678b1a02440a38145014a037c024804522cb123c8b1c57103653336453888c9977346465d8249199921ce4708872a2c31d2c1fc86fb0ee9457e3a583f921b1455e01e80d8a297105c8a6454f8a9e2902899c7110f52435c423c73721e242d22a7c54f108d442628f9108a1cb15242a38382a157147c87248038a3e200a2a7caad22ae153a783c4450981153e85e854e906f235441b83449183230c460454f955a153c8a891429bcf1c4c33187368bdf15d439b866f08d5153e1fc81c1228629b45508a9d0466101c559870d031e17bc2a785df0bd607ec0f1898901c603ec8a58aa88a9f101c2a74bf78bb61dc22a7cab30f4a2abc0c78aa1124a17ac0fd81e3131203ec07b823b0a9d17be2c7818f14da2a8454e82331566249449385eb05d60ba455789890f5e078c07d80f7155208ec345854f18063c242f787130e4a1a9c78085ff04a608a472245ef8f5e15d432486a708d640ac337876f0e6d153e54e8ab315521a2c071858f14da08cc54f870d0b92177c49285f10bde210c1c1837d0a9e154c26b887311c222148998bf71e0e0cec19c8de71c82012c8554bf7953e44cc3d78925124e2fdc2b287130d4e17fc81582290bb2)) (q (ReplayFast.packedGroup 6 0x180419352698cb6499e44c8800a043073481052658e82237a931c5b9097949860e081e6a4bf15842b88492a4bb119c07c84e4a4b706f40ca81e486ff0cd41bf516f837a45ba92cc65b00fa22ce3e388b2a4af442c426917aa4ab06f42df5253807a036a91ac4ef244f126c26a4d31817e34c28cdc49b233546560cc9194a24f16740ea4f978bc2449a7bec73f0ec1391e185840b07ca3df26abc0ef244e076a46dc59f11b50d262979235069135567f68f9706723a4a69dc7fd0f9d2ae655c8d571a763c341478d549aaf09f414582891aad34ee14182851ab92ae655c8e531a7a0a1c7234ab9957234ec1468e48a4a309f41448f22a49f0a0c7ab4ab9850209fc69f4a518296067a0c0c00903012916318822e94872914521841b08222942521ca4308262ae2522ca57081a10645224a57882a102420b8a56a49b013422c50d18f0a43442f9524b8b9614ba924c6430c8215d2923c5c30a5d49168bb923b8c521dca880d23b248a44047c45245866a0ce473e523b9d4a48ec7e452438e1a237e46f85f290932124447524181f6078a217c5eb0bd210ba91fc43b0a59462e8c590b0a47b002c13a523b86623e8a91cc26d0c3148de42488eaa46b333441d50ffa2f610340c4830b0e1a43fc472512d831220ae185840d0e1a442c896837e9027204c41548df91be22720c2c5db097905fe0c2800d02fd48ce2c592318cde1232917c0ad004948b6056903aa4571cec44645fb8bf6216a914c67b04e9489e8e184d6a44b1d042088780a44702a413a52218086116290fc4370b7d487634b84e2a43718fc87a51bf882246fa90cd0f50f29457e0e0915ea42f011c11751378e7e44da90ac75107ad484e2cd84b2a4231a6c34c8618a41f06fc07e81e2a3af1a1439d90cf23ae1e0c071840703d148362358574a41710e426248dd8c5e1142429c3bb10a62372904c0a501b1481e3a8879ca40b15bc24a520388be138a900d1770ee147fe0c881b2a3fb166425951fb8936224a8fcc70f0dcd47de2af8573036547d60248452a3e716ec26151f1809247be3178456a3db117488851978b8615e4280843b232d47ae07c8024a3d3019412151e78e960fe43bc51e58f521d148f1c7110f290c8619086e6a3c31c348c951df8c6611628eec8791145476e2779110a3b319bc24a84910ade40b452051d7a19e21cc39d86850efe154426b51d5884607928e9c87911ce1e128e8c04908a9155e2f181890e1a155c474877ea39f1344891877ea39b16e426251cb8e3a108c3ce51c9884247128e3c01502f547163a88796a38721e43fa409b80c6026a8e0d1770b7d46fe3438782a37b1cec3bf51bb808600f426051b98b3612ba8dbc04501b146d624f861886331c6418c86e6a36716643bf51b189461a4427151af838207aa8d6c01b02f546ae21c84c0a35340ac26f84a6a34f117c27251a59bce45dc3ba51a3894212fa8d0c45d09a5467e0218452833b127c2df4197833a065a8ced12309a1466e07184d4a333135c8918782a32f14b4330889f0be5430e2e5843b218614b235fc4d10d7e23163de88c4a32b065401251938e761e028c8c1e9231f078c0e08426a31b18bc22a517d893a138a8bac68909ad45ce3109002a2df06540aa516b8c96090a8acc0e309a50eb61d68892912b1ee444a509ba13608128a5c7b30fb144f60278633045d446e3a28794a223126c26850f18b321d8286fc04d08a942d624e84e4a0bf1a1c20b8784a09f18ac228504b800e1f3a4fbc45f0919153e2a789f6a073016c03084e4a063025c01f80430a7d334601f80430a7532de0ce88e180c215d246ac44d21c5233e2308618832f065c01248cd895a1344439886a9197198c88848c9a2e645d2461c5eb206122e6386914a916f1eb485a48b58bd640e210ec627043922b62f590de9157082c82f48a7849632da44dc01d209d21661278cd08627082c8254273841209ca102c20506250c461028310862b081418a4237840208da132c20304c9098e101826284cf080c1334269840609a221ec431087910fe218843e844307fc11044d38bc2134a297c51d0a5d14ae28e852a8a63147429845f38bbe17ca3c0c5e30f01076e2f281da8f07178c3c1477f8bc61dfa3c3c5e30f0d13662f084d889af178426b44d18bc2134226ac5e109a9087e0ff821e843707fc10d485390b2214a407c859101d20f642c883c8b3f229c2cf4557914e155a3f6c8a70fd921a64538868800f232400347c591921f1242ec8cf10b921be461886e9037230c40d480b9186202a41cc8cb10711ede46a87b690db2354436489391c2224a425c8e11095207e470881e90af215c45c489990ae22d2441c8571105218642b88608fab226c3ea47c791361f1a2fdc8cd0bf51ece46687b2912f233445b47d3919a1f4a2fdc8ab0bf5225645685fa8b3f22642cf4893912a167a3dbc8970b3d155e4498556800f1edc0034239840208e2870c5df223543761a986e102a20e2419450ab8b0a175c85550d3831e07923c2c5e30f0914e62ec8538924b17a449250b98b1a42e2856c5eb215942de10690e0888300e4220509584124252849c2032125421e1059086a0c3082483047f184161fc26e7c20d1b9d125e1048496a077082c81d501b8bd2406a352c20b0d4908be103822e845b081c11644518866114222bc43308ad1b9e29186e682ab) (q (ReplayFast.packedGroup 6 0x2af21bec5e70bd20df45ca86a30eae16c42d787b1261e2ff49ae8c8318b630441ec82cf26790df6517936b174230549ae839b06f92dce032823a86fb28ec2d885af186a2e6c52683d707b209ac1a7837d26522dca5cdc2bb056a2fc41be8c06972b28bc5ca935d17362ff4624932517ce418432286d98c961b6299bcb7704ae3142992cc7f18b63024159935e98ff0aec5614c49972a4d745fe8b9b145e28ec6248be7266e4c941564c4980ca0e6c11d4be78b6216bc1ec8be718922fca5fecb9b172a28ec1be80ad26522dcc63f8bfd266f092c126873116fd301660b85b10b5e30141ec8c49874e2e762f485eb1586295420d8b26973728bc60f4b7396e609141258b7096e72dcc1288bc6972b28bc9b5935d173a2e8c5ca8ac305764cdc98b8b98972b2e8c2d885af17360f6415a933c945f4dac2f385eb145e0bf40838ba8945f4dac9b685e70bd21a8c3ab87b1060a4c3c5d68c83189204dc5ca81d126aa1a2c3438a2ea6ab179c2f48a310d1228da987c75726de4c3c2f49354a6df1d5c3d0930ea6db1d5c2f487b1060a4d7c5d68c49026e2e540e889faa6d74d74629935d26cf4d9c9b4c5eb26d2104420d841714aa436452953698bd217ac53385e70bd203bc5a65367a6ba2b0e2f485eb267a43645698abf948e106455d4a4d8bd217ac5218a4d15862afa807c4cd201d4d960fc89faa6c727ec9b0c1f913914d7e2f49358a1b316c42d790d8a6bb17a42f5935b873610b29accacd0f462b4a9abcbd1182a09145f853558f4e2d6a9a1c64526854d4e02f823ea6a308f411d864500be2dfa9a7c05f04754d3602f934b8c8a08fa5fccbf9187d31fe61f836717f331fc3ac8c7a97d70aa4989931717d64d2c5e3825317f14d2e126824517ad2fae5e58c1b04922faa9a4c5af0b421dda4f5c5e70bd627844f580ef13e54d1e0e88c40a0ff41fc98e5337a68e4cd699a82c3266d4cd699a8c16a68f2eac62a82c118410eb61d583aca68b15fc5974d3b9a7603029a1c23f003218629a0c1f114794cfe20c840d14a94cf62f485eb1582291c2098ad2a67707340604ae380ae2b8a99cc40b164d4cde16c82d5173a0df45f55335858a0afc5d1837d17e54cce207841114cd4cc6325823e86231b7c188532f83f62982996c05704714cae2d785e90b421ec437d8778a64b179c2f580a526494ca62f385eb264f016c0855325826a040a991c05b02094c8608680daa63f0e34216531d80b20b5c5714a938bd217ac549842c9587102c561530f8bd22d7c5ae87a316ad2b8e31e82369027028c4094a9796b607c45114a93a61e10aa4c8c5e70bd217ac5268ae301ce2642521c5e90bd6290a548ca97152613bc548531b92de25fc0f68978a63307c454453178bce17a498ac67b0c961a9a989c5e70bd219ec31f86a6a62302b4352530f8b6216bc18b83da947f2a2454284ef1505201e11b865b1132201a081c05b020528ee1cf8a3f261e28ec4fa4a3f8bd628fc4f0530f83da4c3a51fc5eb137b28fc0fc89bc936f26dc987c1f1138528ee0f989b693df28ec0f889eea61b28f40f889f0a617192c830437d8bce17ac1be4c0f8bce17ac15a82c1181e2eac1bec0ad00ca042a1bdc37d0aaa0dea984c58b0b1e025a0d3c1a714a14c1e01a843d2086030a982c02d20054c0e035806509c94c060199002902719d415c82f71026099297fc0590c76414615e82f720a208da97ec8610f914bee3458782a5f3117427a84d2a5ef1a2427d84d4a5eb1b841945291807a04d49484a9d8f4e2a72979c05d034e4b32978c5870bb21be487152ef8d2a119427152ed8bae1274975c44d097947062ed91c0a5d3122c315804308ad4b9e2bf84f50be54b962bf92e38b8e17ca970c2fd0da94b7e4e890ab13a546fe3a091bea5bb019494252db89f61a1496c877f0a8e15442f991dd09a14b6647388e910f2229426885450be54b5e2c4808b02ea06ca96ac57f0a1a237a969d09104f202a415852d1808618ac2458454a59f0a7402380dea56323044514cc38bb2176c22c4caf8c5e1dca656ccaf04a6093412b8cac995f32bc12a8249198532be9588cae9d9b003406d4cef99de09541248cc499df3b341238ceea59b00fc04b52cb835a05fa964cd731cee0a1479152c7a58e0a1c1478e4ca58f35641418d42a58b04dc27252c38016006c0be52c19f4e3cac1438d76a57f005c00c9124a57b18c411452bb9ce635bc1458f52a573011c11352b7911e20f41a552b5867238b2959c67b21214ac61278e30a55f3c6473482851ad14ab678c8f4904fa39a2955c01b03054aa6803927101b14a9e8718182a54b01140c152a38ba602fc0ea52a18c9647a294fc5d90e061dc294ac571032a066494a84e4a53b17142f9529b8b8a141c2f952998b8a14042f9529781fe4a5607e8024a5270124948c0a501b54a3e05480daa51b012c2a0528b8096013c29d52898c12183c35052878bfe1a82942c2430e36192c3ce522da45a0f5a940d0e32502439a941d0e721c6053c940c04d02f549fe2d385a907b149f68338242a4f72ab493c81eb118616ec23384e4a4f315c40cc84e524ef129401252758b7607aa401c585100549ce13a867b0dad49c602280490a754676345845d093646743c35187a4b6461c817d25b03d2079c0cc902ea4df44943cd475f8e7e1d7a936c0a5020917ee2fd843ea4d7) (ReplayFast.packedGroup 6 0x3c8c1d28f18a5ff0ecc1d38f82a5b710d42908574a59f032c0688024955316240b78aa8a5930c6c0aa52c78ab2159c0d952779eee09f479f4155831a0552927c2290c621dc291fcd0b1f96095474351638aba458a919c495091e18ac22c49b180b600f404a49158a16141c27889b09227238c89583ba810714742e587b68103244c48a8024800302040008082a43b1e148919226a3ab064404481b2a35316ec0f1515f8b9648fa87bc2092685436612692fea1871e9496d4f7d8ba23df284dc57b2185417e386905ea0e706540f1506b84fa493a63fc5e918fd2fce2e18bf2877318bc1dc41a780ba069a828c0a9259d3bfe02082269d7f066c8ea4e97883a457a10ec5e921ed07fe0ff821c9cb3082c83945398b0a14e2720c31d15611e6627484e708ce49da363d0e10a1a228c46086c68e2f1c6c38b90f521aa1e6271ec51f20d5134627a845d09a134662df80af2351233624d88cc999307042f5874b0bb616fa65dc1c103c532b624d92f898ff148421a858f18eb1c442ba4c578e824b6a62ac6fb0ee5314679b8f6d04fe3eca617cc2f17b60ce463d48898dd622242974c11982232ec12782551c81313e2de87769823346477f82471d2d229e6568c11114e38f41288cc898970cc46774c4983e223ba620c7210ae930d6008801f030a037a615d2c7259130861e785be98374b4c1544185886610dc0c24c17886610d4048858d091d305621b8435243930466568ce71cb2091c75f4c09886610d49194c05980a1e946048618981f161c29d4c0992ca301c2f485210e2210d42c78575031e2dd2603c90303f22442602c9590c3130064a4843b12a12ffe07a84a509c92ff63d691e297e715e42f947638d06194c36943b98a6e115a1dbc3b90b3a0eda3aec75d0b261d8a5f8c0ad24512fb600980d897d730fc5ed8289183d2f9e5478a3d083229e25eec9a1167a14145984a93873e2a4a5ebc0090016042a5e5c6450c5a08ac004823e973b09c4848800b173929ae2f385eb01ca03a45354bc7841a082c1ed4bc18dce18625ddc05920a12166100885897670c5c2164ae180be024a55ecabd15c12eae3028274974f16c42d785e90bd64c7c1eb4ba3a4ce19625cec5ff04552e6e0548270973318b45cbc04704552e56322823c862b1b7c18a4b0780662c1a5c9c62d171b01041154b8980fa1f1e3e387fe96ff27945bbc1f514392af655e8b7f04a22f5a55ec25315792dd648e81f112212dc6019809d160f34ec1104a9395262ba65748a1d03e626e2574c1ed15cb07c44ec4ae197962dd412a8c1a958719141214abf83e22d6a549c5eb14af29844f281f9137d293652f843b14b1292699c8a669487104c5824a3b869a0e5a1bed30f06f928be32282c380be090a102c2c307ee28ec13d832f06be0d841a68363040a17ac4c8c9fb116b2b343ddc1f1148d08162f585e9085608141ba87bb17aa315c5dd8c2b0c4a00dc36f8149213608823ddc5eb0f76106c2088a548f7717a42f58a67081e2c9a102c5eb0bd210ac1028a5714862c5a102cbd518ae2eec6158625006e1b7c0a482210ff61eec102823317e6292c11d88ab18aa019460482d117450df62f58b5914ca0d4e0f88a20858728ec2f485eb132222d41be8353047a08ec161864500be10b499b435386a60d3c1be88b5132228ec2f485eb085a16c42d783d7145e2fcc12682bf0566314462a9313181128be2f485eb0576295c5218bf117da0e9458342c38586292c607437d916a0d4c4c8837d147628bc19785b10b5e17ac2d0855b069e0d9c1b290e715260f5c5268bf318ae2eec615824b049a1b7c0a48b7718a24ba462580390a52188c5248ae503e205aa549c5e90bd610b2517c5e90bd608f411d864500be0d3c21685b10b5e0f5c5269336916b0d4c1be85af0b420d9c1cc877916b2215651083f583f227721a9c39b147626441708a2f26ae2fac1be827b0bd217ac45a824517fe10b419785b10b5e2fcc1618a4d07460f5c1fa835306a221546008bb30ffa189401b8220916b28ec4c88a2f178e17a42f5842d18fe22d2517ca2f047a08ec322805f15262f5c55ec25716e12a4e129825126a128be1c690d9157a2f54129825118a24d345bb4991947616c42d785e90bd6264460a839b085a305c6028abd07ae0d3c5f58c21266a2b0a4c8c37d1476179c2d785e90bd616844c886a30d961b3417e877726b628bc86c8abd152528be2f585e7020e16c42d78a4b15262af451783d7174e2e641a78249172d2a4e62d8c4f0be22d62517d369145d26462f385eb15c20bf40838ae917562a4c62a8abd26d2436455f899095272ba45708b890d9e31d451d85e90bd610b4549838d052a2ffc1248bdc971317ac2f38ae105fa041c5748bab06fa4d245c48a9305322e4c9a38a2097134d9c62a4aeb96c21a2c5a54ae98bd62b8417e837d0bd22ba414c935b0b4216c42f585e7020e16bc5758abd07ae43641a98779145e0e7c16c8b89174a04ac98d4aeb8bce15a42b5856d0ab62e8c6278b8d099a04444ce4ae98b6216bc54983d9157a314a570d32b0b5e16843bb8b9506fa179c2f48b9b15d62ba43428ae0973717a45b0868716b92e562f485eb26b631041be85b10b5e168462a8abd07ae0f641a9835105322f043bc8b9303a6288255ec5e90bd62e749998ac29497192c11e4a2f8bd217ac5758a4b0832)))) (q (q (ReplayFast.packedGroup 6 0x30c6a398c30a9b721cc86794b8a9b308cc16e54d78d2e1d145fe539fa19e21cc345939f0efd5356009823ea9a7303c38454d186ce4d72a67c059057a08daa66d4cd05120a2c6b954cd9ac60a3c7ab54cb9cb6350c1468e76a993419c90654c78e1a0e0a8a5c67d2121059e8a58166a98b0ff462a54c38bc217148fd54c18bb21d143b854bf829a05eaa5ec51f0a461c22a5dc18f231e52caa5cc4d709aa15448d954b7a14e1c7413c867d0f2952d62b881e2a2471e1489184d8a967063c0f454b18ea21e52a57ca0715f607c452754ad801a00241948607048552ae006800b078e0a6c13b860d065552a6239843ca94f0f34352406380c6019c2ba81af0b0e0602a52c10d28a22cc42888b56a94719fc13a54a196aa1e945a8549f95a21e9c567549d96261e9c58a549b962e1e945895499873a24eaa4bd0d727f95256336866721e9524e33786d0a9232d4c3d18b54a91f2cd43d18b3691ab1bf42c388d4a63713c498d52478af2491a190c7190641457e2bd915e936304d44d851d58b1a4752a46c1bd20e54dde33f93768bdf379c2f752a98a3e4aa28ebc7a123ad522e2ec877091971ebc46552d58f4a4b528cec4ed233949e60ca9278a3b3162c8ec50c189da430262bc7a518ad522624f8680a90f1be4855435b86b652163708708a907269c3d289a28feb208c3fa54818cce1184246547fa1c22742a3ec6570d8d51ee025822ea8f310dc21984c4a8ef1cec3b054758e9621eaa39c5250a460ca2a38c7ad214d51be4ee87a713b551b658087a515f951aea358b610f4e2d7aa35c7a50f462d72a34c7a313b9519e23284e4a8cb40ac34f535b893a4d6aa1dca6f01de2a12a0ad43b282a2ccaa1dc50d2875518e2c390e8a8c319bc24854558af251529cfc4ef273d517e1448e92a3fb141c8fe440f881e2c12a2ec4a10169516e1088e6ea8b3130c260849f26ee4154157521f8a42487aa2bc5c70ec151563749246a8a351444cc85131665514e32486a0a8a3143c28689a2a89f171c858544d8d123dbaa25c49d09cd4e8e28f85e7093a4bbc9d151398bce44e2a24c44f0a75511e2328650a88b15bc03648b190ba22c2a21c3a71e1d510624e9202a7474bb49d151178c3240cc88b543f88ca13a2a1ec5db0985505628694149a23344474782471de54f9617593e4a82f505c471543b89f62cb29ffc7450f564ffaa1cc1f11219444e2b38191222550de2328574a86b0fb4951543387be0fec951854ea3a71a148e99110a027404c0ed5431809a123a9b6c5c526d94ce62839338a85f2ac486a542d90ee450c9f7542b87ce153aa14d1db1619509e3428a18a84b1d143d590ca954f1d143d593fd154e1e52a11c15f0a5d5086007802102f523263a288c8a83f401c06f541da1ce15042c290488e2f1c5c3cb541b893a4972a0cc50d0a0e2caaa0bd12b0779505627a8b48a827053ca08c04b03050ee602683b8a31b14ec8c690e6a81f21cc8ed540d8bb60354536540b8096089a964c16d259150262c6817500a1501e1068209072d501695886c495c7092c5715403841a082c1e95401995e116289dc70722754ffe5fb836321954ff63d593fb8e8a2fda9fccb4f03e2286a9fbc2fd05614fd60f88b30a7e7179c24e92ed25de40cc2df93f1a4ba231a9c2c0b727094fbe22e84ed08f54fb605b81d4a7d707c450b53e9955200929f3d1a7168d45360c5841522994f96077868927694f8e022817ca7c30bf42a753df8d0647b29eec4250f2d4f6e20d8ac4a7b3283c9ebc1f9139d4f560f88a14a7a7062c0ed53d18a022cba9e7c8a525cd45d622e9174a79b113c25f539d8b9a4e729e5c443097d423e033908ea793016c01252c983864b229e3c59f10a101462258cd124e24a2c02853c5816e050a8f6c4ed23d94f0e06a84c0a783110c2c29071010e123a9dfc44309214ef606a8146a777415415553b9918e16fa9dbc0a5028d4ed636288c509ad4ece2e887610b3212b2521c41914854ec60aa8024a75f1c7c55148c98f5623229c2c2fd27094eb622f9232a7573e3c70c83371d0d4ea638286f50c314e9e24c87b6a74b19fc25353a3a06616fa9d0c3890ae94e7e2a89110a0e310d4838539d82c622229cdc49b0105216642c80570f812ece1ed8bb307b14e663818778a72f13c4077931aa38713c407781db23864c6a9cac87911154e4e24d887311264e462a59110a71f103c5665137808e4d72429c853226d4e3692f81b2a717090c232864b09d54e260c68024a70f016c08053858122051a5e2cbe5178a0cdc61951df809e477a9c1ccaf08a14e061b2937f809608b29bec14f06554dee11d823d00d2419a9bccfc31eee0a2474f5377816609e225bc2891d4112c62588591096d0d460a7835106514dd602d8092a6e718c41508b96a6e318bc0248458a6df1c743cd455b8ab616fa9b6c49b09de1a2c9b5d2d90f094da6277929ca3d703e40a240f581ea47aa9b3c26b07b14d7e82a8490a6bb18c4116535b88ce13aa9abc7450eed4d562f3845f1c794d462dd84e4a68f097c7935343842239f299ec4610ca14ce62778b48a66f1cec46f533588be2ffa999c05f01294cae1088e76a653097c1de53258c621de298fccd103654c6e3449226a6273f9c70e85291fa547f62c991fca61f396c8358f109b3b36c46c982831b394bfe97f8f2b1f160ea47d352ffa5fe) (q (ReplayFast.packedGroup 6 0x2314888504ba0960302aedc0e32019236e46d8f7cabb3063c21381e4abaf1c343c2519d8e1a105c8ce55d588464dbaa64d28b1489419683294c8a4ab149492a55d38e1a1d04885884d0f0d21fe43f83dcaba3176c80b435d8dc20d72ae7c5a70d010db61b692bcab9b062445c55cb814a4002a54c02f2951486e388952324361e5a860c43b218157262f48a4b26f6571e2da91e29d9308cc76449f983f227e2ae2c38d1495570e0268452ab8306b48168492ab7f42dc75b53a38bae4e8a8d2d2f10df2176465791a4a25f44bc1bd511b89de3b2a38dc23d14961c6c88d55bd847a2dcc11d8609001240ba764c30b08123b22addc84f21fa0deaadcd2bd0ee51f763ee81a4a51b4af49468226ab6f1a2cac555b5877e0d341935597ab2e2bfa841c049210540de2df8745206d474631591d0ab67080c05180550f6556c62c490e2ab5f226432d506f807241ba11cc0570c76093c11c55ad80ba06ac0494807849218ec02c8806862b052418a5099814a4262ad5c56f0e6d56a601484ab2951569e25581271351569639b87150e1e0ca20b5c5290072052436f833b02d5568e22490f8ab17562c8af528d809e4a32ad0cebf0b7a472aacfd1950ae9567622e84f909ad439643a88770cc243f4872852ea3331a2c8cc559b8e821e0aa96d52d17e556663309454a267163c89948478e22211aacbc7a31601565638691b2ab27209c43e54df80b600f4a6f539589364e528d9d2e70d16227443990cf23661342ac8c5db2a51563e0af852cab1b176437c8770a6531044994558b910a21cc8f651c58e224712ac4c1c10b7d508e2e79422ab0f1c448e4558582f20142ac1c70128c5560600980da86230cd4188557f8d161e1aabec5bd03c555ee89f90e6a2831c048a055798822238c8959328911317342bd8888aaef19e425355758c561cdaab9c5fd0c7e1c2439b55378b16221a9e5c5c509de54da9e0d5710b7616a440193cb23460534a5f80cd278244faab8c5bb0b52111c06984beaadf162c24a55198eb23cfa9bfc63126fd52a630f94a89e5f07043a8842107b13c8631e867505965462688cf211db20b246d747b58f6a38ec1278d108f6b083c12a8d10846f1ed411b4cd99e5e11cc66c556d8f5e54a2ab5c5d7088612f2ab4d52f0da1559e7e38f2705963b82ab2c9a10f46269aab1c2e929b12ae6175868905b90a9e55c82a70a9d558663f8964aabf029c06d401d802e0074082555d8a460caaaadc18f03c502be0578104865b18341965559822e0444646555783222382693c2430356419a64dcc9b0246349aaaacac1148e102c55d54538aea40aca2955538326063c2125113831a444a320c641249240fcaa8c58708ad425e3388715212d40267e090091f65553e09b81e2a0d739dc928906b1e195536365952eaa9706fc0f155498112023c9b3c025118e4d9a9afc66f26be229aaa3c085012206ac9065545a1d616cc4435541835a5502aa1c29f1dfd550601f813926e942269bd8391211154fe0c78cbaaa7b21cc86791110aa21dfaa9dc5d507e61d829a1c3ed268542ee85d8f7c9aaf11746ab5539a0464a72489c30b122645ea994c1b907ce4ca262ccc5926f63bb2a9bc68b09364b6497d55358f5e53122a5c7b710f2152c26c407380e62252a99c19d0c3154c6035823eaa5f22dc3a68bfc90a71cfc18583e510a554b6a6d889caa57449488d55298e960fec3bb4cd199a24632a93c0cf01ae0092a92c19b03c9548e388879aaa431e3c351551fa8d62d5c5ad87a116b14cbe3158456a31f15841c88f86a0ff064c2c693ae9f0f090412180690ae9087e83f821e931f0484266898e9cf7463c2164e6b8d661af47f24e0781b2029c0f1497f92fe381c5bb89789c0f07bc0f889a092ff2794997897e9c03004c00580949ba7374c7c38e01067e0cc47034e11839a073c69f4dd39ba6384473d833b1cc1384619983411cd5374e6e38dc9066a374a700cf871c020ce47084f8786860cf419b8f86aa3b004c00580929ce317c44d04e0b9ce200dc01d8e0a9ce3372401c8e7082d305240b441ff805e07fc03e551b8146424c07887d5102d546611b800504c94a4e9499291091d545e2de81eaaa2b163483880250112123a9cad15f272a134aa89c04d097d490e3d19242a9c703eca715511913a433c8df550f80b649b2a86c1bd03c5542e0c880f703c5468e048858d0bae110c4019409091e05bc83880cd234554264ec81fb12dd541e4c981fb15f554161c28324aa07091c1288ec4aa035404a818dd5066639b2a81c33d06623822a80ce7d1c260cdc7c454ff88c2124a1aec35d200953f600a801b020953ee0048015030647528e9c4f123a553e619290b702a206ca0e3c14d038d28a62e185c50b9228a2a7bc0ad055928e60f88a38a9eb08cc76541ff8f8e07fa5b4c5d30baa2da2a79c0ad04f1406e21081c1238a406c2b98bf103d54bf630f847300024bf421e54f1855a089a685cf631dda093412582451f96342c74394ef808253b6316822ca9d702b413854e98a4a147c0c1531f8b1205d498f54e78dc20c9aa72c0d3028d538e0c78aab03c605140de9130a9c306ec0c5840b03b54dfe1b8937ea99b0154014810f00f9532e0058104a5bb5334a655285a50a4b740cc81eaa28316248a040518b0a0142a6fc135014a024c0129387037a0552a6ec67d04ed) (ReplayFast.packedGroup 6 0xb241688edc9e2b1e2c0f24da785ae0b2c6d394f31e2958ee12a8e34aabb1494aae563998062f841238b84a78f1cfc0dc93c707790bde16282f6ac6f2ef463c852918c158c6b188c66ac6b08942a756338562153aa6ac64b29aa48a2b18c4ab18c158be1c68b728bf317e4132562d8b66168c26156258b66147c2d19624ac57088c2a756298a52286ab13c38507b1589626191dea99f18eca6756238c42092431d865aac4311b404c561f873253ea571c2bf15c5586e1b0961a843f091c10f431587460c52a84d509137158761d18402ac370114a7456178b66147c2d184c308a54f260f1897e8a4300f42908525014a4f222adcbd90506302a28ac5590ab50f5621e83d50a294c762eb84c2900b133498e88050faa03c2b05c27f1ae5574e6b18f11050e3d5aadad5b505160a0472655b59a8609f46ac55a785162f62ac7d04926fe438a934c639005a095423a926920053fde2fe85ff0d3d34967858ff7049e34923e3c7c71fb955d623895a689bb179c2b184dd0b7d1f1e7f484ab1b11086e85482ae80ff00b410d87c700fd405680a8424aa7b1c54388842c98430f44610551b8f621c9c3bc54f7829e05f2a55c9d9294726840fb8a1ca92f120c25e52158382485246ec45111ba55d2a49d21123c9513e2398d12a89311cc21f542385a2546a4c7c2c5131d4bf601792fca7ef0294a7b4aa7830a2a9a309c12f0c2546963d791a482d7188c0b553a5881a574a9c9c57d2b1d4db60c29496a3d7021c8f5536b8f5e524a18ac33b06294da61c295b4a51315f4a11506f8c4641ba1aac35529552da62e48b68a31f0104a6850c385422e62779c0b327493a3e05994a291ab175c46a4c15982a008a656c2e50a9d30268308605210d17be01185ee980317849c94ae981aa4fda55ac7a3289d295e36292b117e510be2178f8693f3063c96b9186938f00f490443218ea60c824d9c05f2661259e0258365044d0d5e1ab83c902a6373a4aec9c713f22ad24a6c44b088e17724a4c33706763a924a2c5d7289124d649a89451cae09347474945849209147b549359de63af41298e3a926717ac2df856703c924a627789b2803f082c005801f015a40ba47fd4eb04e206fc0f348fd8ace16fa30bc58d011e06ca309c12d02463582304cae914ad14ee2bc888c86e3438c1b8853a8b2f176490f41cba1da15cc88e4083a3da21d443685d30936178421d958b0106072c257402392b22dd4011961b25122592011c0232c3502062b9918e80471df4011808116ea25244a685970c121a2c49846098c26185c301860f0c123014219896112ba4bc46048911128a47b44398c008b2f13bc2e2849b12ce24a4386936b0e1a259c47f84ef0b8a178434288fd0b0206242f988df113a165c448845d126923f647f89330afe13bc2e285f3113a21cc65680e32a7e23f2499c8fd182e24ca494c8ff217a24a24b3c40711fe13bc2e2926122a223f407185810be6227443994db195a1a1449ac935126523fe27785c50d1623c439d90c326da46cc203841724c2038ca6d952d113a259c9b4858b0b02582c8a888fea18713bc2e285470aa231262f991dd222125b6071953e9213038ca6d447f80de194c23f48f58e221eb4a5848f18b8a126c96c953d0efe22742a385f28103020447d48ed8b8a126c39d90c28047020401188ed189223c2476c8f50046007c00c961711d923d6011896d121207ec47a40238046586e4b68940926b302449a52438cae11fa607c5d7181d008e5ba894d086e1484664928912c242f449e891112ca24c43868023236607e49218902a5131c44b0c928921d925864b087a312c9586638887ad2391585e082953eac2b07ec4cf561384660b8c7535561a53647748f648db8e7e178424d88daaa2f3a846c482851e81355e3448d56a7bb108c810c19b03d1301e21190a50336545a4b6c96d180e2562477c4f52a5923b647681f911dd25b64b6891791f62564040c1fb1221008e01189170baa173c040496987d63df24b3c43312ce4bc44b440238b8e008a4b6c94d24862564219896d12c24bc44a8851d122206e46008873219e40843cf81851292530c8f687390e821a0c8f18964a0434f742c7960b031e24f48bd95609803256427a89510b8621ac442818512a22524600902122bd50b62de877092db256460b89450afe13d44b68910a7bb07c448e5243982e25124b6c5c70e7e163c0f8891d2c16063c49e9561081a490a4b5c71127b9008e2e485c30045246621d857d2b1647b40d1942c810310cc4b692f112d5008e21980110046007c00c808125e22462b08c4231565487e3a5921eac1f161c380853eac1b063c63f521f8bd6070490f560b8e2a17ac0cd92daac1316d42d78574a2ff15fc8bf560781a658160468146989f16a46275603969a1a245694abf957e299ab00c1fb134d49169228776abff0a7c1b655fd8bb2438aafdc85710310dae025836b044d57e60978475000157de30e847320dd0d6e318835aabeb0a545c655f38af61f748af55f1a9a21cdaa65c11d193927fe21d89fea7df060c00494caa2e3117421d849b27de45c426955ef8dd6491a8d2d1a508664bc28d2c587234949ae935822cabdb010404b55eb8bb644e2af4c4fb0d0a54b2af3c41726d957960f185bb21d5578e473887923d9578637c8774abbf1254248844720e157762dd84bc918b))) (q (ReplayFast.packedGroup 6 0x2de69ea8a5888a315d422881370b66168c25f8139091e2de4630847102722e025bccb2b1662141c59944518aea04dc5c8857508a204e424781370b66168c25f8b7918ce17c4b188b3c96f358c45c286cf16f231745bd8c6508e62caa5bccb7d16f2317c23a8b2a970b58c46318b8518da11c45954b7d965611c42378b7c88a315d417e8ce1026e4f842288c0b17220a145ec44518a3e04dc2d985a309860bf409c90870bfe114433784949a1b17a42f386a295ab1bbc3734859805221624c8c13724d901fe3658d0d00fe18ac365863f0ce212042c5830115aa04e478a86a3207a548435085e90cf226440f08423207e38f42d184c3249a06cc5668c7d293e53141d04f1595aa03ec4c84e61a93e2b325e0c20b294e2f02723c5d7227138362c3857489bf175c536407f80fe179c2708acd15aa04e426f92c501f61cc4365863f15b254f470687911c8e19c43968735060248ec3b883fb0b4610941c785749c8f1b2ca4f87c709822b1a706c07f09c22b5409c8ad90d9618fc883869e95b7176c25f4ad58d960c1203fcacd00fe18fc36595210d4217fc329868301c60b8456a8107027204dc56d867115bb116c56cc58b091d2b5603f86cb0d4617a4a90903d0ca61a0c07182e103c2391c26087c715ba2b6470684fb08b6117463685750b162b52723c6cb1a1901fe365807f1a1b04dc1824adf8eee176c06d407f959a18fc36586a30d4217fc260860d2a4224c45638adf0602527c723842308424d8c0d0827b155e19c418294c508da42e40868139064e1cb49c0807f1dea344c7488057048e07fa03fc27b1d1234347778f911fb6015c123833900fd391e31f86cb0d42183430885ff0d46041cb2881390ce2162c24784630216002c97894c50c12060c8b14adf8a0e13bc56f4adb89821f1c56d8e0d95ba2b6427d93b488171e9c2054da7855241ac2a74c29a50205fa612c5b90b4e4baa1d9cfa907663e223a6c74d0e9e4354937491d86161e2a41cc009238d0ece1d98f268f171024119912e899f0354261440b8a0e54e47be4347a9e23c54aea874d0e8a1d442de84012b76402c1a3878b08160dd41938e47099e434c53044cf8f160fac1858e470f5a1e7c2de85b90e7214ec8698a5f1efe298c286850714b255ac52d440b868e1e2cadd94f1073a16f458881f121a6294a1a3d00b2b761d143a8840129e23c54aea83eb068e0e74588840b085f07c4529440ba9320e7449e858f0e221d343a787450e7216d42d385e9031e15d42058b13293a14ec587964f0c32190c2308fbf1612195c53c440b8b6a17a42c78711031e15d4a4c839d127a1d443a683270e8a16f42d38847116e090453c8abb2c76434c3a787510b6a17a43c8840b099e0cdc2178e0d1db206b41238cfc899f39e471a82d705963644a798e48885f0cdc12a82491bb606b4663440b9f02595c7304347a01656ec2c787110e8a1d4420094f11e2a57541f5874d0e9e1ce42da85e906ea0c2c193840b2c1a063c2679643080e1e4488f8f85085e213c76388391b4e2b3c4968847116e29bc3748f8104920d1a267c58f0e22063c1858f8906ea16f43d390d30e9e1d442da85e90f2210bcb2d440ba9e23c54aea83eb0ea21d341ba83270e8a1004805830b18523094add81b90baa16e439c891d03e2102c723911f0f2221447c287f70b3e538407184cf09ce2d1a48ec7510e9a0c9c7c4858f0e8a16d42d385e914c2246c48e87a714c6211c45b8a3d1f02595c730963ba6fe5902ab3d63b198d402eadd858f0e8a1d4420094f11e2a57541f5874f0b7a16d42f48afb295e541c0c78ebf21a6542c5558aed0f161e4413c8a7524fa2adcab38233201559760b2815d13ad46b600591acacb72c44566830b1f0a369c7635659831e542c4c4564b86162c42aeacf1529e21d4457783f12c962c8c3a284010f5a2c840fc81fb03e2273caea858f073a17c453e95c9160a2b041198ed6ac9f161cb27564b8ea22bbca78964b0ea259560f88b20ac971d44b258b20ac9f18a437e8736ac973c54a7883f11e2a1e9ca7881fb03f257563a287510b7a16d42f4840114aa265c4e78ebf2a16063c869858f160a29f493e878b1dc208cc56054f1940e3c543a88a0f07ca57544dc8911121a1d14200874d0e9e16d42d385e90e22163c4f894f12c96593c50f88b7108e0e74505830b1f0259542fe87092cae398494594d0acaf09248448ec6acab18647c386311d8e0924730564fa9e257544dc8a071e2a1d4450783e50e8a10041ce8a0b06163e24b26c7a7143953c6aea89b9140e3c543a88a0f0e8a10042de878b2c960e74a78564b8ea21d341ce8326a9e3282c72390d313c90a9ea7882a6abab0684addc5bd0c123afc1d050118c8219c20b1c16314353c5678a874514413c56b269655031e16f478a964b0e8a1d4459283e308025954b27874d0e9e1ce4aea8327162a0c2c7c29657080e4044add8ad0acaf5954b21964cacab1d145ac87452ca707c453246298c5618a4871564dac9a1d144ee565180360054908810aac9f59343c887450b7a2774b2790d314c9593e3a281f116b159360fc874516b1592e3a28afeac93003404a4a7f873a1822217d067085d08de02c863b057a08da53dca7b061629faaddcda72b7558eeb1d8ed8ac8f44c40d95645a5423b82b21c5bd21a5590682a863129a558fe02594ecac7b) (q (ReplayFast.packedGroup 6 0x1eac06a943d084e16ec86956af83f640544cf56ad8b4e4732b54c00b04f15a7eb54969ead571ebc36d535b80b64d6ab54c14702864ba4b53d3110da95a962068b54ad4707c452f56a18c220092b4fd04705555a769e192e90db54ff68bb90caa68f0f9c9a35015a786035417e86db25d2051a553c3eb16a51bd6a1283fd27fa1bd438287450bd206142ed8aa70e2e43542b29125202a127ca4485bf037e09c2b05d60b05550b7616e8a1aad1f0d1c5fe42dd85ba2c7a9f7c7a520bd0b7659d968303e20b7485e8a5e90430fec9f742dd873e208416e85c9161e2b2c52f8af92d1e45545a9967716aa5a6e20b91e12d331cec471961591a61d8216ecb0f1596297cb0a961916aa063c16e854f229e5a5eb4982fd278603541e093ba90432c3c5658a5f22b62d54b4a854f2c2a0b7638684172a7e2a1c07180fb04660b8c5a2868b05ba209441091450f7a43f447388b90f0e154c2cc84d8ad2b0fecac8872927dd5a4e9e1905515d15a46033810aad1f0fc45a9568d89d6008aa6dc68b29b55a2e3d7943d0db62fdc24f9538ad1305048b6c0cd22d95a1e0fc89d6ad0b406c797568393ae07e450d567796a61e9c5a856758f5a0e6c9b153cf812244ba3add3cf11d113763ad84dcab1f360474a828f1f71473e7798c20a38f471c04b475ba0920dc22cac393072241921bfc73b0e1a062c20c90c911c6239446990fd0eb60dfc3b04557a39e16542ab52438b0601e492144dda516563c9ae941c815f019c2b185bf09ba02bab2ec93f12be0fac48655898bd60ca419294730dca5622a1fc695287d4d0e02394ec82c759740b189b8a6572bbc57f83eb140d2f1e6828e7d04aa3efa4aed6772cea03ec98794b50d2e1a543488bc70012003cb3f82fd0d961b34914823f268625742a78c2b007a59ccb418b5915f62a241f7932aad0717c4a3481f913e25a063da8d12ace742cc3b953439dfe011c09f495da68604fc615804323761f1c4ae5343807a034c02484910a9e3fa4b398afb15124d0c50e5673ace614044e981f9142d59ce50a81f913a159c60cd81e2a353011401f813e978f03ecb3a96710ae213942dc930f235216ec5e3819b296a1a5c21381e6ace303ec98791a9296a1a5cb3b967503c607a42dd817b21d639ecb3981450d9a313c103820d126e257c4b1967112a959de07d818f296a07a434b839d1cf559d607d930f2cf259d48d4967f05fa59dc0c780fb261e59e4b3a91a92cfe0bf4b3b819b074159fe0a2803d028551a64ef946913b159f6a488b4eacf72a3c3d18a88acf31a5ca5a5675801e03ec2f59675027e051415196770ace15c427285a50b721274a0f567799760ffab3ad6750336063c1d0567581f6078c65d81e90b76109c8759673801e005c1ce8096a96b03ec27384e90b7652d28d4c0fb004a49e48d4925cace31e8ca805547acae4a92a95c5a907b53d2ea17952a99a316240d68cd094ef06c4aa349ef86863d2a4f6ca7713de0c2c4f64d699b0e0cec6b4566f88e64962a67c1ed13e90bee12682bd05f6533ab36c02d24b159ae004801301bd496602b863b24b159a62ae855f0ca1599e79282c51b35596e3a583daa61f10dcb2d52518b4a16a405a4f63972a17dc7898ec5058e3d8a2fbc5f71dda0ad475a45f785660aec79645f58bea17dc346506b886a10dc27180229c9b41ac9288e5b04fe3932928d251261d59963968772905f0c6c4175663886a10dcb318022aca302a4b285663acc6138aad5c55d2b55598e5f88e8f09c959861b395b8acbf07e40f989e097af2f5c09e4e318dae18fc36d4e2f9c5e38c413f8e349d4f3a9c755827d1d713a9e14482831d4d596e21a84e500454e6e2f0939aac17050498886d6aba716e497791769ab3574c6ac82812c153566791828d1ab1595e00d800d01bd594601e80de8dcf0af475543238c2a1c6401283230dcd590e020813cab6b393cada8e5eac83003c0108182ac7700540048182a9fb53f47af56318a0610ec258562d8f4a4a6a703c03d138e381ab06c27129d6505e05881e2a44b1d0412f8411282e4892aeac49d25dd53262ec913d299257f2addc5d90a8156d613e8ea0aaab006c00680d8a557002c95555398cc642caa7ece8304fa3caaa78c631242d53862d085af0ee10a2e750828b1b11248ead0930b03d12416833935291e7241449181fb11e53b3600d8ecca7df1d2c9eac5db0ef14ed63888796a6c71c441a38796a6330c7437352eb8bae161c871526f81d2466285dd17b07d642ea51cca3d263227c24f6ca3913d9485622a853ea25f16348635107a786035457482ad208e4ddc98e501389c6139434180e320261e1a86bd4fd27dd12fe2dd85a901a603ec25f8043027d40f686b89c4a0171d143d487769f131d441ee4f85ab6a396c78882851ac529ee945822694ef29ec53b41c584ea3a3c84881c50b7d071e0a681c707f2060a207d555081e102420a8a54881f103c5294f819aee3a0c1428f2a9eff401c85049c58b161c443d689c49e4f40948af4f1588424852632c0ad0209318e2c583a106c61cda62fc0432c2d2e163ce86cd0f2d11462ba8451026e2e42228c575170a114262ec39f03052e1609b962c96fb188412a900288a311442ba813702722df402681b302722e045de81a3039a26e25bec51f2466585a132c675059609925bdc5f116cd11462ba845118cd) (ReplayFast.packedGroup 6 0x5a6eb4d972b873a2762b4dcb59159a2c445ad85d52d35528681594a09477066c211871d147559167e396451b695a2624e925d2d115ca609d81b2ae4f3d3419b8e5ea7d3008c07d930ea5b7337c0878da0a5534b5c9f4474381ba175c95444eba17205bc83844358bd610d421b802325b603ec275879303d109863a1826107795c9639d953a852302fc148569d85fa4ef2b05c5cf0ba62cea6bfcfd523ea35fa857d0af03c546aeb4e80d52c1511e68d58478ad97127438f91c091e313bc47855698f5a55a2489c74112251e668358798a08b033482254498c3e5122807c6ad201d02062b38080a6331d44b654b7d805a2df23a9c75326312b563878ad4938f04d44e353938b9e4e4ab8ac5892e295c8e349868f0d2e008c30c5549a3ca1a3c34994d7004642ca62dd4032a9119062fe864098b3316c62c55c1835e5702ab4d06b2ad1211e3d68846a22715b48894913881a244a041c4ed010555862bf9560ab7b0824ade48078c42201a807c2d1201d1ed603787b4a73b15f49ce4803a0e212521b7c80306de42aab90c2d12061591e18d916e928b05e44a25581a2de4802a1bc69104da560238fc5e70e3e50daa8ac4a11006110c0b79514a063126c8185201831e2aacb234c258bb22fdc6128e31240113662cd84d8ad1b10d421b968cae3f1be42ec87af2e3b1d2c3b8571b8f5a4354423571981f632ecb3f9278a1ab1eb438891a10e021bc486a968ea42b0e7c2c7832729ce53e485b86010122518c90a5011a07e4042a60c6f90f5253028d0c5870dfa19a439b503189da468265bc51f196e40c2b8bc66f2de15c560ba8944ae27117c56c54218df22354a1057038d163042abdc5870e0255eab71c1c10bd65b8ab63c68b2d8d5086a108bf6a7f74fecb8157118d2e2ff2b71c7152dc55c3e03384e118c95c3683395338a3e23542eb90332a65568e9aa95a313ed067638990f920660672b85c6490ae95c2689c8755206643e4a1b444b889614fa1cbc7150b0e147c1cb4bff97fe2572b50d0e906ca2ba2af1c68b2bc64bea253c18f155617ac0e0874b2dc2542c2df96a1094d0e5e8448396a3cf176437c91e6ae0f05bc0aa5705809e1242b81c7a90e8a1c442f5851f0b0e176437c910925e24a7c3ba873721be0d8481f818f2df55c069698da6adff30ac2a754218e92442437c85870a3e4a04a10814b22ee43e49248736adfb1d2cac656fb868e5be685283a0843f189410f56f79b9e4a0a9dfc66f277d4fee37c87a927f55bd68558670a8cb17ac07d90b528961924a32502781aa03cc250826b204d45c62bd84ed22e147ee2f091faaa1b54344ae54558cc251545fb56f38cde29042b796f1812255bab77c2fd15d24f0c36a866f208d4e5622e84ed2729197e2ba90530da5000632f88b3000123be34588eeaddb19bc4fb56eb9f6239cc1248ed6add319bc36d56e78cde5b962c589f6adc740340578574adc303eca9f56df8bb648028dac4c1098611148da55318aea419ca98512f81221cc489756dd84663c22b6dc3fb0ee55b660c781e30b521dc2b6bc6972039426e22e84ed21355b5638e8751083e2e12b69c275001608aa93ac0fb24ea43aab66d6cd21d95b461fb8f2ea1df36848778f0c8d03169434056cfa3925b362108573235d5b2e21081c107b9380601e8e0101b5505e3529311282d5b261ce80230b1e1eb438885e90cde1cb445b88470a465b0c19256c781d2558ab62c2a926860ab2b61c015031a4832b60c2a9226e0ab2b3ac4232ce95afe38891c90c115ace30396b2ad7b43d48f155bf846656fc6eb56bb8b6e078ab5cc5a903c55ade39b865304b15ad607492f69e8b162c39b4deb9e8a0c046f556b38c1a1a82b58c0fb289542d607d90b48d8b195c362524389ee490ab57c7330ae934662ee8d18ad4b11d492c569f8d121342b43c5070d85483e90780ff004959de07d900ca44b126c27885d30d0e178c0dc91bf0e824892af3c0f700d943c6210926092d35a8c5a748bd89e225a434495e689ab1b0c45d88bd10e6234c87884d4abcf300446855d3aae2231aac0c4a30d014eb62c680912759416e01f905b01294a3e94782a8a76f4edc0a2557988c21a9aa50ce310d4d4e46004958089c73ca4271522591c6239c3db88792721152e2f1849b0d164bec471854b11cd461638695e69e5316e42dd83d68e9b574465795d28e2f1d3438b4c47a296478a553d579237d2546623857482e705cc1ce968685bb0bf406a8147035a5a7a0b9d6a32d0e0b7459d8f2902e650ac0c783a316a2153c0fd899f230a2b2cb06895104be0e8c19783ff1e3d25461cf8af882e73ca416e96a32d0e2cec5a89225161e05cc0dc8951154d461628684fb165e44645a249518e8a0e8c3d4839f0e362fdc5658af9150e539c18582331da105ce4a8894f031e1724b528b550e82495c3868af925aa2cbc0fd899f01aa2aac85c809102e605b48c2813ea44b2c3c1d1879f294259dc3a294c517ee2be456594e706161e7c38d8a8704663b3a794c2dd2d465a1c59d81b9161e3ca4553caa724495a7e17e93c321725a7a912cb5315962a1c1cf873f123a2be2794cb0f03725abca158f290a9e253c1d18acb244a2d543d596b12849489638692249e531e7cb57854f2856253c587818f074617c4565960d0812097c7948f1f084e5ac637a83fead5f0e8c0fd96af133e))))) (q (q (q (ReplayFast.packedGroup 6 0x101c0f180e301f604d45668b47277e4bec3458b3111c6239c89187e710f213640ea48d984f630ac74784c29037206c9208dc89037161c13d913d181e14fc59e94f11a611fae1258e448f0302e40d0821b04f60ffc3c087e9a17a18223c0d07d01710dfe20b91e081732d6c10d89d915f602e459e878106fe29840db87eb169e059495187e50fd2042486790bf22be2cc41ce8b110316106438681db0f0a038c341901d168e03bc566429384220bc414947eb967a06dc40d8b592212055c95187e50fd6433c437973325e210e405f85d32192166425a437f95f62a241ce8b110e1a495c59091512dc20dfca9f481b817e1ceca9d88d910362a24108829305c62b323c0c97f043609ec05c80dd167a02fc4ec8b5b0f020ffc6b94781831e268405f827b22a242f465d8407159a2c44172870d243a2d1c07f8a8905fe08ec3bfc2331a8d08be0b7910881732bec4ec8b5b017229840db877f04362d6c4ec822f017229843a5839d162210643c08a4116ad1e0657d827b0f5e2fdc95e8a89042210b4743477f9be62c822a3c49d27e244e205cc22f15f627645ad821b031e151c05c839d16222a2438692571642454465d96e106ff101c56680e3168e0b8c119868b060745243c240b995f62d3c0b2827b134202e45db837f134202e42e785eb0bb609ec3a59151217a101c5668b1105ca1c343c0877f0606308c6b3909d1bfd1e06442888f219e1fbc8938780976f2bec5a789a1017205942ed827b0f5e2d5c1798bb71aea2c840dc8df392265cca6bac5eb0e960c0c6098d5d213a37ca5dbc7af16ae063c1ff9151217a32ec2038acd1622038c343905f11ce4514b9e437f87fe35d41bf8e128eff2fdc374852f0af62cc4337874385fe1b6a2a3c9d9031e08bc57d895912aa2d6cb8a8547155644241ce816f1622009492b950b03822c822a3c9d92e2a086c13d8589045e53240c789a10e8602e4a4385472dfa0ffc6ba4547934202e43d794a51ade09ec1818bb6845f2bec4ec8b5b16b2151c530822f169e5cbc46890cf22525cca117c547043609ec20289d916b65c5413d88d5045e298457d8acd08360e74216945b1511151e5ad8b590e762bec8328b4f24565cbc2a3857b11a22cc4867877f0d0651045a3868b159941964ec818f0bd6086c13d840515f625644aa8b5b0a3e16242eb93c5234623541ce8a8914f62c4410892571cfa2c8439887290e460704b848cbb21d215d48328acd168e414c0d69702a78b2764b8a8589031e086c13d840515f6268405c88d5045e1d0c9208d3e8e8717ac3a192092af949061088a88a41f053c952520b873a26528a6c39d14a5405657a843b15e5304605c80bf13352ede13d83ff22a20f047c2437faaaa4a9210dc21b03da086c2a789d915f62d6cb9a839d06fe483c5ab8b5b162229065448acd12bb1c3482f923722990dfe5ad8afb16b25ccc2ea837e86470bf406a814284372bec2a7821b2d3606845308b5b12ba0e840cd8c11169e1c541918b3d217a2c845208b47176e2cc42c59544976f03ec2e7815d22be2edc4478b570fde0bf49e24a418e8206e438a85cf0a3a47ec44292890dd22904566432395121c545a7819b0bc617ac4ac89550bb60354b4a8b2103721d0465b8865202a2cc42c584c327863c1c2d985b9093e128422393af115a42cc1918618a02b50345a3924316ae1ebc80a4cb78b9e147433087b7272612649054c1183420e840cd85eb16b6147c2ec87150b0e1be4b3f857525022c840de8acd2112304459e8a4124822d1a520c4110e824894af18b5714822cc2608d2f120aa442441c8a890df2161c38a85d912b2521ca069421196e2d1c23587310d16192460853c5837205749e281d4acff0fec2ec86f920312ede8af8885219e46fc566495da9465a6a38fc71f0d0e1a14564471f96921a2c567455791ca43f445c454b8a3e5c3210dd69b0342153c5ac8afb14c22d6c2ea873b02ba178c9ce8b4f0aae2cf410d94ab2e822c440cd8715217a4d545668b2108022d1c20892250372126c97d8b570a96238c17e80e30f6e59fc0f194bf176d086e2ab8b3d15f62d645ad873b273a2d3c2c3851f0bd625644aa8b3103ee2684ba08b1103361c5485e8aab0aea2b3459084010822578c5a380fb0e3e119c0f185a9037a4b3c4ae80250f622d5c945868704363f1aba0cacd082e4784a32c8e521fa233eae68a888aaf2bec5ac8b5b0e764e745a78557088607dc9e189a08aaf2d6c4678b570f622bec5ac873b273a2d3c2eb851f166207dc4d080d50aae2c4485e8acd08021a1c7e384df0d45155e5ab8b5b24ae2c840e09465168e13dc2ab512388b6117485a8b46919f2bec5ac873b273a2d3c46a858712b2255489190ab088619bcab586f1091a127c467512395f62d6439d939d169e175c4ac8955166207dc4d080d52786411453684c3089e2d1c24c919508ba5d04588870d24ae2c848a78cbb159a101c0719122ae830bf485e8401220d155e2c1870d0aad5cfe20895e28aaf1a1422e8556ad375a6c4ec854f14c25ccc0c78b5b15f6495c5908acd082e483c5ab868720be239c8a28cbb01c65cf6544973b85d65362907c3fb0f5e3f128c6d20f02de463290ec68b09e603a490e5739a4ae2652891c68b22455cde39f888cae6b2c8492b9733873a2c42b98d1fb13a95cbe37585d521615cb6529925714cd) (ReplayFast.packedGroup 6 0x3eac7d68d6d1daa33e4ba896a495231aa424893011e3a1a5c5488fb11a263b5c6b7861f005259ba548ca912dab11bc2388cfc9e53192c33d8a4b047e57141c380130d4a5b5479493030d4d36467dc8edb049239da6b8d74f1a7e04546d782491b2134fe69f82491ae15a9601496a4aeb3188473b566d9db636c46888e3505921884669811b08ea59b2babcfb11ce6095467d56e59cea1c444e1858f187a567ab3dcc0b173e0b245f74f1dacf62a325d1c63b17453aae64e82c919a5366e7558d97058e366a755c2d3059a3aaa724c9b12dca543a6d5cdab1da60b2478e4e359c9238d41648d90adff04440918c9ca6034c0476d55679f665bfc6b9530199fe093c7dc4e6f8b1e0e8267bce6f04aa340464e82d919ed39be73c8d9105b239ba95fc8ab047608f413694b10bfa4afa933c63b0c42196493393009ceb39d4ab34bab847608f40098baaaeab3f0416b8db0aea71e54a58914a988f23d46234e759cea09241278cb29747188412a8ba316f94dbe6698d0105a23272663c2cb198d270eba9898726de270aba9c9c103fa260273ace7519fa091c76c4e0d8a3e3832ba8cfad19f2093c76a536f83fa2a223cdd5c70bd24dbc3cd855f26f55bfe2558fae855f0abcb7f574f9a9604546cb574d955e19149a98db119fe0154266811b284558f676b8cc70236365a792cf251dba3aac1688d969e4b3c94b1e82cb1b653c9679282d71b355cbe7da82d71b5922de45b8f56ada7292c75c542f8ee61bec31f91cfa39e50ba96dcb410f4e2cf2573ca8b15ce08cc5894d5da5b63572b54c149000d22de7e288b70d72287c45b86daa85f50bc3b9569ba6ba5aa4b6048b7acca22dab26c2070416369aab9ca1d2a0b1e9451154718df64d72a17cda72d8256e28e7c20b0cf659ca779d64d144122de45b8fc50d7a287a720cda70cf65c02518ca31143d308e009800b012d2e8682484df208d22deba4969b1f8a310c4fd8ba1056e1b6a18fc63123421cdc2ac8c22856f081c60a868f0cd21c5c15b95052da50ade1038c150d2619a487a88b70d1e3564b9a9343173250bc18c8e41063e292c21292cf01ee0ada611d72f098217746114ba1ae923f146218c152d361a3c6d396332e0202a43f8947115d2292c1e7957313e10f3e34b8ef3238a0f3c3a8820b0d261a3c2f48669116e2e8488b86f10bb9308e77991cf18455d2e1359194ae9327ec4f882e912f155ceab98245049a39d2ab9ce3504a63b62a4fc6072ae52b9ea4f8ae6ae8f429c988509184f6424235ec6bd1f651ae635c8fb8995b32b41778a6eae8b53444e255058d2e008c10386690e2e1a4c87a872d174250bc00d826b069e5412ba1d48f087659f2ba0cb472e7b2d343d18b4aae6b081c3799136ab3f17acacf572f853a1fc2ab2d19503d54496ab289a497f3191c3534181830208fa5e0c96112b12e8634b80230d261a3c8928bc10e2d1b9e0098274856f0adc6cd82b31b2d0ade15b86e694d72fe45358ba0ad375a6c7ab4ae180822b824b9c9e301ca25ca8e6d0550bb61dcc3bb91372399032602380c7809e1312001c0c700060322b86c181261148662ae855f0ca24862a47d48f16615c265a08b430f462cf2092c1251922044c64e4d59855a35642a74125823204946945703812a02642c795569887287451087a3144530de6218c370a522ee2790c8111e414d669ac8ad0a99704b4a6551498c8a1cd48a45667acce0ae415b8db2ad373f14b2586d7143d22c60998fb28c4f17c45ab403b8c4e00ec21e88b12c455a562368454acff47447d74101821a0402b19d2dd2c65592e3598fc095bf45dc56f5645807a04ecad655e388da19c2abec1390609551614a867b2da5532633d9222a8f7015408d80f0a8b7012484c542780b62644a2089b0a4470a6491154218272016c6329441237602529f8c63f26a54fb62368094a59b06b496653dba702560a9e2c02d1a762df29cec27b04554ac6958929a935f0e4c2ba4929925226ba17bc11905ed201e16b880691675334459865aa60f027408a9306a31318fc8c4530788de12ac30f9306a48309247df51498e4a3e1a893c09d021e0302891ca5927b62cda879cb11159a08cc544507d95122d5c1758acca0cb2cf45a7843b166141364d08b5705ea2a226f9cb5b08322c42073c9fb01ce283a48cca17142a286448c8a1a9b93415c8264d75a84e288a698c27b060d32de5078a23081a282a51bca0f13f610245054a3193f60bb41758970940b509c502467d8cfa53ca4fed64b1641039e12f854e81cb039407389fc940b28dc5028689146130ae15982b705725912611c0e104f1104e50784131445303e4fd8a0f0822288a5dbc45b222129362e894768fc74ddc3f148d982be173c3f393ed196d086e6e88ded04fa37ea0aeca4d14b502e657d84d90f0202e40d0821b04f623640ae817f235a17645db92f10df244f413d90190ef253747264bb7834205fc2ec91ad04f64bc437c8587227a013494094bf0296290413d90190ef253746154a41aa9e18220aec0b90f02057470748d9a94602e226ccafb043602e43c084d902ba384c13d8a890422259c73e44d989b22bea40dc72928c5136605c815d04361e040d0827b16b22d6c3d885d50e764e745a7881b0c12136459e90f3017e35ca26cd1ad295625644aa827b0bae2354a3d88d9016e0114a5f9187232a)) (q (ReplayFast.packedGroup 6 0x7415784c1063e23cc7d286272dd523ce315906309163eb218fd4b10f2a4ddc2d384c285ab004418282250c0600746c882d5055e18fc5c7831f11e62cfa18fd51f055e2ac496d42d59daa2cfc7d6956725a23642112c01d055e082c0088773044a08ac3a291e50cf6248454590b3124a3e92112c0750ee61be43968cc71f4a2decb7540118022249c11282d5052a2e743a8966319c217a410587112e5e55348e2867b2a8a1a5c18f42d5844a004416a893105fa5cbc9598bf10d2e58646d8943b147924c6baf82d5844a004460a820b2a9a3642112c9270022007416a829519c2089216ac92718863c74008801d14d60bf41128e8f26b2153c76d8a910986175c16a86cb24523244ac7800b00360e7c124817d12610b5617e8edb0da23f04baa86690cde4ba416a94eb08ae36bc7d3804d0e5a0f342f883731ba62bea548cedb18865c2454880bf0d9634fa535c01d124e3c748928d11178200441058d4b14d61b2c73a96eb237635c49ba80ad00b655049c390d3294e4ec2535c927003a004478e91251a22352c17f935909822f0410586d10cd219bca47872d1b2e508497491bb0132317c53585d7073e5c0c0ce94589b2f01dc67f4d4b8b5247ca688cc432e1202ec6a58d3f0d962a42493c0110ee6249c14a9660924f249c3b98011003a27c437d86f914ea2a1c0b2975f05fa3a3ca1e8e0f150640b4ab34cc7aace3eb4657922099233b6c17e86cb2452563c95582491263384470749279262249a548c8f30da124c63658d9091e7559c9688fac80eb432c2dc943c8023007400882af05fa33842608faf021a081c03a8225182a1c44aa68fb90c3e55a45489567171a3bfc8d0839f1676274c50b896702be383a112c4c12ace5c2203ac01105fa00744794011aebe089400e82af002201049ba805b012a163433795f10ade12341cf9054802324c4008801d055e081cab4401180220074621912500ea24c6365930080eb4d64663807528d20e7409181fb21e6352a008c01d055e1dcc8c7801d055e1dcc3188225040e24c436586fb20aa08b4248800900160044829810523621a54b3949319922331c78f812f1ce1089617f801d055e365c1128d1112623c94b3d8d6d0f2617a402097452e0524c62f48041040e24c4aa687112e8a57c42ac97029a23007417f8d97044a0abc9ac8f252cf635b436591250082463cad68a6b1cf61c54b81858b2be1089615782071a2224c49ac954d159a263411286971b562b2427e8fb1049e58f2112c2072d1e0d3c11283672432211a6cbc01d055e1dcc648918f1a233c943658d111db6093c7554c9193f6301656681fb131929ce31686d091e723cc15749c3992234a408d8d6e91e759843b9401d9f8a23cc09d801d13860a847d686030ee61cb47d28a8a938700741804989873e1822479c01d0609180e6028a8a84572a2c54487a5151d007600e94c90532180c7708fc7045604dc6da8fb71d1e0b5c26684e71591180e00e82992992082c301813702764c3c3688e8f2186139c493952f26b23c746cd88f31cf1249eb3286d091e717c45ad868b168d180e00e822b85320bfa00ecfc5003a0a84023822b0c064dcc3b99099044e3384861820711e604ec4938711073e1cdc4b3834f0c1215742b0916f00da2622493c4911e3a4d64a4797511a225b54a2748f3803a196615082fe803b3f1483586cb0d52007409b813b1cea3eccb3685f114e5007683586cb0d520bfc13d8d970bd21a5c34987111bb6035c00e950f11e629bcb3d8e351a225914b81858b0aea01842418927035a1962479d6eb2c8a25fc2f881e3295616a42db85bb0b1e555c2ba949708d5007617f906b1b2e1b2c34b8ddb01ae033c00e4659aeb2382c80188011132196431d8eda803b3054479801d020a041c03396e491e739d438889c30b1e25fc4798737073e063c86a81b303c606f40c14ddb8d2e1b2c9c8926d1bb600f4700892701b6557c4e2839d003659141cf908103c60d1c9b183db0849376e9c8926d1cea270c2c7897f031e42bc0d94d97a0d61b2c7398c431e3a5bac73a91250be2047ca55839d073e06b487995071b2e376c0b289b125223924221967c9ce70bfc3658773189e1bdc9e480cf01ae432c2ed975b030a16d42dc87490b1655e4a4b8e7327fa1a9c00b8fbb124d55e62c5956f218e55e29e4d75f1cea591494893c8aec34ff486585db195e498a835cfc520d604dc7928fb30be22b32835d06b0da25d84b47954d073e24b478f85f129555d86368866f2cca4d6478e948f1e4a26c48928077198d5d7e4f8975d951207ec4c0575ba1961dcc37c85db0b7247c425e509780d2425aa4ed49d1621301654487a715192ac6ab3872d0c7e19ec10584330c56301433893352436529c558574f8c96292c11f8013214e1a92b97c7112ea55a967dc86ab1f810e4e1c99530acdf04ec01e93328cf318fc351869f1fee19e48d390629b5f36bc67d4fb58c92139278fced71e3e0b2c7da538985923c8a7ddc1ab0e42221a7d6ce771db6091c67f4e799dba39e41238d009f4b3ecc35b8fb89dab3ecc3588fc0830317f40c04c6580ca3192739c60b0c8e582402e93890125334e24e9302998f334c6638d009b5f39cc1238ed69b5733ec64881151939366eb978ed699ef33dc7dd8daf05b23e9267cd6d51f5a11d467c4d6d9b3636aa548c6a91522) (q (ReplayFast.packedGroup 6 0x5d3cb9740198032046c45b851b16ae0044092930b1496301c51e4125aa462b3cb17812485ab146c00c811b116e2d5c00896331b4e02a430782d50d4a5b3c51e460f8e22478ca58874f2e01146e08d88b700322d5ca8f8011189e07e45ce89db00ca0e7411d43218c9642a218cc6050c1e5af2092d66721dd006608d86db0d02046c008930b00323564b1993f10cf618b4ba78141024a146c87b401980221a04325811b041200643478c1526962e54ba780091b4e53b431690f52e465cd418c40198d020044334801901524c5c33d8a4b26961a9487b80690642148c38c872b2a61006600886812616192c08d9353028a00449a5801900261a0432593530236369c02386692616082456f8f1d224a19bca65948f00ee337a373c39f28d11a0608d86d68c9b10445ad451ba24a1bbc3b943958736425216ad74725410ade322934b00d6425a08dc01102360adc16a83078c965d3c85442d5856e004408d84c7060e1a04b52830516ae2a2c16a81391b210b56b528a8b0022046c5678299098e1b9c28d805f26a617f432682d50bd21e6cae394b7072a54c4005930885ab547c3b986f900ea488416a46e7ad4a2a2c008811b159e131c9a7823b257e33dc0348e7a8d030adc008811b04121914557934d26962e54b468009002601aca5b951f0ee648ec5f686f90e5648cc88a430786020ade008811b1e520adc183451b871a33da15bc11b05320bf415b86d08a331c5470642b7802208243228aaf269a4d2cb468009002a1e6428c82b71a5248ec9228bed1986559c4cd451999f6340464e8dab099a2672183c0110236535418386d0863f17f42ff86e7047d0c1e08d801118122eac9a5801304e2403453f411b8022046c1578307063e4c2c52586810a36004228bc04100be2b8483f8094860f3c8c008811b055e1f5c7dc851905fa0c1c32589b32616292c11f8cff1f66002423a85170e2a2a44af845198022046c1578f230fae3ee46708307136633fc7d984750a311f5e3658fc11f662f2c13d974c8d0334fca8f451b8c9608fc00489248a33559c260849116550c7e008811b055e0c1c28d85192d4a1a04545831f2a3e478c3888347044657c42c7858b13b601e4599431f855e1dcc03a831f05a91a0618383008a370c1c008811b055e146cb528b571a22017c02093530c9a4c24af8451b860e046c157851900210c1e183801102360abc17e8bcb0da10c1e18283070da1145e24882b72ace13044d4430782360abc00886450a32145c9a983068a330824322862d155e5a34b5e951f248a45dc34096728a2f0044557968d02360abc316864504124d2c15b80091a5253b43b9924522ee1a049d4430780222abc08d936f1b56263208dcf230236043409d813719fe36c47d985f1060e00447d985f1027633fc09b8db100aa043428b82fd16ae35747d245178c9608fc7d9966b095232447dc8fa508ea146c440885f0f8a52a47d78ce11cee00b412a807c860f01540518fb31f823b5416884cd01e21f5c44188570a32145c807846d08e212a4b3f8fb882373c8c1838305054239dc13d801113861b2c32589b326163ee411f8cff1f6636c40298b7d005a095423a811b1711270e13d80111f821b44ba68fb2860f270c1834bed8bb649124e1cbed00224cc436880dd002208243228aaf0d965a346d88cc713863ecc67f811b1a5136462f897569ae357ec8074d6f8e5e1dca5f6c00917d935760088aaf0d96292c33c8d3f873a301c3044d29aa5e4492688c5f119f5331e09d966f0cde0c1a648c6cb0601317ea25899c824b04946ae4c358ae651125e0c1f913b52e760f881f914c6556c4ed4ae783f225ba4e1cc352ec1248615092168c4f1d1486543cfa11a52aa15bc2b71ade043c6d642b7824e046c694401180223f12102c05d11c100460088205056e0f3c31346bd8d7a3d5a15bc011056e1b6a35cc04126b9189e54586b91ead0f3e1028011056e0f3c31f860312421dcc37d91ce879f270c54542b7840a004457386270cde2a244908a81285e3c7434b8a8514de13d47a982b72c66369c72087f101522ba41e74ae780221b5a4e1d64b1ead189ebae88b6840b08144e186bd0c4e3eca4e1c0111ead22fe39287352b5a22fcb8140d984f60362102cedb00221b6c4e18ae7231e1dcc02080112c9a18b45c994ef270208141a7866f0e6a1c941cf80970032017403088471c1a15d49748c372cf92dee0aa913095cf00447ab82451ced2ac696681ad1071270e00889c31ead29ae0fd89a49387092c67f49318b525772008c0111f89249eb7f89c2924b51c43b9431fa0aa1c1c8ef42259d1e1a8c8548bf11f69007611482270bfe48f2008c01d0022089418f951f124e24c44928633040e10cc0278711152257c490d962520aa17a476a9063207e122c1cf813f03c21822492c011063e089449886332a3e081c219804f0e222a44af8921b124e249400e86ed14d6478a548c5870b16411a535ca1f0c66547c38885e92c4a418c81f848b16ae04fc0f08a3d83e2298a376c5a70dd924c6492801d0981249e0088304924b004418f8603044a007449292db2ace41541cd8e61293a08cc76d4925803a0044112831f167e559c82a839b15ce3b6a18fc225002200743b986fb239a415418f48f3959e2b4c3d28acc863f1cb416acfa52ace2cfa112c2d500220894a8f87110c06) (ReplayFast.packedGroup 6 0x288c4ef8b2707ee153c0fd89a72a7e5b846ed8ad301c650545a68cdf05ce13522f0c1f91445172e0fc8a1e81070e7c04145839bf63da42948f7689970b9c1788a6e88fb50e448d44338af24d12201ca530466291a1b0c1fb11ed0d7e105922f1185079e9e8817281071824491808282c3147c2c39530810718240418a8902c22c841fb87512c3210840e0854f16ae0bc48798301250a3b020b0c08313b21c440b087ad069a1f7ca518a89166201e43d683a3162206245988b4f143a34440af95f3167905861d1808316b2100ca5581610b1628745ab89d90e222b34879907d06be2d3c0af81e72b920d846f241e788662d1c22f90eb01f613a42dd878f03cd10ce3cf8b1115121474566840921e617544ac89550bc222f43448b3d01aa10cc26084392726221440f859b09962ae2219c0d50bd2130422391870f1e31ac9bd8ef686bf162c0dc85d50e7e25644aa851f06de22b459e825b168e22f434484f10f3e300471a88bb0ca61b0212dd0eb266a1694abd4161943a2764598815996ae2a2432b80790b062c440c48acd21e641f4204825b1012203441f87e110d20e0c0d2855102ae057c23e8b4f0872583a075c7ad2566311a041c71106be1e7c07589cd28de0d343ef860913ae14744e889dd0b8e51bc4dc879f0bbe1c441ef91c9139e272439f81b9081205644e981fb12de59e44ea808309364e6c9e388752e410566688950881d70d7c3cf871108660d343ef80eb0c1103b627a8a5c81d716043cf87112392100c13d81f9142a242c4878a0b13e2286c4fd8079031207f44bc96791432344450b91712be6172c07680eb02c2056482547df8cde318a219c88306bf0d7c304434d8f5a1c443808587234227148c1834d08650d7e1af87df101e273a454c50d09f639044e8480f87ee1c44876842114751f7e1af8d911b5a171c2c0835f0e2238041fb842121da153c34181f9143e27c43ef81fd0be625e427d926101f628623efc2f1114623040fe86c312f2143428384fb142a382c50b435f86be1c441ef87df13ba26e42e3880f13b61eb463189d111524b9c0fd89d52cf225ba454c73f1151203e3ef89b913ba171c1ef880f13ae15e420589d31542295c724c1fb0be625bc27d8e41a2322752550c9c113a2195c4e482eb06c5203e0dc89dd0e7e171c1ef87010b0e460cac190e713a616943b0840b11a2150c2bf91fb13a227540fd90eb12dd1f7e1af871107be16046d685c7101e1eb46318e3503f2282c50d89f1142a062403c81fd12f259e450c84f525ce117444f88a111a6450c3ef875f154211ea71ac7010b0e1cda407c1f9143e27c41ef85810816285c50585c726ca08cc175880f142a295c0fe85f31c2325e427d8e0ba232286252bc73f0b8e22a6b0a889e901f01e4870865704b6203c454435f86be295c4e789cd13820fdcb0c854f13b60bc45ca89c9060235d26c8d6191c01295e1af87110e62472470047d789f61a2452b43638b8e1b1a1afc3a3080609ec1ef832f0e6a0d7c8c1834d06c61cc470589dd120624044e689c1108e276c6c889d70af2102c5ca89c904660bac7228de91e163b1401b862504420a5c15183050ffe3ad46a9810d0fa21f5a6c8c9c10e621cd42f4851f2b0614fc8a492d11b2110ceac1853f0866115400788469c171cc45ca936503f2282c4f882331e0938060fc8a0e910707e444148bd83721cfc2ea88bc9bb70d8485c4daf834a43ec2f94dad83f22882573c3cf15ce25e26d5c50f0a122caa6d3d2b32c1a15ccba9444b8b0a112a46dc5d111b5366e16082cd1e25365e1a68f4a9b233a8478282471a4135d61198ec08b371cfc2cd4d5d82ca56da2cdc1b9112512be445888f10de1fbc257859b03a9293638689948f431e845264d3f82ae44240b1452b8ba214aa694c249199d349e21d815f27264094951452b887615ec375918b0a5506ee0dd8a0e9a23100c17e93c3208e46aa680cd75143d0ef63a083bc99f745b42604cf9a19e417c4c64cf7939e45ec4e648678cae219c9214c9b836e2952644c7412e7d047608e955919350476096811d0252322266fc71f2c05331e60e95a7172129264e7840d1399235e46b8a49162d290e53284191629235e52188d6993b274c1b789d0954f1d0455348d7a67e294a25ac59911ae12d2648c39f13bd32361cf89cc982b0e745054bed873e276a5cec2551d0528ee5ce9260924728ec0cd842312452b662238ad886930c2c1a44bcb90da234c9d94b9d97e20d3498c45cb8b964302309c61319ca04ac6464b89943225e42798a1696fb00b412a8ae188ea2e245be4adf8a0e266a4c1c983203a261251ed7432e111c6667c8718935f0e444d749b5925226d24e1c05f0b1e349a0b8c1710f7d0b5616a850109de2cb24d4c02f289124962798509168d22de048860891073bcc50f4125934604944d04881826a543a3ebc09f01891e6e3888f448e9f082c8178e7b2e96109a395c1510649146e6f98a60879f146c1e747199f6233ec2398faa8d7b010411646818f46257a322c00d0649190601f91c68c1f122c02186712c2e4bcc320451b83fa52aa1c9c18f12fd0b5659884ed168d04963d389a4810319145ca808102490ade0ec8a46824b1cd41c9411b8c5a006615b8b9480233f1408d86bd0a361c4408d801100323564ba7952329620e34455401985aa146c0088019053a)))) (q (q (ReplayFast.packedGroup 6 0x150c2bf89d50b36274424c90ea9107273c45489c9139a0fac04185eb13822a84119858b1dae30e49bd47e185fa1bd419180d5055a19bcb53425fa1c21f82075c083110603ac3cf96850a9e020c075834d07ce4f5a075c0830a9e097c44196190f5a03ac0fc89cf268e2722441c1f9110537ae9f488fa9107220c12f8deb28d12b5620e8ad49bd7020c6d3488384be020c6d381f91105376e56884171629220e1cd854f1392277c4e689dd082e1cec4414dad85c653626d3c7af18a936862d491029b2f212c6234d9193b61e944ef43f58b92276c4e489cd13be275c9f7870d0d0e105c2bc83f49a4f5a649f74c9d87e6327212fc1f91a4e097c74b85c913b627244e691e722b6275c4ef85790f4a4fbc20b870d0d0e0fd647490d1114a14343f0425f84be349c04181f907e92a9e3a287a9154d0fd6180854f13b627044e489cd139e0fd4178823307ce5b4c8f2425f8a9e097c21181f907eb0fd44e7425f8602020c0fc854f13b627244e782e704bd32761f38b2495ab07040418ad5201a0c5c916425f87ce097c7868c9d25663d62693c30103f2153c04189dd13b627041f982f11ead34465258b950da5337e0e88d4c993b3274a758f0c995b0d341f9854e993b3d3c16c8da08b3717542cd4c91a036369a646c6a919bd203e1249266886f10dc407474d8e9a432a635d30f24f1318e987927a988f1d049944c258f4a57a2600c2fd0dad0f3e08683ce97db09ec656478181061e025e5c029224d1d563aa94369783162ca404bb3810644ea56ac08321b52a9e041912086e7020c1b94405810610121ffc08307fd1006041840094af1d1c56a4a498106550a523c19b2dc5129e90f84a6833b15940ce4a3b8cc65b224f6c32f13d906160c28c24924751e48da491981065a8243fc3eb278d21660418bb2901f5c54a8a474d830a1d323dfc5252d851e5e12792588e0f1d5443f46f585fa441a2e5c4172d8d02be2b480ae897f3a9c71743fd849e216211bc24d046d0fe63d39686877b451cb9d434d8f3e0042041c083069a28721b7c49d24ba44e40df81bd097e0092148c4110779020e1cf808282b315ccaa987968107203c04183f9069a2c840dc83fd0a9e25544ac83df13b205643d586f5167a0a445a78d27207a2cc2148c0830f561d141a6895512b21c1c2ec929f221e365a0acc083069a2d5c4ec83f9164206e41fe854f07be2b34173825f02b20dbc59e85d3017e0a4440e87ed03aa055c0af87bf169d0dbe0ac808307f20d34407860913b20ff42e5836f169e057c2a78b21159a097c5ab82e71bd50566407860912460d3459889d901060fe41a681591641203e1cf839b0c12020c1a683f907fa2d6c5908b11081a153c566842721e623fc12f880e9223224c8fd849927cd23f63d28a6687eb0fd44ef48cf8bb641145fb85bd0dda1d1c06988cb232a553cb5548c39186143458c48c98b4a16e43b848c389f6141c58e9119163522be2d4942c8fc34a6c3f048ad959e2b4c56595e915910d361cf834c90ab1274536925d22d9172e3a285eb115e369cb06827101621db447e434d8b960e6c0418ae70c120fe442a81f91446244448691e50d0622b446493ff207a0d3448c48ad8106172c3048ae7073621540fc8a2307f20ff43d48da701ce282c4fd854f0e360c04b0989f090ab020c1fe854f07f2277c4e489cf139a1ea46d3825f10aa23249ff89d513a61c6c4e084ef04663aba42ac08307f2273c1fe854f1392097c3d489cd1392153c38d83012c2627022e5c08307f20ff4304839b0efa109c47f8ae727d221540fc890d181e27ec0738a0b230e002411d85cb13e1215604183f907fa1df421388ff27d2153c52489c91202273c4e6825f230e002411d89c10b9708cc75643f593b627244dc87a5154d020e0418b59073e2154041c5cb01060fd45ad45cb873e172a407d5bd1d59172e2e583f52955172e30483f513b20e6c588873b0e1a2b3420b85cb28ca1e1a2e5c6830d1652d45a343f79796227a1fac39f0b960e7c1fa89b90736282c3d189fb082e478447290fd101d0fd61fa873b0f4617840fc89cd139e0fdc2a789c9082e220e8f088e311a654ea1fac39f0c12172c1fa8ae690d30bf4068960487eb0e6c3d1961d07ea020c1ef822303f2282c8bd88e521fa282c4fd880fab9a27c2111c2fd0f460e8c4808903149226e467b81b911c644ac1de825d0446109c8c3422384460344155480da5ce14044ea89d301f60c8a26ac28b1ef10fd61fa8b5901060fd45ad839f07ea28741fa8b570106547c26a8b2107ee153c406839b16212036b9288d1219e417c56644d587ea020ca8f89d916ae2b348df88e521fa0e6c4678b1087eb1354510839f07e9202655593e92261178630490bd27b113561cd84d48b97020c51181f913bd13561cf80830b96547c30484d5073e17845e08a1e8bc3178450583df0b8e51dc46887dfa19e4fbc4fd45e1873e17840fc89cc8bc317842a7972511a2433c9f793608bc30fdc9eb44d596be178426a45cb9312020ca8f87df0b962fb23efc3df0fbe1cfc1d185c7101232dc50591e10e1a238c47492d511a6229450a8f7d142e0dbc50d8bf30a263842404c80903f23232404c73f0b8e1c348bd840d03f242ec47492d5114a20242bc8173073e3272404c5c725aa0e7c3f0c9d31c9227423efca2303f2324226ac5c707be) (q (ReplayFast.packedGroup 6 0x5ce44d347d7a51e0ac23c5c39f01d510d601290712bcd0d8e1b1843501d617242c78711073e58443d491e5298257243c587d7293224b448f894f2c8208cc0b28de88faf1724075858f0e220e7cb08818f0f524794a6095c90f161a0c63f83a3127a42e40ab90b71f3e0c2c5898711155629e455d8b0f05d615e44a281e301f62c3427d87d70be6194c44f95990f3525162f585b7037a15d4443907108b62c34ab884fb18922c2a49ec68301d6063c2f585c9120215d4618830b11522c4a480c18f1556414c0f181bd22624804952813e915329e455d8b0905d61e0a3c5c683031e17ac5768afd156e29d457c823305d6300c2ba86490f062bcc85c8091110e333c57b86a10fae17fc12a93811c891e0e870850d0cae501221ac0eb0f06258ca4c925708691e0e1b180eb031e2aac1d185eb0b92163c1cf839d0f1622a4aec85a90b6e16ec0de9589226248043c1890124ae0c2c547893d19ea39b412390891da124f639187310aea090448cccef1cce38cc1278cb092031724075839f07460e74aec81bd0b761e2c0c78aab226216dc2c785eb162e2c4c4808b09081643ac48c8b0d0e5a1cc43368c572dbe126c58549198bd6431c5868c570932126c58584952bbe12442b18461037a11148e04901962e1724870889d219e46fc55d48a995da2bf4580917b0e1a10343a088e925aa229457988a915ee236e07d95e49153315c27d849b17e62bd4a438af88f1724f44b2925712710d8e07583a3031e100444180110b1e0e743f0836315a22c54546839f04662bfc1858ec7216e0c9485c854286c703ac0dc873f06c6247ca4c892d123a10d61cf893686c71cfc075818f0f620e742c787e10e2210d41d1840103720e7c39888a90a76236c3c78363061624043c58903a0122a2a480d009159d0d8e075818f155617ac5898a7915762c3c17592d71c1a13ac584865706c5236e1d1925b13f20c945878acb1d922a1a454caed15fa29d455b840904662fbc7698ed90f1e195c76e8af30d12221c57b488387d60f8c1cf8afe90ff2fcc8149246901b07446c547e18bd62dccb5d937a8f074dfc82a804b254d150e0c785eb037a45bc0f1832701f6181c37187be88171c4c55140eb81d62b9a12fc51f1c8d096e34a86912ce503ae075825f068e096c3cf96f884b703ac1d090bd03f2097cb0884230336150c07585eb13ba096c4e7873f0a76275c2c3840b01f607ac55683970b525bda205c5eb0336097c38e85432c22277439f853b13ae38340dc80eb068e42943d689db1206472c4ea840b13a6108c0cd871d280e3afc0f493c120a5150e07587828817236c2a1840a84bf03ac12f83a08f0707e44e5425f83f2097a340c54f07fe17861f6834c8a3310041a6932b07e20a461f18b2484bf0a4438a90bd28d203ac4e58d3f13be240c480879f04be17244e781b90e820f8c1a683ff05fa5ba44e8851913ae14742bb89d322be221426d97308aef0bf406a86ed2d15146617e96e90df2442497881852342437a148c1f9217a03ac4e589cf07c6277c3a081b904be136c4ea89c90d1610443c188f111c6274c8958c470522153c12e82fd01aa4eec9e144db89b615c40ca8bfe89b703ec555950c84bf07e412f43f58bb642d42b1913884bf276c6c889df01d6272c2e489c90d0e136c1fa89cd24ae417c4e788e311ce23a40e088d310f2229412f90e10aee274428c89dd0bb2521c37c89d325021f84839451987e242c43d086e925bd136e26d85e1033627244ed8d9113be17248df871511d2229412f90e10af227444eb948726aa274c91289d489b7066c4ef8d9101d6272c2f589dd0e7614ec4eb868109b61462340c3a30bc1136e07589cb13ba0fc43d889db13be27243438d910b92273c20091bf1f8e23a435184db114a43aca3f444b8e1a105cabf425b939e0fac4ee40eb83f203aa111c7a3162d072e340896282f31e945a140eb82f203ac0e58083069a1e7cac389cf07d653144ee41cb9b2254d4a34417983f2072c0bc8ae68397088c1cd80eb2a6a479c8ad83f482f32774111839b139a240c48080eb0b922724406817913b60bf4b0c89df0396274c8c2971913a9072e2c38701123105e62c3870107362734481890104b6277c21081cb24c2461c34180fb02f225144ea844b13a655844e8425b8e02240c480870d0e764fbc20b868711ce4b5446089d125be23b41fc89d505c2096a406c223139227741cd89cd1206240407580830b92275c2bc887f05fa58644ef870d0e76105c8c988df11d22294b8c880d13aa2744277858b10d2274c81396ef01aa0c8c9e1969d1e0e0ab433d80f7090643e401285252b3d21fe4eb8579044627241cd89031202070404185eb0b92276c1fa825f08421d4479781cb223a227493091870d06159c43980e301f634644ea8b8f11524bdc26b849908ba16fc4e8894d17811f8607180fb246a2752111c1f90736088c07595350b92240448189db0fc207ec12f90e112de15e44e889d70bb256148c38aa7084d096e8f5825a8fc322748678cf713be1ea4a6247618c564042111c1f90445166e3448b1c844727741cd859b139e27344e4840907d603ac04185c90bbe2b9c17e87e113a6088c3d69679188a3d6c4ea8c2b093621fa111cae707d603ac11189de8b37276c57389c9073627744e7873f07d617242ef888313a61d8420588bd11a2) (ReplayFast.packedGroup 6 0x7ec000946b0f621e2c0ff85c91bd60b6c4d289a71326268c4c683f1217a349c4ca42db83821e2c3d8946b01d6163c0c7839d2a7e4544b70950b0fc2038c20386a305b6150c5af8ad3151e3234b6e45438d461ec4a35871f1e12150c2f68fea8a871c3438f80eb031e2aaca3585c921a2505404892a9115a08cc5438a7524562a3216dd46b01d617245898b15162e2c3464688ed184a22a458591a302e507fe2008b2515de0fc4008400183fe08241068001074603aca4c839f0a3224dc18582db2982253cb20892d02ca3764119891e85b703ac0ff9499074600041cf8937061614641ce879f0a861be42ec82da8a8724dc106894f2c82059470241ff8a8600041d1878b0a3253040ff454381d607fc000879f07460e7c28c84378bb21be41ce82db8ee216f4aec41ff83f600041d1878b0a321e7c07581ff05b60ed62c795490e22535c51d87368693562c3b1909a85b700041b1878b03fe1e7c07582db0cde0e7417e89a7132626549d286830da10bf617e96e885b700041b183a30f1614640ff879f037203ac2e485df086608d44cf89a71326266428e874107c605941ce89952216213c42890bf0fda167c296915f03aa126421c899b016e2b6a11ac58f031e17ac17e84db073a008caec85430b5216dc2de81bd035a1dc4952872d0e42197c09e41ff80021e7c441878b068e429421b83a30a3206e4075818f0b924d8c8f284070e361a0c11a90b911b607fc0ab834d21960f8c53a8afd15f22bb455b823305d6147416d8885248e1ba43b942358746267c4d18993132a26344c0830505d6059418595be83ff00041d1878b0a3203ac3cf843711061c441a390a50e3616341b1818f0bd642e404890b714ae23740ff8b5115f22c3c0b98acb150e141c18594f483ff00043cf83a30a320d1c8f280eb031e2aac46d95772172055c04883df0d064d8c20390a50b1a06e42f585c90a3a15e40ff86e90ede1cb48169247092653fc442845b0ac640dc43981bd03be4a9409e82e1046a1b0416d8233069229d216dc83f103e0dec16d830b076a2bd48fd8af68d8350a45854235956e0d2455d41ff80021e7c1a390a5074642dc28c91e501d6063c38d846d06c609ec3cd87710cda16a49c0924d03c61b0453a8a3f14f229bc1858d131d963e44732823503fd1b0607186530d06248c49c86c1046624f457e8b490616446a49ec2330a0e3bd2360cb13161a141c175931b10e622ec3604939959e2adc55d850706163e52491cb3f15ea2c2c59c8ac7061613eca7a48dd8bb603549de813f12461184228488381d610dc2c6800107461e2c0c785eb073a08acaec949b29f616dc93e88f3084e10241198ee8886f00043cf84370f160d1c85283a30a3203ac0c785eb11ba220c1a690cb27060f8c57c8939202a2bb455b858f0e22479438d8a75120208cc5fa857491bb00043cf84370f160d1c85283a30a3203ac4cf89a3132626644ca858f26c61c448f28407131a24f45fb95c5133623744c0830508760bac1198eba927b4794341816511f61ba437b86ef248e524c442899d109621cc2688599223d220e000879f0f160e8c28c80eb0b970d1c852818f0bd6163c3888c7f23ca150c48081ad0aea16dcb0d81e308a2051a21bc00107461e2c28c80eb073a57642de85b70b52526c115818f0b1e1e7c2f587710e4215d412088f3084e17c420482331dc90d8e1d183ff28560d321b0c5cb228e112a000c1fb000105862eb8443086e12f2000c00106c603ac0c785eb06c2267c4a2839f02c10d8600089450af223dc47d836106c603ac1cf8993127a5cdc81e89a486c300041b0878b00020d8c075818f0bd6220c4a281fb02c30e8c4c9899507c6495c4d387ad29821c444c681611302100488248838f1600041b18945127a07ec21989931332267cb9b8165134a465c9b6899a89d742b499181e885bb42e40b78091182e063c96b85891556220a000c0eb06c60b74000839f09d5220e4fc8435071a1f82275c18f25ae024485c8aab2e2e19bc9df84eb092240b4a4c8937138a495c4b1400181d60b741b180912172305c236810d0d520e8c0d0839d073e19bcb208491009a41548c38427207a1eb420088831a0a3efc5e3800085bb03ac1b182dd073e136c011818f25ae16241d185eb073a48544a891872e3625be1d1842692a3005c3059499126e11ac92b8e0d0e22258a16ec9450f1625bc1f180eb06c6136c0118433074617242c782dd12a227040f38b0f165e05cc5a285f324ae22745aa887327be5a3a4e0c0eb0b1e0d8c26d802307465cdc4e08543216e27248cb8b09166a495c8998b3693932c2c5a0925722662d0a2a1c543240127064a19197128d25460ab81650a86253c90042dd81d6163c26d8023031e17ac25482dd02e60ffc0b289c12c822724388968f0f5a24044a849c9ac82576421385a90b7606f48c392a52a2527062c78023031e17ac2a18e1303662ee490087230c1629da4b7c0eb06c61e2c26d8945031e17ac2e48939126e2bb4579858f15ee29d4973889d219e45ec58087112d1e1eb4ae48ab7120208cc6018574929b141c27d894b23462ce239fc51315bd0d8e1b1894d0f162514075818f0b1e07ec39f9506923b1cc4453473f93020f8c4ca89a3037230143f0830505d624741198ec50e7e1ea44d2494d86c61e2c49e8945873a03aa49ec1fb2a0e))) (q (ReplayFast.packedGroup 6 0x58407e8cbb01d65b840e088f7274617642c4818f263e463216fc2dd01d6172416f894b128613d4973953f125a227407194da85bf0b7416f80230efa5c7c07e42df85ba1df407581611296250c4af84f508ba4544a9f873b080e038c8cc892c80470b7407580232dc226644d1844b2415008e16e877d01d61724a0a80231296250c4ad92e72a7e3234484889c80470b7c1b785d905ba1d2c07585890a3e4bc48848023009a05bc25389991346291c269402385be03acb8a836f00460b740e09109073a05bcb2c89991346134e225899486df50543be80eb031e17240b0894b1286256c4af92e723ae227216fc2dd0efa03ac07e894b129e256c4b68c2485bb07ec000893f0efa03ac07e85270d81079e0758001073e058407e87a5037a5b8401182a702ae4544203953f01c60e740e082dd2b860dbc0b98b0f168a2cbc0f38acb150e4674818870d0d16210c119859d10ea21f41bd87e7104e0c24a1982df04ba596a1b7c0eb22a2101c1ce953f16e6038cb70879f0b920dbc269853b0d161d8cac584f508ba2a0c39f84d68ec7134c3cf8b2b150217c4913873f846621f487288270dd236b42a9d6db0a9d14ee5968b39150a0b5421d82331ddd134e5648ac5272a2b1a1b7cb0d16122aecadb8b0a85bb5b8401182a7073a54fc5b981c12a16163c3cf85eb0bb6564411a88cf0dee0ee440f84c1033a264471887be846b153c38f86a3159e2c4c115830104660b8c76141bd8f3e25044cb8b230b1e0e741cf95d915de06f43409201030621a411a40fd8f16058407585eb0b92163c1b781c10e960b74b708deb131a267c4c9857902ca134c07e90bd132a1c3420b853b13461ebc33782db218e14940d689c3130208cc6f4453b8e7e1a1c86840fd88be176c80f913901fe03f42928025011e2b62269c16501d65b843a581c11332465c4cd85db227242f44ca844b13461ebcae88bf707722f0a16ec16106de1e2c16e899d133e263434584d3133613bc8c2952d2bb62652269c99d131a1a2c4cf899302ca1d2c07585c9073a2654386841709a61e144d188e30f5e515216ec53b004605841b7874b038203ac2c7878b031e17ac1ce953f22a20a9c04887e101c6101c16e81570aa630943b191d916262b3c8c28b3e8ec730942bc80eb031e163c1ce87e10122008c0b085eb0b92213c34587630e1a1e1447188e70cc245142968439278612442a7866f1b5a2a2a3b1c5db16261d8c53c484f82c2176c075818f0b1e0e743f08091004617ac53788ad0ec71ebc2bb859f249e58e22a9cac9161a2a1411985530f5e300c8ec859f8cde176c9b5902b2af1154e5648b490e3e0ef61de905e8a770dbc3c585c90aa64aacb1d853b133226744c6810523664034526453b82c21e2c1b7855302ae1d2c075858f031e17241ce953f22a21f84071840705ba14ec8cb859f158e2ce4aca8b0a8b3f14ec21985c90b3e23bc2ed802315ee2c34542870d04661d8c3d78577249e3914108854e903f5964952804d09811d8ea0a871f21a1167e2ed802315922adc53788ad09ea1ebc2bb924f0a9e0844749453b80462b145968b090a762a043458c250e1a1e1459988e70aee167a2a9c02301d61724153899d133226341ce8a4d23650a9e2c7818f2a7e4544ac0920103660efc1e6800d027204d4153436f81d6163c3c581610002063c4a08997163e2bbc1ce81652bb22c142d485b70b7a06f49008183254a154c46d836f1632465c58d45538b762c742a98b192ae22c6c8c28ac08aa7465ca1e8b1a8a874a5c65d453b958a2cb459591851611134e2bc8c250d0a13ec07190d1080e4982225c5c921c233e444e42dda17a1d8a0ffcb272dc2269a0b0c44b2c0205843c5959708962d841f8834d080a258428c81ff01d617241ce953f22a25b8416e96971e3a2c5c07184072e7a4d64a4897090466059437584ef0936491c872888509a620fc2a985510705112e0b087a314d605843d1878b2b2e258428c81ff01d60e74a9f96e105ba3c746ed8b1501c65cf49ac85f1292205942bc868b0e1a08cc07585c910860deca63855309ae21d443e887921ca1f9c330882711ce0cd42968dad089610e42a7859d278607549c28a3c82c307ec3c581ff01d6163c000818f0b9237ac0b08b2716c2269c5808ad3073a54fc8a896e105ba0fc454787e1162e038c2038b4d16aa08cc0b2853b0dd6166492390e525f2223c59b883d01220d2c9af821127c105866f5878b03fe03ac2c78001031e05842a186c103825b844d2898d133e1cec9d1899b073a265438684172326238c47488d3114a54ec2a787550cbe266433795a28cbf14049724543800203ac2bc85432dc2264c91589a482c337ac3c581ff01d6000432f86c10cbe03ac2e49151217a101c3b182dd134a26344ce89950e764f2c386899b236605844cc47638ec62b2a16ec1c12a16063c5558cbb22a20b7496b92a9136200940d6813922de0efc1e682a68ec72c3c0b9918516891b066f58997163e0e7421389f88cbf00042bc854301d6063c8a88cbb217a101c07186c1134a2b445a58b150d1646143868a8d0f0a2d0432f88e68b3f45142cf46c181d6063c65d80e322a2101c85e85790e7648ac4c98ab715ee2bb434592fb230a29d44738af50cbf4514b4b859f9b5a153a2a1cb2524562bba16dc58f0cde431c0478089004a03f425291a683ff) (q (ReplayFast.packedGroup 6 0x250e7288e5d0676371249ec93d1ef125063a287a92bc1247648e84e2927f171c99b48e1a376577a357c6af11c124f67e2827f1e8124ee7e28ea105063d02381c94d0c6b2cf42788b468c532c849c78a60889b17643818629089a18d249cc5d9273124de1059238925b346c1238f0092471ab474a8efd048e345a48fcafb07c62c82484d0bd06550f861f683e1141d240606684a1287923ee5f28c7704aa2e1a47bcf7311db3db43568f7491c33f7c35a8fee8d5f1abc35d8fe491bb000405c441b93f6288c20d89e4919f364c1478d2a91871cec47848ad8a3e175c06993b891534b7484f8e4c91072354b7a485188362802427d0e1253628920b0c0d50bae0582421d1892c0a53b23f5c5d72b610ac62c092e2855b0354b038143055a03cc3f582b08d8b0bac362482f88862f0240fc1b727a51fae11685ff04f11f9e0778db881cb25cc07280e913cd1f8e2da85af249245da3cdc58920aa4a2c9ae95b08f17038c1de47818fc609e23bfc50f25c91d8eb4d8c1a8817162c20543bd882e1a1c1de4743a636564c55c473f87be1e02397c751118e0f6238fc5c70b0236ba360c23b16e601a40f187e10e5e3682322c64524d518461a68fbe8b3f167c4fa460b9f1e0ea479645cb9466284c1f28a088b3f28d45198a0d14020e044dd459d8866166e2cd8b2907c62c0a2cdc3f107d62bc22cbc5d919a1155e27284e708ca42a228cc3652839138e28c84e32a061faa2a1d63b036514ee11e8b9526f617f438994bd0e6d14662718cbf048a333a271cceb2a06397a26cc0470459135e300832889a715f429744a78dc60d42225c23d0476181c00a8328886f56b4470809288670d3405c4381ab9a105c91b91e086df062c2ab912885bb0fc426c42a784660e0211ac4fb0a2625f2117c22f137a2782117c9b72cbe533a0ffc45f09c5072e98a9303266106f6a01936682c3110c8558bc10de246d206ed59101b903fe00a964881bb03741a640fd8af21e8c91540eb810620ba06ec3ed0a9d008e17a82ed14dd00060fd8023000203ac06e80ff038203f497891090b2e456c026816f12c659644d340fd81d6000401180dd01fe063c07e40ff8a3e163c0c7893f1282265c5938aab25ae27e41ce839f0e221f8490a959f160a530428c8aef14fa2b04ac08b2508020fc4119816f1dc200943d6878f08ce2c8c2cd8edc81bb03ac2c78023031e000406e80ff22b625944b189a703fe2d54a9f90bd073e2d343f08b1715a62c041538a8f02ca08cc0de8b3703ce2d7c27d8160837b2a3c58080e3169a13d40b087af037a4e545a141bdab22153ca0582111c7505865af86a3191a3bda07fc0dd01d6163c011818f000217ac2e4893f163e265c593839d073e1ea43888ab323ca57245828aef14fa0ed42038683158205941198b23118603fc04890b911b653e458e8a571df61a0446e8b1b02c21ba439695c121ca2eda0b0c7a90f3619b49c08ecb1df20ce471d40ff8002008c59380eb127e0e7c3d4894123ca163c388818f0bd624042ba85a30b96402a06ec0eb031e000406e80fda23a008c4b1816081bb163c0c78b25163e10041ce839f0fc22c1428c8aef14fa2b0437583f104663b7c3948ee0804703ac3be802301fa03743cf96fd086d03760fd80eb0efa03f400080230f4a06f407f822f03ce267c1cf899302ca23ec47b839d039612a42c6879f031e263406e86e90dee08d44ce96ed05b6003422c42358af2492c442887309de1a2c8cd8cba81bb26344ca84a91bce5b6c11e854f01ba260417f80bf05c61dfa117c0eb00021df401187a501fa06f407f81cb0b92520c5a891512a7e42f4b70839f2172101c071949b11e62d2499c871f28da055c1158b73246a1c34119823510860dec87283fb066a0d320e5c0fd00461e7c3be80eb039619bc0f3899b2b221d0a0f3c1c10bd6024485c971723b2158c2cf41cb81fa008c3d2879f0efa03aca418b3f2a7e42f4b70959116e608d207fc22f039610cc07580010efa008c3d280fd037a1e7c0c785eb0b92163c1cf81e711ee23ec4cc899f1326140421d81650a5a2214445888f197642f4439886f0fde038c818899d01fe0b742a783fb2ada5b6c12d85a30eaa1bdca9c90b324fa43e4a2342dd817e46e4a1a41e781d600043be80230f4a03f40de839f045e079cb708943129e24b449b8d5d129508be0b9877d045e266c4a381e6845f072c07e80eb00021df401187a5037a1d2c0e0879f031e2fdc117860b001e184447b91ef2dc21304353954f0dad08be07e80230f3e03ac000877d0f4a06f43a58bf70dd243341ef95910a9e0e7c21985c903ce264c0b289810a5e084495b41bd927e06f20e5c0230f4a1df4a41895b03cd03f6011877d03960582011c1fb045e03f416e971f045e03f401182dd0efa03ac0b088f7125a42f4b7080911276252c8c293bf128d08be0fd80fd01d6008c2c682dd045e112c2ec940906de12a42ec874b1bd6147c0c7910902de129c47b8a47132a46142a1899c889703f401182dd0efa03ac0b087b10c16184447b895b0d3e5b844a68c8d1fd508be07e80eb00460b743be892d02c21764a048597045e24b40e0965913190dbe2ec94090a3e4424a43816f094e266a07ec1fb01f90b7e13d80dc81fb008c3be80eb01fa003c01088f718ba42e2011c1fb05ba1df4075818f00460b7cb708deb11ee) (ReplayFast.packedGroup 6 0x13c0128e2f20a9392656c804f0981391e6218001195a2d62477ca1b143a28544fd8a1911de288a720ca0f07d22882063c5eb24aa081c0128ad9018d38ee0128e2f86ca0d3c8b74e118c3e11cc3cb452b81060f7c59e8b4f15f62d645ad852b166136366b58d3706763632705cdff1e9a0cec7bd4e07a7d6296a700ca5b27d62cf26f5cb5913eb0004b2948ad8bae4bb424e925d25de179c50489f5115a4f326edc71314661de26ecc39d216d2c7e58b8a6303e22d5a58bcb1f143d09ee13d8b1686e309ec1b84dc784f641724efc27b13bd270e13d89c292b709ec4ad495f84f6257a6e2c27b2571153e13d928c855b0ab42a747638ec6153a49bc9370a9d05860b0854e915309ec454436384f60d8a585cb0b0a9d133e267854e8faf1f5c2a742fd85fa153a0dec1bd0a9d2b5613d8ad490d321a42a7468184f61a02656c27b195915de2bb854e992309ec6484c019802153a6dcc27b22ad089613d82249b5f09eca6a401d84f6007218fc27b063d36b613d96509b4309ecba94b9784f62e5a5d5c27b17551d3e3a7854e9b2309eca2d4d8b84f6502a073c27b01cd357613d91b68eab1d542a743238646153a695d0270a9d349eb62854e9a375b042a74d19ada2153a67dc27b283d33e613d954699ef09ecb2b4cf5ad26153a670c27b2cd5334613d9166998b5a5c2a74c7f84f63dfa63bc27b2139317613d94f0838b09ec0e24c5b84f658324e3c27b138d3126a06854e8deb1bd42a74c4784f6555247fc27b11fd311613d8e06973709ec5cd4c0984f63022615c27b29d5259e13d896686d709ec1b54c25a786153a1b6c27b06d9306e13d95b8982f09ec84c4b8d84f62e32601c27b21052ffe13d913c97eb56442a74bf184f644325f7c27b25792a3e547854e978f54a42a74bc384f6406a5e0c27b29b92ede13d914a97334fdc2a74b9384f63a3a5c3d4c50a9d2ba6574854e948b09ec5224b7ba77a153a53aca750a9d2dd613d8b9296db09ec5cc4b6784f64aca5b2c27b24512d8e13d8bf096bf4b842a74b5584f648225a6c27b1dfd2d2613d9272968709ec8434b4184f642823f8c27b0fe12cd613d8ce09137226c2a7431384f60c4a139c27b04e52cce13d903a853f0a7c2a743fb87f6153a14ec29d0a9d0a86150854e85470a8c2a740d781ae153a14dc29b0a9d0a5614a854e85330a642a7426d84da153a14bc2970a9d033e067854e845309ec114422784f6089a17fc27b05fd0c0613d830084e309ec13840df84f6037a13bc27b04ed09d613d827485570aac2a7440584f610121ffc27b07fd032e065854e81a303442a7426b84d6153a597c19b275d035606a854e96535acc4994b278f3e561ca8f4b2596ae287c0f88a1f14c62c7e0008b56963b13cc90e855124dd2c6eaa58024962f04ec8ab4a7b86ca0d9c29f437186e229ea4bbcf7304fe3ce22c1cb170b060a346bd8d870a5234d24bac975061625da4efcce12572277a4c3c0d3149925c64c3800112e12c6682b8f20962f383c7d785291f852c4e6e58dc706ee370a48bc67b0c311f8e48b87e2915b245c4564937922e24da0b0c91702c12c3e48b9580961b245cb2c4b0b922e549a582c917252d10d648b843485b7245c16d41bd922e06f212dc91704b50d7e48b835e90ab245c42a4577922e15da3a7c9170e9d2c0e48b97348a8f245c2a34b01922e567a57ec9172ac9152e48b854a95f3245c9544af5922e5a22579c91724012bc648b96ca95db245c86a419d922e0672573c9172a652b7e48b95d295b3245c8b64ad3922e59ca568c9172a712b3e48b90f89597245c81e4717922e1c5a4fcc91713f12b1e48b94929577245ca714ab9922e5b7a07ac91701e92a9e48b93c09547245c8ca4847922e211a550c9172a992a3e48b8c5a951b245c8894a85922e537a53ec917292929e648b911694eb245c9674197922e065a463c917118d29ae48b9294949b245c8c34a47922e40ba51fc917242128ce48b91768de7245c37948cb922e232a512c9172261284e48b90b2941b245c89f4a09922e40ca500c9172069186648b8618804b245c01249f5922e175c28f93f293cf3a541418f38934f269c7d9472f922e1cba4f0c13b13c2130c2eb92e893c304ec26049dfad5a493a4eecfb91d2a0a247b949d7922e33ea4e8c78f1fed273e48b81ad16f527360bd817f009a57f24e5c1f1129f0cbc4a749c987de28824e1d229055d2706a0a8b31168e13dc5ab49bd95ce52aa4ddd451294a26824dbcf6314dd24ce92d90bd06524c620eed261126607748a749b5854233824d8d25b077e45ba4d6cea11f8a0a3c6c449a79d220a3c6be49a588e60ff2494c08326c5245648a8929134a13cc27e8b66934b26d448ac915134a13ec27f89ac934b24544d5851316c524a65b689290a122d924cdc917081642ca4ccc03f2861265e3888715084d26565f990292bdd208e1858233035a38cc1bd8cc504a2208c422447d92aa11f44c9c001121911f623e89549323203c7684541a9a615024bec1b5122525264a492b51ba925cea8087291ba50aa61548e4d0a9d2086410854e92db17f494349658b4e498a4b1c917041648ba4b0cafb000252ba4afc227008e35624adc74b22952566845937d0dca1de24a8c34d1f51253e1f680b8929b4ac41fc491792b2245c9f48b74929715fc94c4947aa6a153a4a2c3472e21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x327672f8f7b06723d32502cb250d4628147518fa106723ffa642cd67024633aa5f0cbe106723212643c503166130ce669824282e705cc5a74c0798662f9419c8c8682a7020c1e4815306492ce6b938dfe929325247368b391f452f5646b84291fa23a1c19c8f8e97a72f4c742833b1cc52f4e1a183371f192f0e7018dcb0672385a5bdcfd11d0e0d0c70c4b3f9d263fb41a18e1e96730d0c7044b2996222c841fa8a1d13b244b45ad49a3934626842858b569347142428389a295eb2864579c1f114b918d631a89df8d52277a4cec99d168e13fc4d0499d8a2613ec4ce4235846a2872556c6f12155277e99c84fb167125465ab9339167d253e5308a5d09f6298a494c083153e18223c9ce431b860cec7194791831e26f22e6cf0b1c8a0ce4768455d97a62f549bd8e368aaf1c4490343f581060fd457d421d843a16e4b8844358b9a42c2205caed108d0fd6041840b07ea0004503440b83ae020ca5743f58106293a183c545281e22ea0f5c3210f1e0c1a0efc67b04ed01d606e832300ea077c3c7843507ea07ac0ef8075081610121facb6316ce2e4c8d783f50ace3c546648404886b037403a8083086a2d9c1a78f14886b020c0f542ad9f4e3d7c13f8f2a83d701d406e81df0f1e07ac19182070602155c6ac8aad172e2bd44b641eb840e010452641df81ba07ac494807501ba0ab431381de855b2f0c79741df83d601d40ef800101ba155c4068c07146e25420f5c07503be000406e83230f2210841ff90cb101a1c1c7e2407581ba277cb1582ad0f1e037403a84230aae301a03ac075040e035414a89df2c56157421a81eb0aad10d603a820701aa0a544ef962b0aba037452687930869157609c8d4b1ce63aaa0f5c0dd0f26277cb158207086a03dc0f54435840e277cb158075052a39cc5518a4b0646523401284352bce46242ae95f0855b081c526407581ba0ab44a7878f00ea277e82a8c24929f0ab455980dc855b035406e82ad1a56130421087510382081c027905515fa03ac68c80f712c50ab60ef80010d060c8c38389f11442287c4fd85c705d61e0c1568a148e0f28843d38a1e855b100406a8207055a2decb038143010e07ae0798e3a83bf037419181eb0106077c2028401053607042108f8907ea03ec59445cb9ebe3b041638f1087eb40348d78aad0ae20ca485a96b283bf03740f58083068e172c8ad83ff01aa0a7c5fb87070b9603740f58083068e456c5fb863106460fd4b5990a5064e2acc07981e103be0e84103858f139e24ce9c081b28e0f1ae409e45cb8f520372205c0dd0f1e0c8c1fa96b30bb6020c1a385eb07fe07042058aad201a46bc19485672632166e38381c488172d8c49941eb81ba07ac3d480dd0c4e07ae0f580dd0816155c21085c30021102e06e81eb2d9e301c525840a83d703743c781eb0aaf03dc1038a4d24b639220f5c0dd0f1e081c0f58009148d07ae06e878f159a2ab419181eb2d66081c2ab8025129e58ac998859b1e2a4034194459b8d4a35b42cd85ca929f2d94797880d266235b2406cc9d1c81155e10380dd0f1e2ab456c81bf003e51720f5c0dd01f6127485a925d0ae20fd440687890f1e07ac2d48556901b03ecb678c072716102e205869d869a170e50e8b2107d62d62205ca1d1cce102c59043f5893a497406e85db0e8a0fd42abc1bf018d102e1f590f31dc1037619180dd081603ec24e90b524ba15c423285570d3e39cc33b96b9018d102e19186a301bb102c1918b250d3a00045ad894f01ba547c39f85c31f8e0fcc06a880c929f1a0c34296b1168d1a76191869d0d065ac4680469d86462c9420580dd2a3e28744a786a30d3a28624a7ca1d164a547c24e90eb142a14347f4469d89f63faa2e1c0dd0933399c5104075810601d206ec0dd0816126450e873f0d3a2bec48f894f17e90f66b2d83d9083a4bd224cc69d0bb6102c4ef869d00020c8c2ed840b01aa31245fa9055098a126497885c280eb035403a469d8106102c62a40dd86462c9406e80012a0903762ed840b143a1a7406e8b8722c20d8c59040dd95f6037448f469d86462c945ad8a1d0816020c57d869d07fe2c846248b470d0a4e94588819b073a1c5469f8af30d46389a579c20702fe235437c85872b1a1f8c39b469d8106176c20589df07f5102e191840b009e0104612830129c911ae2c78af288170c8c3d8846b08162cd4757440b8bb60c8c10385eb184a035462484cf120218cc3768b250b66127c5518acf1336102c81f93d50d3a0a7c357446b9c9a176c75a80d518923ab426296ad0b6616ec250846b1d771ca43bc446b87f6081c55185eb045a17f475580f708d629344cb96ae8b872c947538a0f143a288c50c85c318ad3ad67268eaf844e3ab62ed80830df625943bc4eab9546078a753ca1b00022d3a726c323208e39343d84e6588d23a5a726c6f928c623de31993808d5f1abc47b491f8002247c21943239c9a39941914e97959e3832747ca0b144626e450390ff141d39e62ed8b35273a0a944b293249ccb399459a8e791d1e24c4aa74e8f966a130273ccb35040e06640ca89d69ce703340df945c9ccb393473280cd028539961038e4d1cca2a8c0f18b35126139c6a468143028a32ec02e8ad89ccb011cb214e4d9c9a2cd473280f7040e38bc4eb4e6780022d62732ce4d1cbb2ffc6e284c09c9b03cc07b8207184a) (ReplayFast.packedGroup 6 0x2ede5db8d609d370104b824e799c4a306c4e44da592fe36944de4c1184222f3a5c4c74b17810a0e67f8cb905063372492cb89134200044928b3c817b30444bc80bd142d39ce1cd8e249bdf0e644de4dab9b0635141248d529b4b063c5b0c58f073e259c5a681b29487290c5b04c37885230da638cc7116a135b62c58d6c99833304758824719b5330612a8249198135b639b933d0de5345e12a8249199531c6141820f13ce095466e4c619996092468b4c3986d21cda61bc8d72581309e2d295ce9817011c73c4bdd9b562f725e7ce9b1c8a093c65f4bcd880a5c7c1ff4bb99ffa2ed67cf833b1c552e7e78d8def06763d0a5c8cd691a692e2e23e8acf1ad92e068fb8d6696a736945444b519c7e3a541278cb8952b02a406f49a993522a1e5438bb5067a2f32543c33306622eba262c3670989292670f8a118cf60aa24d4cc27179e0cdc5dc43e587ca0fc450744358dd610d24cfc05b004915661ce89bc875319ec36941d383a60a941508dc5069e011c9ce85ff075216d42d193730ef2203461e4039886200e44d495b310b50ea62db85b524460f6a0e9c3a903a60fd414f95ff1492362c5f8851f018e411c291852518c23abc5c0963718e20ca41c3847317f6093c54a41d38752147c29284c52822074a262c5b50b4618c4a5e87290eed074e2d985a30a3e031c82383a9098a16dc2da85230a4a074c5a9955d06520a54b1343a981060d941a7836703a7168c2db851f018e411c2da85b3098a2d4c14a8c0b07b6147c61e81d3185a58dc1d48a10818f156482a839f0a3e156406391de8ab33ab41b28ead06ce267c5c58e730ac6156486182a1092604ec16f499f983a2e2c7568083150e30dc4cf82070a4a158c2ac848f091a2dd45a8499f9d5a020c103851f0ac615644cf848f187214840908b9e950f2e2c5c88c0b04fe58dc5434b919ce64142543cb8b040e147c2928eb716a2267c54385630ab248c25a8c08714e92a1e54382f516a125a6753896897173ab40418b8b03a72e4461e81d317793b0e1cf89bc96a72d4c5c5d6370a3e286a5a9c5b50b461de428f96371676147c05f8b5307e62e2a756cead1d6f15642b1848e9d6b287c17589fa9d5f2ef463c833b18593ab62b1855929de1232518d04d000228c2740d1d506ca53ea739c5b30b4612f2063c5b70b6a16cc2b385a3137a182455581e301ee031a3f4c7e907fd39be02594e89caf16dc2b3897f137a078c62292c7014a35726e9c5070a2625ea5dbcf53051e395a5b7c34d1f9128b65b78cad145928d61b98dd31c491cae39a857507121caa4f4c9a112fd214639f89e910a228d23cec79d240e2eda6bbce831aee0a3c7d3401f972623fc00f8b3303b901b62b385630a4a01b2736cfb31cd73cdc1418e909cc735f41438f369cbf3ce41438d809c9f3cf47e082831d3939366c28fc1051e3a72724cb93184203824f3c9e71f7103865c98bb701c209c2467c8cf1b61135e1138229001a135a3a6d6e70cde162c8638043234a1d34a004e438f5e1d323ccc6830f3139060cb9181004938964b08a068d2b1a543488a12929b1a5cab447538f52189a30ac6150ea5102e2c3840a927f1e9c4a647a38f4624fa072c10d01c9387e96982a89af339ac6bc4e11805e38424e4c3ed1391342627b917495e3082468449178416245a4a0c5d91281129e7c282aa87170e2c25343b58e8a1eac9da9549108e1dcc1df8083070a0ed41d0454b8412152a404c5e715e1164e0c78808896b164c25a4a3b88fa28ea433c4f710cd36466c88298833b15ac0ce486b8c8e527a256c43b10d612b2276c43b09d9385e03281449c2b169ca9548e1801623820bec17d06e52386007800d11c12bfe1f983ed15fd0b7619782dc80db01b40124e09984a411c5744e0397b230f41448c1c8ab7156c61e4dfd99fe347c3ac8d209bf3016c4b14df1a03a03fc3cc47538de61d4a6ebd2c90049370e6748cb9051233fa6d2c00113e13426052806500492bbe46383da955b497c30b4aa783820ffa48bc63f122d20be4178aad154e2b9a276c4ed1fa90f9e1f08aef07ce281a683cb110002282a4d0c9a1000225e25cecb630285183e315860e93db1dc45fb85d919f1172e52990a714a9150e1ce858f08021be43b5872d084a27b42a184011566235c6d285cb053e28e4479c8f31a0e3a041238ee691e72e7468445cb8d52235c0418a391a16229c479829b05d6172a6d2cb250db6367e9f0897e8a87020c11d81910a8527b61ce8401084a2acc46b934f035a020c35c872d073a539c7c583f513da3a0c19b8e15049237726cdca09126e0f726bccfe90d6a3fea15acd9b1b3e0ad46d24d6d873a359a6b5c5892b62437c8734d199d0e34647e54d679cde1cda69dc46d012d0f5623780350c3e12ac1ea4d37914e06b41d04d2b9302041c08e4b2f8bd62cba647c339191d3466776880f1af12dae5b582491bf20cdc7a34b6b9d6e0cdc6eb44f39676267c28484f316d52f4e4538f1c9323264469b8e25101e37a24c8c3371ad626447cd4b15a30a2862461ca231442285c50e88c31431088e58a8223162127be5328a610f46299a4a1c94313de37c419c8dfc93df0cdc4f74bc397a62f0a675cd3b200524267278def06863d0a370c08326d2496c484832886af4374370835726d20792669c387089530c61a390a497c30fd40418be11861)) (q (ReplayFast.packedGroup 6 0xd8e92d860886ab2a244f88b5326810d2e51c830fa1e60a2c0f884028517282c11989fa85030a2c6c4828d05023f147a083f506da3ff4187804b06aa2ed2187c28d1f8a020c113407380e602e2149caff1392281a130cf771bf60cec7a44215870e135a109c3f50502084a0eac1d5050a3cfc1a18dec84273cfc109836b1bd9084e1978bff1e660cec78c8b4d19ba2fc426b8f3906ea0e1cafb8eb310b618ec1279057265907566c383431a6906963578b2482f30db462e8d5880c7018c90640b1804a02c464f40a181421e940398a2282130054292814b24f9036e1e083c70796166a050ca1d00e704242988a6100e61aa4a8f81f70df62bec34083ed0df22d3c0b285cf0dd22d6c1158211217a2c441a58835107620fc666852f0a9222e456640738a621aa4a8f81f70df61be45a786e916b6042453080db13b24a24442883f00e6247c56690bd1622573411540738a621aa4a8f81f70df22d3c37480db13b24a2444787ef110a433c42586fb15f605942e7851d16b6178c1ef83fb164206e43a081d51126028456684110d0e09841dd8787061e0c342aa870b0a621aa4a8f81f70df22d3c3749289111e1dec41e857d0df62bec0b2895712a60d2c0d2822b042a084c03940db873a04242988a61031e163c354951f03ee1bec57d86f9169e059437b86ef0bd625545ad879f0526247c6278bf5178e2b340bc85a30d0e0d8c35196e113d2268c05d84b101b6596a258c67b126e2b3cb8540db86ba4bd400d800d01b634ca1b1c79f178e2fd42d186f91c4e0d748168e151fb209b44cd906485272c4437d836315f507de2988b5b0d52547c3cf829303ee0e741cf8b1115f61dcc1b1c3fb16424e943438acc83ef14c43cf86a92a3e0424530895503ee12c41b18b4e8963147c2c392f10bb24424b7e84b1009a11543b98b290ee22cbc51943638a62276414984cf0d52547c3cf852702be2e1c0bf8e1c85271aa4a8f86fd0a621e7c354951f06c62c84b7e8b4f03ee05e405f84cf07be0fd40b28553103a0a4c1154553817e174c3f6887124264a8a0fbc6a92a3e1e7c2ed8cbd07ea15ec29881f71662162c65e895516b6042453086a92a3e1e7c5fa8bf70bca16d45948715165e1cdc3368a3283ef32f41fa83df0d52547c2ed853116b6178c0848a610f3e154c5fa8bf716421ce40dc85e513b22ca469f819b159a1a1c34f8587169e236443281f7134231245a3924304551a7e38a879f17ee1d2404186a92c121cdc321869f110605fc71345e58f3e2fdc3a385b917ea2c841fa808312aa163c1ce818f16220c9c9d2830b0d661aac7cc8f490fc60a8c3158ada8aa732f41fa86a92a3e176c3cf857a899f14c45ad810914c21aa4a8f8553197a0fd426789c11376127485a8c490ac6332434044cf87ea176c35889550f3e162c2f28bf517ee2c842da85b90b7a259437693a5099e111c22280cf1a0e267455188088bcb1e7c1fa85db0af75c743404553821214c453086a92a3e1e7c0bc8503134613c45988b47119243aa298c109000223f2084c1f1021112c62ec92f12c9e32bc94f87150e962ca2084c10903da2762084c79f0d52547c0848b4f073a2c440c584b116b512d6624897e89630e7458885d922822bec37c948b0e9620ac5904109836e1aa4a8f852703da2b7c0bc81f116b6276408486e90df62bec0b28553168e12d459890650a06457c442888b111e212c43787ef286a0e74588910b16420fec1a681d1096112d657d8165073a173c2938df3162212d40f787f313d21984048853108725c4a2a9c1f103da276456f8179036e0e746f98b110316470c566410983da07c44ec8b5b15be05e4354951f021215142bd8b310bca1f945a3868509e244442a988748fcb07b40f889d9021215ec5988adf073a2c446f986a92a3e149c5ad85e5096a1fcc2a9d12b0aa517960eb86a912fe0c0466844b583ae207c4bf80e301224eb4b898049027d04260f88b5b03da27641ce8b110e1a062c6f9858f15be05e42e7851d036e17940eb86a92a3e1f94442888b0212212c448886f103e116c4bf80e30aa602fcb188b31012212d448845538f3e0e74588839f15f6442c2a98b208fcb07b40f889d90fca0e7c57d47e58f3e1aa4a8f8adf02f207c40f689d919da2d6c1ce8b110b9e14740b2915f0a5a07bc598843913d202443f28add2e262d1c34293a516420fec0e8834c95bb05942e781b703aa0f7c3b947e58e1a062c2f287e515ba2242676cb5b073a2c44386818b0b9e14740db85e5073e2bec0b2915f0a5a50d40f78b3108721f944f4889101222b7256fc1f10d52547c67681ed16b62764b9986fb15f6176c293851d03ae1e7c0c5870d083233cc084884b103e442c4bf80e316421d2c5fa8adf166215ec7cb8b4714da47c480b4adf88fa53ec0488adf027e2b64292872d2ade12442b48c0299e7059437485cf036e075c3f288850a6210e426080b703aa25fc1f68c2499db1aa4a8f85db03da1e7c65e83f503e22d6c4ec839d1622062c415971d164132f6354951f0dfb1e7c3b9417982f22cf20bed6ad2195003e106800f004205f2378c47d0de21bf474b84690c3132ce6768cb3197a0cd46584ced9a0633cc19f8cec9a070cc419c8d029d4f0bd44f44959a03225624edc20704160aa24eaca1f142e13c450c49d393b6275427889d29ac33ecc7b682891d21) (q (ReplayFast.packedGroup 6 0x4f3c50a81f59d6a51f20d2c0af004e10044bc915516fd02be50e80270f3e1ec405789e5034a07d44f441a594461e7c01387b1015e2794202839d14161064510873b2192239487e870d0316020c9f089f1070608c40d28a1501224d7a0d2c3f514460f7c510873b13ca282c86488e311a610d450d88e9114a2874200847d25ca13d42808af5115a285a057ca2114461cec50e84050802020c05791512dc233144fd840714324f2c50b40af880242f4683818f080207042f58a23143a288423e83f507be27ec1bf88e311d2234c4528435156a286c37482192ab60efc1e2970723f202bc50b865f230a285416d8a18815f2b9c2eb88d50c0a02bc74b402787ea020c1ef879f004e0fec0d2820f0f5e1ea446e8a23141e0edc1ce85e4876f0fec1ef808311ba283c50e8b2514460b84298858113e20edc4fd91bf0d0e23a4452929b142e312450c84fb10ce2fcc50a948714350ede29881fd134109764ef8a27145613f49f0897a841f009c1fd83f507be1e7c0dc87a90c120e741078613141d083e30d8608834b1ea40d28609034a155401383fb07ea0f7c3cf8a0f144606e44898c14834b1e7c01383fb041e09742aa87a9034a32dc1fa83df141e341c511830b076e45ea0d2c20f0336009c1fd94170e621ebc0d24555804e0fec04183f507be1e7c2aa86090f5202e40f88a5514ce495c8a6455581060f7c3cf87a911b9083e10785550c37009c1fd879f073a1ea42cd4555804e0fec507820f07ea0f7c3cf855503721ea41ce86139446244c505457b9a0e283c1fa83df0af6288a2aac02707f6283c10783f507be1e7c3d48a230aaa1796683857b92fa57622aac39d041f083c01383fb010611f41ef879f137a182406580d101aa29342988aa3080e1ea446e8a1d141e288c50b85810e8217144fd93cb1432136c46d8b252a22213a107c555004e0aac2bd87a9041e009c1fd879f073a166e04183df017223741fa81f12e5a2952107c20f004e0fec1fa83df0f3e283c3d48a23073a282c185917b106e238a2bdc555004e0aac2bd80830f5e166c041817f13e23ad46fd459ba0aa4bc22bdc79f0af607e43d4873e8af714c457289be8aab055c01382ab07f61dac041847d07ea155429e87a9073a163c82a86450b3609846b4857b02ca14a465b8f9d1f9a04a44ba8b0f0851166e1fa80830c8a35a40e68a1a8ad3000450d45559a7e0fd22a7cd5b1aca0cec697453596c61b521b6c507190d0dae566864d16410a169fc8a5e844f1b5459241d587fe04261e0821881b70bfc4a140278eca1db43b583f5004e089c1ff8109078e30bc1b580da82130ffc1fa822704220424013876b050a075419c92af077e053c1b683c9a2a228e21b6c08302fe273429a92f086d731e419c8c2c844f04240138227094e1ebc180427d916a278a13dcbd917b62d440d79088844f0ffc0138bd917b61d943b680da843325fc109d1511379042601387650eda1dac084821307ea3a7c6e88bd917b6071c11383ff18060efcadd8e8b0a52085e1fa8163169e286c8a896a284271dac01383f50212071c11387650eda1cc4108821306862ef47108bbf200e0ffc60183c71c36086c13d82171955084e1fa876b004e04240e38213043211f41ff89bd0c120efc4c3421987ea071c1ff82df0c120f1c1df9261026e49da109c76b07ea042463d8c79004e071c11387650eda084c601821884271db43b2876b18f2009c1fa8109038e089c63d85bf042612e47ed422787920ffa10cc76b1fb60fd463d87311fe231e410887650eda33ec01e8d1f042f11cc2488a80842706843b583f50eca31e43b68c7b200e1cc47f88217043208442548fe708de10f443087c92bf2347c01e80d901222a020e3c1c704263e7419b8e2884270d0c19c8e04838f3a7c6e8833b1cd1042601387310ed61db43b2827d2c360fd46178c77021a31fc254900707fe0114041847d06d6071c978817f034204244e78211044e0ce47cc82131f25089e7f882271fb5071e04181c1297e56c40e341099d163a5408683ff010611f42a384a907ea30bc25e85bb25e205fc0c181a1035e273c65c849125fa2d442ca810886d70ffc3b6961b0eca0fd4013876b0e6209f46178c77008a020c23e8c7f0a8e401c60181c1297e071c8d1836b06da3a421b5c3f50ed60dac1b6c7af13810dae7ca83391fcd09f61ff80452c36020c907836b20f20f1c1e483bf0a6a45446018c5312fe15a46068bdb18e609f460f8c1702762ea463484951706076423a8a5886d7020c90795b120f108e6091812b1a2508a602b87c10471089e97e8d1e84274bf4678402781062ffc3b6876b0e620dac6e2854f0426009c7f88fd71b0238840e69628842704346d2402787fe020c01384d7217a0e245b08608804f1dac3ab802682d705940b9402787ea020c5a6836b0aaa2ffc2bd84731b8a2e44114861b0bfe17f411380270016002413a823f0426098418086a90f2e379478181cd08e605acafb8ecf10c2068c83087c906da36a22bdcfdb1c360cec7c945559a3e32ac19d8cf08aa73a443568e9c8a930f9c1a64531937200044ec414da54a053480095eb21ad06ee5a990f300020a2a0dcc1bb0372326a0ddc1bb13c9133e50d80012d450a1674f8d87050a3cfa208c62b20d1100e0998612876f21341db43cb871647da1ddc195031e30a21b6c05500f5) (ReplayFast.packedGroup 6 0x19b412e40db873a036c2128ab28a9f06a40f180fb06090976151802708fa0fd45198ab90ee217649268671110e35543e38b3d1c02000412e44d7804e0fd45e78d25067233ba192c58f004e020c2fe860524922e2a0aec027115e53841ce8be10b1e0fd40ae8949035206b41aa891d20ce009c1ce8be10b1e47a47c381e30e22036a0aec02729c20e745f080bf0b1e0fd404183270dca376430086070c1a1c3c5fb8b8b0e563e1c338845f090a138c59f8a8913be2a2a05fc39d0b1e11f41da8325004e1d2c5fb808308fa5c7c1fd84d7017e163c1da83f502ba0b7c67c8cf72de611ac4a483bf16f6106c36e912282bb009c3a58bf708fa5c7c1fd84d7017e163c1da8de7073a0fd4a8b84d5078e0f0417f89492de6454411e8a392b861734108828b1396057474644d7817e009c1ce83f50106153c1fd84d70b27362c5dc454f88fa163c1da839d064b0ffc19240db804e0e7421488d707ea020c5ea8dd916f502fe348802707fe2f343a58bf701b602fc36e86e12de625fa05fc027073a11f42c783b5179a0ffc3a58bf70e1602fc6f3818f154e2d4c2a782ff2de6553c11e85928e172cf40008e008b270fd410885930dba063c0dd8b611a71164e5628b3116122cdc1198417000210b46a6454f87ea084401383ff0e962fdc1ce859313d20b7c05e82ef0a9d164e01383ff0e962fdc5e685930dba5bcc370d3f514b11b76700960b07fe1b7405f85012d4612be1fa83df02ca10ec257915e8dbb0fd45308b4f167a06dc0b28f272865164e23e858f076a009c1fa80012dc2079c5a78b47167a2cc40b2834881b7009c34883ff0e96020c23e858f076a379c1ce89f101b6359c2b9870f115e1b742c9454f87ea020c2a746dd87ea084401383ff0e962fdc5e6808308fa163c1da839d0dba28540f382ff13d20b7c05e82ef0a9f34f426b8d8b0a9d1b7650d8a17087611b41fa8211073a163c5b086e10fc20a2c3c995c31c71164e4f883f504220ffc041823d2a7a106c1458e3709ae00741ee40db87ea1a4404189f10422009c1ff874b17ee2f345f8866f209e036c50a8a1b143a38042f8843b1d11036e01383ff0e962fdc5e6866901062fc423e858f1bce2a9c06d8cf921a60efc1e08a571196186436e84a681b72a9c0c783ff08fa0fd486981b31362164cba483bf01b51a4623e858f076a0e741fd8325884e009c19288af21a5103665b80011a0e2d6c2068b20864b25fc01394e107f6020c23e858f076a379c1ce83f527c21a44300852314ae1c3c3a38f8702a619146ec83250ee2522caec800d1986235c2148a390e1639547b083431be91c2e3858245050a3b8c77585291bb91c2e7428e7f1b9614a41424691804e4f8434886da8dfb34dc51c469187f6009c1ce8083064e0bf49f094e108fa163c1da8de70e4a232c33485a30b52176430c95d911ae10a434887bf14ee1bf453a81468dfb0fd404180092c7653b45e146918d22454a36ec6cb184d07de0fb95728d7f15fc3d1469daa3e19de3cf91c5156610043cf8ab3238a0d34b2e879f2a460d4c35f8693276a19dc34e86f326c51a763889523238a1a7452486cb27c21cdc2c789bc8d3b081c38b963526c50d4e1a9879f15662d748e28b2316ae10041a683eb0e0d0d4e559869d0f4e0d4c532800114410d4e3d383528d3b1e7c8e28ab308022acc3cf91c50d391b1e4fa87068d7f0d343cf8ab3238a2032359c31b00491aae1248ec08a6b14d40a2469f84aa095c72d46818a3e1764724467b851a324a32ac27f19b9193638687a28c3705fc855864086b30d64a0946138d763d5a2fdcd5d036517ce3a88bc08bcb2e7436a44b38f1e10b2249c147264e050a11ac21116a102be11a812b025e323c6454027804e1004057892887ef341c4fd8b15144508d6095812f192903f64fe83f4817302e407d8492817308d412f8dd2815f009c04183df0f3e02bc20080b9031e447446e40b9804e02bc202808308fa1cc41fa83df0f3e25fc1fb87b101724f842c7839d0b9207c45298a6514ce03f43868a5f09661a0c8de88e9114a179452c809110d22aa49db88028bcb25fc200847d25ce197c57a88ad1c0112ce0138731080a1ec45af897e87ef02bc013840107ee0e743d68b2509662d1c2f286830aab2c4453088b521e641f407784150aa917965888a610aae101c45a90f320fa03bc34485558fea207a259c73112fe0fdc51c80830f5a2c941ce858f0bd24f3c59890f30cae3bf49bd823b269e147cb1d92c687ef25fc01384050e620fdc259869716bd12ce05781f112fe1cc41fb93cf14b217243cf8b25147209f432b82eb0d8d0fde057802703e229942e4873107ea1e7c52e87ad0b1e2c944a783f7050a05944ca43f7880a28e4532897f08fa0f7c13e868905d61e0c52c809102c20fdc700449388fa27040b089de87ef0fe41fb88c4886b4544200420f8382063c23e950b1556454457c83bf139d06962528024815f02bc50e80271442171c202890b121e1004398808307be1e7c3d68b250b1e06948aa89e5073a27c41078a1909f610d450a80910aaa285c24d83f70926476c46686bf10ea21cc30f865510da234c44e84b328ae1d745f980350e7a1b742fd44938d1227ea1fbc5c708b6151424985f308720fda2aac09101aa5bc4783824111c208b4b40443589f6195c22e93e513f5083e4f88a1d0b8e)))) (q (q (ReplayFast.packedGroup 6 0x14ec2009587024a547c78e866f035a04a2092c063017e01fc013839d0b1e020c6b387130e2204944f481a91e3a310c0a981f7035a431c4bf81fb1a0e2d645ad8b47180a1cec1b041f787ea018c05f81c682a702fc03183f5038e009c1ce80831ace1c4403f80bf00c61c4c092897f004e06b40d4839d0106359c388858f00fe02fc0318713024a27a42b5853b02a506a62c78027073a01fc05f80630106359c3898711024a15ac1fa8949035a25fc29d84d716a5049601383f5024a25240d68355047a135a092c405004e08aa031c0bf00fe10142008027073a163c04183bf238a018c6b395a5071604940d4915103ee08aea8f8219a7c21b6a0fbc02707ea2dec28d815d167e07c42f68a6514ce29649158501050a43a452d41a981fe0f2a0a9c1291e39049603f8401077e0494013839d0106018c6b380910795018e03f8401004e0efc8e28083073a51cc0a980bf080a163c031869d164a07dc802814f0c02181c306870f0ce206a40d690d3110e1a8410c8c8d1905086651c897f0b1e11f40139149082215d427184630546275c3e38e0083ef01fc20083bf00c61a741fa80bf004e01fc20083bf16f60f1c48491c501060e748a8851b02ba112c3dd82c71bd239141a18f0a82b3146c2e480270106112c89187bb0bee0b3c3c1406380fe10041df840500c64f8410c84008253523c0dd80c980ee332a031c66f00fe10041e3839d017e10142c780830556018c02491d1265e12e487480d5097605bcac4897e80c701fc2028401078e02fc155866f0b1e009c6f383bf238a020c1ce947308fa03243ed92eb21c605bc0ba90050b421c3c8a481a9035a04a478e948f02b2572c07a806282b34d6464c807701b705144f440c980fe101420083c7017e0aac3378083004e0e74a3983bf0b1e11f406480cf01aa035c392897f031e46bc0ac8b008193020c03f840508020f1c05f82ab241e19bc2c780271bce0efc8e2839d0192090c16180690365032601383f501923d8c06d8b7a8253138c4db40db8802454429587bb02b903261fa8f1d188659f451e81651bee377c1228dcc817f01fc20284010b1e009c1fa8083054a415414f80c9077e471406d951f1e3a310c6f3812913d20bf426081f7017e53bcb1f853f2cfa28f40b28df71952092c6ef40bf80fe100401380c9077e471406d80bf2a3d07de013839d0b1e020c12194ad002a53b4ad24159a0a61b5a094c10d00fe100406483bf024b10d44bf40db80fe100401380c9077e4714041839d20aa0a948a884c11f9e020c82a82a5004e05743e3870a819301fc202829b053e020c82a82a5004e0e7406480db2c7e359c0d687130e222c94a8f812513d204f48f48f791fba3d046c48f051a423fcc15989a4824b009c0118c8481b7032403f8405053e0a9401383f5024a036c086807f08022c9c4bf4125819201fc202829f01060a9420080270b1e04a4a8f81250e2252c44218736825304a40138bb507e904a60138ffc819301fc202829b053e020c15284010746009c1ce858f08fa0fd43548de7108e03240ac862d2c7e28245cf8d8d1c1647e404f86190ce6099c4088829025227a458782f9085a3d8a094c02707ea036e6c681291c1503262c7807f0192036c0419055054a58fc29f84c10bb9032603f808308fa163c4238c43004e379c202829f08020fd43cd967d02ca056431694ed0cde2824a4791f90c321d54064970906925d02064c49f0191056603f80db804e02fe202829f0db501fe041807f004e0e740ac864501b602fc2c783f507fe0a7c0fb871115661cdcb1f822b04c1056606d807f017e009c1ce808307f62fc46b387110143028459240db810601fc013839d01b60fec5a68bf11b162e0206dc0db1566020c03f905525e2009c1ce864502b20a7ca7088af04ba0c9419dc40d11ad0c9601383f51fa23e3c19d8e1884bb163c0138083035239bcb1d90d324fa235c685859b13e1036e041807f004e0e7406d825d2c7e265c6b3425d804e01fc06d8083073a19140ac829f07ea382c213822b80fe009c1ce80bf0b1e1c448f2873704ba46220acc02707ea020c2c940db804e0fd404183fb077e164a03fc0bf004e0fd403f83fb01b60d54108815907820c04ada415987ea01fc1fd83550422036c013839d01064d8c74391510a3605640aeca23141610644f2415983e2056403f83fb07ea0d5410880db004e020c9b191511d0e2f945f18bdf073a2f842c783df14be299c529857902ca1c346ea81a9035a58ec192824318223914392837706f215d41a2845b112220d20acc07f004e1d2ca4540db80fe02fc01380db151208ac38891c92619036e03f83fb0e9602fc013808307ea2c9405082f1238a0efc1e08301128627b4253407f817e009c1ce858f0106057406d871123ca2acc3a287370d06101cae28159084a5b64071957d00fe53e40d983f516a61a44590882316211a465a983f50002283c4118a0a81b7036c05f81f682bb036c05f815d03ef07dc592415d817e0e74559815d084a41f42a7c0011d6a2d4a12ec425217228c20aed1e5156657141ce842503763b0206dc3ff004e0e745f080bf0b1e0fd404194e101b605740c78949064a0c9c37286010c1a1c3c5fb8b8b0ce2221c85c8915167d05760ae80db004e22bca70839d17c202fc2c780830352376419290d303c6153c4cb80630e6e) (q (ReplayFast.packedGroup 6 0x27945058a2314420dbc4fd40c9804e03240e68e188193009c89181590cae3cea05fc027080a0864592951f01060aac357813522d6342c20d8851056a1eea05ac97f015f01fc1ab80628117020ca7392f507f60f1c17f8c47094d01fe031807f0116163c04186b926fe0e4c0d9407f8116018c396839d0b1e009c1fa8083016a02fc05786a900fe03241fd80fd178a14ec4c88e45037625fa07ec0c900fe022c07e897f004e020c1ef958711b903f60d680b501920fec031872d017e02bc03f86a90116009c07e81091a8a32fc5e7897f024625c2084c109192e360c5d18d5282133fcc4078f0481fb018c396839d0b1e009c041853b16e623ec4f58bac8193018c1ce80b5017e02bc03f86a908fa0324213954908010326031872d073a163c01380830192103c9b1840c819334641188c5880ff03f403f80270b1e020c1ce85eb0a76063c05f808b00c61cb423e83f50802561c4f48f1d18864d640008d0703762d645ad873b06c22d1c8a88e7b019206b48b78b0500861304b8480bb1a5a34e419b8d488193431c064948e80ff02bc05a8063073a11f41fd954900fe109c0c794b303ca02d41fd807f031e17ac057808b00c61cb4390858f08fa009c2db81bf0aea019c08286950da102be0458305017e02d404580630e42009c15580af029a04240a9876700fe063c0d494170f2906a601383f501422c947538b3882a7022c05a80bf05560424200414d817e02d4155808b021206a2057c0bf016a0aac04580630e5a0e740d680af029a229c0a981a996a601fa0a9c3c1079105362c78027010614ec1fd88aa817f02fc07ec08b12fd02fe05a82a30116018c3968721073a163c01380830bd603f41fd853b017e1b6c51840fd816a0a8c1ce808307be03f40a680a111ba15ea0a6c0630e5a009c369818f01160e74031858f010611f420086f90ece1a5421390d309d607a485685b7029a06ca07ec06308fa1004aa480b50546022c031872d0e420e742c7840123ca292c51880bf96a617ac041847d07ea229c69b803d150a45bc5b5955b179206fc1028024816b022c17f80b503aa129a05ac08b08fa02d40d6897f154e2a14aad40b5816a018c20287670ede022c2c7897f0bd6063c80385fa816b022c17f8e57198d02be2f585e7157a34aa045c08b015e018caff82a5028d02be045858f08fa02fc58780af00c61cb41ce802707ea101407e842d02a64eac05a841a82a7009ca8f93e11a222f4a05ac39d0b1e020c23e80bf161e03f42168063015e28e4202808b0e5a009c1fa8bc527561cfc29d87bb114e2f3c14b8cc1058e02d207ec0bf011603f42c791fe81fb02bc20280fd0106009c9b183c1017e0f0c0aa847d14ea129c9f0839d0b1e5724031808b161e1cb451c815307ea3984a4e823316a202d667783371bc60954653408b81fa163c041847d017e2c3c05780630e420e7401386b9011602140d588c702aa273c2028a7504d6129c9f08139016a49442d985ad0b7212941ee94530f2a10b207ec0af080102fe05781ad00c64dfc3968721073a163c0138401080a02fcae491c901fa28e40a98e61293a08cc13d8d171df9054e013834b179e333c12a8f0081fb020c9f086fc817f1014200806326fe1cb41ce8027010602fc51c80fd27c2344469b40fd873a018c2168a39080a06b49bf872d0b1e009c04180a1164a23ec91f853b0836146c69b8bcf0f7607c414b8cc114ce294c16683bc817f009c04183df2dc2086405086a311ba34047fd40af80c61cb41ce808308fa02bcaa480bf084e03f49bf83ff00fe4f84ade8d3716a503f62c7847d01fa02fe041847d00c602bcaa486f9073a163c1fd8bef017e2c3c1aa83f50422054c0d48165050906a6216841b051615720a9c42d175e2ec46e5908902ba146c589842e817f020c03183fb17de1cb437c839d07ea06b4b1d823b046a0d52057c0630ece1dbc37c872d073a163c041847d017e2c940a983fb17de06a495580af0602586c0228b410a8e1a8c35741a9814211f4587802707ea10b418093ab16720bc45f3415380c6163c23e815326fe03f20a9c063073a02fc213872d004e054c0d6807f01422d4c206923e82a7163c23e80fd961e01fa05fc0630dde1bdc3968721073a163c23e83f50bd247945598ac72b8a02fc2128b0f26fe06b45a980fd141e24641858d0681fb00040dd80fd024b33bc71940bf8ece1dbc041847d07860f041fd8bef0602129c95680bf0b7e514c8038191031a2b64abb40bf894e0fd4b0d821b066e2f62057c02701420c0426a407f80c60ffc2a14063815e28e403180af073a0c3a031c12500c602fc1ce807f004e0fd45f08c072292173203fc063017e01fc013839d0b1e0fd4041815306fa14ec71f8ecf06723c0a0a9c0af024a018c05f807f08021014013839d0b1e11f46f388470cd219bc6218a0923f225fc23e86190eaa24dca4793e1055602dc06a970916d20b54257967d1ad616a42168d9a815f018c05f83f5038e009c03f84012b0e07040c785eb024a018c05f839d0b1e0fd404183df02ae02bc8a8820f2dc2542c0a98be111ba1c942f78a0482a7009c2009587080a020ca8f8c432cfa19bc9f08cc50002523cb84812986922d1a057c02700fe1004ac389e900c602fc20283f501060f7c09488dd035a5d2464e82a3015e3552094c5eb00fe009c2c78083073a) (ReplayFast.packedGroup 6 0x276c1548e7117350a5e01382292376042c73b80110d5258cc6a586cd0d9e04e47e08fb91b62556c0f181990336025c9a7846d100e3b6a114c027021639dc0088c3d187e08a436686cf0272512c7dc8609147202441248edb03620a5a114c02702162ba473b8f570c1228e4129824504223ee476d8e25073228ba085c22902160aaa114c32313123972085c02706463094114810b1f724ba42eb91410c11042e013832304524f847ab80d51ab23094354810d0ca61b540858db121b226cc76d410b80b602b40858609279e2e82114c02727c23d5c06a8d731f6600440868cff028200a415a82bd1f721b5423a930b1db60ff411482bb06ea12cc7d342bd804e0ad435486c9155e3f0476d82bf1b922b8a15ac0270496095c159cedb155e3ee2155c0271cba33d2152c0272576009c5db8289051a3502151c0270be239b214fc02712761fc44d6429b804e1ccc6b74217842e4caa14bc59526f506d609d90c3166a1242092c02701420d341a986fb052e06d4092842513ca07cc1ce89b8836b009c05086fb069a0d4c14b8a0f036a06e41d583af0846539c050835308461e7c3a291e30742063caad9417261606ec75441258df602841a984230742009c1a680a112820d4c37d847d0f3e1d148f186ef0dee28fc3138a29052e285c5038a1f141e27ec50c842329ce341c185849b143614740c7858f282e0a6c5879381035a1b0439689f10376049214dc5df13d25ad478b887507621eda14bc00103e229541f18a4e8523009c1a685c30e0e07c4383800114c61e9c5324287804e0d343b9951f050e1d444064287804e1dcc1a6880d004e0c043b9951f0e221e5434e8e61083e5274525860305c635d2140c72703bd09ee1f98e6684cf09c4848801b065909860138c7082d705ac140802702d60bfc154821f8fe21b520b5c02702d5077e3988b6d0e4a19bc0ef82610d9604dc1338da104f5077e01387310cc60a145b687250cd224ec054821f1ff65324508891703be4de430a8e25067e3a8210fc02712761a0c36b813b026e3a847fe8d21067e389410f839b17550a1601380108503009c3988011004e1cc439282610d962db4331866f05fe04dc1338da1027609ec7fd828107de37f4712839b047a087e7508ffd1b823c14016821e8503009c3988b6d04c21b2c33782ff026e099c3928da104f63fec5c984e70ee637047f484cd169509ee01382671726139c3b9948f26b209ec5a58b5915d613d47f2427b804e1dcc6568c4284cf009c3b9893b1c9e39b46ce834d0be22b345ac82d12a310986013873116da0aa40548b4884bb009c3b985dc846b106c1f98a428463009c1578bf11ab2081c31682310cc62a841cd834f046a109c61b840d258108d60138a0107a607042164231804e0c046ac422b9e820a1c6c440bf8b1249c4546403f807e02fa10dcb4f168a13bc59d4185a3da03268ee894a81732a8c65d408382f61fac0c1407f807a02944cf407382760bfa031cd712125009e0318609004e020c0398c3100fd02be2f585e90855022e0198cea80ff020c03183a080e7018c4de80af00fe009c03980011446022cb7e84051886288405c93e12dd228540648a17129622744fd90cf0e7600049cf837f143259dc50540c9a7c2070428f85eb08fa009c2eb88ad2942300205cc07f00e60004511802708fa02bc04596fd14421cec2e38c4300c614c42c085eb07be287c0648a170bae20bc05c8a150dd2431487040c98f42408cb1640b980fe01cc0008a1f004e020c057808b2dfa288420281c11446018c29885810b0e439c9419281077627ec0648a0b0e1a105c1b187a3291a0f1405c40c98bd610741cb408b80fe01cc00080af0b0e17ac03180830802442437c85d9077603240508e8f0e2a022a064c401004e1be42ec87710e8e11f4465821a80e702bc2c3807f010611f4031802707be28740398b57179a2d4c9f096e90192100488486f90bb24bc40c288390c82379c26e90df047e19a445340c980fe018c0418a9e815f01fc03183f5010602bc0508163045600045a789bd01922a7c000808308fa009c1ff84010aee5ba459e8b310692136c5a3422b80c626f405780a107ea018c03f80c91436310c0b1808308fa009c1d087e909b615dc17e8a19142e0d2450a40af81060f7c03f88dd00c602bc4948e8e815f009c031808302fe08ac03f89bd07be237485e8c0f1c321fa44fd80af1bfe08641c684db05fa37a415e88ee8457018c0b183f48437161c0418063004e5bf488486f9139a1cdc4cb925a84333ad44f8421787ca0a44510420f8c0e180451993d483ef00b457041d58abe48120d4c7311d2505ae17f963282b31c549d04153875235620a6c01b1726038459981c30b7d048e1408f788213398c7d940fd8f561dca064c08300c602bc1d040bf8b0e5c3205ad5370b66469a057c0631252018c30483ff0ab24f842008063004e020c61880a1076d022e0318027010605fc28f858725e21be439b804d0ec101fe3048063873a02bc03f80630b1e009c1fa808329ce0d7497a83c7077e00340c691c526ba02d437c808b07f602fcb948f8102ba2f9c1088dd102ca085a05fc3f5094e53f410d8cf7095205ac0ae40b580c6020c03f92f5001a4d74a738027077e47140c68015078e0d74057858f016a101451c872d0366024410c951f164a02fc1518d890192))) (q (ReplayFast.packedGroup 6 0x4e04707810b20aa3ebc0178db105922adc01d8d730052015404e810d1f86188c0b2815b01821f3c42f8735088210fc29f89fe82cb009c2188203005e36c401d8d73013a00b43d987b910b6205c21f909308da46247e0410b804e00bc6d882c9007635cc1a78f83125e0524101802900aa02743d987cb039a2f2a062c02700723ee431693811c1e080c01d8d73005200bc6d88055013a2cd45f88dc71f5e0cbc1a78fc308623e0c0a487b30fb2216c0b4807920dd01ae013862d005a30f461f80188073009c01d8d73005200bc6d8809d00ca093c76d84c71e46042c03581a11f0600e482a8ab71f5e10c430f8473018a10fc42d88112b660c3413140c5804e41547d7843100ca00bc6d884c71e46042c55b8c3f187a42240d08f83040600ec6b9802900aa02740868527018a383c0d78181270103160a48165209500e60138065005e36c42638f2300d606847c1810b040600ec6b9802900aa0274086836506ce383c7e1814900723ebc0b3852723be12a4003c0c50f9e1f2c00388110bf1059e0138f831c1e05240178db11e46042c101803b1ae600a402a809d039a068c4838166807314a401c41a1869e334a035c027166a371c4b38faf1f86383c294803902923e0c1a7821480770194035803b054101ae0138e7700ca04ec67f802f1b6200b418082991e460a14085806b14dd042e01382d105920b347e08edb2b8a3e9a035c02704aa01aa032c02700c9030e5b6829c80f71cc47e24075899a3eca017c027005e01961428fb300ca184c035c7311f7101960168b24805f009c0088027005e39dc7d9813919fe00b408687311f720c0412a81f700ae3b6c9858902805f00bc14a803b805a0c02017c0271f6604e467f802f08ea08a47dc402f804e04dc6b98f23013e0abc09c8cff00523ecc016810d187a30fc017803b1f5e1244255811b0c5a3b6c032805700f61f0c3e68301018900ee013813919fe04dc157863300ca013c01782071f6600b401d91df00d6182455480f50e062542035c0f701f603cc5518af913a5019601381a32702383a01dc027026e00bc6b98f23013e0abc09c8cff005200b408684a9088600ec06187cf0f8a01ac3048065143d01ae0138cff03423a0403d805720aa3b6c1cc823a8077009c0088443026e1bb46a582af1ae63ecc01681cd1c1e0d641ed8b1f00ca182401d81f10c520e742128fa6807700ec5304065804e00440278207187a30fc06e807501e62a8c52690090f1a40fa01dc4fb03f2000452e912f137d00be01382af1f6600b40178faf17422702017c0271ae63ecc21c84ab09822caa016c027021600bc01d8cff005a3ebc0328fb308e201ac7ab934b0922087c09b8d7309562caa10fc027005e01940358f5726623f0411f8605005a00ec9a584911f7233fc7d78fb308e21aa40868db1287e13341ea8ad71ae60b449118f2280d70194017934b05c209ca032c02f00ca00ec035814480fb009c12b82511f722db473b406b804e00ec67f802d1f5e3ecc238802f00ca36c403582850d9e1b342488fc109d21334596402d804e00ec67f802f02161aa4086822f046e3ee410f93e1136a04dc73b8db11f6600b412a862100aa11d403e87c91132196c31b8ce1047d087e11b802f043e09ce99886d4843f00ec11b822f005e042c086805300d601a40138cff1f723d5c12b8c3f1f6609cc73b82a9043e07da139d04923be075471e4237804e00bc61e8c3f0556121c2408237135e2b0a11bc2850d9e00ec70b802e845f009c01d802f045e3ee414b8aaf028108be0138653005e08bc6d8930b0daa4f8459a8c09055d08be013803b19fe3ecc23a8d73005200bc354810d01c601540a093e1166a39dc15782550c4236bc03e8fc10f9218e4ad7403b804e00bc08586a9021a017c01d813b27c204e44d9934b047e4d3c8518d731b623f047dc8fb30bfa13345c682af062609cc85e83d51f5e22dc22a403b807600bc02f934b0da900ee4d9802f804e042c354810d1db600bc67f803b1f5e4b447dc82371eae08bc09a82fb1b6108be013810b1db600bc67f803b1f5e4b4411b86d51f723d5c12689db0c76010c354810d2c6635648249055166a477c0488087177636c498880ad12c62834b23822e846f009c0858edb005e33fc01d8faf25a23ee409d93e102722cd46d88fb31cee0abc1248b93050a1b347e084e7099a0b5c538403b804e3b6c0178cff0d5208a47dc823702764f8409c8d731b623ecc255846f260e00ec0e68e770577259c7074237804e3ee40178cff02163d5c12682371b6204d46b98fb309562a0a11bc61f0d5208da14bc027050100be013802f0496093c7ab8fb905031b3c008402f804e00bc140846d052e3ebc1558fb908ea3eca155c027021641248e882850d9e58ca14bc02708e23eca017c027005e00b40158faf1cee23dc7074281804e015c354810d00fa1f2444c82291f723844b1187971f5e39dc30e905506ce3f0a114c0270e620042085c027021639dc1148cff052e3d5c128828114710a5e0138281045233fc0858e7700221b3c7dc825514710a06013810b1cee08a467f8011050258cc3678fb904aa2d4a140c027021608a40088281004e08a467f810b1cee3ecc00886cd026e1b3c7e0944b1b623ee42668255153200044f94281804e2ba415482810a6908a6013810b15d208a414b813b138e) (q (ReplayFast.packedGroup 6 0x2a2a018c027005a0a847ab829d1e460ae47d98131007100ae0148007130100a60138007005600c417f80291b6200b414a8f2305a200dc6b98111131900c6013802b005a016401882951e4500c6013802d005600a46d8803100b233fc6b9810f00aa01d4a114031800e1962015c027005236c401680071eae00c40318cff00aa046412b807d11f23ee414e8d270c5a4e04791834f1c1e080c05190931f0600ac0324063804e00b401880471eae00a46d882070d06001c7d98df1131d00c601380291b623d5c6b98113058a00e2014c027006233fc01482b51ead00a6013802d006233fc031800700522abc76d82ff052a3c8c16580271ae6001c11c898c8053009c0188cff005a018c6b98029000e3ee41278edb098e4184b1781a11e4617f47d38f8307a64bfc1018675013e4e04167898b04d224ac707807100cb5aa440a4063804e001c03186591ead018e013825704963ee476d8395268500c6013802d006200dc7ab80a5040e01fc0318fb9018600ea031c027000e01049ba818d00b602542c68c3d187e093476d962f24fa496c4d7845f020500ee013802d000e01049ba820700fe063402d80950b1a1a0c61e8c3f0c5a4d0c242848b249205b42ba9293126225940aa94890dc6186201bc073054100c6013802d000e30f461f8037004e35cc016803b000e0bfc14a8f23013e3ecc76d8265102e1f4401395411c1e00c4095933a8077009c003804126ea016c04a858d187a30fc7ab8d5912c606344828edb049a22fc7dc4037a0c2145c5b9402d804e00b473b8683000e3ecc01d8cff00b60194035954100c60bfc7078fb9201200dc310863922e6200444c865b08da11bc04a80431f5d01ae0138683005a00ec67f80651eae009c7d9800702662602032c0271cee01947ab8253048a0aca032c0271cee001c61e8c3f2a82018c7dc82491db608248308b732146193c1c68387135e2a140d882af013231940ff94f280c7009c0038281060900ee0138e7700ca00ec0138fb30d063ee4804862124d100ee013806500c63d5c0168e77155e3b6c123803b00d63c8a01dc027048e2c643fd803b260901ae0138fb3000e0a646b9812713010196013806300b23d5a031c0271f6604c401fc00713d100e6003898c805b009c73b8db1005a00e47ab82c5007e33fc1288fb3099a1ad403182f7105a20a43fe88970bea4c12031c0271eae3ecc6d884cd02321a0c003898528960b7a01fc027005a00e41548f571b621a0c0038fb30242133462f80a9000e494a01cc0271f66009c02c8db1005a0a6479190931032215c1688675007e33fc266900f1f7200e4354868d269a18f476d4039804e00b402c82991e4636c4849881910ae403c7dc80391649016600382fe807f009c0168db1000e0bfc01382991e46028c1689093102e1f547d984cd28f500ee312872d1f8500b60138e772c6600b4157402f88da0ee2016c027041636c46b986831f660454266802d19fe08a47dc900907aa3ebc0138043000e30f461f95ad1be226141248edb120a1224999402d804e36c47d984cd1ae6045404e8683005a3ee401d862b005e11b414b91151db6091c02c403b804e36c46b98fb3022a001c7d784c12aea12ac80e89aa805f009c7d98c3d187e18ac01782471db60a5c00c402f804e36c42668683000e260a016c6210c721ab412a84751165001e003802f007604fa003c0271f6600fc01d8007055e00bc6d88d73013a00b408680631db601647e08065215201ac0084065804e00ec00382af021a00bc6d88d73013a00fc7d980631db601647e082291f7218ec73b802d00ca1a8c0358fc50d6e2a2a035c027007e00bc6d8878f1f4e0b4c53740658c92181c2fe8621041600cc51f84e5044a12748b98b251002226454185030cb9018e0138fb3007e08a40178db1005a26cc9a98fc12012193c26684e9153500fe01382291f72001c73b802f1b6200b412a824919fe3b6c4d99353269e3ecc8048fc10c9e0e341c884cd09d23e9c0f481d914d100e6358807a800f009c0168c3d187e001c08d8038800f009c01f8e0f1f724e04013802f1b62018c67f8007007635cc3198faf08e653343e1885d2b523eca031c02700c600e202cc05905ae2012031c02700ca3ecc01d8d73005e36c408684c700d626cc7918fb91f82402403184cd166a0f547d7403f804e001c01d8d73039a27c201ccedb004e001c032802f1b6200b41808a6f052a4e22003c027005e36c401d8d73013a00b4086800719fe3ecc0628f23007200fc7078031039a03043e588110fa6424c7e089b31db6016416480f1140613ec566403f807e042e3169380807f009c01c80c51e46001c67f8fb3005e36c40168fb900c63f049c08365035a18cc4b6803f13ee2ac201cc027000e33fc7d9803b1ae600bc01c8db0818b009c032800719fe3ecc01d8d73005e36c414a803996ea2cd47dc8faf260e073415d4007804e00bc6d8803b1ae602740328055005200e47dc862d000e3c8c14a84c72a8a2cd45f8939d1db63f047d7800b0096080431e84311c1e371c1a78fc31f06188c0a486df112a1ee43398833062a09da003c02700723ee4316803b1ae600a40178db100aa0274086806b1db60b249c08e0f018a149c3968fc30a523ebc82a91df069e12a47c18149166a080c00340c5804e00e47dc80c50e5a009c0358edb0c5a) (ReplayFast.packedGroup 6 0x42257c8f5094f2714349868f0de5064e0c9818d0651127e50b80011679043e0878006890f1ebc4e444858e3a1e72225c281077e13341e243dd826e0a441ab820b015202e472c4291864a0e64ac3880c839302e430440a181420a42092c1cf0895028609285db0f3e0f7405041258142121409282910142287459e8b570f3e0c945a381c92b0e2c841f1841115f5072633b8407143a29840db8acd2386062cb998608824b028424280a1039219dc2038a1f142e141c4fd84870d060a443cf8a19093e561c092449f93ca03bc9cb887d0c12209c1ce8a0b2e7627c20e4c1f105221e7c2088001014207245274487852202843a2879f23c5121623e82910f3e12068f282f78d321a6c17b444b83a234b2148c2912a3d07260e483d70895096661886088393112c240879f164a11f433b84070392285c12c860913ca0e7451c821523ca1bdc3778a3f13f60a2c50c80ef0e8509663cf844b0cee17c42108125824a08520e4c677080e1c44192879f07c600040e781d103e20724304897f14b6172c2c78a39116a08cc175825906f6210442286611016491c374833f2d6d096628e8331066a491c442888b101621bc12c86530cae29648fe93cf29862972240d4c1099d112e192844b065e1e7c240958714ca07c43834481842e0c92226cb8f01850a461928291073e38942268b5907e22872226c2910d8e0e7c712832508970fc438344418fba134a148c2910f3e5afa21fc95b04a20b7a21ac18f18b510ce7bc84b7000d083e59a89671b8e0ec2013c027041d10c6013871882a7009c0a9442f804e39e2215c027098910960138b6e883f009c3084411804e3152207c02713b5103601389a88813009c73a4405804e32ca200c02714910ffe0138e028213009c08443fd804e50021fdc02714590fd6013895882fb009c0be43e5804e28d21efc02714210f76013935687b7009c72643d9804e156a1ebc0270ea50f56013874c87a7009c7044283804e0a0a1e5c0271bf90f2601388ce878f009c6bb43c5804e393a1e1c0271b850f0601389e6877f009c73643bb804e38521dbc02715dd0ece0138d608763009c2c143af804e247a1d5c0271bb50ea601386f4855b009c1564399804e391a1cbc02727a90e560138ae88727009c4d64391804e270a1c5c02713b90df6013872e86f3009c4d34377804e257a1aec02712e50d66013893c86af009c49d4353804e24e21a6c0270ec50d2e01388a8868b009c2ce4339804e178219bc0270fad06f601381bc865b009c219425b804e096a192c02706990c560138926861f009c8ae430d804e349a17dc0271a350be6013958e85ef009c56942f1804e12fa16bc02720150b5601383b2859f009c6ac42cb804e3c52164c0272a350b1e0138c4e858b009c8d242c3804e306a15fc0271e5d0af60138a8e8577009ca8042b9804e2e6215ac02720310ace0139632855f009ca3a42ab804e4332154c02728490a5e0139402851b009c9c14281804e367213bc02718a109ce013934884d3009c5f54265804e2e9a131c0271c3d0986013927e84af009c8804251804e432a126c0272269092e013887a848b009c66a423f804e2f4211cc027187508de0138ed8845f009c76f422b804e1dd2114c0271da508960138f50843f009c3bc4215804e1dca101c0270eed08060138fc683ff009c6d941f7804e3b720f2c0271cf907360138c128363009c70941af804e0f5a0d1c02719f906860138f548307009c7de4181804e3ae20b6c0271ca505a60138f5282cf009c76b4165804e3b1a0adc02707b505260138fb68267009c7df4121804e3b8208dc0271a0904660138db4822b009c7ad4113851a001a088c65519d1043e7b6828d1af9040e013822b1f89025659880011429018e0008b46801f009c007849d05520abc07e86fb22ba02544c4954f0ae24b12007c0270bb603f437d877922ba0aa4157810300c639b44b2804913120bfc06681372a9e556c55189c1290e003a081c0271b4e03f6013806301461e7c866854881e3162c333907a818b1274a3340c1804e098473a40a38182028a061c027055d030603180c10e960f9c00340c1804e176c75d40a3804e24ec031409f804e0aa204ac02705520bfc0314071804e0bfc1544063804e027c8ae807100c60abc06b80cf01aa28d41068094813f1ca40138c4f00e20abc06b80cf01aa11f404ac97f1546079203fcacd000227ea03eca5507c62792038c02700e20abc06a80270bb6402c8bc89bc80f71b34a90407190421ca45fa406b804e1d2c0e083d880c7009c157806300e2009c23e8b0b01ae060c37c806b27a901d6000887f143501ce4c9895480e30e7c01382af01aa26f2035c7490b5e060c83b8589089a06447328a3280cb281c0008afa80c7009c15780d512fe009c0108015055e0354154948d24da0c140138e4280b3009c39687310ee500fe310824920e900ee974958325a100e69648a24806f009c7db945f1ee100c651b80011a0e2b342048b20805b009c9208e7c80571d4433e402988422bf2008c02701f9001e01f8027005a009c0148fc1000e1b340084007800e0c12014c02b0052009c016c8b11ead00a602c80271f6600a46b9812b005500a60138fb3005200b4150829d1eae3c8c35a80311b6204844094031804e00b41508f57053a3ecc35a80290d0600c467f803b0daa))))) (q (q (q (ReplayFast.packedGroup 6 0xf8450e8a19055e285c2778379299239aa1b0c36107f30e741e7436180e60f54263807f01d2043456583830d16341c20b835506c2558c39c882504961ef424f8925244d0d2624f84d501290ae63ad92fa84fb26241aa89e512fe18240f3812904fa0ae48a6427d9bd60fe41aa897f03ce1e7c530860902ea0d2404a865f113a433c533839d14a60dfc13e43f99bd6079c592835507f20bac13e43f986aa25fc3048a610ba61e7ca3e8095225e297445a830785d61a2449f830707f10d260f3839d0f3e0d2450e8a2313ca282c89784c7230a27ea1a4c39d0f3e0d245888a61073e0ae41b6c49905ba01921a4c1e7073a1e7c0008a6714a644bc52e918504f90ae63d482b906922afc0f387af164a0db415c840b0832105c13e436d86da141c278912f168d102e38681e70692174c1ba87af164a1e7c15c840b09361a143c292d907d5102e1a482b9081629740f88b4688171c340f383490ba61ebc592879f057244bc04a840b14c215fc868868704f9102e3cf895d11690d261ba87af164a1ea415c81e7143a288c0ae870d0692141c3cf929d1296151404a91d3225e286215cc39d1a0e0d541cf82b90f3e1ebc59287a90706102caec8729061d102ea9f878b00fd0e0e511800116b50ae61ce818f03ce163c09482b9012242e446d91d913aa02840dd87e11df50ae650e839d1a0e025403c8a230572028450f894b06931f7c44e42b9943a0254280847d073a063c2c782c5051a286c0dd87e108763bba0f3cb3d093e381a094ce2507060a141f1834916420ae485e91552dc24544a9f807f168e101c071812906aa06ec0f38743163d0ae61428349070612a415c8129812a0e0c712828507c60d24590874b07da07440e784a908fa56345a7906508164f8412d8128881712a43a5958d163e02841b68d7e857338941f18b2107da0ae4048839d0b1a01648638b4707d72c7c45a86890aa90d26712828507c60fb40e783830ba612a423e800103e229543a5834905722c7c050850707d615e45f9889f0cc214bc3748214857302442c693e1178e21a40a285d9275a0ae49194349812a102c05093e1178e176452f834904b62972205c0950e96465c1f5d58d14bd0eb60488094870738946f583f105090dee28680948563124404a42ad91ae10a415642378f3e0b1a115ca130455084eb6b807880a3266402841f5893a055e901809480f30fac00084cf0932171c2ef823703ea341c1aa815704260e8c04a871102ea1eb429880310376062403c81fd134259e426384f505620c9414883a9142e126c1bd8863095a45fc50d86531c690dee41f838306f615341d642b187d602540ab84cf0932171c000890d02ea14c40fa8d0706aa06240fe89a12cf2131c27a845d00f206ec10983a3006215fc158871f113a227c450883f11a6450c1bd847b0612102cb41843b0a52127c3af880d07510fae1aa81f502ae133c10983a3012a170c19281750f5a14c40dd84c4846f09640ab41f5896e055a0d1c6972b41055e03f81f5162e068c0fa84db162e0284267809506aa0c1432b815727ba06ec9a781210e6208da0d1c09506aa195c17584dc82af2c5c1aa865709320a14394873102ae068a0fac095099e126410983eb0746170c0508b170b8e07d41aa44db899e2c5c10983a309b603ec4d082ed09c6170c10b81fd073e14c2271c09501f60d5458b8657060a137614287310341136e07180a1162e02544e084c70d12342443988bb0d8a2d4a267c7a927f6133a26ad065087615a2267c745099e11f48f1868307ae0bdc26a44d780fe1d1485283550e3606ec1758ec489ab131c58b80a1012a0a3424f956109da2d3a267c47d0021084e10984cf141e000459044cfa2b61262263c0631431084e2638b21099e084a269c07706a9133e26384cf22aa0254298961916ae01fc87880e301f62d1c68488772286490c54444cf9642131e00084c7141e025405084210aae2c5c2a785c70d061e0c5a942138842084a263d6190002283a262c07902424d3c08d430b84660d520b2c30b02c912fe34484f50d8a1e0c45d859110e65a7a25bc39b04b112ce07183bd06a911de1f48006812b2cc404a8b7884b71ebc9f0825b22a508e60358dce82eb0e7c12c415796a601e429884b302ae1cc40ba415780f214c40c7832508ea11dc3d68733073a0e7c0d98d0708fa389446e8157143a288c2e3873b0e1a222446f8a1b080e27e20bac32516a6060c11c818f0bd61eb43998723073a0e7c0d9857508fa389446e82410dd6286c204879b02ea05bc2d48b0c8967063c5a98285162e163c1ce86570e6206ec3f08236884b00f402082b2876b07342f5937b037606021a1c72907c906c60d8834308490d6e1ad830c86ef0acc0ef816a86b70cfc19e8e2c861b3a940f283411ba90ae615c969084b31eb49b18945096e12cc388847d04b21cdc4238385074228ec1e6809f06ee0c3212cc7ad050a11f425983b5042e5864304847d09660ed425b87ad26c62bb410b835b2c32389412c872d2d1e1a3c34989450e2217a429d897f147212fc4538d37150e29da25fcb03231e051a1adc3cd06b6027a25bc47d09660ed43d6871115421cdcb4784b72c3212fc1498d9e897f0c946cf8dc7053d12de23e84b3076a1eb412c85e90a760d1c10b896b064a06ec0904259873a0962259c58f0f5a5bec3044011aa92) (q (ReplayFast.packedGroup 6 0x17c450e853104361ba40e7857d0881064e0c993e08333316c47f819b084d0306a9f84348157007c9f080c303b204dc14183bf01560d5c15180c1012a11d41e086cb296a112c5a340c1803e4f840558357055e0a42055c01f27c2030c09b8281077e076414183550d9a1b3ca5a83c508960f040608ac904aa11d416882d9012a392c248838d0632338411d401fa7c2081c191801f008e04dc5cb81b519c2037c139829f000e17f42ff80790156066c53586a714e61e7c3d7827b0b3e0fdc50b401fa7c22cd400f8b4d003a2fc4199401f86ce066409c83390646074c9f08b3528c2025412e801f0462072200fc5eb172630ac610801e84bb1f6c12e834d8f5e583c2ee4199840e4f841b3813f00820664139829f063e57b20ccd3e1040e00240cc433992ce4f820ccc013033202e40f1830f101a001a199c4910392025218fc5710ac22cd45ba848c863b0de41e484cd07b50c660058394862f3d942398f6a862704fc4f442c781520b1a17cc047276e037a163c5f317121ec2161cb631726480a154c5db1712087a09ec3670a31046e1aa8325083e046c1278120823b04f408e89e8853f063c139429b8026029413942258b1a1822030d48d019600f453a8aa3010e01840f19351138106860b481a108de089213ac49108620252139d48d163503d64fd830506020d5450f82e101aa03d404a82730cae028450e86830d1214342bf8a19189245f4510845b25ca22848a1847881eb27ec50f80f50d061a24a208a1881eb0c041828a1d0142287c48682e101ea286413a8161143503d62f48305121a407c22f813901f61c442c5971308a2111c07a818d0c110a3ea208699203e04e422f85e90e22162c86384510c7e1e24b8987270cda186422391f902a203d213ac4fb17e6228c46086c284e7287c04a80a1143a12fc3c18a190b8e31245104271943213ec50e426f8bb60ad2133c4730129096e2c795530ae9093622f8094849742f44bf41578a06055a11fc079164a096403982358cde1eb44e287110b16572425386ff063235b20efca1f27c225e20ecc09f0276030a0eac403021d072621881091cbe05f623784751a1d029e4538354812f0e1c525400b8016352c04b8b35014e1b54076c7310dad029e3f8809e812f2cd400580ed014e012406c817d0d9e002c07680a70092025c2de813b04960d542d885b70b521c8c3998153018210240708e4905260704479839b046905f6076804900160b1c0be835507ba26240ea4193a9921b4439681de82fb029c06c40ed9a96002a04bc00b012e03b4103820b02fa1b3414f82a312a903b60058d4b012e0aa407681930d9a1a5c59a82ff053e04dc151829105022b341fd80ef14c1064e005817d8b7a2ff2076c049012e002c2de85b10b6e16a4a64904101c239242428d910276231c5c28bab1869025e00585bd166a027c04b85bd0b6216dc2d481c4812f1a3c5fe400f85220e4a005c00f166a064c159824b00161b3c36680c306f21eb45c984c306aa175c0e4817d0bfe111418f8b4304ea424404a81e50792139c00980972a7e0e7421683c70a36076407641c986aa46ec18981e482fb2cd422b817d03670a4c003417d873e0d54061820b0d9e1b3417f817d036609c41cd81c9175607920e4c1390391079617c8d1716a106ce13792c306860e6c133417d841609d48488acf25860d0c18b831d17564cf430c400b8326092c59a800f0366082c5c9835503aa0e4c19284c30bae07940be86d116ca36bc005823f088a0e7c6118b50847f0c94406839f08ae12bc1cc8c4328d207b44f7417d864a082c550817c84130fcc6f541e59726130c2eb82ff166a0a3c0f2866913c219bc6498457048e0c4c6a841e585f21b441248daf1aa10756712829304220c940f241b3801e030a0c9c00f0dd905f61cc8989052501c629b870880db162caa8400f8976012425c806d00e2411459a800f1666027a007c5af0b6a04dc599800f077e05f436786cb06ae112c27385f107f505f61df813b05060d5406083c108ea02540ea81530ac21634520415384124dec0cb953080e32cd4024834b00924104038406d82a6031c1ff82ff02a6031c1ff8567097212ec28a954f00d9031e28f80c7208d01b625d90450b56147c29285630aca159c02483ff07b2114409d820b04ea01b456c85ff17561824b0f845682a712e425d85bf152638945ff8355042208fc24383e10556272207fc0ff137a4f8416782b301fe1ebc10a86f70dde251c23e8273053601641d0842b02a61b4c1a68bc709620e241c7824c81ff1ebc10a86f7128e11f407f93e104b60acc9bf822d0d7200342358bd681ff251c4f483550b1e1ebc10a86ef1c4a09cc19c80c30586025403b80ff02fa01641ce8193081a4dec1994193832606ca199c409189632c41998ca482fb0ce406182c301fe0d544a389e9012a01dc3d782150df21bbc71283b92c7605f402c839d06a208ec2048c4b196a0d244bf40ff8f5e085437c894701fe416c3d789471c4a09cc2c787af042a0b1c3908059073a06ac840840d12fe15d40f1970f0da10b0e4f487af05850ce64a387af042a1bdc9bf822d0d72016419c905515590ce63d78215128e1ae41aa89e90df20254823817d17ba01dc68942fd855e27a4161c36112fd0abe15784111c490abe197847d07aa0bf433796e90da20b0c14f83250672) (ReplayFast.packedGroup 6 0x3bea0abcc0b20a1050637d8bee822702a45c481128247371c10f411384061ca410f410392a213ec2788b3c816f285c2848a1c806f05b408185db006e048c0b685a502260b3c2f28143016e2c92089c5db006e055c2ec91df0246044c212816d040e037c0a0809501220c7c14d86088283176c01b846d01fa05aa089c00709220254089905102fa25da091c16d0bb2176c0ab91df006e2dd409180950282044e003811308e206c633d8ce8822735ec0898f6882832dd417c412382ae2dd4316816d0bb2176c8ef803700222db49ce8123059e0504025876905860ec410d416d8bb2176c0ab803713d20b7c17f816d16ea07520b6c9e902da025416f91df05fe26f42c6848d08be083c279416d8a1e141459e4157806e176c2d281570566027c16f8dad028a02dc0b5c01d1649055e01b80110bb616940ab82df07261da40b58d3082af003c592863501fa480c8d39335026e0e4207ec0952832140c59e40b78c6a2d8c07d81571c0100de01b80b7021e02ae08182fe806f17642ed85a901fa0b7c01b82110276553c0b685610ae2123c1a48fd2806f00447f485db01fa0b7c01b813b042100de2ed80fd0bb200dc8fa8731015500de2ed80fd0bb206c401b8209044602a43048b4101be185c024873124bd088e04f91df044a18244b38b6d271908461d9905104ed082645b82de806f03f40d885db002200dc8288358806f004401b41b18bb6176416f813b000e05b424890c31cd602a41128609168245920b6c00723be012454a8e6a81fb03f417f80fd0207003c18040fd9ac600742658b24819737ac51040c18d8a0d52050ce51066a05b203ec57d0fba14b2035c011061a0d6c0d8401d814201f43d780590da601ac00e80ff0df611f417d80a904221a92050c07d0f5e0164369801d01fe01ac37d8209226e100203ec7af003a03fc03586fb1c4a1be40078299054203f40088ecd254a0aec11c897e803b1ebc03586fb002201f400780a1020600741c940a198ba10fc1ab407d802210cc62e812280d71ebc10a401181821e7c065874b2b1a0284155807d00d6003c192821508225ba49b88e25012a082462e83ed0022286c21d8a168413104410a800f05f6003c10a86ef0dee38c449b40cb80fa0284035800f01821e7c10a84110412032c11186a522a5088e060879f082201f403580a1001e085417d82099736317404f407d814201ac00780c10f3e03fc10a841117de0aca035c07d00d6030411b80a11d8609644de839d2bb101f6761806b1c4a27a4192807d16ee0f8cb2a406b8142030410480ff0f3e0aac7668ec3042a11f4108806b12fd084615582150dde1bdc07f826d04d6414414c893715a2494c36c80a6841302840608ec308fa0b143cf8e2513d20c941f6820904a20b7c4fd80bd1436285c17e82e5012a0a3421d82ff1abd08261928ec301821d2c1f341e5952e299a0e9c10d12fd073e2c68094839331845a840ed869e056a060c0a1018209641cd80ed0d5208fc30441b584b208d403c40ed814205d4060c0ed18860e6c9ac80c116b6088c5ac83250eb203b40da967d1e3a1b9c94488492b9906d654980c1064a147c2c38701073643cc5ac937b0eb23c0a076c0c1064a38945ac83f1188503461e988ad0751030606089ef0002310a060c1f11885018601c82b301aa034404f80a9081e4a441cf80ed164a028406086af00c218245518eab04e616a42de808700f20b246bc8f7080c303b4159803901aa4a442078061131103061cf82b300720354948809f0152034420780c08327523430440ed83260e7c159803901aa4a4404f80d1081e03b405480c083270e7c159803901aa4a4404f80a901a2103c36a80c18c122a8c05c94168073027c15980a9081e03041e184251b5a271c6dc8039063224c4755898880730acc06083c3013e02a46dc89c71b5a103c59281930d5e2d9c73880390c11064e05087310865030615980c1013e02a402480df06960c6459281c9036a064a0e4c09f05661fc435741938566030404f80a90092037c1a5831906aa064c34f838a83271cc414384328183064c06080a108661cc4037800700220e2c2488266818301bc003801106ee518406041b581421c9c219419380de001c00881930e5a12420ccc1c112fd064e04a84730e5a0e2a092c1f104f9030604a8473071500467b482891d15003e9f08011001e18243d78007073e0a4a055c491012a3f7ca278fd280234f8406080ab001e09f49f0800f000e00441f689891c49007e0f88b108023007c0078011085a27ec5058415001e18249f080c10156285c486800706aa0b14157839f143602541468e25085e10ec1088e7e8023243400880c1801e0304092418794ca0fcc4f24125800e007c00793e104120d545118a2113ca27ec5058c4306dd03060ba8608803f0e7400f40ab80162594128401f8c12003e9f080ab024a007c9f080ab001e2e4c10585eb026e2e6c05480c1201a32ec0e080b916660e842b391a901a601241a685be824b30245d5900d0336316a00fd3e1003e003c36786cd296a0d540f28139063a131a007c0ab003e4f846488199030e42f409b8c0907260de400385f1001e43cc50e8215024a0fb41b48960830f4f840558c91033207045c9801f0bd603049308cbb07a2061c2b385710b7e13942e081930726003c09f8379064a0aac340821500de))) (q (ReplayFast.packedGroup 6 0x32a037cc6318d639ea02cc6091a0e14c41c0835480a3105c20a8a668063038c074901f098d003605f8001002202f4006838320be239487e8a892b9a0ef429880e32975003600689e905da02fc03c858b0e2200042f586a903760c141da80310b8643c415f90ed16e65c3c5f487910ae900c600887a909ad003605f80790b16000405e800d031e4554048839f0fc22c84a7c81bb00ca0f8c0b2400d817a02fc02880790b16000403985eb0d5227640c4800d0a3e5304544907d03764dec01881610bae20bc2218301024603841784031819600045a386890022127c31a88bd0d862c8445d82cb107e21cc18491110aa20a9a006c0bf000227645a7815f0b9e02f40c48051168e1a2403c800d037600c40378b9500b23794a7b82ca80df162cab7848d00de10e403e403183760004354907d13b22d3c0af80790b161c441208de502fe53dc165803100b230e43d485c3076a08a403d81f680b30044398812100b2170a006c05100f21aa4046800900f203c4121800d000227645a7815f168e01cc0dd80c5009a4f8c025849114fa113438887310f2903162c580111bc237a4081873111c1014603c858b0e220004039801101f6117c875901d016a16940dd8a4b031e31ac02889d9011a26645a7815f218e1cc46f440bf818a07c407e80bd018a10540c581b7017e255459e91c3168e04443d484808223032c304839f15f60fc400340fd817a031405f86a9095203f40b981f112fe18241eb80cb002243cc1f58b47283608ec1cf8afb0dd60fc41178729024103fe66f822881fb0f5c06580ff0e020d1c0f8870108fa1ba42ea8415031606dc0088afb03da214c4ec8b2112fe5c542eb851f2346151c07e40ff882a062c85581f101fa18244aa94630bae05bc42a897e81fb02540db86a9168e27046ab40c1806e0302062c27d14c202fc05e897f07ae0d54175823303f226fc06080d514c2031409f8143269e03fc0e880fc81ff04fc0b3809106f5031648d8a610d522dcc06280fd03a2059c286894f012a0a3c14240fd923600443548d4f1aa614344a7828f012903160c081d11a8d03060c38006817f02f405f8a6704fa0044530905f11d222940fc89bf03f627a42e490e1012a246c35484a9234605cc5f9894f0966407a05fc42d002202f435481b70316105405f8a9720be23a43fb81f112fe076c07180ef168e127480f925d09ce0254062938b1fee19c454490f30cae3b9a05fca970022417c34388e710f223040f88e010c1225fc9cb8b47002202fc04a80fd018102fe897839f025102f6683801f14a502c6027863323be330c09e905480c3323459240178086005c030863323be330c0bb879a80c3010c030902d0c5e442422c40998a3e15b405f818d0162030a030c017008601840bb8453006e024419b89470609018600b8043006e018404c8091066e0244929803701fe0c1204cc099002d018600b80610133165c8cf4061802e06b401b80430036005c29e84590c0238940e3832b06520e143a582bc802f010c01b80bd002e018422c84530c0218bc04c951d02fe076444d81c71c4902664de847d010e009404c82b3026a064a04cc1390325018605e809903b2176400b86f9043e0ad42d7874904f201842c58c228133005c5528839221101862ec851f061e439c8d68780802f02f4021801708aa467c1a9874b008611542ff8c23013209e40ec4017817a010c2448483002e168c2ec8cc307fa1c14549803707361ea4391843700c22a4c2ba8205086e076409c874f14a204440cf40178906122454980bd008600dc00b845907fa17fc382821f056a16d43a2839b0e4615d4102843703b2018413c813900361d3c0cf411182a20dca00bcbb30e961d143a485b902e214e428f848309122a4c05e92d1008600dc00b808703b2082c6fc8a7514661394159800f0d460e6c56788ab0ca1005e3a48043002e2b3c21b4017802e2a9205ec0430c66330c8ef813d0d7900de0558111022e0acc01b8633171900de0558117056604442128037017a5ab410f8631273902f60558117022627a41aa82ef017a358a08bc11101561094089834b029a00dc16b87af015604440898141043e0ad41638117073a0ab40c78c44822f044c4de4111822e1d2c0888113015600dc1ff809f04d2049c33f81990b7d049e08880ab013e09a41ff8117006e1d2c0e24117822202ac003803907cd04460888007022627a405581b1021e049c0988d628223055c05580070222044c4f4812d02ae02ac0038111008e044c4f4811716aa368a0d4ccd908de11d466b41799e6a3cc42388cda828b124404a814502f20c5c672417988de11d46714145892202547b58ce708e23d9a091c58506e1044e09180ab0226027c023814501be08440b580fd266a18d20a6c113015600441ac4113806e044c09141458156051401c8c0b0245051609180d3019a02ac207817917120aa452283ff028a271c0d4800701720f9a0a2c0ab0246034c0668179055229140a680371712080c0a28af103a905e60558037013e05e45ff8965043d053609180d3006e149405580cd05522914134814c83ab1c9c05341a9806e080c0d48e25090e001a0d4c0370156048c0698a45116e0ecc069840f1382001c2a383e6824702ac16781a9006e256c09141a981560aca084c10921860efa0bec39f1c4905b60d482470e62) (q (ReplayFast.packedGroup 6 0x2d1a0dbc1b707de2bda0dbc037169506d62b0857101a106ce31f95e283632b340008a1c8347578c321863f22f906661f98a1c832703ec06d418980ca081404a403b8c1e00ea0c3c6db164906061028d3a82ef1abc1134175817a2c920b9c71d0bd239020b8c49d027105be1028575021a02fa0b6cb25017a05020b3c2591649059650780011581058606a813082bf03840034157806e0354a1e414d81f609ca0a4c0f304e5051e31780dc828705d45924141849a034209fc05901a104f612684e882770144126809482730934272410d821a4fb206cc10d01b1024e0868092820b04340824137821a588209ac10d0609041e08681068267043417f4131828e27a2094c14313d1023604689e880fb01f44f44127875a27a206ac0d513d1034e06989e8824b04dc4f44123827627a207bc0f713d103e607c89e881f703ec4f440f381e627a2066c0cd13d1021604289e8823304e44f4400f801e27a2057c0af04b5045e0b687b480530704014411380220d72088d6750369040e01b818681ff0a5c1be40fd800222d2078c037036503be01b829281c300dc40640dd88da115a04ac495012903462468094818b110c04a40c1888e0252046c08d012902fe2418094817b19bc04a40bb8cca025205ac4490129026e2228094812319ac04a408f8cce0252044c48b0129021e244809480fb021c04a407b8112025203cc08f012901ce2c2809480cb118c04a405988c20252028c58b012900c62c3854a801b2f3c49682551a510006006839d0c1200340189611001a01446f7800100b201f2028c05100022d1c00680fb201a02fc5904059800201941f1832c8063003438a80cb00a200045a38011033600c403282dd00f2108c1a3858b110e49d42d185b303ba01cc00085c3001a1c5402c8b1700a22d1c0cd89e900f60bb42c581cd110d01ce00085c300e501ee008807913761ec40a44073801a1c5402c8b1700a200045a3801103360d5418280fb016a025403c80d10cae1ec434381330cf2080202cc0cb00a200045a38011001a068c0484051801a1324028809b00b2030403981070002107400e839b068901ce0608407017a016404d805113d203a4008800d017600041c1841d0d162c843a08b1d093e01ec03981ff003a170a03dc01104a2170c08c4073813602ec060840700b20e0c02889e900220004006841d16421d0458e849f01d21a2cacd88e710f2567404a88e30cc2066c264807b0d92100474d80730002078c13985bb126255ac21c8b4f1d024e4c4ec40c180a225fc06090210019030602c80510992041c1c1868b000200340cd89e901d20044a9290bd215a16ec590836b020a1d04acd8b1d11c6239c24f866110f2567404a956b018a24c205ec5bd0b721ce42d3805900a227a407480110992003405e84070182041c00083830d164bec58e88e311ce127c33088792b3a0254261956b12ca49b4062cb4f08724e4cb0f89d881830034b3880ba817b0144006952512fd016602c809b801a014404d89e9079e25fc125839f075d026e04d805113d200343a280c1017a42940f78a60817b1ea404dc05112fe0144264800d0bd6066c0008b17217a1a242e180bd0e3a01e42118ebf215a07a42db858b01360412028c0510183000405d405192aa014459286890022132400680bb217a2c8406080cb0b8622f405e8b3d00f2108c75f95711499030600680bb2c2202fe1d1839b075d02f600886a30f62080205dca7f001901460288059896e0032028c051017a172402c809500224b9c44e90cf10e613d400784c90d1652e4268859901760ae205ec00d14fe2d6c008800d017e2cf405e80dd01960b741ca873b1c4a54ec56a88d11b2e2c8205fcb5b00b20254008800d191201f685e8b2080b3016403e40bd806e003c26480d5072a240406e849281770b0416682d31ede3c3c98a8ebc80b30164031c38303c9016603189690eae0044006805901230b7473940598e761a2c008800103e223c448d805923461822031c00d00a2018c2be85792e55018e39d8011001a22347394059893e296a028c383157d00c61cd800c803f13dc7f0400d86aa018c000897f003e0384119800d003e018c00085c901c20044018805902ea10b40288a670e1a46148d98a5b012a5c5c060849701aa03fa031c01f0022003402c8a61018a01640ba800c803f06dc00f8011001a01640f88031082a03bc0c581db0ff223ac031817516b5018e34595d6801b003458f4031801a2c9405e809500c6024402c803103ae02ea018c05901c200c405dc45f2e2e25fa018c05906aa08cc22f80110b1a01cc1c180bf0e1a105c4f482e90062127c05d866f2dce55bc16d8043269e006c2928ecd16021c8c6a940318022510401886830605018e05e8095043a018a070cd0714a5018e0068b4700c603c205ec0bd01c2016400680fd02ea2d5a07ec0bd01c211b4068800d01e32c7c0f88a5d12362532070c46d157e034603c8382817b02f404840c5803a0e7c1b640bd8efa02f40008011018a032c16e8e25073e0162062c00d02d502fe0078aba817b11b405e8a61017e049401b84b4817f294c20b891b0efa10b40068b2504fa25fc24e80d125de061c619830b045102f60068b2500b207c4008877d003a032c16e817c81232d1c0318af280b3004402c8609001a08fc1c14059801a2c9402c807d803a) (ReplayFast.packedGroup 6 0x24cc0e680bb01b9023e1e78059009e031c10380d5011e02cc00782cf04da09ac07680fd02fe016c6fc80bf0112021c07586d50c1210840ca814d17f22c020bfc0d50166003c09840fd81aa023c059800f01fa03b6027863301ba03b40ec80ba81db04c402d8d3a817753449c090e8811f035409480d5001e023c18940b381aa352c04780d500b203b414a8130811f0354027808f016604641678df906364b2416586088167065c05d80d500b22a4c0278633018e081c09392c9010a03740de802502fe175c0598c208177016404780d5032e013c3198207017605fcafa812882ff0edca2e86b28177013c103801300521822047c19701aa2a4c01d8207018e013c02c817f0bae062405d808e832f03546a54189a272127481c88c682ff01640278633040e0374974807d024e231c05d808f02e205e607d8608817703541038119052a2164a2e80b8811f1a8c0bb405980b2035437640598c66081c504817900b22a4c02780c7011e02ec37682a102ee191c0368189012a0e7c049408f809e18cc0478a9102fd023e3198207141205e404741818a2613fc5a3417f8e961d443d885bd0b4e081c0ce95f082f318cc02793db01b905be05480d88203423c080415d856206a40bc40018002077a0aac001160d054e0008b7081eb000407a414b800209c205bc001016d022e000808a827f000414541378002057208dc0010431044e00088c2820f000420d40e780024f12072c001179503460009306818b000407340bd8002104a051c001181d000e00080028143000450c40998002282a041c001143501c600089b880d700044fd405f80022792018c0bd027500be028809480370834105829702ca0b5400d83a7074a3c6a00dc20d04160a5c0b2860b05a900560008015164a181c23e8031098200bc82a80c301e2281c1aa87130036017c03581c70306226c32b80590182014404a807119a61942038c1c7294e04d403e812706c60092035c05f00361c4c1aa801d002a00c4260905501861bb46a58b250c0e18142fe847d297a1c2429985d7089e031412f84c30cae16b4250815300d608140c080250132055413c801128a61ca40ea80611fe901ae00082712d01017e01884c10c0e17f400e80710062130402685fd00da006c017801500021c4c39b801d01ea1ec200dc031098217f423e808f00be006c026806d01ba53a42eb84c30b5a49240cb906c80bf000450380310982415439680458e6201aa018c0f10002005459285fd01aa035c116835505ea00c4022863f0c9624d42898a1c808b000400a8b2502ee023c321851122fa27eca268a188063035409a80158cc6028c71286070bfa0074018805f12420114041870900d60f943668015027e334cb3440158142168c2d080a31c4a01142fe80311242181c00e805f01061c2403586cd07ca1814911800f2baa00dc1df80d719a60d54b3480148143028c71280450bfa00c44908607003a017c041870900d61b341f2800f2baa12f409985b30b5a035c1aa8cd32cd204fc01b8015802a0434b4040158c0e005423481590651020e30385fd003a175c2a04045814600c402f893112ca03442eb84bd0b5a12843029223001e0074022815b042e028413a4045808a181c302847d029e40140418025032e1bc2068c03100be18140519223001e0344050c137014103464988965003a09d410b920f02b5028602c806980a2034202fc031014617f4024805f00d205fc06e81cf00b206b404a40698062028c02f8355001e57540628537006e01dc68981ad0c35017e1aa8049001e575430285fd003a11f402f80c5006e01dc0508d132c8a3994086405fa0aa389430386050bfa11f438480dd00d60f9402c86cd19a62b3c32840318146003caea8e250bfa130482a80e50da21c4c018811306aa206c669865100b2037401b91bb2d0100c607280a3098241540618d4b001e181c30285fd003a006c13c80710bfa013403687131c4a11f401880250a4a053c0a58c2f02de15d420284d300b100c62fe806d0e26181c234865100be334c03482650062037404a401b8982006c250931d2109039605184c120aa0044712801d0d9a039430385fd057601c412b40e58c96028c36684c120aa030c00580111c4a1aa430385fd003a226ca538d1901ca01b42c391bb009a52141ad811a81cb000432486470c0e17f423e9723003a21ac28f844f1602106a051c02f0bfa198c0bb864b2baa13640008177013e1fc406a8355126a287427e8a18805f00bc260401d803a009a050c0010bd6041c0728ba4806f13e40dd402fa0aa0aca013c027005e076c000802706aa281c0088b250bb600dc06a82f503a20e5c1fa896520aa028c14c8f77000e0cfc05041d1804e1ca4017c03708fa094410a87490dda259437c86f71426035c952802f02fe01b4567818d03ad009e0008a07002200dc23e9109004e094410a87490dda259437b91371426033c06b806d159e0aec0e880dd03ad009e0ed8001140e077401b80d508fa1ca4013826f07f20c9a0eec729072e071c82a896483b750f4394807e83b3073c2c480dc826f06b409b41d780b258220eac5bb0b5a16cc1e69453240d074623e8151032e4bd20c1c2450306388c19e8e98839b01e403d802482c342f40b240fd824e058203fc5a50b72087a000c00100fe03f20e2cdbb1b2a095465141bb8a1e)))) (q (q (ReplayFast.packedGroup 6 0x292c006802d02fa06b400c919106b622043909058801704d40074009801e04cc004804700160114158819100f6003c00f847d03a60a7c4e384c08013011c0058045001e00240778bed0341002603480470022002c022800f0012004c0a281a103320fa4287877f03a601041e7889d031e03fc867806b02ae341c1bf8063023a023c1af401397da003a004c0470016003c004801301b21302020c041007a0a92034c01d0195011e00780690a22045c1d9804702de09da034c117001e01a4024816f022e01a400782770302012400780a502e10316580810080d3001c007801d12ca24c40ca8277013e13fc034824d036e031423b8b4a818b0d3c0624195801e0bcc0228145237605bc08b4069808a01a208bc045001e05dc08782cf0a222d8c0b88180808b064408b8355003a032c007872d02ea1cc402280770795045e1aa8011001e0bd4022839d0e6206746378f7118da34540ca9149022d01160d6839f0e5a05f4a778044833b003c28981b0822b0074008800f1ee20454289815a832f17a403c4195801e430c09980b8814b029406c4191879e003a058c3a3016104460888b24806300c459241358d5204d2057c3a3015d002e0058b2482cb084c5924029805205920c4c3a30f01060e1d1833a82ff0e8c0dc411b8d52046a0bcc3a30801057e4a68b2482bb1aa40f5415b8746170a0abcad502c90546354832081470e8c0514149ad9a05920a3c3a3042d04963548d0c8243456c0b2411d857e0592084ca7902c9040e8d88b2481ff4b240b240fd84c2059207cd11d02c903de3548b8e81eb070c0b240f38f5a2c92070c6cd1649037634b8b2481ab07040b240d38da22c92066c1af02c903160ad81648123453c0b240798d521ec2030c41d02c901361d18428803b003c1e7839f003900ee2f48c7480730ba4035402783a6003a00fc079079d00662918525035a0e7c0be839d06521032007c02700c2003c0268019164a0d5432b80f501d60284351801e803300e4260862b00c2003c01395e3002a2a4c01d8061001e009c01c8301017206cc00c804d809a018400780270072130431581a2809b00e4260849d01ee01840078b25004e00e40268043010a0d5469d865709be051c0d6818302f9021659a8000809b00e418980fb004e29b426f85c101220374026808522fa458c3044085807229b42e0801100c2003c59282e1004e1a0c0428354812300e4189801100c2003c59282e1004e17f4319835520c25a0449180858f0606c203fc05b01e6496c012406180720214049402780720244049800f00fe04640b8802701ea1a8a016c02d0241009e03f8011023205c40078b2501ea0184013814b1fd502e600084c080ff02e40fa809106aa003c00880c50562000403f80f500c23a8c69182551fe901fe00780f5004f1ec40ab80270df601fa062c091017207d401c84c10002026c00cc73100220d5400780f500c2320c64080191d463c241238d2281730d540078b2500d603d4351806302e2127407d80e302ae547c1de8609073a0262048c085001e0c02042c0390982013e59a82b28073021405c804f018a03540488b970071031605c80d5164a132c7b680d50172013c59284cb08fa033406980fd02962d940b880f91e2203c407d802501c20312027c0b9010a03540278b6d0765013e05c808501aa013c06d8b750071013e06a80cd01a6057c078847d009e03ec07c802501c34b2430440b9810a035406680d3001e0494592800702be11f405c810301c2052c0b8850d0361038603580e12896028407587e681c32d94084408581aa021418080d5010a2c9407f806b05ce0d5432b8f72810b033406a800f0016038408e89c701aa002c06680d301090476003814504fe0572070cb650da902160078355010a0514171806a810b001c07080ef08fa02e430480851bad03fe06a80ff00160ac40da89c7024e18240038cbb01c103fe08d80d506022c9406680d302ee001c7b98f6d00722d9407086b7172e0d647fb896d13a203fc07c817081fb06c428681f50295024e04984c0807300e407840f788ce03e4272409380020aca044ce931df609247f1405d80ba063c049403b8c5600ec04492d1002a578a010c1ab00ba0e840d3819f00420544379837281db437462040eb80d61a2405040c7813e0f3413140bd935e4dea05dc1f300bd02c605e805e80e702b402cc05b0209013e0d884f50141000682a839f00b20d5403880010c1202c48ef8633009e5a5403980c700d6004406583551526081c1cd8d07027e4dec1c080630222046c7604001836201c42c081e70162032c319804f2d2a0b841e7800100d624fc1838683014205e409e40b387760592047c42102c901b60078b2480b30e7c3048059052a023c06a804f040e01b455181bf01e65172036c08f01aa02ec103804f01662a4c0278633018e081c9c08e2f00da560c012857501ba019205dc04f040e15cc05980bb01ee38ea05dc207009e15cc0598d4b1d5502ce009814880b30e7c304808f01aa01640278207016604a40798aa3018e2a4c06a804f0c6601b405d8207029238ea05dc20501ee0472059c60901aa15cc3888715059e265c8c8836301ee258a047c39f079d016605d829500b20d3c1dd4059811e4b2402c8a93018e45a405940bb811e4b2405980cf04d60b3a059c633009e076410380250322) (q (ReplayFast.packedGroup 6 0x166c780391b7d000e01986210062005414c8295005208840aa87ff100200143e8889916fa000c017804f194226cc01f8d98809f194c08c930b03920d52014c0291fb23614047812b0c42013c0a981551b7a001408c8b7d1a39013e003833d067e389c01c8ff8806302ac018404588ea0ac2018c015005a3da40278049015200c200ac02d0ca610e423782b1002a011403c8b631b4603440348d62808b02ac00ac653087211bc158861f005200540228299052a36146a180a5936635441248354808b187c23780150ca610e4158802d1ac6029408f80451b450296016861f08de00546b1829d1cb601e43298439056200d603e835526621aaa00ac12b095600d421e90430005002e00a800a8147065c005409b81d6002a004c0092641024e09a800a802f002400b4091860e002a047c5530015023608d800a8113052c005407f82ba002a03dc93f001501e6476800a80ef002459e4073877a002a037d47d001501b60a8800a80d300246d6406792ba002a030d3ef00150176092800a80b74a6c0054059a72e002a023cc5700150116004929080832a74005403da37e002a01dd0e1001500e6004902c806f1adc00540318012037a017c503001500b635d800a80531ab400540278a0e002a011c50b0015007632b800a80371434005401980f2002a006c5eb031200a2005c00b0019004e1ce80708017002405b800a801b002400c8063002201ac00680a10d1605ac089400d801201ac009801900c6079c00881b1001a252c44e90cf0035003600480110362079c009800b03a6063c1268103001a4a7444e90cf00d60064031801b82d60e74065837f0131003612681b10bce11f42bc8083001a02d474b40198286004e1e7800a801f00240f3400b801200640f38099002206c400780a10016006c031400b8286002a007c009001606c400c809908fa079c009816b02be003c0658063026e14042bf864c8027002c00c818f01f6004c8c8400b8c1200240d880710b020044005847d03ce006403680270046028407d801d002600f40374023929622848a1889d10e6140401191ed01c61a0c06d847f02ed009e03680270012004423e816b022205d40898683044d009e005847d01f6007409c948d007a01f40d2400b8012002c00c809903ce01b40d88131025205ac065816700c61c3401380a101f6041c01685010d7d009e00480630362004404c81e700374614035400b80da006c00481b103ce04c4094810f0016140407d802c80370024013802f03620044050962b08fa079c03681310252038c011802d00fe078400d402f80da04a407d8988805b049c304402780da0aca011c0c92061007e05d81b0803329fc00481e708fa06c400c801100da066c08880630036252c44e90cf003e028407d801d014604a4a46959b007a1e6200fc00903ce3224035401d80da064a00dc00908fa0444031801102d60074018801a803b0024031801108fa01f4046814d00370284089868b00d500660b08a7e80170024005401381f60592007c12700610036028816c8017079c27780a08013009c0c88009001a002c04983550026038405c8d4b00220114007955b261602240958daa8027004c007835503a60f3c00c80771a2646ec086935b031e002400580b90186352c00d800e8033003c00981d3001201141e7818f0bd6002c1aa80b90186352c0fa81cf0032025400dc07303c50066004800b01721304022856f0ac602fca9896808027003c0e9800b1a9613040078013289600dc0608019159a006c02e81e28037003ca258b4701d2002400583550172011400e831502b605245ad868b0389006627e80a08027003c009801b03e9004e004800b0172030c0568045001e00dc039810500ce00ba006c00f026a0024049800b80120064007800d006e007c067800b081e035c1e7805900f607340c6827303a50036022800b0026061c00680dd001e1c8c39983550bce00e41e781d3183a063c1ce857509c2464200fc04500160024009800d003e000425c809f014e008c06e81ca8047002c004801f0002003404f8045014e05e4325931707be12e425d8019081e003c01b809b021203540e9401f8032011400782b10037143c0d84019808a002c004800d001e074c00c801b003e0004689812d0289007e0bc80a700c2292a00dc0450016004c0c3800d0032003c1e7801b07be031c0d68342803700240008019001e074c00980450016061c1e780cf01ae103c551800d0f1e006c030858f2322220402d810d0281006e1ce896e8033003c0e983cf0012033c06b800b081e2a8c0488009001600340bc80011262434a009c01d001e004c00c80790036074c1e7858f0046063c0058f5d183200ec016820b0012003432480d7003e03da016c1692886047200fc4e118c5006e00e801900f21c440cb8009019e035c022800f0a22144c0c0824d02e2014409d89550a42031200cc0130016002400880cf01ae009c00d8aa30032045404840198046003a009c027001e008c00940158f1e01e2009c00b003a004400980791ef1004e006800b0f1e0454047400d801601140bb400b801e0f3c004800b06aa0a84022800f001a03841ce839f002a08f400994272d0206c428784fd00620282009c00b073a0034079800f2976074a006c00900160a8402280d3004e063c2f58355002201140a1858f073a) (ReplayFast.packedGroup 5 0x4463e8a9300020d541cd8081027e3c12002cffd067e0d04750810b1c55000600280030002002c0038085079e3a447f3833f02f900060028085000600441aa802300123fccad5801d002a3fa404a80010246030a004c0cb002200140518019002e0b8439183550046002400781b100d617440488e911fbe319c03780a10492093405e8ef480130224004824d0276010c08c812300fa04e409e80c30b4a16cc2dd84a509461a6c105800d0aea05cc010401786aa003c0d880271eda3a441298fde802b004404f80011fd100161aa80170022000c011801506ca29ec0418005262500567128017000e000c00a8ff1066a0d047cc8e21029e012c9c0817b0c020e741a840158006032c0088023001e001c0788e25002e007400d80830a3e1f6c87181b1270216843008015052a023403590891eee02447608335014204fc7a4824d02b1006e00e8e250a4e1bac63c8c7b0036347c12790891e05006e71292cb1c52058c093800b1fcd005e065800700060d5400b8527003638943758e9f1fe2095419e8d1f259638a200dc39f00e2006c0fe81b080470144399801d1fe5006e0d880cb00220e7c03880170afa0d5400d80a106aa003c2e881f300be03ec046806f00f61a0c09e401b801e032c048806a802f020c00180cb001e161c87185a10362009c28f83550ba2004400b82e100de003c03580910282028200bc355211224d200ac32f0006051c04185870fb6438c07e80b3070a0d42005c023001d001600780270361000e39480cb001e01040d84001805a000c0028ce9025e00b4001800519d200547b4803100020acc02480a91cb601e401b8f790ca6082c5be80a700a60154036916b004a368c0bc802b0f1e0e1c07a80cc800b0014004c01b005e01da002c031000600b400a8f6900020acc03c8049000a00d472d400581520022001c093002a00c414c82950052000c6bd8e8b0c42001408c89b31b6e3bc404e82490115001632980451a1d000e018801505320a5401480031a8600146498b7d00a6015c9988d50800b00c414a82990006350c00a80a50051000e018801505320a54014805d000e000c04e80050c42039c0458153003a092419f8331001626cc05f808717f63c0c0768ece8017345c04b8cf0800b000c018801505320a54014803704163a8400580050e523a7a005c0431366005c71f800b01c63a0c52382d3056d001600a803105320a5401480070ca632e423a80e50f9e20c43e294cd16a2025c03f8a4b1cd23a0c1ba83a50621000e018801505320a5401486530006364c08c930b16a20d52001c031002a0a6414a8029000e000c19e833f000a04649858d1706a9))) (q (ReplayFast.packedGroup 4 0xc004800500c615c4232847d03d2078c2d485bd000e1a643c7822b000100260078571000a018c07c800b08b606c401380a10012126c8ac400b801e06c40138011000a018c43a887311a622745f9805b01061604a60807101960e7c0a38f7c8013003c050845b0ae206c4013801108fa078c2d4809b222206144398065113a09cc5f9805b0106160498f8070800f47940004003801e017c002806308fa00440d880270006032ca6087a923ca020c0358bf3113a21cc02c82f70141001600785e30efa0014003874100e200440d885c5004e002c0508009049a003402f80b102fe0e7404c804d0e1a45ec0c58c4d11c64e9c809400d801e001c0d8800b0142002412685e7004e1714008800108fa0014038877d031e003404c81830e1a49942bc80830bb21be49788e0d016a0eaa006c00500e2063c035800f000e06c400580a1001209342f38027002200f447488a50e2a38345f980828013003c00380110362171401d889d219e45ec00480988017003c2e2849b008d001e003805f00d60044004809900ce0d52004c0050025001e06a806b000a01c4008955b02c2038c683807306a9001600f800f002206c40138581253a2274867806b03620044030803d02c2341a001c7570003000c00880010012389400380050e620002004c0010e62) (q (ReplayFast.packedGroup 1 0x1ea4a608ab305ae104410a85a31c4a1ba4057816300e9001e001800500c615bc004800709c2002c3a28000801700140318795000200143d48062800f) (ReplayFast.packedGroup 0 0x800703620044001800f004e001403187110242)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37872 : (runProg 6 (evenMask 217) (s37872,get4 s37872 0) p37872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 29] [40] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 54] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6347 := (m.poolC false [17, 63] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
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
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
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
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h54 h78 h84 h87 h92 h96 h104 h112 h118 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37872 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5110 u78 78) u87 87) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1568 u78 78) u96 96),Z6396,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u113 Z2508 113),Z7239,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z166,Z3691,Z166,Z166⟩,⟨Z1098,(R (R (R Z5373 u32 32) u84 84) u96 96),Z1098,Z1098⟩,⟨Z1866,Z6706,Z1866,Z1866⟩,⟨(R Z2731 u118 118),Z7463,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4082 u32 32) u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R Z5616 u32 32) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,⟨Z2060,Z6853,Z2060,Z2060⟩,⟨(R u124 Z2988 124),Z7560,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z509,(R (R (R Z4789 u32 32) u84 84) u96 96),Z509,Z509⟩,⟨(R Z1384 u28 28),(R (R Z6014 u54 54) u118 118),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2249 43),(R (R Z7027 u54 54) u118 118),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3234,Z7700,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3539,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,(R (R (R Z5155 u32 32) u78 78) u96 96),Z908,Z908⟩,⟨Z1614,Z6484,Z1614,Z1614⟩,⟨(R u49 Z2526 49),(R (R Z7283 u54 54) u118 118),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3760,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1133,(R (R Z5444 u32 32) u96 96),Z1133,Z1133⟩,⟨(R u109 Z1925 109),(R (R Z6744 u54 54) u118 118),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2836 u87 87),(R (R Z7485 u54 54) u118 118),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z363,(R (R (R Z4276 u32 32) u84 84) u96 96),Z363,Z363⟩,⟨Z1293,(R (R (R Z5712 u32 32) u96 96) u112 112),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6880 u54 54) u118 118),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7600,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z565,(R (R (R Z4863 u32 32) u96 96) u112 112),Z565,Z565⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),Z6136,(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u109 Z2313 109),Z7109,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3266,Z7731,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z986 u84 84),(R (R Z5212 u32 32) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1756,Z6592,Z1756,Z1756⟩,⟨(R u113 Z2603 113),Z7408,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z268,Z3829,Z268,Z268⟩,⟨Z1156,(R (R (R Z5532 u32 32) u87 87) u96 96),Z1156,Z1156⟩,⟨(R (R Z1992 u104 104) u118 118),Z6793,(R (R Z1992 u104 104) u118 118),(R (R Z1992 u104 104) u118 118)⟩,⟨(R Z2863 u54 54),(R (R Z7508 u54 54) u118 118),(R Z2863 u54 54),(R Z2863 u54 54)⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z4516 u32 32) u96 96),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1326,(R (R Z5766 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2206,(R Z6940 u104 104),Z2206,Z2206⟩,⟨(R u45 Z3121 45),(R (R Z7629 u54 54) u118 118),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4942 u32 32) u84 84) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1494,Z6224,Z1494,Z1494⟩,⟨Z2329,(R (R Z7169 u54 54) u118 118),Z2329,Z2329⟩,⟨Z3351,(R (R Z7791 u54 54) u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1057,(R (R (R Z5272 u32 32) u96 96) u112 112),Z1057,Z1057⟩,⟨(R u107 Z1818 107),(R (R Z6638 u54 54) u118 118),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2654 u60 60),Z7435,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z299 u78 78),Z3881,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1201,(R Z5570 u87 87),Z1201,Z1201⟩,⟨Z2041,Z6821,Z2041,Z2041⟩,⟨(R u113 Z2928 113),Z7538,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z474,(R (R Z4584 u32 32) u96 96),Z474,Z474⟩,⟨(R u92 Z1345 92),(R (R Z5788 u32 32) u96 96),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u107 Z2230 107),(R Z6976 u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3182 u54 54),Z7665,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z767,(R (R Z5057 u78 78) u84 84),Z767,Z767⟩,⟨Z1524,Z6346,Z1524,Z1524⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7209 u104 104),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3437,(R Z7834 u104 104),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3508,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5122 u78 78) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1583,Z6420,Z1583,Z1583⟩,⟨(R u113 Z2513 113),Z7247,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z176,Z3710,Z176,Z176⟩,⟨Z1106,(R (R (R (R Z5377 u32 32) u84 84) u96 96) u112 112),Z1106,Z1106⟩,⟨Z1878,Z6713,Z1878,Z1878⟩,⟨Z2797,(R Z7468 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R Z351 u87 87),(R Z4148 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1254,(R (R Z5663 u32 32) u96 96),Z1254,Z1254⟩,⟨Z2064,(R (R Z6859 u54 54) u118 118),Z2064,Z2064⟩,⟨Z2997,Z7565,Z2997,Z2997⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4803 u32 32) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1389 92),Z6032,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2272 107),(R (R Z7033 u54 54) u118 118),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3239,Z7704,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z931 u84 84),(R Z5166 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1621 u96 96),Z6499,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2550 113),(R (R Z7288 u54 54) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3764,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1143 u118 118),(R (R Z5466 u32 32) u96 96),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1943,Z6757,Z1943,Z1943⟩,⟨Z2840,Z7490,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z367 16),(R Z4376 u87 87),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1304,(R Z5745 u112 112),Z1304,Z1304⟩,⟨Z2175,Z6892,Z2175,Z2175⟩,⟨(R u124 (R u92 Z3091 92) 124),(R Z7606 u104 104),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R u92 Z594 92),Z4868,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1471,(R (R Z6156 u54 54) u118 118),Z1471,Z1471⟩,⟨(R u109 Z2317 109),(R (R Z7124 u54 54) u118 118),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3291 124),Z7775,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z993,(R Z5229 u87 87),Z993,Z993⟩,⟨Z1771,Z6600,Z1771,Z1771⟩,⟨(R u113 Z2613 113),Z7414,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z273,Z3854,Z273,Z273⟩,⟨Z1160,(R (R (R Z5544 u32 32) u87 87) u96 96),Z1160,Z1160⟩,⟨Z1996,Z6801,Z1996,Z1996⟩,⟨Z2871,Z7514,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4560 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1330 u28 28),(R (R Z5770 u32 32) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2214 43),Z6948,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3139 109),(R (R Z7639 u54 54) u118 118),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u16 Z674 16),(R (R (R Z4969 u32 32) u87 87) u96 96),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1498,Z6302,Z1498,Z1498⟩,⟨(R u45 Z2333 45),Z7193,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3359,Z7796,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3658,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1068,Z5294,Z1068,Z1068⟩,⟨(R u107 Z1830 107),(R (R (R Z6660 u54 54) u104 104) u118 118),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u124 Z2665 124),(R (R Z7440 u54 54) u118 118),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z310,Z3885,Z310,Z310⟩,⟨Z1207,(R Z5582 u87 87),Z1207,Z1207⟩,⟨(R Z2047 u104 104),(R (R Z6825 u54 54) u118 118),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2946,(R (R Z7542 u54 54) u118 118),Z2946,Z2946⟩⟩,⟨⟨Z483,Z4616,Z483,Z483⟩,⟨(R u92 Z1349 92),(R Z5830 u112 112),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2235 107),(R (R Z6988 u54 54) u118 118),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3196,(R (R Z7669 u54 54) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z5068 u78 78) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1528,Z6354,Z1528,Z1528⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7214,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3454,(R (R (R Z7839 u54 54) u104 104) u118 118),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,(R Z5142 u78 78),Z894,Z894⟩,⟨Z1587,Z6448,Z1587,Z1587⟩,⟨(R u113 Z2517 113),Z7263,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z185,Z3716,Z185,Z185⟩,⟨(R Z1119 u54 54),(R Z5382 u84 84),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R Z1886 u104 104),Z6722,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2816,(R (R (R Z7475 u54 54) u104 104) u118 118),Z2816,Z2816⟩⟩,⟨⟨(R u16 Z355 16),(R (R (R Z4152 u32 32) u78 78) u96 96),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1276,(R (R (R Z5667 u32 32) u96 96) u112 112),Z1276,Z1276⟩,⟨Z2068,(R Z6869 u104 104),Z2068,Z2068⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7574 u54 54) u118 118),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4825 u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1394 92),(R (R Z6086 u54 54) u118 118),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2299 45),Z7073,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3252,(R Z7712 u104 104),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3557,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,(R Z5177 u78 78),Z936,Z936⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6530,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),Z7399,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3794,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1147 u118 118),(R (R Z5471 u32 32) u96 96),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1966 u54 54),Z6782,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨Z2848,Z7496,Z2848,Z2848⟩⟩,⟨⟨Z372,(R (R (R Z4384 u32 32) u87 87) u96 96),Z372,Z372⟩,⟨Z1312,(R (R (R Z5756 u32 32) u96 96) u112 112),Z1312,Z1312⟩,⟨Z2180,Z6908,Z2180,Z2180⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7613,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4884 u112 112),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1475,Z6176,Z1475,Z1475⟩,⟨(R u109 Z2321 109),(R (R Z7141 u54 54) u118 118),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7782 u104 104),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨Z87,Z3595,Z87,Z87⟩,⟨Z1001,Z5247,Z1001,Z1001⟩,⟨Z1778,Z6612,Z1778,Z1778⟩,⟨Z2626,Z7423,Z2626,Z2626⟩⟩,⟨⟨Z285,Z3873,Z285,Z285⟩,⟨Z1164,(R (R (R Z5549 u32 32) u87 87) u96 96),Z1164,Z1164⟩,⟨Z2017,Z6806,Z2017,Z2017⟩,⟨(R (R Z2887 u104 104) u118 118),Z7521,(R (R Z2887 u104 104) u118 118),(R (R Z2887 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4568 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1336 92),(R (R Z5775 u32 32) u96 96),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2222 43),(R (R Z6955 u54 54) u118 118),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3147 109),Z7653,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z5012 u32 32) u96 96),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1507,Z6316,Z1507,Z1507⟩,⟨(R u45 Z2337 45),(R (R Z7198 u54 54) u118 118),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3378,Z7817,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z147,Z3677,Z147,Z147⟩,⟨(R Z1089 u87 87),(R (R Z5333 u84 84) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1850,(R (R Z6674 u54 54) u118 118),Z1850,Z1850⟩,⟨(R Z2677 u84 84),Z7454,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z323,Z3984,Z323,Z323⟩,⟨Z1214,(R Z5603 u112 112),Z1214,Z1214⟩,⟨Z2052,(R (R Z6835 u54 54) u118 118),Z2052,Z2052⟩,⟨(R u124 Z2975 124),(R (R Z7548 u54 54) u118 118),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z495,(R (R Z4752 u78 78) u84 84),Z495,Z495⟩,⟨Z1353,Z5972,Z1353,Z1353⟩,⟨(R u107 Z2239 107),Z7004,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3205 u118 118),(R Z7677 u104 104),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u16 Z781 16),(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1538,Z6368,Z1538,Z1538⟩,⟨(R u16 Z2455 16),Z7227,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3460,(R (R Z7844 u54 54) u118 118),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3525,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z901,(R (R (R Z5150 u32 32) u78 78) u96 96),Z901,Z901⟩,⟨Z1591,(R Z6470 u104 104),Z1591,Z1591⟩,⟨(R u113 Z2521 113),Z7271,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3739,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1124,(R (R Z5398 u84 84) u112 112),Z1124,Z1124⟩,⟨Z1890,Z6735,Z1890,Z1890⟩,⟨Z2827,Z7481,Z2827,Z2827⟩⟩,⟨⟨Z359,(R Z4184 u78 78),Z359,Z359⟩,⟨Z1284,(R (R Z5708 u32 32) u96 96),Z1284,Z1284⟩,⟨Z2074,Z6875,Z2074,Z2074⟩,⟨(R u107 Z3041 107),(R (R Z7584 u54 54) u118 118),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4859 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1442 92),Z6116,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u45 Z2309 45),(R (R Z7091 u54 54) u118 118),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3261,(R (R Z7723 u54 54) u118 118),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z960,(R Z5196 u84 84),Z960,Z960⟩,⟨Z1731,(R Z6578 u104 104),Z1731,Z1731⟩,⟨(R u49 Z2576 49),Z7404,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z261,Z3825,Z261,Z261⟩,⟨Z1152,(R Z5521 u87 87),Z1152,Z1152⟩,⟨Z1976,(R (R Z6789 u54 54) u118 118),Z1976,Z1976⟩,⟨Z2858,Z7503,Z2858,Z2858⟩⟩,⟨⟨Z385,(R (R Z4432 u32 32) u96 96),Z385,Z385⟩,⟨Z1316,(R (R Z5761 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2202,Z6932,Z2202,Z2202⟩,⟨Z3105,(R (R Z7623 u54 54) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4911 u32 32) u78 78) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1488,Z6198,Z1488,Z1488⟩,⟨(R u109 Z2325 109),(R Z7160 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3325,(R (R Z7787 u54 54) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1011 u28 28),(R (R Z5268 u32 32) u96 96),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1782,Z6626,Z1782,Z1782⟩,⟨(R Z2650 u60 60),Z7429,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z294 u78 78),Z3877,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1168,(R Z5559 u87 87),Z1168,Z1168⟩,⟨Z2022,(R Z6812 u104 104),Z2022,Z2022⟩,⟨(R Z2891 u104 104),Z7534,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z463,(R (R (R Z4572 u32 32) u96 96) u112 112),Z463,Z463⟩,⟨Z1341,(R (R (R Z5781 u32 32) u96 96) u112 112),Z1341,Z1341⟩,⟨(R u107 Z2226 107),(R (R Z6967 u54 54) u118 118),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3171,Z7657,Z3171,Z3171⟩⟩,⟨⟨(R u16 Z732 16),(R (R (R Z5016 u32 32) u96 96) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1516,(R (R Z6334 u54 54) u118 118),Z1516,Z1516⟩,⟨(R u109 Z2361 109),Z7204,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3412,(R (R Z7827 u54 54) u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z161,Z3684,Z161,Z161⟩,⟨(R Z1094 u87 87),(R (R (R Z5353 u32 32) u84 84) u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1858,(R (R Z6694 u54 54) u118 118),Z1858,Z1858⟩,⟨(R u113 Z2719 113),Z7458,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z333,(R (R Z4011 u32 32) u96 96),Z333,Z333⟩,⟨(R Z1225 u32 32),(R (R Z5611 u32 32) u96 96),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨Z2056,Z6849,Z2056,Z2056⟩,⟨(R u124 Z2984 124),(R Z7555 u104 104),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z505,(R (R (R Z4758 u32 32) u78 78) u96 96),Z505,Z505⟩,⟨Z1377,Z6002,Z1377,Z1377⟩,⟨(R u43 Z2243 43),Z7015,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3209 u118 118),(R (R Z7684 u54 54) u118 118),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u16 Z790 16),(R Z5094 u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1552,Z6384,Z1552,Z1552⟩,⟨(R u49 Z2500 49),Z7233,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3467,(R (R Z7849 u54 54) u118 118),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5111 u78 78) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1569 u78 78) u96 96),Z6398,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u113 Z2509 113),Z7240,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z167,Z3696,Z167,Z167⟩,⟨Z1100,(R (R (R Z5374 u32 32) u84 84) u96 96),Z1100,Z1100⟩,⟨Z1867,Z6708,Z1867,Z1867⟩,⟨Z2787,(R (R Z7464 u54 54) u118 118),Z2787,Z2787⟩⟩,⟨⟨Z348,(R (R Z4084 u32 32) u96 96),Z348,Z348⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z5645 u112 112),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨Z2061,Z6854,Z2061,Z2061⟩,⟨Z2989,(R (R Z7562 u54 54) u118 118),Z2989,Z2989⟩⟩,⟨⟨(R Z510 u78 78),(R Z4790 u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1385 u28 28),(R (R Z6016 u54 54) u118 118),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2251 43),Z7030,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3235,(R (R Z7701 u54 54) u118 118),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,(R (R (R Z5156 u32 32) u78 78) u96 96),Z926,Z926⟩,⟨Z1617,Z6490,Z1617,Z1617⟩,⟨(R u49 Z2530 49),Z7285,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3761,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1135,(R (R Z5454 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u109 Z1930 109),Z6745,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2837 u87 87),Z7487,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4294 u84 84) u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1296,(R (R Z5713 u32 32) u96 96),Z1296,Z1296⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6882,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 (R u92 Z3085 92) 124),(R (R Z7601 u54 54) u118 118),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4864 u32 32) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1466,Z6140,Z1466,Z1466⟩,⟨(R u109 Z2314 109),(R (R Z7114 u54 54) u118 118),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3267,Z7732,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z988 u87 87),(R Z5223 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1768,Z6594,Z1768,Z1768⟩,⟨(R u113 Z2604 113),Z7409,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z269,Z3830,Z269,Z269⟩,⟨Z1157,(R Z5541 u87 87),Z1157,Z1157⟩,⟨(R (R Z1993 u104 104) u118 118),Z6794,(R (R Z1993 u104 104) u118 118),(R (R Z1993 u104 104) u118 118)⟩,⟨(R Z2864 u54 54),Z7509,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z4554 u32 32) u96 96),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1327,(R (R Z5767 u32 32) u96 96),Z1327,Z1327⟩,⟨(R u43 Z2210 43),(R (R Z6942 u54 54) u118 118),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u45 Z3125 45),Z7632,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4947 u84 84) u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1495,Z6230,Z1495,Z1495⟩,⟨(R u45 Z2330 45),Z7188,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3352,(R (R Z7792 u54 54) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3652,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1063,(R (R Z5273 u32 32) u96 96),Z1063,Z1063⟩,⟨(R u107 Z1819 107),Z6650,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2659 124),Z7436,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨Z1202,(R Z5571 u87 87),Z1202,Z1202⟩,⟨(R Z2043 u104 104),Z6822,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u113 Z2934 113),Z7539,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z475,(R (R Z4586 u32 32) u96 96),Z475,Z475⟩,⟨(R u92 Z1346 92),(R Z5818 u112 112),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u107 Z2232 107),(R (R Z6978 u54 54) u118 118),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3184 u54 54),Z7666,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5059 u78 78) u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1525,Z6347,Z1525,Z1525⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7210,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3439,(R Z7836 u104 104),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3512,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5128 u32 32) u78 78) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1584,(R (R Z6434 u54 54) u118 118),Z1584,Z1584⟩,⟨(R u113 Z2514 113),Z7258,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z178,Z3712,Z178,Z178⟩,⟨Z1107,(R (R (R Z5378 u32 32) u84 84) u96 96),Z1107,Z1107⟩,⟨Z1879,Z6716,Z1879,Z1879⟩,⟨Z2807,(R (R Z7470 u54 54) u118 118),Z2807,Z2807⟩⟩,⟨⟨(R Z352 u87 87),(R (R (R Z4149 u32 32) u78 78) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1255,(R (R Z5664 u32 32) u96 96),Z1255,Z1255⟩,⟨Z2065,Z6862,Z2065,Z2065⟩,⟨(R u43 Z3016 43),Z7566,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4815 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1390 92),Z6066,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7035,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3241,(R (R Z7708 u54 54) u118 118),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z932 u84 84),(R Z5168 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1622 u87 87) u96 96),Z6504,(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u113 Z2551 113),(R (R Z7289 u54 54) u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1144 u118 118),(R (R Z5467 u32 32) u96 96),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1956,(R (R Z6760 u54 54) u118 118),Z1956,Z1956⟩,⟨Z2845,Z7492,Z2845,Z2845⟩⟩,⟨⟨(R u16 Z368 16),(R Z4379 u87 87),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1305,(R (R Z5753 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2176,(R (R Z6897 u54 54) u118 118),Z2176,Z2176⟩,⟨(R u124 Z3092 124),(R (R Z7608 u54 54) u118 118),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u92 Z599 92),Z4876,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1472,Z6160,Z1472,Z1472⟩,⟨(R u109 Z2318 109),Z7137,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3292,(R Z7776 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z995,(R Z5233 u87 87),Z995,Z995⟩,⟨Z1772,Z6604,Z1772,Z1772⟩,⟨(R u113 Z2614 113),Z7415,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z276,Z3861,Z276,Z276⟩,⟨Z1161,(R (R (R Z5545 u32 32) u87 87) u96 96),Z1161,Z1161⟩,⟨Z2000,(R (R Z6802 u54 54) u118 118),Z2000,Z2000⟩,⟨Z2873,(R Z7516 u104 104),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4562 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1333 u28 28),(R (R Z5772 u32 32) u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u43 Z2216 43),Z6950,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3141 109),Z7641,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z676,(R (R Z4981 u32 32) u96 96),Z676,Z676⟩,⟨Z1500,Z6304,Z1500,Z1500⟩,⟨(R u45 Z2334 45),Z7194,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3372,Z7811,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3671,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1076,Z5296,Z1076,Z1076⟩,⟨Z1833,(R Z6662 u104 104),Z1833,Z1833⟩,⟨Z2666,Z7442,Z2666,Z2666⟩⟩,⟨⟨Z316,Z3886,Z316,Z316⟩,⟨Z1208,(R Z5586 u87 87),Z1208,Z1208⟩,⟨Z2048,Z6828,Z2048,Z2048⟩,⟨Z2965,Z7544,Z2965,Z2965⟩⟩,⟨⟨Z484,(R Z4676 u112 112),Z484,Z484⟩,⟨Z1350,(R Z5838 u112 112),Z1350,Z1350⟩,⟨(R u107 Z2236 107),Z6991,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3197,(R Z7673 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z776,(R (R (R Z5074 u78 78) u84 84) u87 87),Z776,Z776⟩,⟨Z1529,Z6356,Z1529,Z1529⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7215,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3455,(R Z7841 u104 104),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3519,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z897,(R (R Z5143 u78 78) u112 112),Z897,Z897⟩,⟨Z1588,Z6458,Z1588,Z1588⟩,⟨(R u113 Z2518 113),Z7264,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3722,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1121 u54 54),(R Z5383 u84 84),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1887,(R (R Z6727 u54 54) u118 118),Z1887,Z1887⟩,⟨Z2818,(R Z7478 u104 104),Z2818,Z2818⟩⟩,⟨⟨Z356,(R Z4166 u78 78),Z356,Z356⟩,⟨Z1278,(R (R Z5668 u32 32) u96 96),Z1278,Z1278⟩,⟨Z2069,(R (R (R Z6870 u54 54) u104 104) u118 118),Z2069,Z2069⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7577,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4828 u32 32) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1395 92),Z6092,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2300 45),(R (R Z7078 u54 54) u118 118),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3255,(R (R Z7714 u54 54) u118 118),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3560,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z941,(R (R Z5185 u78 78) u112 112),Z941,Z941⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6532,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),Z7400,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3799,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1149,(R (R Z5472 u32 32) u96 96),Z1149,Z1149⟩,⟨(R Z1967 u54 54),Z6784,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨Z2849,(R (R Z7497 u54 54) u118 118),Z2849,Z2849⟩⟩,⟨⟨(R u16 Z373 16),(R Z4388 u87 87),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1313,(R (R Z5757 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2195,(R Z6911 u104 104),Z2195,Z2195⟩,⟨(R u124 (R u92 Z3097 92) 124),(R (R Z7614 u54 54) u118 118),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4885,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1477,Z6180,Z1477,Z1477⟩,⟨(R u109 Z2322 109),Z7142,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3317,(R (R (R Z7783 u54 54) u104 104) u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3596,Z88,Z88⟩,⟨Z1002,(R (R Z5248 u32 32) u96 96),Z1002,Z1002⟩,⟨Z1779,(R (R Z6616 u54 54) u118 118),Z1779,Z1779⟩,⟨Z2628,Z7425,Z2628,Z2628⟩⟩,⟨⟨Z286,Z3874,Z286,Z286⟩,⟨Z1165,(R (R (R Z5550 u32 32) u87 87) u96 96),Z1165,Z1165⟩,⟨Z2018,Z6809,Z2018,Z2018⟩,⟨(R Z2888 u118 118),Z7531,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4569 u32 32) u96 96) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1337 92),(R (R Z5777 u32 32) u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2223 43),Z6958,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3150 109),(R Z7654 u104 104),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z688,(R (R Z5013 u32 32) u96 96),Z688,Z688⟩,⟨Z1513,Z6318,Z1513,Z1513⟩,⟨(R u45 Z2338 45),Z7200,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3382,(R (R (R Z7819 u54 54) u104 104) u118 118),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z149,Z3680,Z149,Z149⟩,⟨(R Z1090 u87 87),(R (R (R Z5335 u84 84) u87 87) u112 112),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1853,(R (R Z6676 u54 54) u118 118),Z1853,Z1853⟩,⟨Z2681,(R Z7455 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z328,(R Z3986 u84 84),Z328,Z328⟩,⟨Z1217,(R (R Z5608 u32 32) u96 96),Z1217,Z1217⟩,⟨Z2053,Z6837,Z2053,Z2053⟩,⟨(R u124 Z2976 124),(R Z7552 u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z499,(R (R Z4754 u78 78) u87 87),Z499,Z499⟩,⟨Z1358,Z5976,Z1358,Z1358⟩,⟨(R u107 Z2240 107),(R (R Z7005 u54 54) u118 118),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3206 u118 118),(R (R Z7678 u54 54) u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z5081 u78 78) u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1539,Z6372,Z1539,Z1539⟩,⟨Z2456,Z7229,Z2456,Z2456⟩,⟨Z3462,(R (R Z7845 u54 54) u118 118),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3531,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z904,(R (R (R Z5151 u32 32) u78 78) u96 96),Z904,Z904⟩,⟨Z1592,Z6476,Z1592,Z1592⟩,⟨Z2522,(R (R Z7274 u54 54) u118 118),Z2522,Z2522⟩⟩,⟨⟨(R Z193 u84 84),Z3756,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1126,(R Z5399 u84 84),Z1126,Z1126⟩,⟨(R u45 Z1892 45),Z6736,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2830,Z7482,Z2830,Z2830⟩⟩,⟨⟨Z360,(R (R Z4214 u32 32) u96 96),Z360,Z360⟩,⟨Z1286,(R (R Z5709 u32 32) u96 96),Z1286,Z1286⟩,⟨Z2075,Z6877,Z2075,Z2075⟩,⟨(R u107 Z3042 107),Z7587,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4860 u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u124 (R u92 Z1443 92) 124),Z6120,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u45 Z2310 45),Z7098,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3262,Z7726,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z5197 u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1742,Z6582,Z1742,Z1742⟩,⟨(R u49 Z2579 49),(R Z7405 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z262,Z3826,Z262,Z262⟩,⟨Z1153,(R (R (R Z5522 u32 32) u87 87) u96 96),Z1153,Z1153⟩,⟨Z1987,Z6790,Z1987,Z1987⟩,⟨Z2859,Z7505,Z2859,Z2859⟩⟩,⟨⟨Z391,(R (R Z4474 u32 32) u96 96),Z391,Z391⟩,⟨Z1317,(R (R Z5762 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2203,Z6933,Z2203,Z2203⟩,⟨(R u45 Z3108 45),Z7626,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4916 u78 78) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1489,Z6204,Z1489,Z1489⟩,⟨(R u109 Z2326 109),Z7164,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3326,Z7788,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1014 u28 28),(R (R Z5269 u32 32) u96 96),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1784,Z6628,Z1784,Z1784⟩,⟨Z2651,(R (R Z7430 u54 54) u118 118),Z2651,Z2651⟩⟩,⟨⟨(R Z295 u78 78),Z3878,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1170,(R (R Z5561 u87 87) u112 112),Z1170,Z1170⟩,⟨Z2034,Z6813,Z2034,Z2034⟩,⟨(R (R Z2892 u104 104) u118 118),(R (R Z7535 u54 54) u118 118),(R (R Z2892 u104 104) u118 118),(R (R Z2892 u104 104) u118 118)⟩⟩,⟨⟨Z465,(R (R Z4574 u32 32) u96 96),Z465,Z465⟩,⟨Z1342,(R (R (R Z5782 u32 32) u96 96) u112 112),Z1342,Z1342⟩,⟨(R u107 Z2227 107),Z6971,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3179 u54 54),Z7659,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z750,(R (R Z5017 u32 32) u96 96),Z750,Z750⟩,⟨Z1517,(R (R Z6336 u54 54) u118 118),Z1517,Z1517⟩,⟨(R u109 Z2363 109),Z7206,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3418,(R (R Z7828 u54 54) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z163,Z3686,Z163,Z163⟩,⟨Z1095,(R (R Z5358 u84 84) u112 112),Z1095,Z1095⟩,⟨Z1859,(R (R Z6696 u54 54) u118 118),Z1859,Z1859⟩,⟨(R u113 Z2720 113),Z7459,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z335,(R (R Z4012 u32 32) u96 96),Z335,Z335⟩,⟨(R Z1226 u32 32),(R (R (R Z5612 u32 32) u96 96) u112 112),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨Z2057,(R Z6850 u104 104),Z2057,Z2057⟩,⟨(R u124 Z2985 124),(R Z7556 u104 104),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4760 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1381 u28 28),(R Z6006 u104 104),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2244 43),(R (R Z7018 u54 54) u118 118),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3210 u118 118),Z7687,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u16 Z792 16),(R (R (R (R Z5105 u32 32) u78 78) u87 87) u96 96),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1554,(R (R Z6386 u54 54) u118 118),Z1554,Z1554⟩,⟨(R u49 Z2505 49),(R (R Z7234 u54 54) u118 118),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3488,(R (R Z7850 u54 54) u118 118),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5114 u78 78) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1571 u78 78) u96 96),Z6404,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u113 Z2511 113),(R (R Z7244 u54 54) u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z172,Z3707,Z172,Z172⟩,⟨Z1101,(R (R (R Z5375 u32 32) u84 84) u96 96),Z1101,Z1101⟩,⟨Z1873,Z6710,Z1873,Z1873⟩,⟨Z2795,Z7466,Z2795,Z2795⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4126 u78 78) u84 84),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R Z5653 u32 32) u96 96),(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R (R Z1252 u84 84) u87 87) u96 96)⟩,⟨Z2062,Z6855,Z2062,Z2062⟩,⟨Z2990,(R (R Z7563 u54 54) u118 118),Z2990,Z2990⟩⟩,⟨⟨(R Z511 u78 78),(R Z4792 u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1387 92),Z6026,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2270 107),(R (R Z7031 u54 54) u118 118),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3236,Z7702,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z927,(R Z5157 u78 78),Z927,Z927⟩,⟨(R (R Z1619 u87 87) u96 96),Z6497,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u49 Z2531 49),Z7286,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1138,(R (R Z5464 u32 32) u96 96),Z1138,Z1138⟩,⟨(R u109 Z1931 109),Z6749,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2838 u87 87),Z7488,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z365,(R (R Z4330 u32 32) u96 96),Z365,Z365⟩,⟨Z1301,(R (R Z5715 u32 32) u96 96),Z1301,Z1301⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6883,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7602,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4866 u32 32) u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1467,(R Z6148 u104 104),Z1467,Z1467⟩,⟨(R u109 Z2315 109),Z7117,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3272,Z7771,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3577,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z990,(R Z5224 u87 87),Z990,Z990⟩,⟨Z1769,Z6597,Z1769,Z1769⟩,⟨(R u113 Z2605 113),Z7410,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z270,Z3831,Z270,Z270⟩,⟨Z1158,(R (R (R Z5542 u32 32) u87 87) u96 96),Z1158,Z1158⟩,⟨(R Z1994 u118 118),Z6795,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2865,Z7511,Z2865,Z2865⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z4556 u32 32) u96 96),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R Z1328 u28 28),(R (R Z5768 u32 32) u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u43 Z2212 43),Z6945,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3134 109),Z7634,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4956 u32 32) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1496,Z6232,Z1496,Z1496⟩,⟨(R u45 Z2331 45),Z7190,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3353,(R (R Z7793 u54 54) u118 118),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3653,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1065,(R (R Z5275 u32 32) u96 96),Z1065,Z1065⟩,⟨(R u107 Z1827 107),(R Z6654 u104 104),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2660,(R Z7438 u104 104),Z2660,Z2660⟩⟩,⟨⟨Z308,Z3883,Z308,Z308⟩,⟨Z1204,(R (R Z5572 u87 87) u112 112),Z1204,Z1204⟩,⟨(R Z2044 u104 104),(R Z6823 u104 104),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u113 Z2937 113),(R Z7540 u104 104),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z478,(R (R Z4588 u32 32) u96 96),Z478,Z478⟩,⟨(R u92 Z1347 92),Z5819,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2233 107),Z6980,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3188,(R Z7667 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5063 u32 32) u78 78) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1526,Z6348,Z1526,Z1526⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7211 u54 54) u118 118),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3451,(R (R (R Z7837 u54 54) u104 104) u118 118),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3514,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5133 u78 78) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1585,(R (R Z6436 u54 54) u118 118),Z1585,Z1585⟩,⟨(R u113 Z2515 113),Z7260,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z180,Z3713,Z180,Z180⟩,⟨Z1109,(R (R (R Z5380 u32 32) u84 84) u96 96),Z1109,Z1109⟩,⟨(R Z1884 u104 104),Z6719,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2810,Z7473,Z2810,Z2810⟩⟩,⟨⟨Z353,(R (R (R Z4150 u32 32) u78 78) u96 96),Z353,Z353⟩,⟨Z1260,(R (R Z5665 u32 32) u96 96),Z1260,Z1260⟩,⟨Z2066,(R Z6863 u104 104),Z2066,Z2066⟩,⟨(R u43 Z3018 43),Z7569,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4816 u32 32) u87 87) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1391 92),Z6070,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2277 107),Z7036,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3244,Z7710,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z933 u84 84),(R (R Z5173 u78 78) u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R Z6518 u54 54) u118 118),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2552 113),Z7292,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1145 u118 118),(R (R (R Z5468 u32 32) u96 96) u112 112),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R Z1964 u54 54),Z6779,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨Z2846,Z7493,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z370 16),(R (R (R Z4382 u32 32) u87 87) u96 96),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1306,(R (R Z5754 u32 32) u96 96),Z1306,Z1306⟩,⟨Z2177,Z6903,Z2177,Z2177⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7611,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u92 Z605 92),(R Z4878 u112 112),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1473,Z6168,Z1473,Z1473⟩,⟨(R u109 Z2319 109),(R Z7139 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3295 124),Z7777,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z996,(R Z5234 u87 87),Z996,Z996⟩,⟨Z1774,(R Z6605 u104 104),Z1774,Z1774⟩,⟨(R u113 Z2616 113),(R (R Z7419 u54 54) u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z277,Z3866,Z277,Z277⟩,⟨Z1162,(R (R (R (R Z5546 u32 32) u87 87) u96 96) u112 112),Z1162,Z1162⟩,⟨Z2006,Z6803,Z2006,Z2006⟩,⟨Z2875,Z7517,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4564 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1334 92),(R (R Z5773 u32 32) u96 96),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u43 Z2217 43),Z6951,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u109 Z3143 109),Z7642,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4992 u32 32) u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1503,Z6306,Z1503,Z1503⟩,⟨(R u45 Z2335 45),Z7195,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3373,(R (R Z7813 u54 54) u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z139,Z3672,Z139,Z139⟩,⟨Z1077,(R (R (R Z5317 u32 32) u84 84) u96 96),Z1077,Z1077⟩,⟨Z1837,(R Z6670 u104 104),Z1837,Z1837⟩,⟨(R u124 Z2668 124),Z7443,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z319,Z3976,Z319,Z319⟩,⟨Z1211,(R (R Z5588 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2050,Z6830,Z2050,Z2050⟩,⟨Z2971,Z7545,Z2971,Z2971⟩⟩,⟨⟨Z488,(R Z4704 u112 112),Z488,Z488⟩,⟨Z1351,(R Z5843 u112 112),Z1351,Z1351⟩,⟨(R u107 Z2237 107),Z7002,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3200,(R (R (R Z7674 u54 54) u104 104) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z5076 u78 78) u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1536,Z6360,Z1536,Z1536⟩,⟨(R u16 Z2453 16),(R (R Z7223 u54 54) u118 118),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3456,(R Z7842 u104 104),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,(R (R (R Z5148 u32 32) u78 78) u96 96),Z898,Z898⟩,⟨Z1589,Z6460,Z1589,Z1589⟩,⟨(R u113 Z2519 113),Z7267,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3733,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1122,(R Z5384 u84 84),Z1122,Z1122⟩,⟨(R Z1888 u104 104),Z6729,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2819,(R (R Z7479 u54 54) u118 118),Z2819,Z2819⟩⟩,⟨⟨Z357,(R Z4168 u78 78),Z357,Z357⟩,⟨Z1279,(R (R Z5670 u32 32) u96 96),Z1279,Z1279⟩,⟨Z2072,(R Z6873 u104 104),Z2072,Z2072⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7579,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4839 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1403,Z6100,Z1403,Z1403⟩,⟨(R u45 Z2306 45),Z7079,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3258,(R (R (R Z7719 u54 54) u104 104) u118 118),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z953,(R (R Z5186 u78 78) u112 112),Z953,Z953⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6572,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2574 u118 118),Z7402,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z244,Z3800,Z244,Z244⟩,⟨Z1150,(R Z5483 u112 112),Z1150,Z1150⟩,⟨(R Z1968 u54 54),Z6786,(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨Z2850,Z7500,Z2850,Z2850⟩⟩,⟨⟨Z380,(R Z4408 u87 87),Z380,Z380⟩,⟨Z1314,(R (R Z5759 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2196,(R (R Z6913 u54 54) u118 118),Z2196,Z2196⟩,⟨(R u124 (R u92 Z3098 92) 124),(R Z7618 u104 104),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨Z618,(R Z4894 u112 112),Z618,Z618⟩,⟨Z1484,Z6190,Z1484,Z1484⟩,⟨(R u109 Z2323 109),Z7144,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3318,(R Z7784 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3601,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1005,(R (R Z5258 u32 32) u96 96),Z1005,Z1005⟩,⟨Z1780,Z6620,Z1780,Z1780⟩,⟨Z2635,Z7426,Z2635,Z2635⟩⟩,⟨⟨Z289,Z3875,Z289,Z289⟩,⟨Z1166,(R Z5551 u87 87),Z1166,Z1166⟩,⟨Z2020,Z6810,Z2020,Z2020⟩,⟨(R (R Z2889 u104 104) u118 118),Z7532,(R (R Z2889 u104 104) u118 118),(R (R Z2889 u104 104) u118 118)⟩⟩,⟨⟨Z455,(R (R (R Z4570 u32 32) u96 96) u112 112),Z455,Z455⟩,⟨Z1338,(R (R Z5778 u32 32) u96 96),Z1338,Z1338⟩,⟨(R u43 Z2224 43),Z6959,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3151 109),Z7655,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z696,(R (R Z5014 u32 32) u96 96),Z696,Z696⟩,⟨Z1514,Z6320,Z1514,Z1514⟩,⟨(R u45 Z2339 45),Z7201,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3388,(R Z7822 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z158,Z3682,Z158,Z158⟩,⟨(R Z1091 u87 87),(R (R (R Z5342 u32 32) u84 84) u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1856,Z6680,Z1856,Z1856⟩,⟨(R u49 Z2694 49),Z7456,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z330,Z4008,Z330,Z330⟩,⟨Z1220,(R (R Z5609 u32 32) u96 96),Z1220,Z1220⟩,⟨Z2054,Z6838,Z2054,Z2054⟩,⟨Z2979,(R (R (R Z7553 u54 54) u104 104) u118 118),Z2979,Z2979⟩⟩,⟨⟨Z500,(R Z4756 u78 78),Z500,Z500⟩,⟨Z1360,Z5984,Z1360,Z1360⟩,⟨(R u107 Z2241 107),Z7008,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3207,(R (R Z7682 u54 54) u118 118),Z3207,Z3207⟩⟩,⟨⟨(R u16 Z786 16),(R (R (R Z5083 u78 78) u84 84) u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R Z1541 u32 32),Z6374,(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u49 Z2490 49),Z7230,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3464,Z7847,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3533,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z906,(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),Z906,Z906⟩,⟨Z1610,(R (R Z6478 u54 54) u118 118),Z1610,Z1610⟩,⟨(R u49 Z2524 49),(R (R (R Z7279 u54 54) u104 104) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1127,(R (R (R Z5421 u32 32) u87 87) u96 96),Z1127,Z1127⟩,⟨(R u109 Z1918 109),Z6739,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2834,(R (R Z7483 u54 54) u118 118),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4216 u32 32) u96 96),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1287,(R (R Z5710 u32 32) u96 96),Z1287,Z1287⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6878 u54 54) u118 118),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3044 107),Z7597,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4861 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u124 (R u92 Z1449 92) 124),Z6124,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u45 Z2311 45),(R (R Z7103 u54 54) u118 118),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3263,(R (R Z7728 u54 54) u118 118),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3570,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R (R Z5198 u32 32) u84 84) u96 96),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1754,(R (R Z6586 u54 54) u118 118),Z1754,Z1754⟩,⟨(R u49 Z2588 49),Z7406,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z263,Z3827,Z263,Z263⟩,⟨Z1154,(R Z5530 u87 87),Z1154,Z1154⟩,⟨(R (R Z1990 u104 104) u118 118),Z6791,(R (R Z1990 u104 104) u118 118),(R (R Z1990 u104 104) u118 118)⟩,⟨Z2860,(R Z7506 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4476 u32 32) u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1324,(R (R (R Z5763 u32 32) u96 96) u112 112),Z1324,Z1324⟩,⟨Z2204,Z6934,Z2204,Z2204⟩,⟨(R u45 Z3113 45),(R (R Z7627 u54 54) u118 118),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4921 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1490,(R (R Z6218 u54 54) u118 118),Z1490,Z1490⟩,⟨(R u109 Z2327 109),(R (R Z7167 u54 54) u118 118),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3337,Z7789,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,(R (R Z5270 u32 32) u96 96),Z1042,Z1042⟩,⟨(R u43 Z1789 43),(R Z6630 u104 104),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2652 u60 60),Z7432,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z297 u78 78),Z3879,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1173,(R Z5562 u87 87),Z1173,Z1173⟩,⟨Z2035,(R (R Z6814 u54 54) u118 118),Z2035,Z2035⟩,⟨(R u49 Z2898 49),Z7536,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z471,(R (R Z4576 u32 32) u96 96),Z471,Z471⟩,⟨Z1343,(R (R Z5784 u32 32) u96 96),Z1343,Z1343⟩,⟨(R u107 Z2228 107),Z6973,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3180 u54 54),(R Z7661 u104 104),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z761,(R (R Z5019 u32 32) u96 96),Z761,Z761⟩,⟨Z1518,Z6340,Z1518,Z1518⟩,⟨(R (R Z2381 u78 78) u112 112),Z7207,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3433,(R (R Z7829 u54 54) u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z164,Z3688,Z164,Z164⟩,⟨Z1096,(R (R (R Z5363 u32 32) u84 84) u96 96),Z1096,Z1096⟩,⟨Z1861,(R (R Z6698 u54 54) u118 118),Z1861,Z1861⟩,⟨(R u113 Z2725 113),Z7460,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z341,(R Z4068 u87 87),Z341,Z341⟩,⟨Z1243,(R (R Z5613 u32 32) u96 96),Z1243,Z1243⟩,⟨Z2058,Z6851,Z2058,Z2058⟩,⟨(R u124 Z2986 124),(R (R Z7557 u54 54) u118 118),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4761 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1382 u28 28),Z6010,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2246 43),(R (R (R Z7023 u54 54) u104 104) u118 118),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3211,Z7697,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z5108 u78 78) u87 87),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1563,(R (R Z6388 u54 54) u118 118),Z1563,Z1563⟩,⟨(R u113 Z2506 113),Z7236,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3491,(R (R Z7851 u54 54) u118 118),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5117 u32 32) u78 78) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1572,Z6416,Z1572,Z1572⟩,⟨(R u113 Z2512 113),Z7246,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z174,Z3708,Z174,Z174⟩,⟨Z1103,(R (R (R Z5376 u32 32) u84 84) u96 96),Z1103,Z1103⟩,⟨Z1877,Z6712,Z1877,Z1877⟩,⟨Z2796,Z7467,Z2796,Z2796⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4135 u78 78) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R Z1253 u84 84) u96 96),Z5662,(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z2063,Z6858,Z2063,Z2063⟩,⟨Z2991,Z7564,Z2991,Z2991⟩⟩,⟨⟨Z512,(R (R Z4794 u84 84) u112 112),Z512,Z512⟩,⟨(R u92 Z1388 92),Z6028,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z7032 u54 54) u118 118),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3237,Z7703,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z35,Z3543,Z35,Z35⟩,⟨(R Z930 u84 84),(R Z5165 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1620 u87 87) u96 96),Z6498,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u49 Z2532 49),(R (R Z7287 u54 54) u118 118),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3763,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1142,(R (R Z5465 u32 32) u96 96),Z1142,Z1142⟩,⟨Z1939,Z6750,Z1939,Z1939⟩,⟨(R Z2839 u87 87),Z7489,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z366,(R (R Z4332 u32 32) u96 96),Z366,Z366⟩,⟨Z1302,(R (R Z5716 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2155,Z6889,Z2155,Z2155⟩,⟨(R u124 Z3089 124),Z7604,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z593,(R (R Z4867 u32 32) u96 96),Z593,Z593⟩,⟨Z1468,Z6152,Z1468,Z1468⟩,⟨(R u109 Z2316 109),Z7119,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3278,(R (R Z7772 u54 54) u118 118),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z992,(R (R (R Z5225 u32 32) u87 87) u96 96),Z992,Z992⟩,⟨Z1770,Z6598,Z1770,Z1770⟩,⟨(R u113 Z2612 113),Z7411,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z271,Z3848,Z271,Z271⟩,⟨Z1159,(R (R (R Z5543 u32 32) u87 87) u96 96),Z1159,Z1159⟩,⟨(R (R Z1995 u104 104) u118 118),Z6797,(R (R Z1995 u104 104) u118 118),(R (R Z1995 u104 104) u118 118)⟩,⟨(R Z2866 u54 54),Z7513,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z4558 u32 32) u96 96),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R Z1329 u28 28),(R (R (R Z5769 u32 32) u96 96) u112 112),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u43 Z2213 43),Z6947,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3137 109),Z7638,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z665 u78 78),Z4958,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1497,Z6296,Z1497,Z1497⟩,⟨(R u45 Z2332 45),Z7191,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3357,Z7795,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1067,(R (R Z5276 u32 32) u96 96),Z1067,Z1067⟩,⟨(R u107 Z1828 107),(R (R (R Z6658 u54 54) u104 104) u118 118),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2662 124),Z7439,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z309,Z3884,Z309,Z309⟩,⟨Z1205,(R (R Z5577 u87 87) u112 112),Z1205,Z1205⟩,⟨(R Z2046 u104 104),Z6824,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2942,Z7541,Z2942,Z2942⟩⟩,⟨⟨Z481,Z4600,Z481,Z481⟩,⟨(R u92 Z1348 92),(R Z5828 u112 112),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2234 107),Z6981,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3191,Z7668,Z3191,Z3191⟩⟩,⟨⟨(R Z774 u80 80),(R Z5066 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1527,Z6352,Z1527,Z1527⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7212,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3452,(R (R (R Z7838 u54 54) u104 104) u118 118),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3515,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,(R (R (R Z5138 u32 32) u78 78) u96 96),Z883,Z883⟩,⟨Z1586,Z6440,Z1586,Z1586⟩,⟨(R u113 Z2516 113),(R (R Z7261 u54 54) u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z182,Z3715,Z182,Z182⟩,⟨Z1112,(R (R (R Z5381 u32 32) u84 84) u96 96),Z1112,Z1112⟩,⟨(R Z1885 u104 104),Z6720,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2815,(R Z7474 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z354,(R (R (R Z4151 u32 32) u78 78) u96 96),Z354,Z354⟩,⟨Z1261,(R (R Z5666 u32 32) u96 96),Z1261,Z1261⟩,⟨Z2067,(R (R Z6865 u54 54) u118 118),Z2067,Z2067⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7572 u104 104),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4819 u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1392 92),Z6072,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z7049 u54 54) u118 118),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3246,Z7711,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z934,(R Z5174 u78 78),Z934,Z934⟩,⟨(R Z1624 u87 87),(R (R Z6520 u54 54) u118 118),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2556 113),Z7398,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1146 u118 118),(R (R Z5469 u32 32) u96 96),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1965,Z6781,Z1965,Z1965⟩,⟨Z2847,(R Z7495 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u16 Z371 16),(R (R (R Z4383 u32 32) u87 87) u96 96),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1307,(R (R Z5755 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2178,Z6905,Z2178,Z2178⟩,⟨(R u124 (R u92 Z3094 92) 124),(R Z7612 u104 104),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R u92 Z607 92),Z4879,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1474,Z6174,Z1474,Z1474⟩,⟨(R u109 Z2320 109),Z7140,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3301 124),(R (R Z7778 u54 54) u118 118),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z999,(R (R Z5237 u32 32) u96 96),Z999,Z999⟩,⟨Z1775,(R Z6608 u104 104),Z1775,Z1775⟩,⟨(R u113 Z2617 113),Z7422,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z283,Z3868,Z283,Z283⟩,⟨Z1163,(R (R (R Z5547 u32 32) u87 87) u96 96),Z1163,Z1163⟩,⟨Z2012,Z6805,Z2012,Z2012⟩,⟨Z2884,(R (R Z7518 u54 54) u118 118),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4566 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1335 92),(R (R (R Z5774 u32 32) u96 96) u112 112),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2218 43),(R Z6953 u104 104),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u109 Z3145 109),Z7652,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z5002 u32 32) u96 96),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1506,Z6314,Z1506,Z1506⟩,⟨(R u45 Z2336 45),Z7197,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3375,(R (R Z7814 u54 54) u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3675,Z141,Z141⟩,⟨Z1088,(R (R (R (R Z5330 u32 32) u84 84) u87 87) u96 96),Z1088,Z1088⟩,⟨Z1849,(R Z6672 u104 104),Z1849,Z1849⟩,⟨(R u124 Z2671 124),Z7453,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z320,(R Z3980 u78 78),Z320,Z320⟩,⟨Z1213,(R (R Z5598 u32 32) u96 96),Z1213,Z1213⟩,⟨Z2051,Z6834,Z2051,Z2051⟩,⟨(R u124 Z2973 124),(R Z7546 u104 104),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z489,(R (R Z4741 u32 32) u96 96),Z489,Z489⟩,⟨Z1352,(R Z5845 u112 112),Z1352,Z1352⟩,⟨(R u107 Z2238 107),(R Z7003 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3203,(R Z7675 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z5077 u78 78) u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1537,Z6366,Z1537,Z1537⟩,⟨(R u16 Z2454 16),Z7226,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3458,(R (R Z7843 u54 54) u118 118),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z900,(R (R (R Z5149 u32 32) u78 78) u96 96),Z900,Z900⟩,⟨Z1590,Z6464,Z1590,Z1590⟩,⟨(R u113 Z2520 113),Z7270,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3735,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1123,(R (R Z5385 u84 84) u112 112),Z1123,Z1123⟩,⟨(R Z1889 u104 104),Z6730,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2821,Z7480,Z2821,Z2821⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4172 u78 78) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1281,(R (R Z5671 u32 32) u96 96),Z1281,Z1281⟩,⟨Z2073,(R (R Z6874 u54 54) u118 118),Z2073,Z2073⟩,⟨(R u107 Z3037 107),(R Z7582 u104 104),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4849 u32 32) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1412,Z6112,Z1412,Z1412⟩,⟨(R u45 Z2307 45),Z7086,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3260,(R Z7722 u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3564,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z959,(R Z5189 u78 78),Z959,Z959⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6574,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2575,Z7403,Z2575,Z2575⟩⟩,⟨⟨Z247,Z3818,Z247,Z247⟩,⟨Z1151,(R (R (R Z5511 u32 32) u87 87) u96 96),Z1151,Z1151⟩,⟨(R Z1969 u54 54),Z6788,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z2857,Z7501,Z2857,Z2857⟩⟩,⟨⟨Z382,(R (R Z4430 u32 32) u96 96),Z382,Z382⟩,⟨Z1315,(R (R Z5760 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2201,Z6916,Z2201,Z2201⟩,⟨(R u124 Z3099 124),(R (R (R Z7619 u54 54) u104 104) u118 118),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4905 u78 78) u84 84),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1487,Z6197,Z1487,Z1487⟩,⟨(R u109 Z2324 109),(R (R Z7154 u54 54) u118 118),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3321,(R Z7786 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1008,Z5267,Z1008,Z1008⟩,⟨Z1781,Z6624,Z1781,Z1781⟩,⟨Z2647,(R Z7428 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z292,Z3876,Z292,Z292⟩,⟨Z1167,(R Z5552 u87 87),Z1167,Z1167⟩,⟨Z2021,Z6811,Z2021,Z2021⟩,⟨(R (R Z2890 u104 104) u118 118),(R Z7533 u104 104),(R (R Z2890 u104 104) u118 118),(R (R Z2890 u104 104) u118 118)⟩⟩,⟨⟨Z459,(R (R (R Z4571 u32 32) u96 96) u112 112),Z459,Z459⟩,⟨Z1340,(R (R (R Z5779 u32 32) u96 96) u112 112),Z1340,Z1340⟩,⟨(R u43 Z2225 43),Z6962,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3158,(R (R Z7656 u54 54) u118 118),Z3158,Z3158⟩⟩,⟨⟨Z724,(R (R Z5015 u32 32) u96 96),Z724,Z724⟩,⟨Z1515,Z6332,Z1515,Z1515⟩,⟨(R u109 Z2360 109),Z7203,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3390,(R (R Z7823 u54 54) u118 118),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z160,Z3683,Z160,Z160⟩,⟨Z1093,(R (R Z5347 u84 84) u112 112),Z1093,Z1093⟩,⟨Z1857,Z6688,Z1857,Z1857⟩,⟨(R u113 Z2718 113),(R (R Z7457 u54 54) u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z331,(R (R Z4010 u32 32) u96 96),Z331,Z331⟩,⟨Z1224,(R (R Z5610 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2055,Z6848,Z2055,Z2055⟩,⟨(R u124 Z2983 124),(R Z7554 u104 104),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z501,(R Z4757 u78 78),Z501,Z501⟩,⟨Z1371,Z6000,Z1371,Z1371⟩,⟨Z2242,(R (R Z7012 u54 54) u118 118),Z2242,Z2242⟩,⟨(R Z3208 u118 118),(R (R Z7683 u54 54) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u16 Z788 16),(R (R (R Z5092 u32 32) u78 78) u96 96),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1550,(R Z6378 u104 104),Z1550,Z1550⟩,⟨(R u49 Z2491 49),Z7231,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3465,Z7848,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3536,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z907,(R (R (R Z5153 u32 32) u78 78) u96 96),Z907,Z907⟩,⟨Z1611,(R (R Z6480 u54 54) u118 118),Z1611,Z1611⟩,⟨(R u49 Z2525 49),(R Z7282 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3759,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1132,(R (R Z5433 u32 32) u96 96),Z1132,Z1132⟩,⟨(R u109 Z1924 109),Z6740,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2835 u87 87),(R (R Z7484 u54 54) u118 118),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u16 Z362 16),(R (R (R Z4274 u32 32) u84 84) u96 96),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1290,(R (R Z5711 u32 32) u96 96),Z1290,Z1290⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6879 u54 54) u118 118),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3045 107),(R Z7599 u104 104),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z559,(R (R Z4862 u32 32) u96 96),Z559,Z559⟩,⟨(R u124 (R u92 Z1455 92) 124),Z6134,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2312 45),Z7106,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3264,(R (R Z7729 u54 54) u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z5203 u84 84) u112 112),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1755,(R (R Z6588 u54 54) u118 118),Z1755,Z1755⟩,⟨(R u113 Z2602 113),(R (R Z7407 u54 54) u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z267,Z3828,Z267,Z267⟩,⟨Z1155,(R Z5531 u87 87),Z1155,Z1155⟩,⟨(R Z1991 u104 104),Z6792,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R Z2861 u54 54),Z7507,(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4514 u32 32) u96 96),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1325,(R (R Z5764 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2205,Z6937,Z2205,Z2205⟩,⟨(R u45 Z3115 45),(R (R Z7628 u54 54) u118 118),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4927 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1493,(R (R Z6220 u54 54) u118 118),Z1493,Z1493⟩,⟨(R u109 Z2328 109),(R (R Z7168 u54 54) u118 118),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,Z7790,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1044,(R (R Z5271 u32 32) u96 96),Z1044,Z1044⟩,⟨(R u107 Z1815 107),Z6634,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2653 u60 60),Z7433,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z298 u78 78),Z3880,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1174,(R Z5568 u87 87),Z1174,Z1174⟩,⟨Z2038,Z6820,Z2038,Z2038⟩,⟨(R u49 Z2902 49),Z7537,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z472,(R (R Z4582 u32 32) u96 96),Z472,Z472⟩,⟨(R u92 Z1344 92),(R (R Z5785 u32 32) u96 96),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u107 Z2229 107),Z6975,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3181,(R (R Z7663 u54 54) u118 118),Z3181,Z3181⟩⟩,⟨⟨Z764,(R (R Z5020 u32 32) u96 96),Z764,Z764⟩,⟨Z1519,Z6345,Z1519,Z1519⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7208,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3434,(R (R (R Z7833 u54 54) u104 104) u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z165,Z3690,Z165,Z165⟩,⟨Z1097,(R (R Z5368 u84 84) u112 112),Z1097,Z1097⟩,⟨Z1862,(R (R Z6700 u54 54) u118 118),Z1862,Z1862⟩,⟨(R u113 Z2726 113),Z7461,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z344,Z4076,Z344,Z344⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R Z5615 u32 32) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨Z2059,(R (R Z6852 u54 54) u118 118),Z2059,Z2059⟩,⟨(R u124 Z2987 124),Z7558,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4774 u32 32) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1383 u28 28),Z6012,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2247 43),(R Z7026 u104 104),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3232,(R Z7699 u104 104),Z3232,Z3232⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5109 u78 78) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1566 u78 78) u96 96),Z6392,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u113 Z2507 113),Z7237,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3495,Z7852,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37872 ok37872)
