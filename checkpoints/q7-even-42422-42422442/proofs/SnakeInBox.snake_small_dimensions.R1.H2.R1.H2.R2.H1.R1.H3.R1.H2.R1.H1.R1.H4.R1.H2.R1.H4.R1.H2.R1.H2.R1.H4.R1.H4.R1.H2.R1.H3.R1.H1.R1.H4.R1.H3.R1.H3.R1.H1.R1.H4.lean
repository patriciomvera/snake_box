import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s26904 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900819985864507427) (lf 57349) (lf 57349)) (node (lf 66524816023607) (lf 918834384642506806) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 950373882396278832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8523833459) (lf 140753461166140) (lf 8523833459) (lf 8523833459))) (node (node (lf 5301854223) (lf 1117009268907638868) (lf 5301854223) (lf 5301854223)) (node (lf 15503794375) (lf 1080980466318344256) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404873) (lf 6493992579054663139336) (lf 132506789404873) (lf 132506789404873)) (lf 3449251)) (node (node (lf 10847144912192639614982) (lf 1144024264971190302) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100948774286038799349235726) (lf 9150666041026793046100) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192058063) (lf 96761050169364) (lf 132507192058063) (lf 132507192058063)) (lf 3227973)) (node (node (lf 16040583335) (lf 1080977167783411752) (lf 16040583335) (lf 16040583335)) (node (lf 1777875) (lf 122609505796116) (lf 1777875) (lf 1777875)) (node (lf 13724936101522781798484) (lf 7674638261661448142890) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 1080963977066709046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 173731159212093) (lf 7600977392753112088630) (lf 173731159212093) (lf 173731159212093)) (node (lf 8929278100447367282850) (lf 1044957721445335096) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088513050675347516) (lf 1153055658985029712) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 115460667523219) (lf 1144050657881211000) (lf 115460667523219) (lf 115460667523219)) (node (lf 114912455614661) (lf 8855355999663247949896) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846266603) (lf 6789167505832317108232) (lf 16846266603) (lf 16846266603)) (lf 3473695)) (node (node (lf 26940786647049) (lf 138546787385374) (lf 26940786647049) (lf 26940786647049)) (node (lf 62127843434573) (lf 950349690455752712) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913457) (lf 7674611236765148987428) (lf 62129856913457) (lf 62129856913457)) (lf 3391829)) (node (node (lf 1466419) (lf 1135043453861691432) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 1004417077119418404) (lf 6510288981) (lf 6510288981)) (node (lf 9298276040563618513108) (lf 1153022671488221232) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 107214597963806))) (node (node (node (lf 4765048839) (lf 10939531328) (lf 4765048839) (lf 4765048839)) (node (lf 35738222010417) (lf 9371900852629469298742) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443613413) (lf 17181696060) (lf 16443613413) (lf 16443613413)) (lf 14093884496544365527102)) (node (node (lf 1515657) (lf 109962706092062) (lf 1515657) (lf 1515657)) (node (lf 7969930299079227113608) (lf 9372026963314640552008) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429788191944845590604) (lf 9002839845076273135624) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3195179)) (node (node (lf 15772000427) (lf 136350985551912) (lf 15772000427) (lf 15772000427)) (node (lf 7584096337) (lf 950373879711924232) (lf 7584096337) (lf 7584096337)) (node (lf 132507192074417) (lf 1153025969217847332) (lf 132507192074417) (lf 132507192074417)) (lf 3195235)) (node (node (lf 134152768077988) (lf 116559775957056) (lf 134152768077988) (lf 134152768077988)) (node (lf 614427) (lf 1062965521677123622) (lf 614427) (lf 614427)) (node (lf 9372063017957968363702) (lf 8781695110963702595632) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 11544059944))) (node (node (node (lf 2885902347) (lf 927853686511222860) (lf 2885902347) (lf 2885902347)) (node (lf 97926681115941660810297348) (lf 1135017065582231616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 1099005866588143720) (lf 16040911015) (lf 16040911015)) (lf 141304359002353)) (node (node (lf 1368227) (lf 1144014369366392862) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114947140) (lf 9372081008709192351820) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368016167116) (lf 1153035862943596552) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3277113)) (node (node (lf 12819243179) (lf 116553870213160) (lf 12819243179) (lf 12819243179)) (node (lf 64327135043605) (lf 1004407180038225934) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107209818288) (lf 7674674288259443916838) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3457393)) (node (node (lf 105015777091735) (lf 1117005968829251662) (lf 105015777091735) (lf 105015777091735)) (node (lf 778319) (lf 1004417077522071594) (lf 778319) (lf 778319)) (node (lf 141303956283625) (lf 936853181466918972) (lf 141303956283625) (lf 141303956283625)) (lf 11543248931)))) (node (node (node (node (lf 155655) (lf 918834390481076278) (lf 155655) (lf 155655)) (node (lf 1405189058262908968) (lf 1080963973643763766) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1876163) (lf 1062965522348212272) (lf 1876163) (lf 1876163)) (node (lf 16980599019) (lf 1153051259730493502) (lf 16980599019) (lf 16980599019))) (node (node (lf 113259295359110) (lf 131954482479200) (lf 113259295359110) (lf 113259295359110)) (node (lf 15503777927) (lf 131948912312384) (lf 15503777927) (lf 15503777927)) (node (lf 136904835899593) (lf 7674584199774221926408) (lf 136904835899593) (lf 136904835899593)) (lf 3375377)) (node (node (lf 1035927981061849222) (lf 1117004865827602462) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405666967755) (lf 9372081013107238862932) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194319) (lf 936856480001851412) (lf 16175194319) (lf 16175194319)) (lf 3211591)) (node (node (lf 1071953479747289230) (lf 116554675683368) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1777815) (lf 129757338238996) (lf 1777815) (lf 1777815)) (node (lf 16712114419) (lf 1062942977796046890) (lf 16712114419) (lf 16712114419)) (lf 3416479))) (node (node (node (lf 4630683653) (lf 1116992774085738550) (lf 4630683653) (lf 4630683653)) (node (lf 1564735) (lf 9150503894947532996662) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 140752455139384) (lf 7047258181) (lf 7047258181)) (node (lf 141304224768245) (lf 1153052362329145452) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 151738241949700) (lf 100059182333982) (lf 151738241949700) (lf 151738241949700)) (node (lf 114912455614601) (lf 8855365006862502707272) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 792708305234821128) (lf 16040943819) (lf 16040943819)) (lf 3195173)) (node (node (lf 57727112224777) (lf 1144046255204073502) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192783) (lf 1004396184519131144) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 7010555471708161441828) (lf 62129722499121) (lf 62129722499121)) (lf 3490135)) (node (node (lf 1499315) (lf 900819992575541302) (lf 1499315) (lf 1499315)) (node (lf 8120967257) (lf 1071979317867429924) (lf 8120967257) (lf 8120967257)) (node (lf 8523800691) (lf 1062946276330930224) (lf 8523800691) (lf 8523800691)) (lf 13086752798))) (node (node (node (lf 11208351879) (lf 136350381572160) (lf 11208351879) (lf 11208351879)) (node (lf 565315) (lf 1144014369366736950) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 140751649882174) (lf 16443547813) (lf 16443547813)) (lf 141304358985967)) (node (node (lf 118759605059720) (lf 131952938975262) (lf 118759605059720) (lf 118759605059720)) (node (lf 8560262142083443753096) (lf 927853679867445324) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507057873069) (lf 1044909887320457224) (lf 132507057873069) (lf 132507057873069)) (lf 3178801)) (node (node (lf 1925291) (lf 900819985864507432) (lf 1925291) (lf 1925291)) (node (lf 132505178579145) (lf 1044957718224109576) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347177) (lf 8781587017975575740452) (lf 141303419347177) (lf 141303419347177)) (lf 3211625)) (node (node (lf 1499191) (lf 138550008840256) (lf 1499191) (lf 1499191)) (node (lf 2056415) (lf 140752454991910) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466164312) (lf 1153052358302613552) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 10939269160))) (node (node (node (lf 1663115) (lf 1117004870861127756) (lf 1663115) (lf 1663115)) (node (lf 125908377215173) (lf 112156629106752) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 140753327775852) (lf 1908841) (lf 1908841)) (lf 141304291885296)) (node (node (lf 1315073083908046852) (lf 116553870213150) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12249124504285802504260) (lf 9298113889528636407886) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 9298240007367613317292) (lf 1153051256106614792) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3244349)) (node (node (lf 11879637135) (lf 138546787123240) (lf 11879637135) (lf 11879637135)) (node (lf 1098997070630109380) (lf 1062972117136277518) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577896691) (lf 1062940778772791334) (lf 16577896691) (lf 16577896691)) (lf 3195253)) (node (node (lf 105015642841255) (lf 1080980470345105492) (lf 105015642841255) (lf 105015642841255)) (node (lf 2089183) (lf 1062972119015325738) (lf 2089183) (lf 2089183)) (node (lf 141303956185273) (lf 1062957271447273532) (lf 141303956185273) (lf 141303956185273)) (lf 116559776604244)))) (node (node (node (node (lf 1138821) (lf 927848737836482614) (lf 1138821) (lf 1138821)) (node (lf 2039993) (lf 7527172402059630149686) (lf 2039993) (lf 2039993)) (node (lf 1892547) (lf 140751649767472) (lf 1892547) (lf 1892547)) (node (lf 2089211) (lf 1153035866970128452) (lf 2089211) (lf 2089211))) (node (node (lf 5436219401) (lf 139648916504672) (lf 5436219401) (lf 5436219401)) (node (lf 44535120437257) (lf 1117024657037197376) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 6494001586253917896712) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3178773)) (node (node (lf 57727112241189) (lf 1135020364117164062) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125297862) (lf 1144052852273938528) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 6789149506826970382372) (lf 16040911055) (lf 16040911055)) (lf 3375437)) (node (node (lf 1450033) (lf 1144030862041055272) (lf 1450033) (lf 1450033)) (node (lf 1827015) (lf 950352990869733412) (lf 1827015) (lf 1827015)) (node (lf 139104933028069) (lf 1153035865225297962) (lf 139104933028069) (lf 139104933028069)) (lf 3408255))) (node (node (node (lf 13221568645) (lf 1135014320695902262) (lf 13221568645) (lf 13221568645)) (node (lf 69823216672799) (lf 8855364996966898057270) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315693605) (lf 122609505796156) (lf 7315693605) (lf 7315693605)) (lf 140754468946164)) (node (node (lf 1237139) (lf 116553870016542) (lf 1237139) (lf 1237139)) (node (lf 114912455598217) (lf 954873078608461896) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 7674647250169005228040) (lf 1941613) (lf 1941613)) (lf 3326245)) (node (node (lf 57728185999369) (lf 100067101294632) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843418185) (lf 950360685572194312) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488242360368) (lf 828752495416639524) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3375457)) (node (node (lf 12282388627) (lf 100067101638710) (lf 12282388627) (lf 12282388627)) (node (lf 1777877) (lf 1004399485067329574) (lf 1777877) (lf 1777877)) (node (lf 17114800375) (lf 1153025970023153712) (lf 17114800375) (lf 17114800375)) (lf 116561319460894))) (node (node (node (lf 1122313) (lf 139646432968739) (lf 1122313) (lf 1122313)) (node (lf 1663171) (lf 9298276005921082507318) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 1098994320709419076) (lf 7047274567) (lf 7047274567)) (lf 141304358887615)) (node (node (lf 10551960982613777399830) (lf 100059853537310) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15772262603) (lf 9371900864724097204300) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 8560145008904202862600) (lf 132507057823949) (lf 132507057823949)) (lf 3227955)) (node (node (lf 130303739125925) (lf 100062001020968) (lf 130303739125925) (lf 130303739125925)) (node (lf 131955422773448) (lf 1004392886386851854) (lf 131955422773448) (lf 131955422773448)) (node (lf 141303419347121) (lf 1153049058962374692) (lf 141303419347121) (lf 141303419347121)) (lf 3260781)) (node (node (lf 31339772698647) (lf 1144024268058640456) (lf 31339772698647) (lf 31339772698647)) (node (lf 137453853360330) (lf 950360687853895722) (lf 137453853360330) (lf 137453853360330)) (node (lf 13872496543862660726840) (lf 1062950674377441336) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 10939531304))) (node (node (node (lf 13758734475) (lf 954876383787122766) (lf 13758734475) (lf 13758734475)) (node (lf 7822338331541218279556) (lf 1144026463994478656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642281) (lf 140753864745076) (lf 66528037642281) (lf 66528037642281)) (lf 3187075)) (node (node (lf 1315106069256880132) (lf 138546787123230) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130306155323589) (lf 1144027563506270286) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574799) (lf 936826793187835918) (lf 69826572574799) (lf 69826572574799)) (lf 3375425)) (node (node (lf 16040468623) (lf 954875276826345512) (lf 16040468623) (lf 16040468623)) (node (lf 729159) (lf 140752454795278) (lf 729159) (lf 729159)) (node (lf 16846315699) (lf 8707800042780114944038) (lf 16846315699) (lf 16846315699)) (lf 3252619)) (node (node (lf 135802505322663) (lf 136350985551968) (lf 135802505322663) (lf 135802505322663)) (node (lf 1585320401457348688) (lf 140751649718314) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445854497302812229816) (lf 1071971067906097212) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 136350985551907)))) (node (node (node (node (lf 1204359) (lf 100062001020963) (lf 1204359) (lf 1204359)) (node (lf 16778772658) (lf 8855337975369133785142) (lf 16778772658) (lf 16778772658)) (node (lf 1925283) (lf 122607895019576) (lf 1925283) (lf 1925283)) (node (lf 68727732019261) (lf 1153049061915164752) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1225023082331226120) (lf 1144046259834699888) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 99135754527527676485877828) (lf 1144050653250650176) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449976939) (lf 7674593206973476683784) (lf 7449976939) (lf 7449976939)) (lf 3293461)) (node (node (lf 31338833174537) (lf 1135023662652096542) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092016033906830) (lf 9372081032898448162936) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 8560036937906308562980) (lf 62129856946281) (lf 62129856946281)) (lf 3440975)) (node (node (lf 7583834161) (lf 139646433230888) (lf 7583834161) (lf 7583834161)) (node (lf 1630359) (lf 1004403882979688484) (lf 1630359) (lf 1630359)) (node (lf 16712114389) (lf 828759092486406192) (lf 16712114389) (lf 16712114389)) (lf 3539327))) (node (node (node (lf 1105927) (lf 112163272884288) (lf 1105927) (lf 1105927)) (node (lf 17114325175) (lf 954863183003811894) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 129757338239036) (lf 15906709733) (lf 15906709733)) (lf 2089087)) (node (node (lf 12282159239) (lf 138546786926622) (lf 12282159239) (lf 12282159239)) (node (lf 128107668971721) (lf 9371900862525073948744) (lf 128107668971721) (lf 128107668971721)) (node (lf 68727060930637) (lf 7674674271766769500168) (lf 68727060930637) (lf 68727060930637)) (lf 3260711)) (node (node (lf 1342130965958639626) (lf 113261241024552) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 7583965261) (lf 122604673794056) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107217) (lf 936838887815741476) (lf 132507192107217) (lf 132507192107217)) (lf 3490145)) (node (node (lf 16443187379) (lf 1144014372453990454) (lf 16443187379) (lf 16443187379)) (node (lf 761931) (lf 1004407181648838694) (lf 761931) (lf 761931)) (node (lf 16577880247) (lf 8781587024572645507120) (lf 16577880247) (lf 16577880247)) (lf 136352529055774))) (node (node (node (lf 13490004101) (lf 927851487487967304) (lf 13490004101) (lf 13490004101)) (node (lf 46734143692805) (lf 954873077803057216) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040927463) (lf 140752455336016) (lf 16040927463) (lf 16040927463)) (lf 9445881521099197104318)) (node (node (lf 319523) (lf 100062001020958) (lf 319523) (lf 319523)) (node (lf 1679437) (lf 1144026463994642508) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 8560226073697495678984) (lf 132507057627309) (lf 132507057627309)) (lf 3408183)) (node (node (lf 15906250925) (lf 1144014369366392872) (lf 15906250925) (lf 15906250925)) (node (lf 1728707) (lf 1004399483456716814) (lf 1728707) (lf 1728707)) (node (lf 141303419117745) (lf 792724797909237798) (lf 141303419117745) (lf 141303419117745)) (lf 3211631)) (node (node (lf 93696104730989123407757334) (lf 1144026467081896012) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820749) (lf 1004407181917274154) (lf 6241820749) (lf 6241820749)) (node (lf 136905775554745) (lf 1153035866164822072) (lf 136905775554745) (lf 136905775554745)) (lf 136352529055784))) (node (node (node (lf 112161729888388) (lf 1135020366734786638) (lf 112161729888388) (lf 112161729888388)) (node (lf 1630279) (lf 1117005965339246656) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820840) (lf 792708304429285384) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3285391)) (node (node (lf 1368103) (lf 109957605818398) (lf 1368103) (lf 1368103)) (node (lf 1062963875027697860) (lf 9372062995410194464846) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140203907735787) (lf 8707800029585975410702) (lf 140203907735787) (lf 140203907735787)) (lf 3522881)) (node (node (lf 12819193999) (lf 1135019264605519912) (lf 12819193999) (lf 12819193999)) (node (lf 974919) (lf 122607358050324) (lf 974919) (lf 974919)) (node (lf 68727597867109) (lf 8781695105466144456742) (lf 68727597867109) (lf 68727597867109)) (lf 3449251)) (node (node (lf 9076626847213796245654) (lf 1135043457082949752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 942181) (lf 122607358148656) (lf 942181) (lf 942181)) (node (lf 2056315) (lf 140753058463804) (lf 2056315) (lf 2056315)) (lf 100059853537315))))) (node (node (node (node (node (lf 90117) (lf 900819985864613942) (lf 90117) (lf 90117)) (node (lf 66524279136297) (lf 927841584031465526) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892581) (lf 1004417077924724784) (lf 1892581) (lf 1892581)) (node (lf 8523833451) (lf 7674728344649111994430) (lf 8523833451) (lf 8523833451))) (node (node (lf 9961593097067773902854) (lf 1135023665269669972) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 13490512007) (lf 1117009263874179136) (lf 13490512007) (lf 13490512007)) (node (lf 136904835915977) (lf 6789140484234552836104) (lf 136904835915977) (lf 136904835915977)) (lf 3383707)) (node (node (lf 12282290311) (lf 954875276826345502) (lf 12282290311) (lf 12282290311)) (node (lf 100949364644900102929465358) (lf 9298239993616737894484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 936845484885409812) (lf 16175194343) (lf 16175194343)) (lf 3260741)) (node (node (lf 16040386703) (lf 1117005965339246632) (lf 16040386703) (lf 16040386703)) (node (lf 1827033) (lf 127557509644308) (lf 1827033) (lf 1827033)) (node (lf 13724936103172250566740) (lf 1153018273038991402) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3219847))) (node (node (node (lf 1089541) (lf 1080963973643788342) (lf 1089541) (lf 1089541)) (node (lf 173731159212093) (lf 7822338321638029361206) (lf 173731159212093) (lf 173731159212093)) (node (lf 1876069) (lf 1071979319209607224) (lf 1876069) (lf 1876069)) (node (lf 14020088513050675216444) (lf 8781713156148537688168) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 151734014066692) (lf 1144052854756982908) (lf 151734014066692) (lf 151734014066692)) (node (lf 128106595147973) (lf 9150503904843137646664) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 7674611221371986198536) (lf 15906726091) (lf 15906726091)) (lf 3490079)) (node (node (lf 57727649128485) (lf 139646433230878) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465229) (lf 1004392885984198664) (lf 5436465229) (lf 5436465229)) (node (lf 62129856716849) (lf 1153014974101405732) (lf 62129856716849) (lf 62129856716849)) (lf 3473749)) (node (node (lf 1378131176212152338) (lf 1144050653250650152) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 5973385289) (lf 1044951123033391140) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 882802288551755824) (lf 2023543) (lf 2023543)) (lf 4295254046))) (node (node (node (lf 9597689991) (lf 13087014976) (lf 9597689991) (lf 9597689991)) (node (lf 1441187619047702584) (lf 1080963973644025910) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 1004417078864248894) (lf 15906676933) (lf 15906676933)) (lf 14093884494345342271550)) (node (node (lf 1777801) (lf 112161729380382) (lf 1777801) (lf 1777801)) (node (lf 8560226109437932765320) (lf 9298276015816687157320) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429788193594314358860) (lf 1153022668803866632) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3244331)) (node (node (lf 11611234443) (lf 138550008840232) (lf 11611234443) (lf 11611234443)) (node (lf 114912858317001) (lf 936823495659749384) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419363537) (lf 7674728330355460833316) (lf 141303419363537) (lf 141303419363537)) (lf 3228003)) (node (node (lf 16376070322) (lf 11543511104) (lf 16376070322) (lf 16376070322)) (node (lf 1007643) (lf 1062972118746890278) (lf 1007643) (lf 1007643)) (node (lf 2039929) (lf 1153049059767681072) (lf 2039929) (lf 2039929)) (lf 13087637544))) (node (node (node (lf 5033517067) (lf 112161125564492) (lf 5033517067) (lf 5033517067)) (node (lf 97926681115943859833552900) (lf 1144024264971190336) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 140753059438696) (lf 16577781927) (lf 16577781927)) (lf 141304358969585)) (node (node (lf 1400995) (lf 109955995140126) (lf 1400995) (lf 1400995)) (node (lf 12249052440094493458500) (lf 954876377143345230) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 9298240007368016167084) (lf 8707908112678497615880) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3309881)) (node (node (lf 11879669903) (lf 6442975272) (lf 11879669903) (lf 11879669903)) (node (lf 102762974726248130400632900) (lf 950367283044712462) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464106941382832) (lf 8560118003799113007142) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3482023)) (node (node (lf 135802505339063) (lf 1135020367338766414) (lf 135802505339063) (lf 135802505339063)) (node (lf 1040479) (lf 1044951123436044330) (lf 1040479) (lf 1040479)) (node (lf 141303956283577) (lf 1062953972912341052) (lf 141303956283577) (lf 141303956283577)) (lf 11544059968)))) (node (node (node (node (lf 155659) (lf 918834384642531382) (lf 155659) (lf 155659)) (node (lf 1515703) (lf 1116992771199598646) (lf 1515703) (lf 1515703)) (node (lf 1876131) (lf 1062972119417978928) (lf 1876131) (lf 1876131)) (node (lf 2072827) (lf 1153052359242137662) (lf 2072827) (lf 2072827))) (node (node (lf 3288457225) (lf 136352529055840) (lf 3288457225) (lf 3288457225)) (node (lf 1646665) (lf 136347495694400) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 8560027915313891016712) (lf 136905372803273) (lf 136905372803273)) (lf 3408145)) (node (node (lf 26940786663461) (lf 1135019264605519902) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405666967751) (lf 1144046255204073568) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718443) (lf 140751447654420) (lf 17114718443) (lf 17114718443)) (lf 3408201)) (node (node (lf 1071961176731369614) (lf 1080980466318344232) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1728711) (lf 134154579509268) (lf 1728711) (lf 1728711)) (node (lf 139104664576213) (lf 7674728333653995716650) (lf 139104664576213) (lf 139104664576213)) (lf 3506557))) (node (node (node (lf 4630814725) (lf 1116992771199623222) (lf 4630814725) (lf 4630814725)) (node (lf 35738356211743) (lf 9298077847537477845046) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047258149) (lf 122608297689148) (lf 7047258149) (lf 7047258149)) (node (lf 141304224768237) (lf 1153055660864077932) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1237015) (lf 4295295006) (lf 1237015) (lf 1237015)) (node (lf 128106595147913) (lf 9150512912042392404040) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 7674638242969750470664) (lf 16040943787) (lf 16040943787)) (lf 3227941)) (node (node (lf 31339370061833) (lf 1135043453861691422) (lf 31339370061833) (lf 31339370061833)) (node (lf 6510223439) (lf 950356287525617672) (lf 6510223439) (lf 6510223439)) (node (lf 62129454063665) (lf 7674638258362913259556) (lf 62129454063665) (lf 62129454063665)) (lf 3391835)) (node (node (lf 12282388627) (lf 918834391085056054) (lf 12282388627) (lf 12282388627)) (node (lf 8120901705) (lf 140752454975524) (lf 8120901705) (lf 8120901705)) (node (lf 8523800679) (lf 1098975073886765104) (lf 8523800679) (lf 8523800679)) (lf 109964249595934))) (node (node (node (lf 11208417415) (lf 136352529055808) (lf 11208417415) (lf 11208417415)) (node (lf 581699) (lf 9150666024534118629430) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 140752455188542) (lf 15369543845) (lf 15369543845)) (lf 141304358985919)) (node (node (lf 2080595987) (lf 136350985551902) (lf 2080595987) (lf 2080595987)) (node (lf 1663051) (lf 8855365009061525962828) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 1062924286098374664) (lf 139104127639757) (lf 139104127639757)) (lf 3211569)) (node (node (lf 11879686315) (lf 918834384642424872) (lf 11879686315) (lf 11879686315)) (node (lf 1080978823360118984) (lf 1071979315988381704) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507057856721) (lf 1153035864822644772) (lf 132507057856721) (lf 132507057856721)) (lf 3342697)) (node (node (lf 34638441930803) (lf 139649520484416) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728715) (lf 950356289807319082) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466164280) (lf 1153055656837546032) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 13086752808))) (node (node (node (lf 13624500363) (lf 1135019267223158860) (lf 13624500363) (lf 13624500363)) (node (lf 117111478853765) (lf 1080976068271767616) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642343) (lf 140753327874156) (lf 66528037642343) (lf 66528037642343)) (lf 141304291852528)) (node (node (lf 1315106069458231330) (lf 6442975262) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 14027432139) (lf 9371900865823608832078) (lf 14027432139) (lf 14027432139)) (node (lf 1957999) (lf 1153055654153191432) (lf 1957999) (lf 1957999)) (lf 3277117)) (node (node (lf 16040468647) (lf 139646432968744) (lf 16040468647) (lf 16040468647)) (node (lf 118761551708356) (lf 1071979316391034894) (lf 118761551708356) (lf 118761551708356)) (node (lf 16846332147) (lf 8560145025396877279270) (lf 16846332147) (lf 16846332147)) (lf 3228021)) (node (node (lf 135802505322675) (lf 1117009267364134996) (lf 135802505322675) (lf 135802505322675)) (node (lf 12986944728738600517712) (lf 1071972721200316458) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136904835801273) (lf 140750642249788) (lf 136904835801273) (lf 136904835801273)) (lf 116561320181844)))) (node (node (node (node (lf 1335429) (lf 954863182198259747) (lf 1335429) (lf 1335429)) (node (lf 12819259563) (lf 7600959378354602573878) (lf 12819259563) (lf 12819259563)) (node (lf 1892515) (lf 140752455073840) (lf 1892515) (lf 1892515)) (node (lf 2056435) (lf 1153051260133146692) (lf 2056435) (lf 2056435))) (node (node (lf 149536802717704) (lf 139651063988320) (lf 149536802717704) (lf 149536802717704)) (node (lf 57730333745221) (lf 1135039055815114816) (lf 57730333745221) (lf 57730333745221)) (node (lf 1117024664621465800) (lf 6789149491433807593480) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3195157)) (node (node (lf 31339370061863) (lf 116554675683358) (lf 31339370061863) (lf 31339370061863)) (node (lf 8191291231262545068174) (lf 9298276037806919712880) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718415) (lf 747687702123823140) (lf 17114718415) (lf 17114718415)) (lf 3391821)) (node (node (lf 4362477609) (lf 131948912312360) (lf 4362477609) (lf 4362477609)) (node (lf 2023647) (lf 1004396186398179364) (lf 2023647) (lf 2023647)) (node (lf 139104933028053) (lf 1153049059365027882) (lf 139104933028053) (lf 139104933028053)) (lf 3441023))) (node (node (node (lf 1351813) (lf 1144014371850010678) (lf 1351813) (lf 1351813)) (node (lf 1564855) (lf 9150512902146787754038) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 127557509644348) (lf 7852564549) (lf 7852564549)) (lf 140754468946156)) (node (node (lf 1237127) (lf 6442778654) (lf 1237127) (lf 1237127)) (node (lf 128107668906181) (lf 8855392028460266979400) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722712141) (lf 828737102253850632) (lf 62129722712141) (lf 62129722712141)) (lf 3162407)) (node (node (lf 1400875) (lf 11543248936) (lf 1400875) (lf 1400875)) (node (lf 5436448841) (lf 828737104602660872) (lf 5436448841) (lf 5436448841)) (node (lf 13577312604388730732592) (lf 7674674287159932289060) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3408225)) (node (node (lf 16308953267) (lf 1080963977670688822) (lf 16308953267) (lf 16308953267)) (node (lf 16711885001) (lf 1004403883113906214) (lf 16711885001) (lf 16711885001)) (node (lf 16712130791) (lf 7674728336952530599984) (lf 16712130791) (lf 16712130791)) (lf 10939531294))) (node (node (node (lf 4899282953) (lf 139648916504640) (lf 4899282953) (lf 4899282953)) (node (lf 1613893) (lf 9372062982216054931510) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1071979320820219984) (lf 7047274535) (lf 7047274535)) (lf 140204578824383)) (node (node (lf 10551960982613777399822) (lf 900819985864507422) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15772278987) (lf 1080976068271931468) (lf 15772278987) (lf 15772278987)) (node (lf 132507057823917) (lf 1153025967338799112) (lf 132507057823917) (lf 132507057823917)) (lf 3277107)) (node (node (lf 15906218155) (lf 1080963973643681832) (lf 15906218155) (lf 15906218155)) (node (lf 131955422757064) (lf 1004393985898496014) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419314385) (lf 1153051257985663012) (lf 141303419314385) (lf 141303419314385)) (lf 3309933)) (node (node (lf 65424767508519) (lf 954875282731991116) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321749) (lf 116009885728810) (lf 6510321749) (lf 6510321749)) (node (lf 13872496542763149099064) (lf 1153025970560024632) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 6442999848))) (node (node (node (lf 1417349) (lf 113262784675918) (lf 1417349) (lf 1417349)) (node (lf 8412634141899923931268) (lf 954876376337989696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129453998121) (lf 6789041405042750504968) (lf 62129453998121) (lf 62129453998121)) (lf 3195139)) (node (node (lf 11611185285) (lf 139646432968734) (lf 11611185285) (lf 11611185285)) (node (lf 14027432133) (lf 9298239990318203011150) (lf 14027432133) (lf 14027432133)) (node (lf 13503584177088541573222) (lf 1062927584633257998) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3440961)) (node (node (lf 12819194023) (lf 112156629106728) (lf 12819194023) (lf 12819194023)) (node (lf 974937) (lf 116009617113108) (lf 974937) (lf 974937)) (node (lf 9224480056519836713138) (lf 8781587019075087368230) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375481)) (node (node (lf 7010591510958326464662) (lf 138550008840288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457315920) (lf 140752455024682) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9187586568371679461560) (lf 1098992666072973372) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 136350985904248)))) (node (node (node (node (lf 1597575) (lf 100062001127478) (lf 1597575) (lf 1597575)) (node (lf 16778772650) (lf 9150485880549023481910) (lf 16778772650) (lf 16778772650)) (node (lf 1990851) (lf 1004407182856798264) (lf 1990851) (lf 1990851)) (node (lf 68727329366077) (lf 8781713142954398154832) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 149538950479880) (lf 1135043456478969976) (lf 149538950479880) (lf 149538950479880)) (node (lf 99135164195684672269221896) (lf 1144052852273938496) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315742763) (lf 8560036922513145774088) (lf 7315742763) (lf 7315742763)) (lf 3326229)) (node (node (lf 57728185999399) (lf 1144030862041055262) (lf 57728185999399) (lf 57728185999399)) (node (lf 1712209) (lf 1004380791356112904) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 8781397866791225835556) (lf 62129856946257) (lf 62129856946257)) (lf 3457359)) (node (node (lf 1369155863667154984) (lf 1117024657037197352) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 2023575) (lf 116009483075620) (lf 2023575) (lf 2023575)) (node (lf 16980549861) (lf 7231952435987167510576) (lf 16980549861) (lf 16980549861)) (lf 13086556190))) (node (node (node (lf 1006706695) (lf 113262784528448) (lf 1006706695) (lf 1006706695)) (node (lf 35738356260921) (lf 8855392018564662329398) (lf 35738356260921) (lf 35738356260921)) (node (lf 16443580645) (lf 130856849883196) (lf 16443580645) (lf 16443580645)) (lf 69826975227967)) (node (node (lf 1237129) (lf 139646432772126) (lf 1237129) (lf 1237129)) (node (lf 119311039013001) (lf 1080973869248675912) (lf 119311039013001) (lf 119311039013001)) (node (lf 68726792429645) (lf 8560117987306438590472) (lf 68726792429645) (lf 68726792429645)) (lf 3309863)) (node (node (lf 1342130965958639626) (lf 116559775957032) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62128917192777) (lf 1004407179635572744) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107185) (lf 1044925280483246116) (lf 132507192107185) (lf 132507192107185)) (lf 3514795)) (node (node (lf 16443138213) (lf 109962706092096) (lf 16443138213) (lf 16443138213)) (node (lf 1007709) (lf 950367284655325222) (lf 1007709) (lf 1007709)) (node (lf 17114783975) (lf 9002947953457562779696) (lf 17114783975) (lf 17114783975)) (lf 138549404860446))) (node (node (node (lf 109960357789828) (lf 1117002669690388552) (lf 109960357789828) (lf 109960357789828)) (node (lf 55531042086981) (lf 109957605818432) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577798375) (lf 1062977069569114216) (lf 16577798375) (lf 16577798375)) (lf 9445881518900173848766)) (node (node (lf 352291) (lf 1080963973643681822) (lf 352291) (lf 352291)) (node (lf 59928551710789) (lf 9150666036628746534988) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 8707800026287440527368) (lf 139104127590605) (lf 139104127590605)) (lf 3424567)) (node (node (lf 15906218149) (lf 109955995140136) (lf 15906218149) (lf 15906218149)) (node (lf 1990867) (lf 1004403881503293454) (lf 1990867) (lf 1990867)) (node (lf 9445818464107210014928) (lf 7674638259462424887334) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3285391)) (node (node (lf 93696104730988573316399126) (lf 954876382243618894) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369941) (lf 950367284923760682) (lf 8389369941) (lf 8389369941)) (node (lf 141303956300009) (lf 1153049060304551992) (lf 141303956300009) (lf 141303956300009)) (lf 138549404860456))) (node (node (node (lf 1171471) (lf 1135020368882270286) (lf 1171471) (lf 1171471)) (node (lf 5302198343) (lf 1135020364117164096) (lf 5302198343) (lf 5302198343)) (node (lf 108807456308923179341512744) (lf 828737101985120264) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293443)) (node (node (lf 10846928731713944436742) (lf 1080973869248479262) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1695823) (lf 9372081009808703979598) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 8781587005880947834894) (lf 132507192090831) (lf 132507192090831)) (lf 3547567)) (node (node (lf 16040583339) (lf 1144026463994478632) (lf 16040583339) (lf 16040583339)) (node (lf 581655) (lf 14160461844) (lf 581655) (lf 581655)) (node (lf 68727597867093) (lf 1153049059096592422) (lf 68727597867093) (lf 68727597867093)) (lf 3473785)) (node (node (lf 9076653869361651826838) (lf 1144050656337707128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876647) (lf 1004407182319927344) (lf 876647) (lf 876647)) (node (lf 8523849851) (lf 1071986461069115452) (lf 8523849851) (lf 8523849851)) (lf 100066497396790))))) (node (node (node (node (node (lf 155653) (lf 900827140072210486) (lf 155653) (lf 155653)) (node (lf 66524816023593) (lf 954863182198341686) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925349) (lf 1044951123838697520) (lf 1925349) (lf 1925349)) (node (lf 17114833147) (lf 1153035866567475262) (lf 17114833147) (lf 17114833147))) (node (node (lf 13892706443) (lf 1135023667417153620) (lf 13892706443) (lf 13892706443)) (node (lf 15503843527) (lf 1135023662652096576) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803301) (lf 738665109706276872) (lf 136905372803301) (lf 136905372803301)) (lf 3293449)) (node (node (lf 15503646887) (lf 112156629106718) (lf 15503646887) (lf 15503646887)) (node (lf 100949364644900102929432590) (lf 9372026969911710318676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735759) (lf 114354578489364) (lf 140203907735759) (lf 140203907735759)) (lf 3293509)) (node (node (lf 16040583311) (lf 1135020364117164072) (lf 16040583311) (lf 16040583311)) (node (lf 1777863) (lf 127558314950676) (lf 1777863) (lf 1777863)) (node (lf 139104933028083) (lf 936842186350624810) (lf 139104933028083) (lf 139104933028083)) (lf 3375485))) (node (node (node (lf 2483101701) (lf 1080971125167358006) (lf 2483101701) (lf 2483101701)) (node (lf 21207416893) (lf 918834385984782390) (lf 21207416893) (lf 21207416893)) (node (lf 7315726437) (lf 1098994319904112696) (lf 7315726437) (lf 7315726437)) (node (lf 14020088513050138345532) (lf 1153052362060709992) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 151738241949714) (lf 1144052856904466556) (lf 151738241949714) (lf 151738241949714)) (node (lf 110514274869385) (lf 7822347338732888768584) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 1153014972222357512) (lf 15906726059) (lf 15906726059)) (lf 3522847)) (node (node (lf 31338833158153) (lf 1117024657037197342) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750412361) (lf 1004393985495842824) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695761) (lf 6789194542823244169252) (lf 62129722695761) (lf 62129722695761)) (lf 3359063)) (node (node (lf 1378164161762451490) (lf 1144052852273938472) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 8120901717) (lf 1044957720103157796) (lf 8120901717) (lf 8120901717)) (node (lf 8523817079) (lf 936845484885508144) (lf 8523817079) (lf 8523817079)) (lf 10939269150))) (node (node (node (lf 11208302727) (lf 131952334995520) (lf 11208302727) (lf 11208302727)) (node (lf 1441187619047702576) (lf 1116992771199860790) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 1062972120357503038) (lf 15906676901) (lf 15906676901)) (lf 115457101795695841518534718)) (node (node (lf 1777849) (lf 116559775957022) (lf 1777849) (lf 1777849)) (node (lf 8560262138234951729288) (lf 9372062992111659581512) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104396091627) (lf 882780298319200264) (lf 139104396091627) (lf 139104396091627)) (lf 3260715)) (node (node (lf 15772000427) (lf 139649520484392) (lf 15772000427) (lf 15772000427)) (node (lf 132505178595533) (lf 1004417075240370184) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419363505) (lf 8560226089090658467876) (lf 141303419363505) (lf 141303419363505)) (lf 3309923)) (node (node (lf 16376021156) (lf 131952938975296) (lf 16376021156) (lf 16376021156)) (node (lf 104576584825608356753915930) (lf 1071979318001647654) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528306077753) (lf 8781713125362212110384) (lf 66528306077753) (lf 66528306077753)) (lf 100059182333987))) (node (node (node (lf 1171595) (lf 112163273048140) (lf 1171595) (lf 1171595)) (node (lf 117111747322053) (lf 927853678659469376) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 1071986468652433516) (lf 15503777959) (lf 15503777959)) (lf 141304224751857)) (node (node (lf 1466531) (lf 112155286831134) (lf 1466531) (lf 1466531)) (node (lf 12249124497688531386436) (lf 8855392031758801862734) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8855504637150434525356) (lf 8781695088973470040072) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3178813)) (node (node (lf 16040468651) (lf 131948912050216) (lf 16040468651) (lf 16040468651)) (node (lf 102762089264516544363790356) (lf 1004417075643023374) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8255348851) (lf 936839987327369254) (lf 8255348851) (lf 8255348851)) (lf 3506545)) (node (node (lf 101717107859607) (lf 1144027566593523790) (lf 101717107859607) (lf 101717107859607)) (node (lf 778271) (lf 1044957720505810986) (lf 778271) (lf 778271)) (node (lf 136905641238713) (lf 936856480001851452) (lf 136905641238713) (lf 136905641238713)) (lf 11543273536)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927841584031383587) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16711622839) (lf 1135007169977516086) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 1071979318672736304) (lf 1925351) (lf 1925351)) (node (lf 17114816755) (lf 8560226106682844512324) (lf 17114816755) (lf 17114816755))) (node (node (lf 5435940873) (lf 138549404860512) (lf 5435940873) (lf 5435940873)) (node (lf 57729259987013) (lf 138546787385408) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621465828) (lf 8781388844198808289288) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457297)) (node (node (lf 31338833174565) (lf 1144026463994478622) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405666967695) (lf 1135043453861691488) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943823) (lf 140753326931988) (lf 16040943823) (lf 16040943823)) (lf 3424585)) (node (node (lf 1071961176731336846) (lf 1117009263874179112) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 2023635) (lf 17181696020) (lf 2023635) (lf 2023635)) (node (lf 16980549875) (lf 8707800044979138199594) (lf 16980549875) (lf 16980549875)) (lf 3359103))) (node (node (node (lf 1122437) (lf 1116999922186387510) (lf 1122437) (lf 1122437)) (node (lf 69823350956087) (lf 9371864823832450269238) (lf 69823350956087) (lf 69823350956087)) (node (lf 7852630117) (lf 116011630624828) (lf 7852630117) (lf 7852630117)) (node (lf 141304224719085) (lf 1153055660998295662) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2080563219) (lf 109955994943518) (lf 2080563219) (lf 2080563219)) (node (lf 119311039013061) (lf 9298086864632337252424) (lf 119311039013061) (lf 119311039013061)) (node (lf 15772246187) (lf 8560081958509419560968) (lf 15772246187) (lf 15772246187)) (lf 3260709)) (node (node (lf 57728186064937) (lf 1144050653250650142) (lf 57728186064937) (lf 57728186064937)) (node (lf 7583965263) (lf 1004399483054063624) (lf 7583965263) (lf 7583965263)) (node (lf 13577312605488510992464) (lf 8560081973902582349860) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3473755)) (node (node (lf 1466515) (lf 927841590339813430) (lf 1466515) (lf 1466515)) (node (lf 14564368585) (lf 950352991003951142) (lf 14564368585) (lf 14564368585)) (node (lf 8523800631) (lf 140749300006960) (lf 8523800631) (lf 8523800631)) (lf 112163272884254))) (node (node (node (lf 13356032135) (lf 138549404860480) (lf 13356032135) (lf 13356032135)) (node (lf 1614019) (lf 9298239977124063477814) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 950373883738456132) (lf 1892455) (lf 1892455)) (lf 141304358953199)) (node (node (lf 2080595979) (lf 138550008840222) (lf 2080595979) (lf 2080595979)) (node (lf 5302231115) (lf 9150512914241415659596) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639725) (lf 140746615652360) (lf 139104127639725) (lf 139104127639725)) (lf 3162419)) (node (node (lf 130304007577771) (lf 927841584031383592) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912791199944) (lf 140752454746120) (lf 114912791199944) (lf 114912791199944)) (node (lf 132507057856689) (lf 8707908128071660404772) (lf 132507057856689) (lf 132507057856689)) (lf 3178861)) (node (node (lf 31339772796967) (lf 954873083708735560) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056403) (lf 1004399485335765034) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466033208) (lf 936846584397135922) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 112163272884264))) (node (node (node (lf 1417355) (lf 1135019269370642508) (lf 1417355) (lf 1417355)) (node (lf 125908377247941) (lf 1117004865827602496) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454227497) (lf 140753462091886) (lf 62129454227497) (lf 62129454227497)) (lf 141304157634800)) (node (node (lf 10773348921001831055364) (lf 131948912050206) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13758980293) (lf 1080977167783559246) (lf 13758980293) (lf 13758980293)) (node (lf 69826572574827) (lf 1153014972625010702) (lf 69826572574827) (lf 69826572574827)) (lf 3326269)) (node (node (lf 12819243151) (lf 109957605818408) (lf 12819243151) (lf 12819243151)) (node (lf 134154915848402) (lf 1098994317085540366) (lf 134154915848402) (lf 134154915848402)) (node (lf 16443662515) (lf 1153025969352065062) (lf 16443662515) (lf 16443662515)) (lf 3277173)) (node (node (lf 100617327796375) (lf 1135023665873649748) (lf 100617327796375) (lf 100617327796375)) (node (lf 12986944728738600517712) (lf 1071979318270083114) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445854497302812360920) (lf 1044949469739221052) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 11544060000)))) (node (node (node (node (lf 1597573) (lf 954863182198366262) (lf 1597573) (lf 1597573)) (node (lf 16845791403) (lf 7822320307239519846454) (lf 16845791403) (lf 16845791403)) (node (lf 1990891) (lf 116010422599730) (lf 1990891) (lf 1990891)) (node (lf 2056427) (lf 8707908152260916215888) (lf 2056427) (lf 2056427))) (node (node (lf 149538950201352) (lf 1117024662070427760) (lf 149538950201352) (lf 149538950201352)) (node (lf 57729259970569) (lf 1144046255204073536) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621449416) (lf 747672308961034248) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3227925)) (node (node (lf 26940786663433) (lf 1080980466318344222) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125297806) (lf 9372063014101892137072) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762366017742) (lf 7010510435711887654948) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3457357)) (node (node (lf 62126769446953) (lf 136347495694376) (lf 62126769446953) (lf 62126769446953)) (node (lf 1826967) (lf 950356289404665892) (lf 1826967) (lf 1826967)) (node (lf 16980582645) (lf 1153051258388316202) (lf 16980582645) (lf 16980582645)) (lf 3473791))) (node (node (node (lf 1613957) (lf 1144021519950659638) (lf 1613957) (lf 1613957)) (node (lf 17114325175) (lf 9298086854736732602422) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 127558314950716) (lf 7852564517) (lf 7852564517)) (lf 139105000128748)) (node (node (lf 1499287) (lf 131948911853598) (lf 1499287) (lf 1499287)) (node (lf 119310502109321) (lf 9150539933640156676168) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792478797) (lf 7010591485112017682440) (lf 68726792478797) (lf 68726792478797)) (lf 3211559)) (node (node (lf 163830118498314) (lf 109962706092072) (lf 163830118498314) (lf 163830118498314)) (node (lf 62128917192781) (lf 1004403881100640264) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 8560118002699601379364) (lf 132507192107241) (lf 132507192107241)) (lf 3440993)) (node (node (lf 16308920467) (lf 1116992774689718326) (lf 16308920467) (lf 16308920467)) (node (lf 1777865) (lf 116009617293350) (lf 1777865) (lf 1777865)) (node (lf 16712130743) (lf 8560226095687728234544) (lf 16712130743) (lf 16712130743)) (lf 13087014942))) (node (node (node (lf 9740205152082650513412) (lf 139651063988288) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 46734412161093) (lf 9372080996614564446262) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 1098994321514725456) (lf 7449927719) (lf 7449927719)) (lf 9445881521099734106334)) (node (node (lf 10551960982613777367054) (lf 918834384642424862) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893197963) (lf 1117004865827766348) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091597) (lf 7674728314962298044424) (lf 139104396091597) (lf 139104396091597)) (lf 3309875)) (node (node (lf 11879686309) (lf 1116992771199516712) (lf 11879686309) (lf 11879686309)) (node (lf 696403) (lf 950352989393338382) (lf 696403) (lf 696403)) (node (lf 141303419314353) (lf 1153014974235623462) (lf 141303419314353) (lf 141303419314353)) (lf 3342701)) (node (node (lf 34638307680295) (lf 112161729544268) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321741) (lf 122606955495466) (lf 6510321741) (lf 6510321741)) (node (lf 141303956300021) (lf 7674728341350577111096) (lf 141303956300021) (lf 141303956300021)) (lf 13087014952))) (node (node (node (lf 1679493) (lf 1080977173353726030) (lf 1679493) (lf 1679493)) (node (lf 8412670170696942895236) (lf 113256140750912) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500509225) (lf 639585917903945736) (lf 66527500509225) (lf 66527500509225)) (lf 3219847)) (node (node (lf 15369347237) (lf 927851479636181022) (lf 15369347237) (lf 15369347237)) (node (lf 15906513101) (lf 9372026966613175435342) (lf 15906513101) (lf 15906513101)) (node (lf 13503521126143666995278) (lf 1153025967741452302) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3473729)) (node (node (lf 11476983951) (lf 1080976068271767592) (lf 11476983951) (lf 11476983951)) (node (lf 729111) (lf 116009885581332) (lf 729111) (lf 729111)) (node (lf 2007157) (lf 1153035864956862502) (lf 2007157) (lf 2007157)) (lf 3408249)) (node (node (lf 9076653869361651925158) (lf 139649520484448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 1004403883784994864) (lf 843877) (lf 843877)) (node (lf 9445854497302006923448) (lf 140751447654460) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 139649520787582)))) (node (node (node (node (lf 1597579) (lf 107214598307894) (lf 1597579) (lf 1597579)) (node (lf 16778674346) (lf 9298059833138968330294) (lf 16778674346) (lf 16778674346)) (node (lf 1990819) (lf 950373882933149752) (lf 1990819) (lf 1990819)) (node (lf 68726792364093) (lf 1153051260938453072) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3422724115) (lf 1135043458626453624) (lf 3422724115) (lf 3422724115)) (node (lf 99135754527527676485877768) (lf 7600977402648716738632) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449960491) (lf 8781397851398063046664) (lf 7449960491) (lf 7449960491)) (lf 3359007)) (node (node (lf 57727112241161) (lf 131948912312350) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523156041) (lf 116007603699720) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946225) (lf 1153012775078117412) (lf 62129856946225) (lf 62129856946225)) (lf 3539279)) (node (node (lf 16174686381) (lf 1135039055815114792) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002143725928598) (lf 122606552842276) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980549845) (lf 7674674293757002055728) (lf 16980549845) (lf 16980549845)) (lf 13087637534))) (node (node (node (lf 2617319431) (lf 116559171977280) (lf 2617319431) (lf 2617319431)) (node (lf 35738356260913) (lf 9150539923744552026166) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638241477) (lf 134154579509308) (lf 15638241477) (lf 15638241477)) (lf 14093884496544902529118)) (node (node (lf 1515671) (lf 100067101294622) (lf 1515671) (lf 1515671)) (node (lf 128107132035209) (lf 1144024264971386952) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429788193594314408036) (lf 8707691939896383438856) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3326247)) (node (node (lf 1417387) (lf 11543511080) (lf 1417387) (lf 1417387)) (node (lf 6510223433) (lf 950367282642059272) (lf 6510223433) (lf 6510223433)) (node (lf 141303419363561) (lf 1062939679261163556) (lf 141303419363561) (lf 141303419363561)) (lf 3539297)) (node (node (lf 16443187365) (lf 112161729380416) (lf 16443187365) (lf 16443187365)) (node (lf 761883) (lf 1004417077253636134) (lf 761883) (lf 761883)) (node (lf 17114783927) (lf 1153035865627951152) (lf 17114783927) (lf 17114783927)) (lf 138551552344094))) (node (node (node (lf 1138699) (lf 1117002671837872200) (lf 1138699) (lf 1138699)) (node (lf 46734412128261) (lf 1080973869248479296) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257863) (lf 1062977070374420584) (lf 15638257863) (lf 15638257863)) (lf 9408965512754617893054)) (node (node (lf 417827) (lf 1116992771199516702) (lf 417827) (lf 417827)) (node (lf 59928820162629) (lf 9298276018015710412876) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 8781587002582412951560) (lf 139104127590573) (lf 139104127590573)) (lf 3506487)) (node (node (lf 1062946280693907620) (lf 112155286831144) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728659) (lf 116008006680590) (lf 1728659) (lf 1728659)) (node (lf 9445818464107210014896) (lf 8560081975002093977638) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3342703)) (node (node (lf 101717107957927) (lf 113261241172046) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369933) (lf 1004410480452206634) (lf 8389369933) (lf 8389369933)) (node (lf 141303956299961) (lf 1153051259327840312) (lf 141303956299961) (lf 141303956299961)) (lf 100067102187574))) (node (node (node (lf 2080497675) (lf 1144027568137027662) (lf 2080497675) (lf 2080497675)) (node (lf 98531217785703672605851654) (lf 1144027563506122816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 936823494652624904) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3318163)) (node (node (lf 10847144912192706764834) (lf 1117002666804314142) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 61028331806735) (lf 1117009263874277460) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175194347) (lf 1153035863346249742) (lf 16175194347) (lf 16175194347)) (lf 3178821)) (node (node (lf 16040419471) (lf 954876376337989672) (lf 16040419471) (lf 16040419471)) (node (lf 974871) (lf 122608700391444) (lf 974871) (lf 974871)) (node (lf 68727329300565) (lf 1153051258119880742) (lf 68727329300565) (lf 68727329300565)) (lf 3506553)) (node (node (lf 1515577) (lf 1144052855360962684) (lf 1515577) (lf 1515577)) (node (lf 942183) (lf 950367285326413872) (lf 942183) (lf 942183)) (node (lf 8389615731) (lf 1099008059235991612) (lf 8389615731) (lf 8389615731)) (lf 100060054945846))))) (node (node (node (node (node (lf 90119) (lf 918834384642424867) (lf 90119) (lf 90119)) (node (lf 1405158271937331240) (lf 100062001102902) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1990885) (lf 1044957720908464176) (lf 1990885) (lf 1990885)) (node (lf 16980599027) (lf 1153049060707205182) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706439) (lf 1144030866671910996) (lf 13892706439) (lf 13892706439)) (node (lf 13893165191) (lf 1144030862041055296) (lf 13893165191) (lf 13893165191)) (node (lf 132506789388489) (lf 7010501413119470108680) (lf 132506789388489) (lf 132506789388489)) (lf 3293455)) (node (node (lf 15503515783) (lf 1080976068271767582) (lf 15503515783) (lf 15503515783)) (node (lf 100949364644899552838074382) (lf 9298276022413756923988) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114734831) (lf 129749620326420) (lf 17114734831) (lf 17114734831)) (lf 3342661)) (node (node (lf 1071961176731369638) (lf 1144027563506122792) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 2023641) (lf 129756532932628) (lf 2023641) (lf 2023641)) (node (lf 136905641320661) (lf 1044928579018129450) (lf 136905641320661) (lf 136905641320661)) (lf 3391869))) (node (node (node (lf 2483200005) (lf 1116992771199516707) (lf 2483200005) (lf 2483200005)) (node (lf 173731159212093) (lf 8855355989767643299894) (lf 173731159212093) (lf 173731159212093)) (node (lf 7852597349) (lf 140751649833016) (lf 7852597349) (lf 7852597349)) (node (lf 14020088509751603462204) (lf 1153055660595642472) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1243039678052057092) (lf 11543052318) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 128107132035271) (lf 927851480844189768) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846282987) (lf 6789194527430081380360) (lf 16846282987) (lf 16846282987)) (lf 3178789)) (node (node (lf 57728185999397) (lf 1135039055815114782) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436465225) (lf 950352988990685192) (lf 5436465225) (lf 5436465225)) (node (lf 62129722695729) (lf 792723698397610020) (lf 62129722695729) (lf 62129722695729)) (lf 3424599)) (node (node (lf 1378164161560985618) (lf 100067101376566) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 6510288969) (lf 1062972118612672548) (lf 6510288969) (lf 6510288969)) (node (lf 8121147447) (lf 1044931877553012784) (lf 8121147447) (lf 8121147447)) (lf 4496818206))) (node (node (node (lf 13355786375) (lf 131954482479168) (lf 13355786375) (lf 13355786375)) (node (lf 1441187619047669808) (lf 1135007169977778230) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443547845) (lf 1071979319612260414) (lf 16443547845) (lf 16443547845)) (lf 141304358985975)) (node (node (lf 14564139145) (lf 11543511070) (lf 14564139145) (lf 14564139145)) (node (lf 8560262142083443769480) (lf 9372081006510169096264) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057873101) (lf 936823494652952584) (lf 132507057873101) (lf 132507057873101)) (lf 3326251)) (node (node (lf 1400971) (lf 100059853537320) (lf 1400971) (lf 1400971)) (node (lf 132505178595529) (lf 1044951121154342920) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191877809) (lf 8707800041680603316260) (lf 132507191877809) (lf 132507191877809)) (lf 3178857)) (node (node (lf 16376070308) (lf 136350985551936) (lf 16376070308) (lf 16376070308)) (node (lf 1827019) (lf 1098994318696153126) (lf 1827019) (lf 1827019)) (node (lf 66528305946681) (lf 1153051258790969392) (lf 66528305946681) (lf 66528305946681)) (lf 100060054863912))) (node (node (node (lf 1400971) (lf 1080976073842098252) (lf 1400971) (lf 1400971)) (node (lf 125907840344261) (lf 954875276826345536) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 1099008065611399276) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 141304291885304)) (node (node (lf 1351717) (lf 113254932676638) (lf 1351717) (lf 1351717)) (node (lf 12249124504285802504266) (lf 9150539936938691559502) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9298240007368015970476) (lf 1153049057083326472) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3195197)) (node (node (lf 12819243175) (lf 136347495432232) (lf 12819243175) (lf 12819243175)) (node (lf 102762974726248130400632852) (lf 1044957718626762766) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 1044926379994873894) (lf 7852679219) (lf 7852679219)) (lf 3178869)) (node (node (lf 135802102669479) (lf 116559776055380) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827023) (lf 1062965521945559082) (lf 1827023) (lf 1827023)) (node (lf 141303956185305) (lf 1044942872669356092) (lf 141303956185305) (lf 141303956185305)) (lf 13087637568)))) (node (node (node (node (lf 1106053) (lf 927841584031490102) (lf 1106053) (lf 1106053)) (node (lf 16711622839) (lf 1144014369366474806) (lf 16711622839) (lf 16711622839)) (node (lf 1990887) (lf 1098994319367241776) (lf 1990887) (lf 1990887)) (node (lf 17114816747) (lf 8707800059272789360708) (lf 17114816747) (lf 17114816747))) (node (node (lf 5436219407) (lf 138551552344160) (lf 5436219407) (lf 5436219407)) (node (lf 57729796874309) (lf 139646433230912) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110461640) (lf 1153011673687425032) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3522833)) (node (node (lf 22542605918217) (lf 113256140750878) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717199) (lf 1144050653250650208) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114718439) (lf 6494001601647080685604) (lf 17114718439) (lf 17114718439)) (lf 3457353)) (node (node (lf 1071961176328683662) (lf 1135023662652096552) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1728663) (lf 1004393987374891044) (lf 1728663) (lf 1728663)) (node (lf 16443662549) (lf 8781587021274110623786) (lf 16443662549) (lf 16443662549)) (lf 3383707))) (node (node (node (lf 11074084997) (lf 1135007172595253302) (lf 11074084997) (lf 11074084997)) (node (lf 69823350956063) (lf 7822347328837284118582) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315693637) (lf 116012436029500) (lf 7315693637) (lf 7315693637)) (lf 1153060609606975724)) (node (node (lf 3691241495) (lf 112155286634526) (lf 3691241495) (lf 3691241495)) (node (lf 128107132035269) (lf 9371873840927309676616) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 1153018270757289992) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309861)) (node (node (lf 57727649128457) (lf 1144052852273938462) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750395977) (lf 828737103797354504) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510795824) (lf 1153018272636338212) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3318163)) (node (node (lf 1990835) (lf 954863188104085558) (lf 1990835) (lf 1990835)) (node (lf 16711885013) (lf 1004396186532397094) (lf 16711885013) (lf 16711885013)) (node (lf 16712130803) (lf 7674701315354766327856) (lf 16712130803) (lf 16712130803)) (lf 113262784528414))) (node (node (node (lf 7305658333200028598407) (lf 138551552344128) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1630403) (lf 9372026953419035902006) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 1062965523690389572) (lf 7449944167) (lf 7449944167)) (lf 141304358953151)) (node (node (lf 10551960965571011592206) (lf 139649520484382) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893214411) (lf 8855392030659290234956) (lf 13893214411) (lf 13893214411)) (node (lf 139104396091621) (lf 7674701293364533772296) (lf 139104396091621) (lf 139104396091621)) (lf 3195187)) (node (node (lf 11611234469) (lf 954863182198259752) (lf 11611234469) (lf 11611234469)) (node (lf 131955422773452) (lf 116008006352910) (lf 131955422773452) (lf 131955422773452)) (node (lf 141303419347153) (lf 8781695104366632828964) (lf 141303419347153) (lf 141303419347153)) (lf 3195245)) (node (node (lf 34638441930791) (lf 1117002670294368328) (lf 34638441930791) (lf 34638441930791)) (node (lf 2056395) (lf 950357389318963242) (lf 2056395) (lf 2056395)) (node (lf 113643491687329514818043960) (lf 936849882932019256) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 6442778659))) (node (node (node (lf 1679499) (lf 1144026468625399884) (lf 1679499) (lf 1679499)) (node (lf 8412670172896167502018) (lf 1135019264605519936) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642313) (lf 140753864646772) (lf 66528037642313) (lf 66528037642313)) (lf 3162371)) (node (node (lf 10773348921001831055364) (lf 136347495432222) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906480331) (lf 1135020364117311566) (lf 15906480331) (lf 15906480331)) (node (lf 69826572574823) (lf 792711603769704462) (lf 69826572574823) (lf 69826572574823)) (lf 3350935)) (node (node (lf 16040583345) (lf 1144024264971190312) (lf 16040583345) (lf 16040583345)) (node (lf 134154714497220) (lf 140751649488910) (lf 134154714497220) (lf 134154714497220)) (node (lf 16577880243) (lf 8560226090190170095654) (lf 16577880243) (lf 16577880243)) (lf 3309941)) (node (node (lf 135801968418983) (lf 1144030865128407124) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585320401457348696) (lf 1098994318964588586) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445854497302812360888) (lf 1062963868517138492) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 13087637600)))) (node (node (node (node (lf 1138823) (lf 954870335600754742) (lf 1138823) (lf 1138823)) (node (lf 12752142506) (lf 900819987475267638) (lf 12752142506) (lf 12752142506)) (node (lf 1925315) (lf 1071979318806954034) (lf 1925315) (lf 1925315)) (node (lf 2072701) (lf 8781695128555888640080) (lf 2072701) (lf 2072701))) (node (node (lf 149538950479886) (lf 1135039060579942512) (lf 149538950479886) (lf 149538950479886)) (node (lf 57729796874249) (lf 1135043453861691456) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 7010510420318724866056) (lf 1925227) (lf 1925227)) (lf 3277077)) (node (node (lf 57727649128487) (lf 1117009263874179102) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125265038) (lf 9372081028500401651824) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 7674593222366639472676) (lf 1974385) (lf 1974385)) (lf 3359055)) (node (node (lf 7583703081) (lf 138546787385384) (lf 7583703081) (lf 7583703081)) (node (lf 2023623) (lf 1004399484933111844) (lf 2023623) (lf 2023623)) (node (lf 16712114405) (lf 1153019372953288752) (lf 16712114405) (lf 16712114405)) (lf 3506559))) (node (node (node (lf 13221798021) (lf 109964249595968) (lf 13221798021) (lf 13221798021)) (node (lf 2089151) (lf 9371873831031705026614) (lf 2089151) (lf 2089151)) (node (lf 6778560549) (lf 129756532932668) (lf 6778560549) (lf 6778560549)) (lf 140754468897004)) (node (node (lf 12282159251) (lf 136347495235614) (lf 12282159251) (lf 12282159251)) (node (lf 128106595131529) (lf 9298113886230101524552) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930661) (lf 7231952413996934955016) (lf 68727060930661) (lf 68727060930661)) (lf 3227943)) (node (node (lf 163834346430498) (lf 112161729380392) (lf 163834346430498) (lf 163834346430498)) (node (lf 6510223437) (lf 116007604027400) (lf 6510223437) (lf 6510223437)) (node (lf 141303419363565) (lf 1153022670682914852) (lf 141303419363565) (lf 141303419363565)) (lf 3473761)) (node (node (lf 12416606373) (lf 1135007173199233078) (lf 12416606373) (lf 12416606373)) (node (lf 2040025) (lf 122606687060006) (lf 2040025) (lf 2040025)) (node (lf 17114783987) (lf 8707800048277673082928) (lf 17114783987) (lf 17114783987)) (lf 131954482479134))) (node (node (node (lf 13490004103) (lf 918844288233209928) (lf 13490004103) (lf 13490004103)) (node (lf 42336097181701) (lf 918844280247222336) (lf 42336097181701) (lf 42336097181701)) (node (lf 6912794663) (lf 140751650029648) (lf 6912794663) (lf 6912794663)) (lf 9445881521099733975230)) (node (node (lf 303139) (lf 954863182198259742) (lf 303139) (lf 303139)) (node (lf 8634004080183119200394) (lf 1135019264605683788) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104396091565) (lf 9002893888271801679880) (lf 139104396091565) (lf 139104396091565)) (lf 3359031)) (node (node (lf 130304007577765) (lf 1135007169977434152) (lf 130304007577765) (lf 130304007577765)) (node (lf 1745107) (lf 1004396184921784334) (lf 1745107) (lf 1745107)) (node (lf 132506789224625) (lf 6789194543922755797030) (lf 132506789224625) (lf 132506789224625)) (lf 3162479)) (node (node (lf 93696104730989123407855638) (lf 1117004869317623884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402717) (lf 950363986388828202) (lf 8389402717) (lf 8389402717)) (node (lf 136905775554793) (lf 9002947957855609290808) (lf 136905775554793) (lf 136905775554793)) (lf 136350381572136))) (node (node (node (lf 1679533) (lf 1117005970372755534) (lf 1679533) (lf 1679533)) (node (lf 8412670172895966150788) (lf 1080977167783411776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751488355205487820872) (lf 7674485120582419595272) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3252619)) (node (node (lf 1026915284114751620) (lf 954873077803057182) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15906480325) (lf 9298276019115222040654) (lf 15906480325) (lf 15906480325)) (node (lf 13503584176538450182222) (lf 8560226076996030562318) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3506497)) (node (node (lf 16040419495) (lf 1117004865827602472) (lf 16040419495) (lf 16040419495)) (node (lf 778263) (lf 116010288283668) (lf 778263) (lf 778263)) (node (lf 68727597867123) (lf 8707908129171172032550) (lf 68727597867123) (lf 68727597867123)) (lf 3424633)) (node (node (lf 9076653869361651925142) (lf 1144046258291196016) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876645) (lf 116010288382000) (lf 876645) (lf 876645)) (node (lf 9445854496202495295672) (lf 1062977062656868412) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 139651064365182)))) (node (node (node (node (lf 1597587) (lf 1080963973643681827) (lf 1597587) (lf 1597587)) (node (lf 21206925373) (lf 9371846809433940754486) (lf 21206925373) (lf 21206925373)) (node (lf 1597603) (lf 1004417078461595704) (lf 1597603) (lf 1597603)) (node (lf 14020088513050675347548) (lf 1153052360450097232) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12013723795) (lf 1144050655733727352) (lf 12013723795) (lf 12013723795)) (node (lf 99135754527527676485861384) (lf 918844281589432392) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040960235) (lf 1153012773199069192) (lf 16040960235) (lf 16040960235)) (lf 3440927)) (node (node (lf 31339370061861) (lf 136347495694366) (lf 31339370061861) (lf 31339370061861)) (node (lf 53331750412365) (lf 122604673466376) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 765702100633337892) (lf 62129856913489) (lf 62129856913489)) (lf 3375445)) (node (node (lf 16107577516) (lf 1144046255204073512) (lf 16107577516) (lf 16107577516)) (node (lf 1777753) (lf 950373881590972452) (lf 1777753) (lf 1777753)) (node (lf 16443547861) (lf 8560118009296671146032) (lf 16443547861) (lf 16443547861)) (lf 100066497314846))) (node (node (node (lf 2617368583) (lf 116561319460928) (lf 2617368583) (lf 2617368583)) (node (lf 35738356228145) (lf 9298113876334496874550) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638241445) (lf 17181597756) (lf 15638241445) (lf 15638241445)) (lf 14093884496544902398014)) (node (node (lf 12416376969) (lf 11543248926) (lf 12416376969) (lf 12416376969)) (node (lf 8560262142083443769540) (lf 9298239987019668127816) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429788193594314408012) (lf 8781478916191355863048) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3162411)) (node (node (lf 11611234443) (lf 131952938975272) (lf 11611234443) (lf 11611234443)) (node (lf 7583965257) (lf 936823494854443016) (lf 7583965257) (lf 7583965257)) (node (lf 132507192074449) (lf 8560145024297365651492) (lf 132507192074449) (lf 132507192074449)) (lf 3162467)) (node (node (lf 12349489316) (lf 113261241024576) (lf 12349489316) (lf 12349489316)) (node (lf 1007691) (lf 1044957720237375526) (lf 1007691) (lf 1007691)) (node (lf 16577781943) (lf 8707908134668730171440) (lf 16577781943) (lf 16577781943)) (lf 139651063988254))) (node (node (node (lf 2885804043) (lf 1144024269602144328) (lf 2885804043) (lf 2885804043)) (node (lf 97926681079912863791333380) (lf 1117002666804314176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 1071984269629177960) (lf 15638257831) (lf 15638257831)) (lf 141304359002361)) (node (node (lf 1351843) (lf 1135007169977434142) (lf 1351843) (lf 1351843)) (node (lf 59929625468997) (lf 9372062994310682837068) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127393965) (lf 9002947931467330224136) (lf 139104127393965) (lf 139104127393965)) (lf 3211577)) (node (node (lf 11879669927) (lf 113254932676648) (lf 11879669927) (lf 11879669927)) (node (lf 1744981) (lf 122605076447246) (lf 1744981) (lf 1744981)) (node (lf 8892402629997261095088) (lf 1153018272770555942) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3375473)) (node (node (lf 105015777091751) (lf 1080977171810222158) (lf 105015777091751) (lf 105015777091751)) (node (lf 794719) (lf 950373881993625642) (lf 794719) (lf 794719)) (node (lf 136905775456441) (lf 1153052358839484472) (lf 136905775456441) (lf 136905775456441)) (lf 107214598930486))) (node (node (node (lf 2080497671) (lf 1117009266760155220) (lf 2080497671) (lf 2080497671)) (node (lf 13893181639) (lf 116554675683392) (lf 13893181639) (lf 13893181639)) (node (lf 136905372803303) (lf 6125057697579801018376) (lf 136905372803303) (lf 136905372803303)) (lf 3350935)) (node (node (lf 10847144904496058220550) (lf 1135017065582231582) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100949364644900102929465414) (lf 1144030862041153620) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735783) (lf 1153051256509267982) (lf 140203907735783) (lf 140203907735783)) (lf 3195205)) (node (node (lf 12819161231) (lf 113256140750888) (lf 12819161231) (lf 12819161231)) (node (lf 103367511432038938879508502) (lf 116012436029460) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13724936103172250681444) (lf 792726996932493354) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3539321)) (node (node (lf 35737953558569) (lf 900819985864589366) (lf 35737953558569) (lf 35737953558569)) (node (lf 942187) (lf 1004410480854859824) (lf 942187) (lf 942187)) (node (lf 8389615723) (lf 140753326932028) (lf 8389615723) (lf 8389615723)) (lf 107214598045750))))))
set_option maxRecDepth 524288 in
private def p26904 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10c421a843719b6337c66a856d049a1084264848d091e175c73881ed00960422750c43109793a7e06b842b01e13a7602681089d37060c63b45f78a4e066a2f7c5ef070e17da74cc0db0d661afc07f8e97800e04e2741c241033519463288cce8ceb1ad433a86c1026939fe24e8cdc8cdf19bc00645818b023262339c67300191dbe3b886e88ecf02740d3467181b203f407f81d5007e333c0bc8c768b0303640e780fd01f6115401f8cdd02fa31da213c54919c109de12682f704ed05463388cdf084e32e42c0815118fa19c466f803719aa0d840118427197206dc65880dd013a3a0a328c23d043d05463388cdf084e32e40a885818ace16020a8c427197205442c0c1b71961054663e80dd0342027473f815083a31604053867d0edd05463388cdf198e054466d861b085a31f43a687670b020d7c1b08cd5049a112c13b82d903a2130424d8ca282a331f42138cb90ce2337c06f844501ee05440db8ca31962036c2b3809d034e194436887710d8519de33b8e958dd2087a740c45f02121234025804d0bce176c1ce4751849a09da33cc7510cf23a020e8c24d0ce2337c6638cdb0c3610b40e88cab01be2d045a284c10986125c28b85271c6a336422c8421091a123c2d782a30ae60f3c306851502fa0c4a740c6eb04411db622c848c8e071c0c3ad876c884f07446558cc7048219c466f80331d02053c0ad8ca319b6036c30d8651084e0882740c1d11956331c12080df01ee10fc66c812d126519c66638671029e3a02743c7830d953a0622481d11956037c07b81bd0376008c63e8cb91962090404e8b43843e1a5637486770d2a028a338c44901be3a3465180db03a232ac66386510d7e06f43388cb90dca1d56120821e8cff19fc3aa4b3f8f021aca3b5c4590bc212323b4c6770d6d1cfe24d81368e4f138438cc4a109460f42341c6b30f021b22340c62d19c1194609b849b02b6336a2b2c6b504471e0c36041d183a23a1c0e8822301b61942111c1551cfa33542b28cdf1d0232e406f803301ee10fc2228cd919b617146638c7d06c210cc65c823b0c36160c3b586770dd2088a2b2cc7d02aa3a0465c81bb1962331c04e81cb0476068c2b286cc8ca3057c651457f813a068a2b2c6710dca087a213ce8b0dc9074601981d119be11240aa82df81be03da131c55119c1074664c815501be3a540e88cd9087e3a320e8c1551d0232e40e78ccf198e0364229811b03a2185c30d8cdb19c211142a884e3092e1294651816d18ee017c73c81d38d6a19d4360813883a305547408cb90236114c2e2842718fa15fc23e828b0ed2160c3b386710d6605547408cb90b8a109c63e811b08a615fc23e828b0ed2160c3b686790e0611e40e981d1039e15d4328829304c63352149c24d006e112c139426398fa0a2c3b481551d0232e408d84270aea2d0c59f8b410492094c0148293051a098c1bf87250e4e1a0c34087310e321e4c1b7856519b60b7c1f589e68acb1d5c39f851708a6109c06c8b43088a139424b849f094a100466e8ca30aca39e431f84f7059a0c02328cc7d05b2194466a82490052098a328c1551d0232e40e78ccf1682093401b844b04ea0db41d7865105ee336a328c5170a32338466e86510cd51da61af836119aa093401b844b04e915fe0aa8e81197217142138c7d0e9219d43a787690b0615fc1af836107fe33541268037089609dc16c82f70982336a74acc9918fa05547408cb91cfa3354124843300520d847498cd90b8a114c08d8e950b06185c74b86b30ce21bf43a3826308f20b6428b84b909ce336a74bccb90236114c34cc0d901f919f633e86989d2b046c22980d90ece19c435980fc9d270554748c43f1d1f037c746c03301ed3a2e3c086be9d131ad43c186ce9d0f059c6674e85875a0db2380c7710e013a0673e8cd51d02008c63e81b7037a32c466f80dd013a159c1b08e83814e39fc3484e819cfa335406f80f7036e06f4211844518fa32c466f8cc719b602741b080dd0ace186c2c087671cff19c436681a69cfb037c01b844b01ed39ee3b886aa8e8710c401380f089d319dc3a1840089cf139c20284e89cf3036c01f80fe9c5b1a24554c78f0d392a767168a9d15420c8c5544a9d86720cb454e4e779bb237d411d8e049c5b0cfc19983271595389e7168e269ceb00f422980fe99af0924015826304be335c147836118f9335e66f828f19ad38b671585191c5922de07981c6916b16942e888ad848e1ddc3bc86f2892b125445688fd08e223ea3bdc77b0e1f1d8c3874495892a22dc23788b4892b11cc23a89248927125420184929ce7045c0858c8a9cab0f9c72a4e7185660a8c1ce4bff97fe2ff41ce4e6f843a0b2630a861308410b0e1648385058539b6327866a9cd712a425383d09cd30b4c1e884a70631399e1da80c89ccb1ccc731c7890e4139863c487329cbf0b341714e5d85aa0c62323c3e9073a191c1e8437786fa0ddc31f4e5b87ce09fc1678343062539663058e57827a086a72ac27f062d394e30886589ca3182c31a4e4f859e0be2726cc91194e046c6564e4b8c7e3926351873b0f2d391e24d84bc9c8b113c24e84f49c87132c26d84209c83133426e84209c7f08ac71c4e3d87be0e841e983ee9c770f5419b83f09c7302bc0684e3787aa0cdc1714e3599ba336c28e8caa9c6701a41e84e3181b604da717c0d701d9) (q (ReplayFast.packedGroup 6 0x333c0268cb102a2322465181d318ee05a464c865103aa1b0c3b883f901ae1dba0e9c0ef03a60544644867107fa10ac66c843119b601ec0c78ed719ad074e33883fd07ea03bc667804d1962054464480d702ca05ac0b88ca3193231dc0ea803f00be074c080467181de333c0268cb102a2322406b83fb0a8232640ea867119ba05940b88ca318ee00fc02f8675020119c60a88c8901ae150464c83fb009a32c40778ccf03aa1274651816318ee00fc08086b50f061b3c1ff81a48a83057c0b58e7f19450ff60778ccf009a32c40a88c8901ae1d9c1fe81d50396326465c815f02d605a46518cdd18ee113c02f8cd9027617943618cd70ee2336c355867087fb11340a88c8901ae0ff466e816502d605c46518c9918ee114c01f805f19b204ec21d85410d861dc435b80fb021a3a9424643fd87fa013465881511912035c22a8c9902be05a46518c7700be04ec36187710edf1b440d247679d7201346588151191203bc66780d701e21a9c3c086b30d7e04dc75d8ca31932058c0ea8ec518ed160674b810081df03bc2c08ca281df03bc0a88c8902c205cc655810b1931160607781511912035c2c087710d863b54655810b193206040bf8ed08ce3054464480d70ecd16062c086ab0ce11d9e3a18c7c800b03c400281a68ce3054464480d71d7203c22c0c6d1009a32c40a88c8901ae0fe409ac76718f903be0a88c8901ae03bc64c8173030205fc6518cdd18ee3b2436187710d563b02077c0ef194605446448ec10d821a9c63b8781030a3a62077c04d196205ec66e84550ce23adc359404d82a232240268cab026a328c5a086a70f021acc0778cb90ede333c08f8581026a328c0bb81511912013465581351946331c5a086a90f061b2c0778cb90ede333c11f811f0336145c35587710dd2088430b8cdd1c6a14842528cd908723ac207ec1cf08aa03f209ac0ef1972013465581511912047c06b8ec316821a9c3c086bf1d5e04d464c805f1d353b0e0a88c8901ae337424e81370d861dc43558b4181de32e40a88c89009a32ac08f8ec08edf03bc65c815119120134655811f01ae084c6518ec10d4e1e0435f8ed301de32e40a88c89009a32ac08f8ca31d821a9c3c080d703023abc64c404d809a0584651876f02a232240b3816d1d8632623b7c04d01de32e40a88c89021a059c64c41ed8ede1aaa026cccf03da03bc65c80e502a232245a08b450352331c11d89a71266073c10181271932271c66c83b708be0424026804b073a176c6704ed9876e032276bc5e119c13ade3c086a71d81335e2a6843908be12320f6c1ed0296328a0f5c45b0ade07ac32785db0b8107b60778cb902a232240f68cd7193107b60a88c8901ae05a463b805f026a1b0c3b886ab1d6e07b2768ccdd18ee3b2624e81389d83054464480d71d81335e0868cd702da3b0e63b86c1807e035c36080ff07ea0fec075853b02711b0606b86b30d6a1e043c186a70d8203ac1fb813899af0544644810d01ae333c0e78cd70f021a9c760ceb901d11bae3ad86ea8273017c09c41ed81de32e40a88c8901ae03c4074842b021a33640f68c989d3f07bc1ce40fd81ae043407e4cd78d661afc761465182a2322406b86508e0b0fec08040ef82a2322475b80ef19b6054464481b919be10d406b80f10d561dc43748ec1198d14ee74586a681df14ec07746519d7a3b2409a453b8ca2054464480d7094208543058ca3037231f466f8027086a03c435386af0f021cbc35f87051d7a337429d815902a2322466f843509c6139c221843905b2335466b8cd881df2d045a28ecb01dd098e397870481df19440ac8e9f094a19440a88c8901ae057c0b281631932337463b8455007e098c2728423088610e466a8cd90056044407780ff1d9b2cfc3534e9f9d9a008c651865104363b4474f86a70f021afc76ac1511912035c0b78ed39cfe04da74fc1511912035c74f8cd908721394206848d0bca337c21a80f09da3054464480d70a9a14ec66c8cdd1d3e127435387810d7e04da74fc1511d3e3222767c0d701e13b3603c8b41168a38ca756c6ab0ee23ab2765c2ef07a13b2602f8cdd02e231da763c2ed07a13b1601f81009d8704dc09a83fb000e0402760c61b04493afe24d84c09d7705ac0af8cdd1d7a328a759c5191d653ad614180209d5b1ba41124e8784920d841304651995605446448651021632640ee80e50246336422f8109009231dc00d80d7035e06e463e8cdf004e10d47438ca301e2052435386ab08421e043b884390d7e1ba47568cda9d0f035c02f81350d861dc435580f08ca3194475a8cab0ca207740728b41168a05dc0b98cdd199e331c74385171c6a148466c8ce108723a02755c05f1d553ad66518eb50d4e1e0435f8ebb00be31dc0c18cdd1d7b12747184e879d6a08f43548e8703353aee0a88eab1911194632887810d4e3ad60a88c891d6a06e466f4eb982a2322475bc02718f93ad606b843501d519463288cc69d33337422a849d1d313ace24c84bc8ca3054464480d7195631f401380e90d561dc43748c991d5e19446514eb1827a138a757c6bf0d6604dc09a83fb000e03fa328c2130ca13ab60a88c8901ae1cfc6518213199e331c11e861b044119de33b86aa9d57035c09a4ea98a2e1382753c3ad07393a962f28cb89d4739c424741ed88be03840a88c8901ae2d045a280f10846) (ReplayFast.packedGroup 6 0x8d430884fe92830f8c725493d9d4a1732359c3e30d651ce616783d081ef1ce407b86111d7613fa499c2cb07a1229e283866c81ef251475d893d126603dc11788a681ef03dc4a085a507521ce43858eb912853aee11987388e170f7c1eb85fb0e151dc63b881c3089206fa0fac7890ee907ce0f9839b03e939fe73f85c89c97392c0684eb98c1613fa75bc3550af60d9a077c23501dd074e06881d3048d3ac60d4820b03853a9673187748a830f7c1d483d70a813a161ab8e84927f0d5412a83628daf1e3c36b493b8e0a1dca49bc78f0e4a0dfa498c5b70b76108239cc93d01ee25041d483df126224cc10085a7114e02bc115893712860f5c1f787310e721e3c39d86d70efa075c2e681a10aea15ec0e1893b018a32aa49bc9331262229c11580f7128208041ef83a9015e33541238199127e24dc33089451d4a1e3c34e878d1c723abe1e186b89d4b03dc4a083a9126224cc10085a70ee61cc42e68e3d0aea24ec74ec35707620db249bc9331262229c11580f7128208041ef83a9015e33541238199127e169c3058cd70c6615d426a85cd126e1ddc1ea87790e6a0fba66ec611046e086237cc6fb0df1336e3ca871b8ec61c6a63bc59d0c6124d61f2823119b91c2e31f870b07dd1a8e1d5846f0ba103de07b893c87d70e9c19d83ea81ef31dc35189310b6a03dc1c487c18466109a1cfc2c9073d1ade1ad83d0873f08cc10c821b03661ada07bc9330f82251463b80f70d4624c42da85f3114e08bc2348cdb07c63a744a186690bf60f5c2a9848b0aaa0e7c49a87310e6a0e9c19e878f0ef21a743c6870d0c7e0ddc1bc80d5053a022c1198dae9d3b24cc66d80f70cca24fc0cc83411d3a0e84655893a9d3b336c332893f0f82251463b80f70d4624c42da85f308d20f8c1f987390e761d942998e9b89623942351c9330f82251411686a3114d3a66719802099b724f449980f718ee335c4a18cdb12623a5e2da8e8d876e17c273fc379053939862fd86b899bb17ec66e8e389c930e9c19e83ec99331bc437b878f0e761a7439c8c9901a11a9637d86a49c6b06a4715c5b5046607da36dc7790db5337e25c8e2a999f16cc2d7842098ef24cc4538c770f822514117893d0d471f044a283e301ee333c35c878d0f2e1e3c39d87310d460e7c1de8e3899bb392435c4cdb8f82251407b85fb07ae1b34385839e84cb09940684cd78c1618c266ac6f10dee1e3c39d869d0e7203441de83ee999f1f044a283e301ee0f0c1dd8e390c1e0e7a0d1c1a30f1931de10689308f831f04499460f98ee1a72306c60f0c1a1082658c35b0c1a15ca1cfc3df1c7a0fbc49d839f19570d5c1b6436986ae0da249cc73b0e711f063e088a6894b121425247c181ee1f044a186050cbe18c23e0c3e50b621f0449f8199127a0f5c1a083f10e7a1bec34786111272025a651c4eb0a611f0e10885f08f830edc2d883e901ee1f043e186630bda1214252860d0b0932661ba83ee92730fa40408939046e144c32e4c898a16143c21040f781ee25142d883e90c2208dc32e80f7128a184411b87c10f86086c63ec4ab0a1e16462c4859708411616283865489f3198c2d883e90b0a164430284f889ff06a410c44f98caa13e427f84208ce30f8c3384c778f1e1cc2338c3ef0e621e3c34e878d0ce103de2cc893b114e08441db85950b2e250c3e0893d0ece24c405a81a9019206fc01780f6968308cc10c47719d1a06fa3b7c7390e761bda3b3c5fb1c7a1ae4385c7310e0b1e3c3c646d38c161b4626a86328d9f06a410681f68d9b0f8c2d6822d0c7d1afe3988e3c8d730f8c2d682310c7d1ade0a484208d6718fc3c6878f0de2090a355c27f058d188e27186228d031e243c346778f121c2a33ac3e30bf6054431f87870f121e42338c0d106fa18fa328c2370cad160622c86548a83188c1f784e39cc21e1a252c5b107d211fc210860f09f21952213c1a903ed0ffe2c2859108410ff639d86a287f317341fac7390e761df2132c24303a71a740d1c78f0de105462fd862281db00ac0764137875a0daa09ac26506d503c62328463073903be30885bd0cad002607084651d3900160028cab009a32c40a88c8901ae03c466c81231d821a9c3c086cd026a00146558151191203c466c81231d821aa43c186cb0d4e1e0435f8009193203bc66780d707fe04dc651817719ba14840cd823d198d03c60a88c8901ae074c0d18423087a03c40158cd4834731f40e980091932068c65c845f02a2322406b80270e8603c466d843519be1794213848c83a703bc66780051956331c11e86768397050421041a381de333c0028cab198e08f40268cb102a232240e5811f1d821aa43c186df040d00260028cab02a23224085804d196203bc66781d501ae3b0435387810d661b3407d80090345069621c848c829b10ec2464101887a39c42484005809a32c40a68cdf0ace0544644843501ae040465181a5193205a42a08c7700be04ec36187710d561b4400241a58202328c0268cb1029a337c2b38151191203bc66780d703aa0694369875b0d721b140e98c7702e2337424e84550b01074e02f803f0e0a04ea080c04d1962053466f856702a232240778ccf01ae058c0af816518ee326466e81d5007e11540d28e89020105360a88c890ce20ff421184310856336c66c854d03a60534252868109c5074e33883fd01de))) (q (q (ReplayFast.packedGroup 6 0xd8c1298f73858201bc141827f01111f0e1da87c3073608447334d5b93860f4c1d08d5b1baf178c2f0875d8eba399a6adc9c3138a0d0400287e3042219a41f483b51eca399c244848301ee067c05a80b30212065c6eb81191ab53dc6287850b07fd3dbe32f86050b6218bc2f686550872127c2724f6d872e0c627b5c03504e53da64df827f059e14241884f118b7a3c4279bc3471e6d3d9e386829a9ecb17bc2f98f638b6219a27b0c2e71ebf0efc30f475d87660e641cd82c50eba17ca7aec08107c13d6e30886569eb30c0c7abc71b0d413d562fd86b88c1326f4731825306c63d4c2ba86090c6e110c2724f539cc61c4c1b185750c6a3d4625882e89e9f17ec31e4f4d86fa17327a5c3970be93d261e082e29e8f0efc31e4f4587860f8a7a1ce3300f13d0655487051db73abc76d467b80f6020433d4f3f85a613ec18847418e821d22794c5fb0b4a18f20d5c0b7035512de25b861e8d7308c479486b89e7b1b9c10f4f3b8b2a17ca79cc5a507c53cde13f83129e6b0eb476e4f3384aa3c8a798c5a30b623cc2795c27904fe3caa798c70b13951d762ba875c9e5f16943854f2d84f60c02795ce75137d1d761298362817302e43ae4f298f2e0ff406a4f278ea2110c22386349e4b142418a4f2387a615ec71e8e659cca0d8a790c5a51e3f17ec1f14f1d897214ba781c4690be506ae0d580a09df7111c1394ea59d4a0d8a759c2cf062139d616683009ce70f041804e69885638ba724c3d30af60fb473283669c77178c655440186de0a4c0e3400d801a100271cc43d04e533562e483790531326616682fe83e706a40f947899c723b6c30289ca8f0709fc15f4781862626fa3bcc03106d51dde023839c8ec715d4258861e8ebb02dc01047258bb63bea252c66309490f861f087248eb70f7c71d4757876e3c0a3a7c3df19a91d2e1ef8c988e8b0f9c734474387be3922076c43701d91cfe2128eb28273036409c457f822a39ca06ec0dd0afd1cee08e8e7481b7036c39f463f81ae1d0a069c3e501a503ee06c80fa87e70f7c1f941a781ba069a07fc0d901fd04ee06d813a84bf092412f426184920982075c0d701d50c061f0830086cf0d541b3436386aa0d8a1f8c3df07e10f8e1f1863e819f0f9406740d587ca0352320c3e30c8118f61f1863c8c8b0f8c322430787c20c1a182c3e106090bfe1f082fe86070f8418140e981ae03a21bfc73b06fd1ca63c187288ce71e0c33946ff8f061bfa373c7830dcd1a4e3c186928d531e0c35447418f061d3a38ac7630e291a363b1868c8e5f1de43bb47098f121c22389c7890e251bbe377875c8e5b1bbc3a547078dde1c1a343c72f0d0d1a1639786848dc31d6c37046978eb61a5a337c7810cdd1cae3c0875688031d1420047298e8210021e2c72d07891c2639583c486ff1ca41bf427d8e1209f21f5c3df07d53c5e05780d187ca03421f6c3df07d9190e1f186429c7f0f9471f458187d2160277ac3b71de904de1ab81369d93036c7644e5387d2394a72ec3e71cb909be126826e84eb093413a457386b615ca050c35d01410426070810886df0d5c1b7436b86ae0daa16bc25105ad09c6126827084e70934139431387ce0c4a18ac3e706290c461f38310862f0f9c18b431987ce0c6232ec3e90cb919561f486548cb30fa432c465787d2195a32dc3e90cb539563028e54996316dc6584f1187d201ec04089bf047209fc2898319079e1972213c229084d3a063f18f1686db0ebc1ab836c9baf30746eb8e8106c235846ea810f1cfa34ca784c28107391e3e19a84b91c391c9606783c10601166616682e086db16641b647218e661e2439087310f1e1c941aa836306fe15d42d68f090bd93b0633285951d8218c47888ef8927724ec2e64f1b820a119a78cc4d51ca13c5e0d487709e2b10ec2d08f13881e12322c0c5bb0b0113167888633098a24c2788c4cf0b3618da787c3e704fe0e72328c3e90b621942786c2ab07393bee1d985e1056e0aac77d8bfe9e17065c2984f098cc6272a33bc27b1cbe0a6c33b87129e0f10fc2474f058b62198c7804e35842202d471a4f038b620844252c5f10bea16242524f0187d2194630886508f8715d43e143ef87be0fba77fc4ff134d3bf610185a70b993bee1b08c0f07393be6304860708411c363bc870c8b0b198430285848f1b1e3c1f1878d0c7d16161f485849def0fd42e846718ce20dd41b989409deb16d410785f49de708442f74ef18b7a0fa427582390cb93bbe10185a70ba13bb625886329dd70ec476e4ee9812e04ac04a436586aa0d926e9c2331ba5074e1f281d29dcf0df42e84ee5840a091a771c081137d1a7634e878f0ee61742726c3af1c993b860ff8195048d3b7e0288197013138e61f28edb1c72272c1148e5481df0fa432f80ee8cf7396c4df400d801a1cbc33d4ec38c163b0a76ec59d19553b0e11b8ec29db70f941188e389daf0fa40774ed584663ae264ec5a30b4e0e7437dc0b5134d1a3e37d868e991b3394646811119391c5e3c787169da7182c2ca86309da31c143af4ec387d23b0a726c3571c9904d61ab81349d8b11d41d5805304f60c9c14e4ec38cc2141c32c47618ec61d82760c5b308fe17b275dc59b0c6939561f4865f0b62195a726c59306d9392e3788246928b35740988e4c928719943684787868e3952132c3e504c907d60fa878689ff) (ReplayFast.packedGroup 6 0x3bd44d383b706c615d42f685b101de22fa252c9c313820e8405589bb1c7a1cd4397870d067a272425289c70af639fc79182591c920d541ef88bf1dfe0a347788f118e6a1cbc39885cd126e02bc056820701461a4c36f4eff8e6a1cbc77885c89cff014c23a8e7e9d03198c2d885f4894b270c4e0867b042222fc1d08781076e1f8c3f384a513961d9c74089a69de316942d38eff13953b9e32f86050b621952771c3850732032276fc5ad1e3d3b0602980f6994701ec0458ca3063119ee4e180ab1376271419d89c107420f4c1f687370ec21cf434787350e1a03dc0298473032e0a7c14e80990a62095413c827b00f613ac4de89bf059e0c621b2c44b0ea102ae05589c313820d9402c805107a60e8445f867b137a0cdc1f687310e7a1c5c34786570e420d1c4df8eaf81020252390c079012a01a403287208cf722fc1a4867b193a0cac7b44c9d87a60e841f6873d0d1e02523e1c3e913951e062da85b11e62269c11889ca8ebb1c6c39b472586f60c02304c31f19310d961b289c1117e18244de833707420f4c1f687310e2e195c3998713076a1c941a389bf059a182c72f82e704a612c416285530c651c9619b83a107a60fb439887170cae1ccc1da87e30fce0b041638253087a120477c8f528e4302043c0460986ca0ed44e087e30fce3b0445f867b06920ed4304832b137e09fc16782c7062214f43694609869213541da83d307421f8c3f383ed0e621ccc38b8e630c120b04163825304ce12041b18ef90aea18d2304c3b50fc61f9c1cc839704f20e2c1c8827f050226fc18082cb05f2099c0808ef90f850d964e089c9076a0f4c1d088bf06ca26f419b83ed0e621cd438b872f0c12271c2bd8f2304a6195c16082c5068e11a44df85c901020b341bc83008caf09fc7718f2a8c131ccc731848b04221d721b2c3b507420d241b2832b137e09fc16082c704a6122c79189c686cb22fc33d8349076a0f4c1d083df07da1cc439a8aa90e2e1cbc1b289c70af63c8c12982c104fe1c944df43658e66398c1da848b0eba0b1c161820f072e09e412989a7015e1c82077c789139502ae4e189c513820d041e983a107da22fc39e868f015603bc1b28eaf069e182402880f7032e026a304c27f07ce0d944e189c50682271c1d083d307da1cdc3b087350e5e1ccc1da8657139619ac2d28cd70c1215d416284690b91195e4de83b50c0a3d4c12982c508d2195c2e485d3193a07f41c78e668caf11a430289c50aea18d425886569d5f27041b289c3138a271c1a083a107a60fb439e868f0e6a1cbc39987130e621c5c75780f7033e065c2388eef1dbe36f44d38f110cd53abe4de89c506820ed47bc8f2b05820b1c3f2c43d0fc300d43a84365938627141a083a107a60fb439e868f0e621c5c554867b0fca0d943f047e5868626fc7bb89cb07d218143f2837b019e03541e08229060613ac32e82eb071a0f423f2cf7713960c141f08ef1015e269a3f0c9c30cf627141a089c707420f4c1f687350e5e1ccc73187310e2e2aa43f089cb0cd63ddc62c8c57137e182c39c47e18fc226fc13f82cf0a260c423f0c60507d219ec1da87c308d21f84160825306c615d417b86348fc30e6413c8e6707c207f477347c3858e09e41c58933060103be4e189c1138a0d0405589c707420f4c1f6873d0d1e1cd439787330d021cc438b8aa9076a1f943f089c90cda15ec791825301de26f427384b904b638746348c6b0c3e189c1a785fd0bfe09fc10f8c9d0dd2172423584e881df22fc33d8365117e19ec1da80ef068626fc39282c508d217241be837907c11c961cc82791cce0f840fe8f4c81df3dcc67e40ab938627141a083a107a60fb439e868f0e621c1438b8aa9117e0ed405580ef1ede272c3928789134e02d42da820f1cce0af479d47899d5e1e22392c9c506820e841e983ed0e622aa438b873d0d1e03bc4de87330e260ed43e180bb018203dc0cf81971dbe36f46818d9d18061c940408db5137e049c13f8d2b1cfa0afa3e1c9c506821f0c7bcc3b500f602044df827f06260b0416582531c6d3dbe3f187e70cbe18142d88f6f1ee21952077c9c5068219ec07789cb1eee26fc1a183650f853dde2788f75860a0c0c1bd8d5b8782033a3e1c9c50f8603dc0cf81971b7903be72a822901aa02bc07789a68f8700144e283b50cbe272c3e182c1058e17a407b819f1cfa065c6ce81251a551f0e13c827f137e13c418240ab938627141a083a107a60fb439b87610e661a0438983b5139202ac4de84b90f86356c7b04f65877e0b9a6ebc27f069d356e2ba82111ec91f0e23486578a66065c07b40ab938627141a083a107a60fb439e868f117e19ec05583659dbe03da055c9c3117e19ec1d083d3138a0d041f687331cc60ed405589bf068609fc6ad82c104a60d92055c9c3138a27241a083a107a60fb43998e630e621c5c55483b50fc61f9c6eb87c306c6094c7bb89cb0b623dd47bc8e670bea02ac244848301aa183411486569ef30ed410785e5134e0b14057827907c13dde38287170bf613c431e83790609375e4e189c506820e841e983ed0e66398c3348dd71eeb16c44e189c506820e841e983ed0e6e1d843988aa9076a1f8c3f382111eca399c2348489090603dc055860d032e0354298822909d619726adc9c3117e19ec1d083d3138a0d041f687331cc60ed46ad8cfd0f86)) (q (ReplayFast.packedGroup 6 0x14d428a4b938ed203fa110c3c90442086a2b2c06500920222110cb930aca08845cb456582ce159422a8b8e84432e4c24e8e311d161b2436286eb173a0fa40c8815d2002066c11085170c2e19a45d5500187d209045cc8bab0bd215243354ffd88aa03fa4afc60f027a3ff44af4ba78a2e3f924afc60f174e257c3078ba707d22eac108866716a3135c335495f82b22e5c5ce83e7072a0e0c5cc824100da01dc455896312be257418f808117422d441a6808900ae03227ffc06501113ff65d284b117260f240ae821b02de15942278ba88acb059c0b7816d171e2ea45a88e790aca3b227fdc28b06993fe601f845301fd183e09e860e9eab0f9c4bf832312e53b061958341130131960328ff493230f241ca8383043a06dc064497d87923fea307c97d0c1e31924c7c3a11d81183e1f383c907d20e0c4c78999130e0cac10e821b035206ec1148959195602bc3078990931f056c1e4898f043a06a40dd89510c6a02bc7aa8996931f056c1e4898f0452086a4c7c3e70792263c1be85ad01aa2aa43988ff9129a3fee0d4821c9ff30dcc19583f2931f0f9c1e48383043a06a40dd863519563fe44c28957131e0cac057860f87423b0430780d49ff317ec385837507421ae44a74c6582b60f241f48383117622cc10e821b035206ec11488a90c6a32ac632497d82b60f2410d822907ce0f241c1821d046606ec31a8cab12fa22a4040894c92fb0fa44be88bb1166319645888b90b5a0e84385497d87ce0fa4040898712fe25f43b38984988b31946224b5781162d5a7fbc72d0d793fd6021808898cb31940c08bc29fe706dc10e4ff18a7604ea7f6cfed18422fd40918b989fdf0edc2fa4fed9fda301c0938b969fdb047c0968ba49fd7048c0948ca69fd30ac41494fe784f60c941804fe5893e13822c9c3af0b260da2280c501050a0c42136c2cf068a134413682f89fc70adc21e803104e93f861918eae9fbf0e9c1f945cf8b4e11d42e747958f2a1e5c38d893905fe0dc41f64fdd806210f415b82729fb73f6c69a8d190232322a7edcfdb021a049464d4fdb9976043c6b14fd98ec21cda7e4c0e301ca085a648cc910246045c0978c7e99233f24094811119213f267e48c809faf044408b8d269fab14d40d24fd385ea0d3a7e8c44505bd3f3e11086e91cf63b3a7e6c68f0e793f2e113848c9f033e042e84fc9823a343a7e3c3a908e23bdc1f74013802600544984fc586063f0e1dc83ec9f830f541f64fbf87aa0cd41f64fbd845213ac7294fbb815e169c1d482311efa3cae79583ee9f733cec3994fb7877e0bfa7dac13d02b90b5616a8020826b0eb409a4fb389460b5a7d8c3ad058d3ebe05080209f5b00d41b54fab9c5e3ea623d872d0d613e9e22384209f4b0e241cc82c49f4710ac7178ecd01fd3e862d6870a9f3f1f8c12f43f987f20fba7cec30d069d3e6e18f8f99859a0c0a7cbc13d042d24f612a893d06c53e562d385a514a93e4e1dd83ee9f230f641b342a785720a9c1ce4f8f88ba116c1ce4f8b9f160c4a7c6c3d306cd3e2e0c283109e771c4c173422788763cea0f6c0eb03da089a7c4c4d509ae01e27afcf5f07d93e1e51f891904622c22638cc6b0c3631c249dc5fb12760f8a7c2c5a50b4e29027c1c5cd1f030fd41f64f7f8b4a169c5244f7d877a0eec4a04f7b827a08727bcc34107e13dce11580af0e9e090a7b7c26b026d3da6745813a9ebf1e343984f5389aa0be27a8c57b0b993d361d9848b057d3cee21c86369e6338f4795cf410e613c661a283149e2306fc3098eff88921682778c05301313b061e983ec9d0314141884e7f88d214c2727c1b10041195e32b821e9ab7183432a49cb8dba1b6c1fe89c98f263b6a4e3c5a50b99270e220849f084127063088218937f17ec2d2861f0b92146431e49bd8102356c18149bb8292086a4d3c08113c922fe0908da08fc71c1c35847c3888609ca3c0c0811e591c9639280ce8caf13a437440ab81563bac32b47218e5e173237dc6110cb9195e4e489c307ae270405583b106ae03dc1b58cab117e094c2ba865713760e9c19e874300a61cc439a87050e5e1c3473f829b053e271c13c827b08d21f0c3c089bf1d020f9c4e5839d1cc21bea32bc0ab076232ac2ba88bf06d603dc4e183d7026a09ac4de833707e21cc439a873d0e2e1cbc34786570fc6271c1d48efd134e02d410580c900a20ac439047c3917e0ec46558357017a083c2ec89a7073a39843e149c584fe0c424e0c9c11dd602aa4e0c9c3138a27241eb80ab07620dac65582530aea1f8c4e383a9138226f409a89bb06760fac23787351c931cbc3868cd493830f5c19a83ed0e661c4c34087e789723d7c17047e386da02aa3c4c03504e119ee223827489f309ec64c44a580f609661a282cf1e4903be13d8f5c815719ec05589bb138627041e983a11c7a1cc4399873515521c14731870d067a129407789c709f2094c12c8255137a135431789bf1d8a09ec3c489c307a638f43998e6307420d9c398871715520d541ef88bf01020f841be8f108f1315d472844f99382270c1d083d3015626ec71e87331cc60cf4252871306c615d427c89bd1ea2394227ccf190cf503be07784f904a609544de84d50c5e26fc13d8ec1053918be1a28e4e89f33b0414f40ef8cca1f8c3f384691dea269c0778255137a135445f87891396181427c862e81df) (ReplayFast.packedGroup 6 0xc0a0816f02c205b40aa815918d62fcc5b88c6d17562df45c6453b985208ec62041418792395a09fc141027e041c29d810897631b9474580da96c32d845a4812117492d860918b6096f3117c5a8c54903492cb65a88b79172e04945964b798256047c5914b5197ea2e640908b3496970af402d4b3b8d8a38c24c8c34b031525f6800853d03a9000e1e4839307d20e0c09e897d043a2ec40018b79037626442f98b510cce056c5a58a0d15362a344788fbb152d26461e4813d043a2de40dd8b3b01ea03cc5d881ad035e03944be815b0c6a01b44c88bc3178a0084210845917712f161f487ff10aa213c41f88430ece1ea25e1c3c9078e103420b84af004213f402b848e96f32de4001c3c9027a08740dc81b70005041e208810700412ef65cb8b2d0252301a5d7c45f0211000e00183e9175d2ea65d483e90cce304a5d8c3c9027a087400183e9176206e40db8bae97630f2409e821d12fa0e4c1f4839507062de406481bb02b60d2c5d886350be217cc334853d08fe2ee4084818897730114021818897630fa45a8866716372c6c6204b79827a25f4001839507063fb45bc845f021201140644baf84222d443338c1317532eac060812116992e06036802096a30f241f4863116a218d25becec90d8639ec31f4b7996f22fd45cb810d17612de65bc8b8f023e2eca5bcc11302162e625b5c45f16d301140844b67893604ea5b0c12f16452d6e24e8f6896b32d5c5d88b2d021e2e5a5abcb57021604545914b57964a04845c742fd85fa39125a9cb9d17f2042c5db4b4b98e231025a2cb4516962e3c0918bbe9697045c0858ba4968b2e5c603811117611b1636286eb043d2cee1c181bb19552ca62f085a0963f3b345f4405d80ba2fe411d8bf4963730a41208c1292bf0f247bd460f874e3caa29dc01b084113062fd8670844300f47fe41818be6199a0bbc1cf0d31029e02f813a8007183c11081810006029c01280e90d4e2cfc74586a90d9614ec0a9806702ed07561e483e90cd219ac2ca863482ef0f9c1e4808b012205dc044817d02ea05e401c8c3b178a311c07d81d5039e08f460b8c23033606e428b8635098231b20bbc3e916d62d7c5b28177033609045b88b5b0422150c335453b8322035c0ae853b16362c7c800895f01162d9c39d8b5292bf02440c2895f0a2e14e40cd8c43047a30c24afc3e700ca022401c849f07d2145422680ff12be2ef258fcbc5007a03fc1fd8e3096370f9c2b28b1b01162daa58dc3e707d2127c23085150a72022c0488b648a772fb48008be50e762ebc0c18b56814f000c0c081910442183c09e815d014e2fb45a5834b16d61b045e2802d1636317c21580eb0a761a9a58dc04500b60af40478c5286970f9c63240a787ce40040538be516920d2c6328b66869740043608bbf06961b2429dce8b1d55029e21580eb0d4e1aa474586cb014e2ca459c853b1d562c6a29dc53b0a2e14ac002895f85ea3e7229dc19b047a061459d40a7885603ac35486cb07ce0d2c4af8c65085603ac35486cb014e14ec0cd495f87ce0bd429c834e8a7714ac5f08b650d822ef21a5c49f07ce0fa40c184610a2a145c29c80a7033505de28b83e707d212ac0bb851502fa113422c834b0a4e2da44af8bc286972efc4af8b66800704f400140a7814e2d7c0478c30814f0904053808f01822d6a053c0c1183d017611e823f1831000e11081810322183c0ae853b0d4e1abc59f8e8b04c6000c02e80a707ce2d14045809116ca0194044803900923ff45de40a780a20f9c1c8838305820b1417a854b069d01765be802b086e01741458b89014d017658f825f16b2148c1a582f500b92d6658f83e7168a0174193833d15da13645644b4587ce0bd41a6405d87ce017258fc3e705b20d3402e83e7066e0c8c1998aa686970f9c28b8523069601765f08b45093a3b2409d8b6500ba3fd2053cb7d0516097c16c8ebd16522f9415e8be1066e3d52001c53b006a0bdc221827704e60a2c0538b89000514ee0748b5901d5000e221803505ee09cc5b0849d0d4e1ab474586970276000c5bc8b1e814f0a2c5c48b61093a0094053853b01d12d865f28b8116c12e262158521089e3ea407540a78516009407486ad0d621a5c39680a708562e16290844f08f5029e0538be517030abc0488be0814f0d7c0538091170a0abc5c04b7d9d7a2f725bcc03505ee09dc139835f014e2d8659482b717c9029e09d800b014d2d6621584370846008c012802716fa0bdc1398b1f963e0adc5c244c187d219a20c0c181029608840c08b890d4e3a2c5d484c117722d643608b7916c205c46234b7982de05b45b54b5996f22d625dccbd902de2fb25bcc05f0276126c0ac8c4489832e243538e8b167e130424e8ec90276001c7fe8b5996b205b40b38b5296b32d840b48bb883032ea41108bfb20062f345bc86a7167e3a2c8028c0d030206145d886c116b1401624e8ec902762d64003817f1ffa2ec2801cba917f608840a98c0b086203ac3538b3f02f205cc0bd8b59176230345f4c03f1ff92ea61e482291cad2de6074802716f12e2607480eb004e10c40ac8b88898306741f3815917d210c424c80eb0d6219fc5d484c1097a0b6428d834f17c12ea61f486170cd22fca4afc03f01fd088630783c9027a257c1108ba920062e5c0b7821aa00740040c8815ca00311641f383e9093e)))) (q (q (ReplayFast.packedGroup 6 0x6a410b81bf00ce00cc03c45cf868e307a1efca890b9e2a4c47683df108a375c70ac5751d61375e1d483d51c91211654488ed0b9e2a4c42283de9b570b146eb82c2908b0ed405a8847108a082c064805900ae06ac5a9cb8101550f7e5048b5314ba36ac2ba83df1d3a2a021efca0916a629746d585750752169c1ef4dab87520f546a78eeb15012d4e2d383a9076a36ac2ba8cab15020f7e1aa80af07aa0f7c1f78f2b0e621ccc54a8aa9126e1c4c30282790c6a12c45a9833714ee0b9c1e082cb0a26033c03d83188b9f2a241d483d511da170c30b866d1c2e173c5048e151c9329741978d4f07da2a0439a8b9704a6392423a89649c2b385c1ea83b51dae2a5470a8a81172e32ac22385fb0b4a0ea4423884507de1cc439a87050e5e18f42e4839f09d611a42df82811e35385670b85fb07520f541ef83ef04fa1504399825d1cc60b6c75b8b4381962d0a2e7ce17151238542e74e178af6385c1d88a808b9f0ea41ea8a5d065e0fb439a872f0b9e259270ac3b51c2a385e2ba857b19562a0270aca891b570f541d483ef0e6a1cbc77e89649af308a475c4c9187521df449c8c908ba7011402d42db8d02398c1ee83a50af60d8c16d85d29a9f0cbc12a8e6507d90fe62d283f89a3719741e78ce5862a0c6413f8352996318441ab83e907a212b416b80791f5a144c1c386fa85b70b6c30f429385260dba648c3371f81323606f81be8803167420048b5845e1e341ba88b498ef064c07b47298e521d62638c60b1ef50996117826507861aca635c3bb1ec931961198e588f1b1694117824703a61bc41e1878c98c7025c3448c5f95521c1406983c31e7107ce11981f2934f269c46741f583ea187a629c2370c22395a60dc5a70b4a283a5b8c3a5183506960d2843916e1312e0b581670cb9311e5cb83b11df632aa622c1ad188702c40504c418166013a61dc44509c930ae6d18dab06c23402614c2c70582308e21e87509843010c016805a914f08dc78088a70df51c260c989508ba70d541ec87088b97172c1b985d2983f14244e24c1b9d4a174a60cc0851cb91e7e3cf87a10041305e3dd87bd004130360a3813d00f119d62d2822f0ce9302e3058e590436301e0a380789713048c5c445cf8406173a5fdc3a71e651ae605786b88eaf198c3ab410781c2041a3b5c43b0ed52fd60938fea84fb0e84791424b849609f25f9c5fb0d9903b622c8fd481af035c0764bed8c1631da5f2c1af19612f862788fb70c810fae2fd822f0ce10b5618b8315050e0b5219dc3eb06762f7639b87610a652f261ab8ea69787071c0df856d0b412efe126836a977b16c41ce4bb38f221a0430f497d92fa323408e81291a352eae1268b96975338546da851d1c2d25f66728d79021e353a2bfcc9112fa15fc68c812119352e96126824f076a0b12430c3e310b30df406847718b7a1dc242bc25106b2182c1e843258636221c5d28325063e0cbc42c432590c20c9442b4ba5849a09447a94b9987720c0a5cbc3b106d52e3e30283e916af09441ac83d096a70f5418f82cd1f72263a5a4c7150e6d25f66488cad1a5a043c6ae4887849a093c7a6485f875e0daa3c1c3b706b2093c2da8771816a0e72313c86f10be0954443462186723c722aac3470f05153609e815d0376085a253c459094e10822a2c6210776189a29dcaa90102035227ec96b115608c44a34277806a110c13b44cf8a0613f421043c987ce3f4a1e3c05101350e461f38c591fa631aa001c161000602aa0c0c551033d05861c884cf00060e541c18161163601741e38771019206a4109834b03122dac0c043c7899e058458d800312fa06060c080f687230f240eac0e501c608720b0c4cf072a0e0c064802d099e000c1e4819f02c203940d7853b0aa215142aa855903aa0e4410d8167176603da1c8c3c707220e4c033815f029201e423382f9049a3e9a29dc00301ee000c267853b02ce05842a6819e964b12bc210473b805638ba06cc0d90e75133e5a984cf000603040cf8b49164a03da5a6c5e90cd505861e4816096930f240db816182c20862592cb230aaa2f245d5810f16992c8e5928b8f174a04745914b2596ae2c940888b4896af043c0948bbe96a7133c1e4816702be086a267c211099e2d5c5ee8b53037203041e48b6108be2e5c3188ba8972f0f241f4866716a218d25b0cb6117792d4e1e48b5296af0f240db8b53843205cc10e44cf8006133c016803316b203da267c211000603dc1e483c707d22e6433586670c2e133c5a28b530a92154c11286350dda06e42ce867f043a2e5c0338b571fc60be403c44cf836e06f42674b978a2e2d145cb897d0a92303460584991d412e6600180f71792304c0858115022e2eac5a68b8d18c5133e00183c90c6a071426782de8ee3000c3b841819fda00cc16f8445089206022a6c02d178615347e88b989787000c5d98be1171a2f0a5f0cc291792046c6314bb38aaa07540dd8b9997322ecc5d2810d177d2ece08d8127171d2e665d98c2102222e625e6c0331fa1017602e8bcc97bb000c07b4bd98b2217ca5e6cc2b17f6090460d4bc5824603da07dcecd01f52f0e6148bab021a2f225c6c43f16f906061e4839307d20e0c31a818096fb00bc16f416182c2087229dc53b18952dc620684e483ab0f2431a839307d20e0c33386690aaa17ca001c003033a2dc40ac81d496e3) (q (ReplayFast.packedGroup 6 0x394433585490a9e383210fc71f0e461c1438a821f07c516161328151045e169417485c30b0a1a542ba8e9d0b8e182c3188e510cd6135c07b469582a208bc2d282d920521a542e687730eea1cbc3828e630d3e0f8c51c8a17077624fa2c2c1930b0a1e340578a1684cb0544132820503fa02d417482d90ef21a540a887cf0fa6262433a8ed5132d099670a82648b0b064c23a88b484cb02d40a8822f0b4a0ba416c82650b0a066410587790d2a17343b987750e0a317c3898f2107c6023c11283bb077e180c63586ed05c619fc21784bc8b0b16943c6837511590ba61da81510b0a1c3c7bf8fed05d215d465585c7162215ec57f45c78d6608042e38a471032206c33a8a388d6721041ee85fb203215ec35987910f3228e430d87130df224d435c82470782023c1734841948e02bc3c68193132d0ba60a8870f1fda0ed42e18841112622445248161188a02bc38489f506e20e9466a8aff15e23dbc655858f04fe01b401080570166021c174804f08c61702420c1510e1e40940a8870f1fda170c2c28667076a1c241ba8371074a1e3466a81910332064c4c48bbf19563f042c789970fa2264c4bf83dd1766133c1a384b10ac11c3e0a8870f040a26640a8870f040a07f405a8585076a21047b78bbf1cce1f4402b80f7188a2e02420c15113121f3c3e99017132d1c3e05a870f11262244622820b1cce27d402c805717011c3e2e185850cce0544117820b1ba5161616c85c30e1e15d42c24721815e1e32387c15105b221041ba8373074a1c3c81587211dd62bfa390ceeb0e41335604082cd19a91c8651c872113cd1c3e305870ea05b064c4c9484182a22104384502b84023bac51c47098e124096102901184022542384cfed1efe1734456872f03261c2434f89989083182c16c870f816a082c0d48e67043a06fc02c826f829e301a0a8c2d902a209bc7dc8eeb14fe0e9430585c3151e16142ba859b0e1e281c05a820b0352399c0df821d00b2053c16f470f8d3e1cbc77e89628b0b000c775860b076a335c728866b0a92135c13b854f05860afc02c838b1e8501060ec81d701020102137c151108621042e18a5b1dd629fc13785850aea335c728866b09ae02aa2c2c15114b63bac53f825507b20ccc387847512c509be12a83d906660b642e18605098a0f7c1a9846f0e1e15d405586352022137413741519f7240945038a8d07ba0f9454785fb1cc21e4473186810b0a29fc1d2857b05b63c8c0a883628b0b2a348128a07151e08c42fd85c30cce16141da83dd108621046558fc10aea163c5d984b109722a2405586b9010206742678a75068e1582812c585016a082c73380590356210c42080570042170c81281a9037e070c22482df0b42050c309821ca04b02d41058e6700b206ac421884100ae00845cb81a9037e01b473e4585951a0f7416c8a5b07564094503902914fe09542bd83630e3e1c147308584a0530ec4813cfad188d409652d8333151a0f7416c80b50416258c23a877914fe09542bd870e8ef30ec462387790191408e2de82350df5403e221826e8e1f0eac3874721a01e272a132c22f0b4a099412183750e421bca810c20501ed407e05a820b019140762cd858d08413a6e2ba8e9aa023124c7064cd581aa3d5c808470f86c61c8c731870f0eea335280dc4710b9522b645685cca02f0e9433a44ad895a0b5a72fc3231cbd318e16483d08ceb15ec1ee83e50b4a08bc2fd90170cea40643c887931cc60b6c3978f2306c6032c06685cd0052028c16e82410d22318c03f866ea03308bc7905017845e2eca80ac4eb0df5404e0408096a0230c8c180478186660b343c04cb18c2232c410d500f834231c27e8c2331fa1403652a857b14813ad61278eb49ec31c4c3408f6089cb182c10d8e59029213927a6c1a904663d32805c4b105c940264ff81a9015608cc7cb5007888610e415f499d8332267211cc5bd0472197225ac4b5001938b67168096a00b01ec04b500389ae3942800c5a7040217327fac53703113fb6117822b14913fae1bc82fe9fab08bc1158a491fa7314c4d84fd183523e5a5e1c1c708822f0a2c2cfb9151d131633084c50b093f2e2cd858d19113f062cf8caa9f73314c05542898512119a7dbc6611dad098613182609f530f2c18c4fa781e2042275cc4031d713e46205841309193dee18c85430625087e1df82e282a30544065821e86cb00dc1b24f698c1618ca2c0c5811f953d96202840d09190a1e14380209397272c11881d69eab0af42494f5386de3a145588f6a97930ac43bc827285d30a0c5e442e585ca0ee41744f4d981a085a799c0af03ad3c6e78d844307a218542704e39855e38e2791c3a51d6d3c76308821a9e37110c25184e09df7144c37d4ecd805610dc13082630d5e38ba75cc40d09c13aae1c3838903ed3a9e0408300976717ec5d94e8f889205547474ddf8a260d3a3f0c4470fc10a4e0de82929bb736846ef85211bb52ece5d98f209d4b05642734ea187060f42558c44108860dba34ac3a507562ac210fc21f00521a52149ce850525272622085a08d3f1a7c4e44e65850e0c6272ec13d0315392609e818696e311d41ec825516e1024e34680928d27021c01044578e0a3982020c3551f220d8c49b809d04ba010422b80a30d26092a36fc6e70dbd385e7d68c0c9baf13242104c1f8352085c0a781be908b) (ReplayFast.packedGroup 6 0x1ccc73183d705b2081411a80ad135e3adc13e857b0536029401485c906360bac05184290d361a5c38386ad04be38bc14a828d0a8217e41e88c15187a06ec5cd429b840a0ea42e3873d0d1e1cd439787331cc60f5c75b827d0af6029401485c9014610a434d86970e0e1ab412f8e2f051e0a541468dcd1ea234e2146c241013508d6102851705b20f9411a83a90b8e1cd439787331cc61cc42bd8f76840f0d5c5cb82ed07a218444dc40ef80060ea42e387310e2e2aa428b82d90b860f9410380af1f763dfc1468a87107e20f430888a7071a0e5c1e88e8105d629cc73a832b01de2962146c0030752171c39a872f0b860d5c1d88b971d3a2eac7e082f305da0bdc2ba83d10b92184430a84690cce214c35b85030ab5081e03a806f188a0ea42e3873d0d1e1cd439787331cc61cc41eb82d90ffe1ff43fc87fb004200e4059829b140a3adc13e857b005217342e48429051a02b405186910d3619f433787070dc601f412f8207067a3ba2146c7fb0ffe145c16c83e5051a04c423a8eaf13fe3c8c501429b8ff61ffc386872f07520ec45cb8e9d026a09b4129857513fe280c2e6833d04f607f414d8c1f80a20322422cc1f10893c661678f1884db0d5c1f382cf068a14041364f7f8752171c39a872f0e66398c398857b1efd1ce61f387388e4b0cac040871715520f0c1df87249eff3bf47bbc28d0b913dd61f382cf068a140431784d1098e1ada757c32b1d5d3dce0408f76937b37d430d8e1c8d27094c3e74085810a1a4a027c397009d1bfe082818c88a33cfc4de428d87ae0ea41aa8eb704fa24dc014842908a20a3423d825f0dfe1d227b7c0811fcd26f619589bc9ecf02047ba4f51837637ca79fc37b06090a76029829c9e670b3c1a189c486031a84554871b0e623f0c1804c6387ce140435b426d84da318a791c345059e14041f3827f1e7e1adc26882670c5d1ade21082c90d6d3bee1de83ec9d330204554871701aa3ef44de4e898d422aa438d87311f893a0616783451d0139d61cb838d070e0fa41e882d105da24c424382be99b333646a2810f1add394e1c780b31d3138b607c84eb03111b462388eee8cc3181433086d09c2b110c3a84e0d87be29aa6e9c025086238ba3c4c6f712723f7a3b9c7730f121df2304c27b1fbe1cc438b860899ab01044b94cb1846639725dfce430c692e061d48b80976702bc11580d497031bc437b87898e0a24e43c44b718d5238ba45ac19508e222d2076c0ed0ed63942578c115044124f603d8e5a8ef711c40ca85308d470a643bd86a2912307f42e84841846e394a40dc18b10330124084471d888611041b44203840625aa067c71d0d4a033a3f3c04300411f4e1d28f508f9f0f743f3478d874a15ec77e47899f263ce23bcc9571f76265a3bac2f30f11074e11580af03a51b560168c06834f38b406940dd8752171c39e86f90e6a1cbc39886d71552169c100822b015e172c33a8e3f03b2174412380d50aee032c01f8453022e069c74480fe814b037404e86d50cfa0294051802904f91c8e2e6857b135d1c7e6298a4e8e2b1be4122470f886e3b3a384ce3305ad1bce0cc824689f30c7427c46ed99121bea373c3a90b8d1b761ed8f228db30e2c1e846b3867a3f7a34fcf670e69172e2d380af0b951a560a484ae8b97075c36e893907fa172a33ad0010ee61df455489390b9738fc1de83ee8b8f0f5c1f7458587523e0a1bfc50704710ba6117870a84cb08140c9824684970c7c73a4243875208047b94235840a08044a7421f98a6067a0d2c5bd046a3bea0a8c2550495010602085751d3a0544174821e82a301040a881a5040a080470a8950834b087c02083d902a20dfc11581a506660954121823704c9090e11586d90dba1c4c1fe8f491e2d069611b82428083069410f815106fe010462982d92052279a020c22b0402169c1d283d9127a01021bfc5851fa6087a0d2c1a502a208142c2901084970e941ec8362808302bc2d383e5074a0f642e687730eea2aa436b8e6300820352121c0af0456169c1f28355074a15ec13286dd0dae0ff41bf86f10ee6035412185d1010201fc11284510dce092a132c0af0b4e075c0d089c0834b069410f8c5301ed069610f82650aea3a740d282e998a6279a0d2c2650af615d410f86110b0a0ed40a882d90b8608dc62982e90456291c7618e51043613940d28443181a01646d542e9843e08dc2bd83a50c2205440c982470de21bcc36b872f0432086c0d082e90df6168c2e884711e66291c7618a4285d30b6417485070a2605942e342658b960dd41b983a5043e18442c2815105b208dc629821b028e09941158cb11471099610f82370c22086c0a48219034207540a881930b0a0ed413282470df61bc436b81d7103a28e47e089308b9705442c2821f046e3f540c98265115a168c37d45c7869e36ba2c2c4ff043d09960c982470b0a1bcc1ba837104c916160c98247115a1bcc1be837904cb1cbc66a85cb08e20992174c32306720996283851315d9087e17481510b86087c55e82650b0a15d474e8aff0af62c4430586311ca219ac26b89f48b0b0eac3844265843e054470a8265040a2662132c2e9043e2af416c826520522bfa132cb711331087e174815105b2170c2d2822f04ca161410088191036285c19983ab205228e41ec82550cea291c3058789043e0d8c2ba85c50c62))) (q (q (ReplayFast.packedGroup 6 0x11ae7f08a0285b70ed47d280c884fb182c728854f0c6103be0528eeb112238f439a870d0e661c4c01c880f07aa311430581d50006215c1d4827d1e4e03bc02880c105b61c8c1978d4f04aa0a7c2e28dd485b7203c448827d03aa015c5a9427d9c7a1cd439787330e260f5460d83a9006a09f41da87fc81df203c1ea8eeb1122000c79380ef04fb1c8c12dc32f04aa0b8c626893281df0ed4614838b1c663ad206ec4810841029601c80a504b603bc06e84ff18a608dc4e081a10b3d037612d80ef0b8619b406e82db09fe0374629827d13650b6e27f82da87cb15ec34d42db98a626aa077c2db07ca0c540778fbb032a2c5a077c3a907aa0fbc39e86f914aa293411780ee87cb0c542a042db8752171c06e87310e0a406416d83150752171c398870520321cdc3b080dd149e0cd425c81990a6611c44ac42db862a28b212dce0d1f72096a13ec61118a608dc27386591bbe1e3a12dc31507521bb439a872f0e661a0438987310e0a306c407884d066a096c4488e9d172e15d4349425b89720f541d4827d0af6092412d861f0b9226fc2a285ff0bfa11ac4288656814b00e416d80a509fe0f9405241d9848e064c0ec43e58b86229c6298237070e270438381a107ca167e4db83a9040208ac2e543e581ba0ea42e387350e5e168c4d7857b20421732052c5c30cce0c541f283a9014a3e542a083d507de1cd439e872f0df219d410281930b9a091c2cf822f201919d61d4877914aa080411581d90485167e100822b048d15065158fbb15c102961d485c701ba1cc439987051cc64064520900d0dba02944dc819d12b208140c98da11b2e06e46e543e5862a0ea474e85750cea2e5c129858f0b3e2eac1d8835702c231148148fad181a0f94515882f14aa3e541ea8337099e08bc2c28f5f03fa17e434e43e587520f5c2e387310e661c143899019145a38dc72f82cb0b9e28da16dcfb900721b8c622831500720b6a18ac20b0466211216dc3a90dda1ccc73187310dae0f94407884d062a17e4448827d0dba15ec12e82db16861502448ca051f762a1a18ac80f18360ea40ea80ab1cae04f4039806d0452087438581a110aa2a1c507802117f602bc0eb80b303fa0c52426ca9b1f762832407ca711f7628023fec035005a0b041618ee30ff311a4448472393fe3eec53146e387621b8c383c611046e385c10d46e387521b8c376c5c707de0f5453746e387623eb47a683b11f5a311439a872f0b86199c74e858f0aea167c5d58b970752306c2e685c903fa11a426584cf01560674036856300422f2405980c88d3b3d0c719819d004202cc5dc80c88cc301dc4f740398cc23b5401c469b840a406a348ce3d07e60d045814661807219842e1867d841619bc75881a91e2119ce77f81be8cdf06a45a0466185de00e22e8c33d068229722c6c3411525136e1958a72899703946464315862a298c02c8e6686cf015c733431594c6214c42a8e6700ae0082177c20b172e06a403b8e7d037d081e16783148073081c057803907520b4406e82010456090c33a874f048e15d40ca819303b23a7471e898a832b08041d480af04561d3c123824301ba169c0ca81d907de0fcc1de852b0d3a38fa0ecc5a7015e1cc439a8aa90dae1cbc06a81d90ba2089401f845317261ba2176c34107e50b4603b80aa840f00e4103429b859e1b6418c42078b86000c103860b00ee075442b80ab05360bb4168863517ca136c26582ee85a3170c00182070c1601dc0ea885701560a6c176858d0b360d9c1e882d105df24c41774367871a0bbe11b82ee86ab1a3c1e380c885df075437642ed8cd6293c319834105ea315c765429b8c7208bc335863305ea0bbc765838b18ae31247c58474840f000c03b85c30156081c14d85751d3a4034308866d06aa3b2c1e882cf05d60bb423a8e111a1626f41b08a3e853701dc05582070b8619b400189b90c220a6c63783d1059e0bac23a8e20853701dc2e180ab0cda000c1d4829b06ce140c12388ad06fa1d3a281c19913650d9e308866d06aa0f4416782eb06ce37d423ac341065628c21b3c241046e184410d865902ca36c21aac38d114d0a6e30882290436270432c81b902ca31dc6d0823b1b59081e1d485a5045e2e043858a4d01df0664772895680730ea41038039015e0804115874f048e01dc63b4039840e03bc26a860b0c6a15d40ea86611dd60584622807710ae01bc03a8021007226e212cc32b202500e611780390752096471e89ae84b3169428b87310e661cd4554870518be398c3978f390c8601ec040807d0b920f0c1dd860309d6113c27a80d10eb202b478c8a2f101a203c1b18367005219ca103c20701de135430586350aea3eec33083a91dd62a1c71e87350e5e3bf44b5420781de1fec3ff84d507523bac502866107a638f460d87330e6a1cf4731872f0d1e3114728806f00ea15d401085cd0b920d8c05981fd04a618bc501832b0102025402882951cce27fa077c0ef00ee169c2d285a30b86229c4dc40ef81de0ea40018077040e26dc057820104561d3c63b8246846b01ec04082591469081e1d485c307ca2834426884f015e3eec54d8611040e2a141aa8e3d0e6224dc13c8e81114e29ec1c6827b07a229841758e74840f0d5c7638b9681df0ea42e387350e5e1cc4382800300ee03bc06e9019040e1c8c06e83a90b8e1cf434787350e5e) (ReplayFast.packedGroup 6 0x17ec1bb8e3d0b8e0dd41b983a707c61e5c1fe80d500f60b7a1bbc22f0bf61cc455487051e8219041bb84eb01aa01ec78c89ac8c07183c167860284871a6c34f82430dbb01dc36c42439c7a171c440887f15ce0e9c12146d98e623d044da469f975601dc4f087f304d91a6e1eb80770d3602aa34ec3d70d3a08c4143469d94161a6e117828681df199c077869584ae1292213c0b506561a5458483d3084e0a1a34acb97026a094c0648ac700a20e9c13d869f1fbd1a4e1958194894b0db411ac23515362c2452a83d31c7a02bc1158731050e2aa457d84a501a908d62cd82350e6238f4441888515d23c8c3598ab6846b2aa43828f41141a08d4117866181a603541e183768b3718bc3988e3d147e3e1c2cd462f9e822834195822f032914063598aac87c3020419586b91fbe287216fc9db059e1a52077c66704ae03ba143c32b07e206543984257841e01dc75881a90b2e01d416f81be81df199c1f085f9079e18541b6825701de1a4c28080af0456198471e87311552035403b807b188a0844265806f00ea269c7bd824f050d140641a8833146e0d142808c630422164426881c7089618ba349c3d70d261d9c79586b9074e01ec03b869593b63cdc4e64693845e18941d08e3d05d21cc41be8aa90e0a0354320807b09d63c6433ac0771359189603b89ae81df180c53e8855150e214c1a28e3d1e461cf40778a628c070f5c30786250ece20f441f8f230c0518961a287fb140a1ffc7918e3d13fe1cf4077c33d0d1e03bc79281912009095e333836d05a2095c29dc53b00ee08ac05782fb13de38f43988aa9134e035229dc0771371095e1688667076e01dc6228211099601bc03a853b0b5a095c1a4848b110e3ad40108057058d14ee11789af074238f4174873106fa14ea1f0c66706da0f82307c62514e5180671e84db07e10f8603b85ff0c020edc62280030422132c0e38b5700de01d472980210192014402b8b8d0be60e342d183d10596183c1f0865705d2279232bc3a707422a921f0c3d704ae0f8471e873d0d1e3aba1f0ca4107c22ae212bc5fb045e1c2c1d383a104ae2852307c60f14e629f4312c7671405183e1eb860f14c60f84507460f87ae180c71e87670e6227fc38b8f6e8c0728143078a588c0317542f085e3076e311400185970b12132c5ab84cf00de01d472980210192011c022839d08ce0f2c2c884c70d2917fe28480ec87c302bc180c32b01020e9c3a1827b0e620c0438b83e08bfb08dc37d45cd95521c143208643078621622e5c22f0de21bdc3a7870512723e4c1bb433b88e60cea2e4c05308e6339a2cfc2310b37020419586b9032a0eec2c2c73107e1160624185f48a8b0d0458044e78bf61892272c1ff048d13160ff80f6890f190c1bc8be088d70f5c1e98b06873f16b44a04343875e32aa18ac06f00ea02e40fd81f70206393a137c1971cb63ccc1a1807b02e23ba46ce425b8bf6095e04086b884873c8c1368ab483b3185427d80ec832b1c5c554808101aa034c1bd8e7281df142407683cf068a3acc280824f0592134417c843d0abd03b61f382cf068a1b6475940d187521dca056c2330dfe0e7a01cc0ef014a00e4001860b08d609f405684ff03aa215c262861701a20ea41ea83ef03b206541da873d0d1e170c19b860b03aa000c42b84c509fe11ac13e8c53046e09bc281800f005a025c6d5807b043e16040768baf031906561d483d507de1cf434787330e260d4c19b824304b628640cc809704b201ec50982370a260652121cc53135d03461d480d11c7a1cd439e873703b21cbc3478761144e0d040cc809b012e0964028807b144208dc121851304fe346c1da82c50736168c3fc80c88487289c1a98a1108de14c42758195862e0e5c68d40d19446065456740ad862a11ac30586170752170c12183d507de1cf40ec86f904ae139c056866b19ae18cc2cd84b101a20ea41ea83ef0e7a1be439987130e621c1419b8c6b04ca3ce44ac40d184521392056c3a907aa0fbc39e86f90c1615141328959066e0ea41ea83ef0e6a1cbc39987130e621c1455485a51e72190c62f83c3077e1c94300860318d613ac03d807f00fa034471b84b1085e1e1c056824904ba18d440684868a8b08a4117821b027a26e2273ca41045e09944a7425787520f541f787330e26182c19b825709ce09546a785419d360b92273c33707520f541f787350e5e1ccc38987310e0a2aa450f8803100216941178f390c86317c1e183bf0c02180c635807f00fa034471b84b1085e02b412e84e684af0cdc1d483d507de1cd439787330e261cc43828aa91f0a20544098a15148208bc79c864318be0f0c1df86010c0631ac03f807d01a238dc258842f015a095c273c635090f00342ba844f0b91090e30b84871c7a1cf437c81d9145a08bc132894a83b31cf437c83a9040208ac0ec8242890f288c7dd8ad088d716747a98e5084b70f5412d42db888a071a13ec0351e4d037624380dc81df3ee4077426f846e302a077c039062a03ba101c03304dd03be0528eeb112238f439987130e621c145548039101e0f5430585c301de3834335833519ae18cc2cd84b109ca31ac17382291e720f0478b8a0e81df029477588911c7a1cf434787350e5e1ccc7318039101e0f5460d83a901de0c6c13e85750fc205442c285c90e4607f4234834705b601442358fbb0405)) (q (ReplayFast.packedGroup 6 0xd521f0c6110ca90e7e2e88a5b067e2a221bfc67303850dde11783758e0a2aa4330435581aa034c1ba8efa868b1c5c5548f66863b064c77843158d423a2438d83710609033e1f883f30772033a180c3d707e10ba611782df865606560ca873106010b461d08f8c84df14f43b5413f81c204fa12cc08d1945095e1eb83ea82930c7433b40ed870a3d2a037c06f01da0fa442b860b03aa08dc0a482190a1e182c7e581af177d05261f488570c16075411b821b0cba05242db85bb1262390c75d41d9846e3952076c06f1daa0b44076806f0c16075401c81d9076e250c726825907ce1ce442b835b0a2214341ff8bbe83b3182c0ea82e904ae0f9c39c885706b6076433586330a22390a0ecc2cf0c16075426a834503b23dd431a844718c508d6057839e81db01bc305823501da250c13785b5041e08cc63282df033e017442b426f9c9a182c4a183b704de096612c8e3d062a0c045758a2f15ca16b40578f7d1ef10c56115822f1481096630587310e7a1be43478259062a0ddc7a08af510fa0d041aa437788ea28c440883558332091c0fe81d5188a000c03a809b1ca6307a18ac22b045e28da12cc73d0d1e1cc4349822b045e293c0cc825881db08d403780391daa182c17480ed04af095c3988e3d0d660c04555813515cd0c06040832b050e0fcc1de83b906e2034c7ab8ea684af1a4c12b42e9845608bc529425795f23d04519423580de182c01c823504ae09be39c838b1d66182c2ca82f50c69095e726860b1286095c2da820f04de1cc471e860115022a1c53984db077a0ee427883f3019f0dd4067426f84de20ec16fc60b03aa08cc18a426f8e2e2aa430581d506561a4c114826f1ee6215418a426f8452182c0ea88470629095e12b8e3d150e29cc2cf8a0484af1cc412b8a7d1e82280a12bc6930452396405542358c162a6411a80ed8e7203b41c5866b1d660bd4319423594f20cac11a8e3d1fbe2a0c09a8a5e846b29e42cf8a0b0e6235e434940ef877a0fc2037c0ef046a01bc01c82de846b01bc0778039046a09bc12b84ff060213ac2d883b707d218445ab835503320d041bb8f7907e638f41de83b906ea0ba4067c081019e0c0a1bbc34109d616c4398873d0e6e1c5c37c87610a6211a41bb8879146a08ac123850f0a1607f45ec437781022e641214355949a2bcc057822b01020cac12180d507723d62180c5b10bf90ba6280813515d109be03784ff00de09bc01c80ef05bf08d42d882858a2617f2137c06f0c2200e407782350b620f5c12b8243076e0fa45ab82370cba13ac137822b050a0d040cc8f790e7a1cdc37c8761048e14c40fe846903aa086c63e85f2850b18442d883d70486314c4ef426f98a626b212bcfb900dd090e040832b050e0fc411487310cba2aa438b84eb08a108d630883e90cda3b5c11a8b13152e29441a084a5015e08ac3988aa90d26035457b807b0a260a6a11ac66d0c2208d4121807713c1090e39c838d1e0108d61eb866d0c220204195828707e208a439886590e2e3a642758f3e81df01bc01c80ef1e0a18441218af7152e0cac1bb822b06fe2942077c06f1e0a0f5c077806f0c2200e41bf83d70c22090c11a8c5313c1090e28280ec846b0a1c1158c53136903be0378f0500de184401c80ef06fe282a077c039109201bc1f4861116ae02bc45385ff14f20c0452f83491ce901be01c80ef046a090c0378a9b162e0664137825714a909be057822b06da2c241d0874f048e07fc4d2406f807203bc121823505a20db41eb82850e7a0edc6228211099601dc037807504dd0a1671e8f79160909be34789f70fee0d040cc8021013602cc60f4243846a01dc4fd42358cd208d416f8285048638d41b6826f076e311410884cb00ee01bc03a82e91e821a243988e3d0d222c0c1d3834103322adc49e809685d329344188503147e0d040108e3d01660d5439e426f95d23cc451a4243876e2a4c53d858d04861cc439e8f410d1e283405a85b5041e3bd42f8843b046607ec4b4810504de123a121ce3d048604d454242858cd238d4168836d045e17ec1f083a11c7a1d9c17487310b460df4554870501aa190403d84eb0cea0f9c167829b063218541278285076e084426585910be10f862fd83d707c2109c7bc874314762acc49e86b8884f1cc47a0862487c30f5c57283e1145d0b7e2138b13068212943988f4105be2942252ce3d1fbe2c1c09a8ac2884f0b7c213446b8e2a1cf2213c3d7084e1b7471e854507e1109e09a80770db2171c1d389ce87c30d04177cf410b0908d611a869b1c6a18bc2cd8731026a090c117828707760f82121c58d1fbe298211ac46b05be1a72077c03901de090c11a88a3114a2c641778afb16320edc25285b5041e109a11ac55b0a76090c01c889d11362bdc136867d0469156e121803908d614ee121869488d72a5c195822f06ef0a1c349846b0e6204d47ef8ac285df0b3c1a281d906ed090e12180b505be16d410787c085bf0bbc33e424381de00e412182df0a7601dc4f281d9068a0b3c3fa87f706ef318c24284d106ed14ee450889f15f23dd4167834503b2318c268843d06ef14242ad42df87ae0b7c1bb836d0a750dde1db83d7141e02bc040832b06020fc453187310e7a0d242458aa90e2e1a3c7ae8279058e0256028809485bf2a64529822b050d090e01c869b04860db43018077045e) (ReplayFast.packedGroup 6 0x1e7c1148edf0f2e24e41b842ff8b06090e02e832b049a093c1a782430c2e0bfc04087ad0f6e1ea42c981d903320a644c787bf0f561cdc27883b3057e1d8473f42ff84860d3c00d801d011201741958b6510ad090e1a7801b003a022402e832b082e102427083c70b62184417f8cf90a2a1edc43383d5048514561958515032a033c11490148a2b1eb425c87bc85ff0cac04087ad0f6e1ef43d485fd033213ac17f8620878f102420b84e1069e006c00e808900ba0cac1e385150cd21e3c67e80810f6d145645286690a2a225a1e3c8670cd21454437434987660b12192c34500de0c9402e87bf06921edc278805d06561edc17f824d0f5206645cb85310a5e1ec423484b1131e1c2439e83510d1e0f1c5d24349802a007c00e801b069238d43cf434986921eac1d385ad0f5208b4332870b0da61ef2332c3490cca1eac3de83a71f411b3612e88990d9a211a1a4c349110d1b460018856868b017412687b90102222c1958b971102263c3988aa9068a1a4c368882d1766212a368c4eb20462284117884a8cb30ca41d4824d002a0d6400f824f003a006c5cb87b1131e1cd439b872f0e1a1d84368879f0c9a3b1427887ab0f7e0ed432c46098f6a010443242998652263c39a870d0e661c4c1e983a704f60b3412a82990c111c6e1d08d4e8a2b017420b84110a2e13c428a834f1c3d164e1268015003e007400d87b10b26305a38ac0770fdd1c26126825105f105860b0885680bb21cc02e887700721eba02ec05d10fa0c961f4861116ad017602e887b10760c9440881610f050c961268b9710e20e8441d822d1f4101763d7824d172e21c4192898f0e622aa45c7887d0e0a20ec76d8811041e1e0c384823318ca067c02e4709841e199477a8b1b0aae3162192c325068221d2383c62d09c11c0e2698dd68dff1bbc36346fb8b6a16f4335467d85e619f227bc49d09ed1bb62e383731e3d1afe64281151a25121e0cc822d090e392a0fbc10d1b3d03be07788cc834b16e40d981f681df1afc4f98e3d0e622aa407789b71e8227f411b80ab176602044f185130dda1bea077c6ff0d7e27cc71e873d0df202ac0d289fd045e08cc07746ff93e6278c06784eb0d7e38f43988693204627f411780aa8ddb16c401c89f88d7f27b446686bf06da27e235fc03913e5166e34886be81a70cb406944878e0a1c5c278832d090d03be07789f9016a166a077c26501ed034e11784f101de020406946e3857a0d4a36ecca71926042c64146d99ac6048c6ab414984aa0522367c2f31c71079e1ce81e71f4d1af6229847b1fee39e2352c0291d0d1a86158867c8d3f0fa4335469d887a1a6e01a82731d0a1d422f6c3970bd902761b08029013913960c984e48d2b243401c8ad8814b185c0524691845e173233ecc4704e103be35287990d421c6c04084f101dd19de1d880c887730ea42d283bf07723d7a25ac789048d12a61d2857b0b4a24ea1bac3b70422032216dcf8f091d0a1e7b88ee684bb0dd412e85b11496290c01c88da84bb293c1ba8397071a09745268a091042209446d822f148612a452585b30b5e0db451d83d31c7a1cc41bb807b050e28c43a285950422108416d8e50895300e4521437591b60dd45218039149609747698a4c86eb290c12e8a4d06ea293c32f803914950dd612e8a4d0c7219ac1db8595042239440e385f302b63a4212ec25d12a50b5e25482d684bb28240c989b3148601dc33b8a270e621ccc39e8e630d021be433e8265048e292c0fe836d1476236c6298a4307420cdc1eb86171046207c527866906ea17ec3388f5f00fe01f406585a30b5216ac746857506c6187c12e842f096919f650488db045e1c7a33bc3d71c7a1d6c3a18a3b144e04d450c467587663c3a003c455093a001a1fdc15902aa351a09ccb3f1d1639e41fd813881cf039c68b811d19b1039e073812919b119ce01c80408cc310e4270429b87ce0a6a326c4711e15063e326818e85330b8428c82988c070fa43248e330c060f4232cc3e90ee1195605987768c8b1c241e8462f9fe218fa312c0e101c60622307c0b11ca5180e735830905ad180622d8f8f1ce209d41d784928bff031405e839c8ba31c5c3828c9906f218f22e5c3a91e5d16de10680b5076e06fc06481f901e6174a2cfc2051169166e2da86ce8b1b05b40c285628b0b1bc42e5874b0e0a0dcc7a245838cca3b4a268c4d1084115be2cb84390bdd159e558836f19560bdc1d68f6a8ab70d641ad83cb079a2c920e8c43303a1151621e8274814f126c05342618862009c130863e83a30d8474387030b0502762b3809d03a107961c481e5009514ee22f804b80120424025839c84c31abc1b0826089ab0adc26a450b963e38ba008c0170022016a282c5690ade0712281c435004e38ba280c10d1c5d136e35e86c7000f03fc003813a89ab10f424844a5876a3ad40108057058111d62d689ca88a3043c0908d5e884f36ac1a943ff999a0a546f543eb85a60c621e1c3a91f010df63ad8fcd012d0dee1bd8dc30a3e36f21bdc5230a4238621b8c32b060105de089817686ab0ea41f943079a4a34d408b8d10860b0674267855c8607396c03d8199012d0bfe3af87650e2e24e41f883f307720dc417f40ef860a0c0c1bc8f46819f0cac1a2873101de033a069c0d501a60dec1be83c107860c1c66d8644862b0cac34983150e62))))) (q (q (q (ReplayFast.packedGroup 6 0x2f3c1e681bd17de18d40778055013a2e420fcc05502b62e4204ec357013a2f6c03b8364839b2f445e7830d17960e341c78bad03f2044c0e6894686a30d5c1c58381058a0b1c1798364861b01545c8815500aa2e447478bef00aa2e441868e9117c50c365ba8055172239f45ed8361061a2c9c1ab838b070211a414a82c513990c3618680551722037c331430d80aa2e440aa8b7516aa0c345e8805517220f2c1ab838b071a0e045be8b8d1cfa11245f18bdb17de17cc1b085c5131a046c5d6816b06322b9c0408916861b01545c881bd17de2dd41868b7d1cfa11140db8bdb17ce2f4c5e7861b01390c3602a8155172108e60188e14833f10ac088845308f50156365805483030a2c1304055964e01545ef8479164e08e45e58169175a043c012819e80ab08e45e58b27004a01540b48bad021e067a02acb2716aa00ec18682391796155c012818106a203a4357868500aa0a2c03b835280ab009402a4351964e043c5d68239179610c45e8830d079a0e346258b4d17e10c365938be30a022f8c5938025025203a43578685061a2d5401d8054861b08e45e58be3164e0094094819f81d21a9c59f819e84732c9c2a28b270472022c5aa4239964e15442808be3047214fc145830d06a108e659385510a022f8c1458025024203a43538b3f17d62bc45d6808b08be2d5424782390a3a2f9a2a8cb2702420094074808b16aa1a9c59f843117a21a0c5f185510d4a08e429f8f9c84732f8c18d8b27004a048407486a7167e10c45e883cd06ae2fac5788bad17e201245d785530bd2262c0ef82391326267c4cd83d317ae18ec1e146a58a2e3e745f58af10a3a2eb45f88be708be17a45a8468382420094074808b16aa1ac439686a7167e10ac5c28beb030603645d6455185b20bcc1a28bda891f10e42a5848e88f302345aa419f82e205a45f582211759060623c8181033e2fc423c85510d4914061ab868283032fc4280857508f20f340c086348d9710c40608bd08d4b2f9c28080ef0c362f4a34ac10f0a1514065f7843117a20f340dc821c88f32f2c23c8bc517c511e623c8bad021603da23ccbd308622f4407b8121164e2dac0ef8bd7047a02aa218c431175a1a5423c8bcb0d3214045aa46998116023c5938bdf0bef00b40228b4a8a0305fc33244798d2a2f2c08f8bd304822f8c21580eb0d521b2c23c85f717cd11e61ab82770a022c9c5f18bdb08622eb4070866316ea1a64145828f17be0bd423c8bf08d331a545e5811f085603ac357826308622eb4070835b06b22e241be8beb17de11844e1450197c61a545e583570a020a5413b8bda8d2b10c45d681670cc91a0e1458295052e2f6c3ba8bde8a0310c45d68b8901162fac0c18b5488f30f2c1c5834d1ef60d4a218c3570862199423c816d0a022f4c35686eb0d0511e62808bd30d5a1bac23c86838eaa2f2a23cc10d0a0211e45ed802b16aa142c5f5816f0cc919ee593854581222f7a23cc6b10e5a1abc342810d06ae00d433d8bdf08f22f8c7f18545164e0a2c012803d00a919ee01a83570d9e0bcc5f187e104e2114c5f7828b0b8a11f223cc35704ee2f9c01a84530a4a11ec23c828b0b8a19ec5f745018a020d5c218c43708622f6c13b8be68a0314040138b748ccb0f3410d4663805a0d641ae80650fcd19661c08ea08b270cf41a08aa08b0b0e8c49f454786720d0454f45158d2a2b7a0d1c24703461902256c28b0f8505462bd815088eb1094227873f0e8211ea203c5471f391006117858483a300a40e841e5873607921a2c02b06890276219809c87c33cd420043c787aa1c6a1bec4330d49056e0ad8bcc80d701ac25640ad8c4a02b21b9c0af08e90dc619b837c83a706640e98247077a1bdc49c8f7883f704140fd436f8856009c7d54345886e3e7c06b4325806a09dc17b8fb10f850c5669a811d1a210c1e1838315128a04b40958c9a862b0c1c6498d57025e358a183c307062a045408b8cba862b0c1c653811d1b3d0c1e089811b023232b20fbc31503ee0c1c089811b1a590c5618a86d9023e049c6ae43159a22343c0968d1883ef042c08881f68337066c341869883e7101c78941619c32387428c8e1e80bb07cc02e816100821c5443241f380ba00e40b04195841607ca02ec315068a1efc02e8ec30f79017602e87b50656007c00a801b003a0c943cf816107520f5c1f687350e5e1ea42d3824d040240043e9857503290d160b0801f002a006c00e83250f3e1ea41a286d10f790d1611687b507523e82192c1611d621b442e1824d083610245cb85a0862b01740b087b70f6a19643cd419586de1ec20b0c19502c2224c11b819502c2224c3088e570fdd05860ca8843032a01740b08fd10fdd05863da881d02c2096c44742ff863e0f541b9837907da1d7464c4243825a049c6404195864a0d1402e801d0036022412182ff0a2a0654275805d06560f1c2d886631eb608a418a87ad0f7a3e643ae8370878f13ac02e832b019e1eb43de87bf0bf613c20cac32b078e1ef41f088a5109e08bc0ca43c7878e164c3df83e18b62198c1f0459385be164c1158f050fee20d42e8c19d1961164e0558c5310a90f1e19583c7032a08a411780ab033a397228ac32b01021eb43de8f050f7e17ec27884eb078f1e740ce83c689e30f5416687950ba218f4398837307d90f1e09e8015003e007400d8cb10316) (q (ReplayFast.packedGroup 6 0x10458645a58fea22ca0fac5a50bf615ec0fa87d2912302c40644763936a3cac4fd457d838e1d8c0ae44b78afa12da443c597038d0a7e029829e8d0712e434148838422132a43fc32b14ed070607280df038121862ed8f0c8af314646dc45778b663c22274cf29137e13bc27685790aee13a2426c575038d000608880008d4300c43504615821e213227dc61509f51b2e0ce86ca83cb0e540f247fb85ee1fea056c725015918ee1c9863a8ebb0f543ae43af875e38ea3d5c615137509161178244880308bc200479f91e600e454c467b8f0a19ec3c54245848a1006378840115521c141de83bb10c116262d8879f0b121eaa311c3d70c4521f62ba857b1d3a231243dc33d066e295a1d1c4b91b8d05261d1814890f308b412e48778222327a43ac08111a108c64788231141921ce2bd871a89cf12e42734845845a08bc46f41e183c607820a4c3d902910a5e14b884490e301b47d7486f85ea0d4a36ac1530da92166265859090af1fdc47548459bda331c14a8de48f13093c1288788905f24c441746bf908a1afc6ac483d866e2572410c33915b120464108d27195204a46d344c3903e20f465444bf857a20421fbc4bf07ee130a027c39b009d20f641e8da490a30a2c1a9484d82721a9c6e945eb818e02fc7c745df8bbe17ac05f8f0d1059211635f88451a4d151e19f8546852f21346f38297198921361478291199115161ab85448c0f0cf41938ac8844f181c11384a6909339ac3224845821e32a241ec08d19dd20ee06180bb073920ce380837c903f207c663808f18e920c61498364905f119c6ad482d80b60edc32a4825987a30b41b08b7a90473a2c003480d820620320f3c045005a079a410c821190a04bc69d48218246048466446bf8d7e04840858c9484e70a2c139481f8122022c67840d98ed2036240ac02b1029204e06388129037260440cc34112fd205673d870e90271cb47aa85df0ca9204601785d28ffb0af43fe480f8516016a3fec53f0ff9067e17d8ffa81ff048c000c42b08a6067c3a38749167e1aa407f80011c5d1b8e2a586e285773f647df41e7817e016c15482bb03cd1cb60168b4a8b270cdc2c9447b88a611ec39684da901b06ac010480382721a9c06b48018086016a3fec4591e0d1fee2218f6a8cbb1384330865c8ff31e74544819712c51fde7f68a8f0462281a0cdc45303350ffe1ff8df88feb33544ca47f395b2010458747e7944a010452244e787ba139a2dfc1151a3907ee2df81fa846b08c411a41cb8592072a3e1c2010de5072e0e5821a89e30c7c278467d806a19f2367c45509e90b5636982d485fb147c17e41e5871e0792319c0250c6506be30981ae886310ec2184601806a1b3a201c4030c01183e1ca860e81cf014407347c19d6a0b1a376c0f10dd91ef60ce8e488e97039c00244fb89f605143a54725849e094439247b9854a016a0e9c22b03a51d5609e87548f5f08ac52a47ab97ca1e7e3b785fc8f3b0664816475d863e1d747cd471d86ae1c74393479b8bca158a3aec75d07e11e26189805c8ed712e43b5477982f2378a3bbc20f016a38aa3bac22d045e23623b9cfd113e91dc67818532853f11cc14f47559036392232ec4430585196e32d87550cb9188e31185c68edf144c02e8c888ed70cd429747558c0a19b23a5c2d3095d1c8e3918e508e8b24e43ad4741879e18c2379c3a90de513461078e9688d711ac7bc44c7898e13421fac3f520011ce621f84490be51c9618c805c859f0b3c2898f6d0bf91c8e0dd815c8e4316c432e471b94ce1c6c48146f385da1dbc379446b833211aa38dc71b0e422b441178f410de213944b8472198a6274a38fc2010e411c6e38d8a22841b08cc10688448e373f444e947158222324a1c3c385070e119a384c45f10311bb626781868db31b6469b8d2f0256323a36cc6d91986047c65746d9824a22fa369c24f04a20c4402e45ed870a17b22c2c3d90b09034606889c6899f142402e84ce8d97135c7da43318662095417246b987520fb2358cf8f092116ee0928d288a1f143c2dd85fc8d4b0d04299469986820cdc4ba45738a9e1c1a1b3c0b306cd06be0d785728d0b1a14092812b1a591a166cf81211a691a0e7a7852d9da214b233dc70512721bb231dc38d1cd6333a319c42b025238ba2abc4df047115461d782748a8b0ebc1ce45018bf61ae20f0c1e10739138e21f848c891f0384071818688f31c74270447589c6187a222c1c70c5a2f0a218c35b06ae2ca21a8cb8718ce0d84627434d869a048c0908b46869b2c840978ba2861b186c63041f9822e3fe20e6c35707160e0470a900f00620b1a04ec5391fc901c621a8ece80ab2f4c1868bcb00aa2e441e6807104823fcc5e8407180e2185c02a8b9100662f4c1868bcb01be0f2c1ad835906ae0d741c5815b17ce186c0558bef17e203d40de81bb0b422f440e685e117c604b4293896500da01dc0108045009219ec1a88f7b069901c65e9830d179601545c880df079a07e45f3809d17a2090405580f5086218d431981bb039a11145f1812d0a4e25940388351164e14044ad4071861a2f2c5f1852700aa2e4401980df06b20d5c1ae838b07020114010805b00e20a2c3f082bf08ea150c5f5444584de117c2ad4431861a2f2c02a8b9101be25a4096811302562f8c5d68b270cc61a645aa409d96ea07e402a8b91036e) (ReplayFast.packedGroup 6 0xc6c0ca87330d021c4c12885cf034a007430f83bf0bf60b8400f862681b301e443480a50f59007600d81a300f21b4402e850904a2173c03a819d003a199c00fc24d11020f1c42e401d896201e420884090922157200dc015034601e400d8895014a1eda00dc0790da219b4204841b0b42006c00e81991b95007600d80790da219b42048077082e138400a801d097206646e3401d80f221cc434401b912e064403c86d10cda102403b841709c200540d181a506823de439a873d0e6e1cbc3478761003612e431086a51b2a13ac24e87251c6205a403d86c31afa036404c401b80f221a438d83e50f990056368807710da01e444e8015003e007400d8673182d09360d181a507521b4c18d83ed0e6a1cbc800824d078e408c40b424da04620120ebc2bb0ed5072e2bd87b0834b1b441e983d71109068e03b80790c12222a07bcfd100e903be629807480f301e403bc07700e901e61268b9700ba0f9c3c1841f081201e442187a90ffe20fc798858910a901e6077872500f61b4c18d801d002a01e41268b9700ba0f9c3c186d118a603dc3da881d1126140444740f7832a1cc4554870501ee0ddc5d9883481ef005400f801d00361e8460b8bf30f7d03be00e801500f203dc0b881850da2017428482110a2613ac1268b9707ce1e0c20b84090cd2138472b854d0bf23a342f785a308d203bc0d18341066e219a07bc78901ee0c6c02e850906a601742848513049e0edc1f38359073a13ac1268b970f06094405d83d1174a17e423486d101de06940ca87310e6e1c143b086cd0a6206640cb87ca834b20742d6889281df03bc0ca889310ca2224341888e81df1cc439b87050ec218f436680ef0a61068e204841709c2219444488430f3a0e8c44740f786360174289850909d609345cb83e70f0609441ac839b0b460dd41e880510bf203dc0ca87b5103a224c421879d0faa1fdc0ff81a2832b1fd41f840f78e621cf4382868f0c7a1b3404d80ef83322152055c3a907ea1b9a03ac195015616f418088a701de0654055902309d601d47db80f7034a232439b83410ec20d8a07bc0f701df0654055902309d616f418080751196033c14289e08157075c180807501de26d4055822b00de275c0e5875a83af03bc07bc03900e903be0ca830100ea232c45e85a7015608040eb80ef1d8623242df80f683af01d41d486e710fa0fd20d2c0751c7a1d6c35981a503ad0d8e32680f6860306542d8861103aa0edc168c2110b120b3e2cb8739038d06964618135118106560ca81a500ea38f43ad86b303ae276409a89d0832b01d40d288cf0e7a1be401c89fb01560c044dc822b032908361b287e1038d06960d281d700ea0db410680ab00722e5c775825301de095c1e0806f13ae1d6c124cb491c6d083605581a503ae083477580ee841b01d40d281d706da232c1d485c70e6a1cbc07b887d040a271a0d2c1a51daa0b3a0d2c1a51d620b3a0d2c07501de0b3c05a835f0aea08340d4820b1c6a232c1bf85cb04520692106c07507420f4c1f787331cc60d8c2fd86810c3e10bc12482d1005202ac1678731007208bc2cd837704ae1c2c24c807d00fe032c2d585a9001a1fc4037820c859f01d41d083d307de1cc438280ab0c720dcc26282cf01de17ec76f870b0b9619043ee87df117a26a42d1876309d60ddc349821100f626b43c3827f0cd20fac2c085911d190b3e26280ab06e601d41d083d307de1cc431c82cf117a26a401c859b00de0ddc349876309d601ec4d682110b2a160c13f8e51038e0fac61d42cf81560dcc16744c581560dcc03a83a107a60fbc39e86f9098a065445e44c580ea0cf405583a107a60fbc39987131e5601bc4d58255078e15d426280ef04ae0f0471b44c5a01639421b9c22f045a22f2167c07507420f4c1f781cb8e7a1be40cac4e501ed051e1d083d3039501d60a38075032a26c203ac075006600b41b989f5059e27521b9c9d50156231c02089f104220edc0df901f034226c42628372859f231c3f7804113e208442878237038e1eac42c4195918e02ac0ca81a101ee08ac0ff84e506e61bc44fa8aa90c2208dc5d9821b00f6020460382cf13b90656055822b01ee13943788f4119ba27d20a3c1a90fda1fbc1198ed50432085c3098147041638d40ca8eab06fe3eb440643298aea186c3b841d793ce23140eb89ef065226bc2fecf410e6201bc3ad871a865300e44f58301876e083c0d48eb1203e06fc2cb8b7c83af02ac27f89af060227a426281d6860300e44f587eb0fd21d5a0ebc611007227ac27f89af03b203bc11580af0b6208dc2fe8285043213ac4ed81a106520c043988aa90dae1c5c78b81d707823faa2bcc191113e228228fcce7021e35ea28dc51f0a3635346bb810f19c50dee1bd8dc91c4a14ac70f45258a4a36d46df851b1b8114962bc85250a3e37122bcc5791b6d22865d485230a52388a44fc5210a56386a44dc8e5007229b244bc16502c61c92311c5fb0c45138e1eb85fb0cf6187a1ddc14d09c6071a11ac3bb0469151e2c9854715760ccc569484d909a161223ac03911bd072e25c84751f7d06d61648021043206d40e54577876615da2c0c5b30766160216dc86105b51fce3f989228feb0f541e9871a8b7f0ea42388ef705d9114644b87f508a216fa44ccfbb04b9225e3fa8c8f0216327a3faccaf08a234ba3e9c92115ae))) (q (q (ReplayFast.packedGroup 6 0x1b260428e65004114b629686428d2b00e447842d5810a0b5233fc2371e39191638c8ecb0c89198e532808111c9168644d8a688af3009434a423184622a6a2adcb19007224ba23ac47514a1142e07285a0897b12f46b5810f19a112f60948762823b34fc68a811d190d12be116822b117512ae19b809b0d1a1cdc3ad44339aa2347408e8c8e826320f44b1411b823604c463f442d8f3e2a3a1c7c87514050e06012850a86fb12ac24f801c82f705ec00e43518086008206ec35701ba0c3603b8364836f2ec411240dd81ba06ec1e6814f043903760a7838f01ba0c340db8e66861b0f3410e40dd82aa0374628814f00aa303c61e815b18ce10bc5c580290516037c3318b6d014e1b0c74587010d92097c16e8c55057a3184293830d01823092186c12d1d0503760a78055051603745fe8b7706fa098c3a9843317ee0f340ad86351812186c24d81d1097a170c28b866d182103760a780550066037c1e6838b07020374616815b01ea18d4627842d0c360d44723874d1d16029c5b18663061a0b021a8c199032e25a2186c35d07160e0433184fb058a2cf45dd87030619037614580dd16f620941be86fd1d16037c1c5838106a20b046178663011e2d721a8c14f00aa037c1ab838b0702056c07a8c370eaa029c3818b5d0cc60b1206ec433029e015401980df079a056c07a80dd0c6a0d441b0861b093612bc3318b4f014e1b1c33f8579097a0b742938b7f057a2e0a257c35d07160e0416282c1163a1c0c0458b4f09f62dcc186c115133a25a206ec03300ee0a2c06f83cb06ae0d740ad814f01ea1e7433187551e6e037415e830d008a119e0368020861b01541c5838d061a119c2ad430d8a2e150c634830d16dd03761e683cb06b60d5c1c58381057e0374257853d0da6315a3cec35707160e0416282c10e061d563aa8193032e2a023aac9610332262a381c53f0902156a186c49b014e1b1c33f84bd0e060c3408b86bc848704c4121429b85363392394c69908360ce44b945999ba2046c6b4431f863e1662391c23b1b5d197e1178f410de21392035c06b1f66007225dc4b9093212ec39484f4850f181432f82870c6112de2ba80aa883b10743aa441180ee409a0e0c1c108210f6e1ed84b6853f0cfc14f41f587b607d2387c02b0e1d13ee07087228433131c27d41b384663f2412882190f5606cc0e5478981ca15b40e5447b822e11ea1fac07307e915362da854c8f0703dc46e477184ca22e23b5c0f714511d8e0888c968b4310742d081c48e072f045e3861b17690c361e683cb0e060c346194757999a33ac30d8ce88eab0b240d747398fc60df2392cc73011e329a391c06500920082381cc5d18b60f422e2c3a90b8a2f747df46ed8352082c0df42d786120b5a36bc11f19591b4e38d833706462b8a368c6850da204a469246418c82062a368c12f0d091b3625286ed07051b2e19b833908351ade326887e8d070d0419e88fa8c9b0d041968a748c83077c0c4463b81420082311c3a90c45189e305821a8c1f00940744579885e3afa1f9c5331fb20fca292c5250af2149c450454587461512306c467039518262ca8e508ba32fb42e7c36d0cd516be2d785b3049b0c041268634803f007c33585c784220f7e2ca8e5102b6071a00fced3083601dc03a8cd707be3b5401c825d125208041d48575003e271c648890687bf2c544928bed1daa2c04798825c80eb29ac1ef8a90802b005403a457d8afa01d21fac3f500e913ee27d80748b7b400c03a45b78ba201d22c8c75500e916263de80748b031c8c03a455d8d9601d22abc55700e90e0e1c1807487f70fec03a454d8b6e01d2182c30500e9137e724807489bb3e5c03a44d998e201d226bc95f00e904fe09f80748283050403a44d3916e01d2266ce5900e9093612680748993133403a415782ae01d2079c0f300e9053e0a7807482ab055403a415982b201d20a9c15300e901ce03980748297052c03a4145828a01d2036c06d00e9131e2648074833b067403a44c589b201d2253c4dd00e91296269807481eb03d403a4143828601d2248c4df00e9108616583cf1dda0b9a20fc4410395106e20d80ef1615106e544891d01ee09741178f410de213944c944178cb619aa208c3a30be5102659f8822836b0d846fe4015802a06d2042c01501090fd600a8870844f005411343ed802a20ba1f2c015098d0e8e00a8cce8727005431d4383802a1c0a1bfc01520390dce00a860e860b00541824363802a129206ec01501b90d6600a86b684db005413640b9802a02e2195c015094d0a1e00a8286863b00543ab4301802a3be2164c0150b210aee00a8930850b00543064251802a0b22127c0151cdd093600a8e40839700542104021802a00820d2c91300822bf209ec13d00e9068e1c183930be1057601380a881b32e7c5d083d080f3034403c832306562b4a068c32d06720d04564407995da0cdc565405d89ae01d200fc3a9045e034200ec15d00e9006e72b8074802b2eac368807900ba09440d18077002a213c425883f107215ec1e388370b9e1b4400a884f00f2212c41f857b00ee20e420d84090b42105c270866d19be211a00ac0770346017400a801b0a121b4c18d81950e7a1a3c00e801f014a072a00fc05d0a121c9403d86d3063609442e7807910ba0c743ec401d834601dc00a801b01b201e402e85090da6) (ReplayFast.packedGroup 6 0x130416f83c1129a01dc4a5875b066e1cc439987050d220ddc389850907c601ec2d585a90f0e12ec4a4902905c209544a74117838e0c346154115845e04543b987f6822b08bc1148115014a03dc26686a2822b08bc11580f714a5044e1088fee821b17bc2fa85b30591042e0038df90a32380201fc76f007d022e0588020810703940e2406783be07a40df405f92fa146c3a5403f8576196a017c301050a199a015cfd71b4e042c69d400780ee0434679802b1b52019c0a78d8900be00bc0458ccb000e37ec3fe8df71bfe150c61b8c39069e0d4c7f482fb06160a2c6f48429022635a401f81f90d761a1c04180c10b32114c09c86bd0e8e066423e85c30ce61682089c46116d21bec41d4067800e37ec0158da9021a33cc017801d00ce0b5c69e808b199637fc2a18c37187201dc1a9828b057a0ac41e88df71bd2180c68381230cd23b3431481b4821b001c6fd802f1bfe150c03b8f9c805f00ac6d48def005e06641a08339018f01dc534402f800e37ec0158da91bde023c679809119960614060802e817b05f400e402f9ba200ac6d48def1bfe023c67980911996001c6fd8c371872378c11f802f0a7a37dc09681831ad2073c0cd402f9cd611bc1cf86cb061e29ac17c83d1026a3f8c15a82670c9219ac3348629038100ae0178ccb000e37ec0b28d89005635a40aa8d3d021e05c43608cf2805f00ac6b48155000e37ec0b28d8902e233cc060802e811b0f3c31a402f9a7a374408686c08057001c0b58dfa800f00bc6f7800702aa36a4015808f19e500ae0038155029e00bc6f7808d09d602f4665802b0abe01dc39440bd800e05546d482fd005f031c00384eb017a00bc0a78186805f00bc66580c71b52022c67981791b1202f46b48af10d6a03ae1118ebc817b00bc66580c71b5203ac0038033011633cc27d808d00ee02f44ae80b1019222ac33983b712cd02f6003802f1996031c6d4808b19e6012406f8c37187202f2075c02f1996031c6d4808b19e605fc6f180070092037c61b8c39047e374405ec0bd018a3e9c0ee83f481d3007c334402f822635a40758043018e36a40748d89093a001c01784eb10021cb414582b11bee0f946f4842908f5044e00380df01d203ac1758043005e30dc61c85d3076a02c41548fa7073a05fc0f7821681d7031c0748d89000e00bc6d4808d19e6017c7168d690ba612fc14582b11bee37a42148b8516b61d1a074c14f000d023604680c782aa001a046c08d19e636a415b8007029e03a46e880c7017e36a404684eb186e30e46c480eb1bee045c6b480450c823e9a075c0e91ba2341c0638007006602fc0de8dfd011a33cc61b8c39087e17ac2ef8ec909aa1ac43618de9051620ca074c007006636a404684eb186e30e4096812b022637dc6658d69029e2dac2e9818b076a02d415581f107390236003808d199603a40aa8da881d300cc09781151bee35a40248baf035613ea046c00702aa36a40468df7029e00aa046c12d0e2900ae0038155005e037c17580b10086016c1da8c3718720aac1ce84eb0356310c6ff870903d6061a003cd3d0056001c04680e91996010c61b8c390e5a37dc088812703ce35a2074c121021e03a2046c02b000e03ac00e808d199605e46f182211ad211546d48d3d00ee1a846f480d70d4e2cfc0bb8714811b08840468d68844300ac0758175003902360758da9000e34f40468af081d734f40758ccb000e00ac0b48d690442023604686b481d700ac021800701d61cb46fb40eb9a7a10ac01580eb0d4e05a40b18d6908123622003c5f7199603040158d3d1ba2001c08f810d01d336a40b48d68800f374469e8d07004e001c074802b02ea35a469e86a7167e18ca003cd3d1a0e009c00386a701d118ce07e8778800f3a2c59f802b1b1200740b480071ad103a60748d3c8bef0bf46d4802b1a7a05a46b485f702c636222fbc10f004a102435380e885fb02446f742b78116332a046c6a9056d00ae679808d0056332c0458da8856f18cc06b8df70c0237a20f3c1e71ba100ae0468da919e600ac0478dee805702346d48cf31a7a00ac6b4803f02163ff435a86a901ae37a4158867c805700b40468da91a7a17dc2e98df705160ac42158123170a37a43a4802b16e102366798d3d186e30e40468ccb005a052c6c48ec90d8639ec3b482b71bde0bf43638d690bee174c0f38df7056237442158de9024e1cea363cc3718722fa408681111ba2204c6fb42fd8ab237fa15bc08d1996052c6c48cf31d921b1c37782fd1bee1b0c3b48e7b005a34f43a985d3056e1c0a3a9ccf31ad22fa4086871581823742046c051011905362f2814c811b33cc69e8ccb011a37bc0a58d891d921b0c73d86331bee1804381c70f1bd11c0621d87888c1b0e3430646d181661954064441d883a072a1a8c3010c690c561d88fad06e5046e08d831485df1b4417743159fb60c5438a8c82862b04a418a42eb805a01941a842d785d60b5a35bc40b0832138407146a38f5e24ba0d7c1af03950cae21d832a87cb36a46fb85211bf50a262a4853705120f9234ac81b1d820cb420d464d8d2a2a32306c38b06b6183208dcfdb024e046a237c6b70c9a106a1dec71b066e08d2177ccbb17ea320a11ac2ef077a08d21d5c46f07561a8a0a6c19d02991bf621e8ea28da7178c33644bd82b23da2071c0df01c6007208ec4bd0239)) (q (ReplayFast.packedGroup 6 0x16bc15d866a802f05640ad800f0056005c033809104fe401c15f82f7039a1a6c3168726812301dc00b828b02b2056c007802b00ce04cc03c806d1b4a30bc6f68d391aca191415a80ff0cd214843248df080cf0f9c34a8c30802f0a2c007815902b6145c00b8b9d17f230d407f8bb6802f00040ad8017026e0afc2aa838b0502191438c862b02ee03040fc841f038d005e29b800102b2003c09982f7039a08e422182a50e323d4c3168187018202ec265883b0c9e15143334001820e00040338017103e0b1c355808f85063ffa00bc54f0792005a033c107075a09dc16782968003041c0ac815b001e04cc5fc8bf71b4e349c6ac83b50e32041c145801709860a5c355806505ee0ad432e85170001005e17a854f1b560ba413b400f82b2019c5fc8bf71b4e1c640478107002e003c1cc8fa5058e0bdc13b84430a9e1c1c7a94017876a041a007c1070e320384048800f002e006414187c1058a0e742a7844305760e8c3354091a03e3e9a047c15b02b2349c680802717ee2fe406080451b32049c06180bb1cd23e9c35681c90d2e1b840ae820906be170c222406781c2024401680450ba6030c05d80670a9e0aa41e481eb07ea0d7474f8fa680cf024402280bb018603840338c31185e07ac0d58fa680cf04cc04880bb0186023c0f78077008a00b42e9815902b6028415f827f001201e47ff853700ce062a050c1cd014107be1a58b5e8143011407081ef1f4d0246070810705d60c6c048881f052e2cdc59c80a085d7041c16780e1103e0a5c6188c2f01430194024807300ee0c9413b84430e3200841cc828101423d4a167c2f50a9e0f241678277055a0ba638e862d1ea50b3e17a854f076a109a083c0f30ff6041c4378296830b0e2405c853a82570aec333412182b61afc4088b790bd204840958ca9024a349a095c12b023e3212090ccb31a6204846cc402b805606146b342c3820e080a09ccda51b4e0a3c6d141078272041a14bc2c3052e03ca15bcead0e1d0ad600e806b0c560f4214ece3d0e661c4c148429b99ae394402e866a85230cbc1e382550a810a1679a80f284db02cc0f5424584fe03ca11fc6cb14d20d0453542378b1e072a050c7890141088617b80e2843f0ecc2a84203858603ca0fcc88303e3102c06f850a83df06ac0f5820b06cd05f604f817c8353141c0d441df938a03ca0d4c50f046e408c2c8410787fe153c14b40f381de06a40ef8107158203cc0f841df81de077a0f3c06d00d5077e0f38107035203dc50f890103a607fc4b741dd9c6a0972083c107035303bc47181e700de298c47181e710f608d48044107820e079c0ee81df07a60e8471e87310e662aa43828713043e07bc07b88d30352095c079806f078209742c98a1109720b9a0f7c1dd03ce077c71e87310e0a2aa4083821f158638d450e41df83be079c10181071c6a2ad20eec1dd03ce3bac76a820283bb041c0f383d307423b542e381a991fa3cac50d41078c72170c08385170cd6079c01c85170752170c0ee868311fe066417687370ec23da425884950a65041e0f381ef0352029408341ef8c7207e400f41a983f22afa083c1f911f503ce07b81ef03ce220c18e836d01e6240455c8a1f045602bc1d0874f09ca25ba079cc4504220edc441836d04060f4c1d08e3d0e621ccc55487050d02087c50e88d30bf60ba4117859b06ee06a438584eb00f606742d1813d00da0864167857d031203cc083841c843f2fcc76d88fe840723dc2fe8a1483df07e4761858303dd07e62e180ef03e307e40f781e70406077447f85bd03ba23fc1d4857503e21df449c8e3d1dd623da0f8d00103e1080e0f7803903cd07e60f781e7007224020f8ced511a507be0f38ac511fa0ba40d481ef0e620ddc3488f4100f613ac2db8a1a83df216c71e875b156a09b455141e794b603bc0f388f883d701cc23341e7957a03dc50b865f12d9077e1d8841083bb172c11680f711a5073e2bd85cb07520f5c311823b07f106a655388f5035203bc55741a983522ab403790290fea195c7958ed5142506a603780a515560f5c81486571e56284c0d4854c836b11cc19f829c833702ac09641398a92152c09c4185805635640918d1282fb07142f181be82ef15c42b581c4828f0b242f741399bd633341488df4822f09741a0812d032e045c102847106aa0ea437985bf07e61cd439b82290b4612c4397876120361dec2ba84eb082e18da08bc25d025a065c08b81350272294c11486050035045e7758a3d1c7a1ccc389873107a620a412e8341025a065c08b82df1466051c529866b0b360ddc275860b00de01ec51484210535051e11b812d04ba065c7758a3d1052045c71e873d0d1e0d04313821f00de080c2dd809a822f07f4114823b022a087c28787ab06fe045a09cc25d0682091c16f84b50dea1bdc5198a1b0d1a24e4181875b145104d61178138825b04d40968957028e07644ac4147828e251c09a812d12ae160c12e819912a222a412281350b8604b411286df0411051e4a38135025a255c2c1825d0332254426688a9045204e62008246826b25444aa8039115104b64a88947115202944aa80ef12b208bc096412f80ee1a6a096c12d01de2562096c3b7128e0f5c2fd812d04ba06641a08f7908d61cc439b87050ec20f8c1b682110b46253c03b8329028e252a096c5fb128e0f5c3e287c71152) (ReplayFast.packedGroup 6 0x19b2156c26105120ab2002c079069e0012101c30504050c7600f86cb0682218a08ccffb02320ccc303430f99f633dc28c8cf884eb03a41d8827485833b8c033405980b20b02186cc011b6a3e3c1dd430b83aa0282160c057004102ce05982c0835f06bc0794305867e0462181c01f00ce0cfc428811885ab142416a430184523c7217ec2f700390be6077866885e30ccc19e82ef80ee25ca016c49b00590bb609e801c85d71494174c55f003d0b763cc86f91dc10b5e130801e8563090415842cf852e04cc079428d806209c204dc045101d006602b86b30e7a1a3c19e80470086006402880030caa0f2c04d8191033207bc00f80771ef60a32136c6550f720e72058c0b104d90b261b288870ea10ad600f826105690b1e1228317058b142400f42c3888e09d2160c1c907390a3602881eb00ae1954359833d1ff61cf46178c1d0d1e0a3215fcec3003d0af674e81bb057a02ec1fa42bd87623eb45cb8057057701dc13942b9833a007a15ac289048a0a5a159c6f91dc90ac60d78296855f091418b42ad80de091407942ab81e6308c14a42a9848a0c4a083c3dd1ec1039e08380e6854f0cd42e2402d8a4e00b20d4c19d03510a963518a9a85470f5418f410d806a0432145c56b065509d6145827484e30a2c13842a18516124a079c2c701e50a5e15f80f2852b0b04079426b84d603ca144c34701e50a0e15780f285030ac4079427f856603ca13ec2a901e509a615280f284cf0a8c0794263854203ca130c48b01e5097e24080f284bb09a4079424384ce03ca120c48301e508fe24480f284730ae4079421d857a03ca0f9c2ad01e5015e02b80f280b3016407941dd875a03ca0e4c28301e506be14080f280df0ecc079401f81de007c0e4841b03ba01bc494892501ee21e42e5406f8836029458a80f704ba01bc0d7823483bb072420d88ed152a2a4407b8898803f072400f841b162600e449341c9883607240f98929003e249c1b689151c7a1cc43828bf303b907ce20d836d03e62c14037871b0d9608d40ee41f3883607241e983a11c7a1cf437c8e3504ba08ac79584e5133d07be6138c11048230fa0e4ca950836007c549836d150223b43b381dc835f1b2c56d401f81de007a0c7c8150d85060609e821c8233046467041778866147c094887682bb145c336414587163ea209cc69f18b104ce0608132826f3bac13e41339dd60832092c0f5066e1692091c66b1cda063a090c36510620f8208fc2f11c29046670c82951c2104361798750820f041c68b8d4b023217a46994107824a043c6ba85e91ac101560a2805481ff196c335837a81eb1694457803912ed03a61da80f281bb193454b40d9876e0844779810d0b2e10542638304818703d4252801c81430b241d181ae802b3f2400a405580ee19fc00e84c9082a106420684b1070601541f3866900f20e4202ac07300da103420c8415003a0e0c25184a10cb201dc264837d092e0f4438e838b06ba01540f586c91c622ee43618e7b069e196461480f3153a001406c80530c1d024617782430d0a1b5c645408f8bc219b2041c34901e501a603482d680eb1ce4281403f83e619ac7b2803e80cf0b14079405b8c9219a2016c42508f500ae3908668801f114c0888fa28003003c5bd83570002001c039807700da308c616802b0bc230f441287550e362fdc16e8e93185e2e6c0c0835280570d5c6118c2d005210bc1e5835d1f22124c14580dd1736098461e826f0e1e1abc131825f05ba30bc364834e801f01cc03b806d001e179c2f485e10bb6132c34e802b069e0d4c7878367011500ae2f484cb0bb6179c015854718621b444168891004100ae2f484cb0bb6179c1b180b11cce19d443080791861003e000800f08760042007c69f09263e4403b80730002123422d800f00561a746118e710cda18a418a402b88ba1a7c33680110c5200ac22d8373054d00ae1da82c0802319b433586050c69003e22d845d107500060008549001e10e40ac815b00220bd443786010dc60a2c09b812100561d54039802d104a18b4218402d8a9221bc17a84390e321c9c048862d0c560a9c041837280572fdc6938da30e4e3b343168c2a802300042a4800f02b200445fb8da500ee1ca42a3812105560282008c0010a92003c21c815b0ff201dc0088699185e3414393862d0ace1a6c6f9875506c23792008c197032608fc03a8d390bd2047c6e7400f82b20fa45fc83c901d2065c03340018002003c0a98bd4801f00040078011005601dc0ac815b0daa36146bf8d871a3e048c394402b85ea21bc15486d500aa0282008c00f000205640908107059e0a5c17b872902a63612007c00f0a9e056408382c309860c9413f808e801f05640ad802d002e003c06087fb0022016c2e98c21037e071c5cb8f890ada3fd44e486d50baa0a2200bc0c10995003e2a780c3002e1c640ad80c1017606fc0e3862d0882003c3c48f0f0aee04aa00bc38b06ae09dc15f400f888218b438c86450f120f3c14085770c8e199a000c001018600040ac815b001e00ac099801718423fd44378067000200b400b805b008e1fec079815902b6003c015886f02721fe403b8699185e028200bc00100a205640ad800f0056005c18d854f05620aa41e4813701422fdc5da8c2d17361fe43aa8803193902860ad8719107602460488f630cd902463168083094e)))) (q (q (q (ReplayFast.packedGroup 6 0x98c18c83cf03aa024c1318077004a06741a78319079e0a040f9802b007604346558c41062a0fd4032c1b9019100ee015809304c600dc03b8025033a0d3c18c82cb003e004c14182810636094c2118443088e0974046803b05f2042c713861b0eae354c67f8d7d070238a201dc99712f209240ca402b8126098c03b8025033a0d3c18c83cf003e037c14181670076110c223808d0056381c70585191c1100ee049826300ee00940ce834f06320f3c0a283eb07ce07cc0868e9d062a03c41ce8569039500960128189006e007413b836d006e007413b809303e632ac01b801d0962015406f807700260c6c129803b07d20f9c053403b84ee0d5c04981f30121009601b801d04ee0d5c22180df00ee004c049828304c607cc012803b01ca1f243e88003037e3b74655836d03c21f6c2ba819b0fad00ee049803700ee007422182770076021c1a7854f006e01dc04981f300aa007422182770506037c012817f0076021c1a780130962098c12983ed06360364053403b80ca0d5c04483e705123bac3934025803a015465585731b62381c7058b891a81003e6918ca51b2633b46aa80250076003a06fc0df04523f240a084dd006e01dc04981f30602189c10d83cd0c26046c00e818b030e3c6c01a84fb013e1b3208dc22904360f3c7e484dd00ee004c0498263033a0d3c18c808703d606c409684af09f9037e114803700ee189c04e801d02e205ac7e4809304c60a0462080a9988a07aa04ec4430139004e0498283050200dc009857f02ee1564054816502de01dc1a78513017b189c33440a981260a040098283006e15fc0bb8559015205b408e81630602133433440a981260a0c1408037002615fc0bb85591646046c13180a900ee0d3a054c1450bfe17740a581228027004c049826302ce05ac0b4819d0255004e0498283050200dc06f803701260a04009828316c200dc02a809305120bcc0f981e70122071434d83d1042a030a048c44701c202c43f080f1046d004e01b809305020a0c5b0809105e607cc00f8197017a01540098d2f026e047a009c03701260a041418b610122007c0cb80bd00aa0bcc0948cad195e31e423680271d9e04dc356869701520d7c0094129806e024c14082830122007c0cb82f30252370c09881378da618a409b4131806e024c0f982810506007c0cb80bd0252370c5b0809100aa047e65580138126098c10880110cd6110c08f80130bfd04ae03b834f063203ae1e7801a81bf0d3405ecc05172a04a459540a78b4a03d41ea83f10e661c4c15182e113060ee44c34093806e024c053808f094a0bb2053c19d012701dc428408f806a0aea03ac03500ee09c2031c59d058501861bd801e809f3164609852318d90126144801e806f01dc1b2844b009201dc1b2844b006e09cc0ee80df052602c4064404981be0af2019c5f304ce0e72016c3a3025500a60108059009e1b4200ac0150052328200ac049197a01d4641801500661b0a00ac049197a00b435680a7002900b60248cbd00ea00b464140158dd6012465e8cb3002a06445978b3316ce018403182250c32187404983c480eb055400a4069831e04ea024c159002900ce73d802d8c7e31ea014c14b002b329c01681ed197e005465c8029197a1474194801e8053005465c82f518f6329c01680151972152c00f8cc30332065c4288283196e00a40ad8c82805300a465984371f9e01d430b808f1981005601681ed197e329c291801f04de1c9400a801d006605d436e4033806601dc0984033802a00746538cb30e4a08f40bc8cb4802b00b40f68cbf197a12646538523003e0c6c2b08725029e328400a8c9308aa00cc20484db0e9a1bbc27984f50c720c8c19383f704c2185c3334033805a329c65981ed197e064c3628ebc802b10fc019806508be01240bf8014805b01a465c8725005a0244183815b03060baa016c069194e32e43928cbb01d632f417582f1017a053c650802d0306324a075cca7197601a465c852b003e056c64184c5098e12940398c7b038e06fc3c4844d06de0a3c1398cb680d301a40ad8069197603ac6538193197a149c00f8cb31986150c65f8223033e19e439f419f889e32f421285270c2e0a2c2e184770e8e3a2c0cf428b8932113c66185271966199c31c84f31e7a1d62111ccbd194e149c00f8cc30a8632fc24c844f00ee3fec17d84f50eb2088c0cfc14f1d7a3282075ccbb00d232f46538527003e330c2a18cbf084a053c03b8ca101d61d243ac8b85033e3912034ccbb194e32cc641809100d2038c65e801d0a4e01dc00f8cc30a8632fc24c828b047a32d463d863f02e62e243538c931ff61cac17d86ce851701dc4ae88ab0ce6259c0588ed880d3329c59a8b310516007c2908cbf198601a41e886490c5619a2145c54f198509be2a48cc283db07b41378069166a2cc41e884cb0516071a137cca703da14fc00f815b197a330c21f80df00ee11640cb819904de257425c835112d107b66538cb90656007c2948cbd02b6320c0f682d905ee065c19f8345196d07b66538cb90656007c2948cbd0872330c7f2862d194e07b40ad832e83db329c6608cb3190610d419984390a6a054c00f819703320cfc19c834503da32dc30b82fd1fc90cce653832f997a14a400f832b8a7a330a194c55319850c7e03b84e08233046403343059ff6154c033402b8056) (ReplayFast.packedGroup 6 0x17602e801e817f145c1dd403f8a2e00fa05ec589003d02e628b871c816f157400f40b3899e007a053c5170ed9027e28b8726813b145c330409b8b06007a048c5171d71023628b8f908117145c78d40898a2e3a9203cc5171e2901c6283801e80c311fc00f405f890a007a02ac5170cd1013e28b866a809b0fa45de404b847e0e8a022c3e90c220f4201fc5e705b500b6073804c8027003c009819d003e00b419f800502da01dc03c824501d60c42016c0ef0026067400e8669000a05b40b18626803b004c002816302da00b400780371a9635d470f8e05042e364475e86c31cf61da407e8dd90372388403880271a15005e6a58d7502223862002c0ef0026005c002819d00ee3f740ac801c8067352c6ba8cfd0d82364200ec01f001e058433480770265001601a8013000a005c0ce801d11063e4200ec07718463a740ce800f016219dc00e85e50271007603b8c2306ae067405886771d3a100c0a640178026067400f800f067e0ce41968341055e01dc5644005802605640168013033a007c007803700be00cc002832d10310016009800f033a007c01a8005003a058403b875103ba03cc1cc8eeb002d001600e8013005a00dc007819d003e017c0198423048601e4002830f029600fc0228d8f1ae61b046a440458a3235142bc8d6e807f003c01b8d8d1ae21b046a34033806a003c18b82af040e0e141388273005f111c655402d8026057c0b38035005a026c07482690282085c10d83cd005e2da405a8e9e805f038405880f0805b01dc009800f003a059c0708035005a1d440ee80a7011900b6007801d087a00b407480f2805b03840e48009035607aa00ec08f00ea111c74e401786ea19b2009c0350006003c00e82eb011200dc02a802f00260734110860c8027003c01b8055003a004c175802d007e005c01781f7006602241d185dd0442158c35b40338066003c01680890026087c1364033806e007400b802f03ee02fc016402f801e0074175802d007e0224009821f006e01540708045005e103c08280331f4e054c17e84e10ac605f40f5402f801e0224009821f005a00dc02a80e10746012c02281cb02120d6c1ce802f012202e2025c399071609b2016c00f0112004c00e82eb002e00dc02a857f01c209dc19284650396161c1a14013801e00741758017006e0154009802d08ca0c94001800f003a022400b8013081e00dc02a802d020a00cc2318465107500ce01b835d06ae04fc015402d8826003c0448037168a15fc0fb860d00660bac01f8413011200b201fc491026500b60168060806702fc1c3826c8027003c00e82eb002e022401b805500262d142bf81f7006609d405f826d06ae18342ab81f08067022401981e30b72123c0e5403385d6022428281cb0b821894110848f0c9e04cc2c6831e8027003c00e82eb011200dc02a80e10396004c1cb85b916d20c92009c037001e0074009808900aa03840e5801f05d603fc1bd81730cda00ac2c585668027003c00e82eb098a02243a8827303ba00dc02a80e10026072a017c00f01121d4413981dd006e015407081cb06b60e541cd80b50095007600b800f011200dc02a8035006601dc7ee875104e60d5c01f802f01c2072c027808b072a07940c286d902862de400e408b86ae000c080404f8ad23a72017c26704fe00dc02a8b5908a22d44071801d039600bc0a1804f073a00b42b48634809f2d641cd80b3011500fe01a800f011201dc3a8835704e63f740198017006e104c22f825f16b211443358403007e192c18a403380ee00d40078089043e005c01b80551fba1d4413983570482098404e80e10746072c2c38033003e17a40f2804f0df900ce0708037165a00cc0368184813b00d400780890ea23f7400b803708a217841a1409384be007a030c56300c1005e04984df002e003c044803500ee1d4200bc09f0126003c044803700aa094c03b808f1fba09a417584b102a602740c480bb002e0d2c2a2409f8126003c044803700aa01dc04781dd0d36027c17580e3003a099c05881791882084c1fa409f801e094c258809d110639340128479075e1e6a04ec0f50b4a04941728b490eb5024e0078089006a024c0b9809d177200dc02a817305fa00d4139802b03ba0d5c07081eb0d3603040df8789013e000c078409d806e003c01a809302e600ac04482fd04e6077402a806d0d360274053c45f035d02761ab80e1039602743c485690206135c025409d81c207ac08480b703d218ea049c077001e022434d875106ae023c0ee80e1006e015411b846508c6117c0d782eb02a6264441d409182860bf2046c25100350226221843d05d5021e0b7817a80cb08c442282a480770d5c13b4025816219da010c49f07d5003e09e800e8027163c655400f802600dc03b8021012607cc007825d004a05bc00e8edd013900860ce8020804b0d5c1a78fc907ce0c2428685110396085c2b883d0801f00dc03b8013004a037c0498283050200ac0ce816b02de0d3c289803b017a35b40078e0919ea334c30a8d40807700dc0ac802b84ee0072012cf9d080e008629c801c8027037c03b80130636094c0128191005601ec01080970d161a343898737032a25cc4598989034e0f647a4402180ee00940ce834f0056021c0b6809304c6306414081f304d63f240108cab01620194621402b80ee00940ce834f0126)) (q (ReplayFast.packedGroup 6 0x25ea024c5310029011e02a8014808b013c00a40438a660052018c0771215007e077801500ee0d0419c801f14d2208456b819900622b540218f210f320acc4b9404380ee29a408a8904806301dc00a8339068229a44b98e35144a2fcc11682dc803f005403b83390682208408080d1067e0c6c00f801500ee00c456a8a6912e6167c482403180ee09142ca806f0e8218c4167822703bd007e00a807701c20cfc068824507ce040418d804f0b2a01bc16785e90bb6090411f84d3049a0aac1ad883a803307741b54015803e0064021803101ce38d400a892311b21dd45f987990df21394459401580ee00c471a8c4504220db444183b701ce007c0228ad915fe29244cc819303fe0ae400a820d00da0b5c02c82c0802b01dc12a8053002a0a346cd4045803e010c0188e3506da01140248a3900ee38d4622821106da220c1db82b9027a04b4061820d016207ac0c9837500ae011c5dc825507262ffa024ce35008a31141b688830cbe3d0449a85010e220f04040898912fe01cc0248104808b01dc512865f12e500c60218077003e00c44828ad501c61fcc08a85fb1e721e6437c82650b4900c603b801f008a01042d2805d01ee00c202ec65f01de2c3a022c7b3008a069403b83b11f823a742c78b97006a09cc02e81cb0126003c036811680bb0d5c0018e6b00250116071891f1246011400f80f70ee9011603b801f095208142d24043808a010c4904045808a010e04d8042808b01dc022801f0fa62c4471a8a470cbe265a024c3d906360122022c077057e039c3e9401981de011400f805f0032017403080f70eb61ccc38987310e0a0cdc08a82df014a0f5c413882b14a6095c2e68f1f078216a42d584bb05cd018603b80a50ed5006600f80190086007c022811500c21d6c398805f0ab611d42e683771d621bb4275807b08920ae4056406180be0184021812280c301dc04d8e351455017e03b804500c201c404a805f0a2a026c570409580ee0db477585151f762b72038c045003e08ac3ad873d0df2139419b8235003200e44d1404985c609540244061803e011411580a500c20cdc3ad82350e7a1be427280191345018603b80a504560b7c0308b9706da04ac566406180ee017c00c8514808b011402ec01f00330ae46228883027a030c0f580b10572084444183b706ea2ee41c98018808b011402e8e9d0762163c7e08b9704523f24059801280bb010c022805d003e03bc030822d01ee01940e788d680c301dc1d487f507de1cd4397892f123622ec3c68060808b01740388045008601dc00f83a90fea0fbc39e86f90ee101161ab8b971dd6094c09183370eb61ccc3898e3705960ee4022855a80e3017400f85cb0dce1cf437c8265012a02ac74e84b700e102ae00f812d015615ec458409589fe22ea038cb97006e1bb4096405d80ba03bc496405d80ee007c484875b0e621c14038805d125602165f9878280bb01747b440718c72199c021c2bf00860a6a02fc0771e620ef2021c0b703761362018c0770fcd007e00f88eb0236039c02187f7140e00c40738a8f01362a3476f87910f2e0ff41b68a7f0f261b6c73185ad015e084402f8575038606840ed80f901aa01ec0408a7505720b140c682130311017e03b80e7151e026c5468a690b0a047412d8a74806301dc0738a8f01362a3476f87910f2e0ff41b68a7f1cc602bc534836504220b240e380310aea161406a8109010229d2021c01f1c6a046a00fc077003e239419b8043172e23a44c787310e0a0ae4077813d11e6017c114823311a23b7c478805d0b02136202fc13d003e1e9415c805f058a062c0398c450109017e03b801b0bf204f400f80ef11e6239415c88e709e213ac02f404380ee239419b83d50256004c47384eb00e20b3417f879511e618f432185f90452006a00fc043003e2e5c74e8447011d007e021801f02661d6c3998e630e6203bc07b80951e822a645438151053a2a6a04ac75b0e66398c5058a0502a20a74506404382661d6c39e868f066e03a4021812b00920914163829500f60252021c01f02661d6c3988125027a0ae405e401f82661d6c398813d01de0ae400f8f41008604c453e80bd819e1a4c275822900bf061c2b2818a808703bc44183b70eb61cc438b813d05721e0453e812b01be2e5c0218a86803f220c07b83b702661d6c3988717027a0ae400f8781140604ac06f8b97140a010e1e385750422030c02f81c0803f01dc44180f7076e04cc3ad87310e2e04f415c82d701b204c41c78a03019e1a4c08f824b09d608a40078279031602f40a08665003e010c0588fa6826701dc0778a71026e026c53780f7026504de03b85a082672804280823500f6198c18d833d058d04c608e812b858a004a030c0f711c1017e02f8060825301dc256411b823623aa092c8e7007229e2091c07715ba00e4485411f8e661c4c39887170eba092c275827905d20a5c25882530545046e03b811b14d1047603782b48237010454540a182e2004a030c0610141045e0748c4500b206ba088c1650025016e28b805a821b145c2e7410b8a2e214200fc305003d0426156801e820b0b5400f41038a2e0d3a080c517063903fe28b82a081fb145c18640f18a2e0c0a000c5170001036606c801e8023145c00840c38186007a073cf05003d039628b811681c706a400f40e18a2e174206fc219003d) (ReplayFast.packedGroup 6 0x17c0848639008e01140278e09001e215c5cb8e1300ca23a411a8a0480cb000c08483611a19017e54688f1046a2832027c0030c7204241ee85fb0c3e38243c5874510ad01160018e051c3a04240324039816a08cc107877709a23bd43d581fb0e0100a601480318006171c31c8ed5099a08a408d801f008a0f543ad80311ed21ccc2588f3a8063000c3ad87310e0a0f541e083bf0ce20f8c2d688d08053000c00a80dc804703cc00780668033019c2f6800901d9000e001801900be008c06c8e4d026d008e00c80d5004603bc07c40238032031c001805f1e62182c33780b68033000c018400d81d206ba001c019000603dc06780df07ae0544398870517e603bc0804003803e006407780f70006047c07080af009d000e30b801901de011c07b8131188a000c2fd822f01a602240598117023a030c04983d70072054433d813504ae01b405e87310e6a07f406680cb076e0db438285cd06ee1c3406c83e309d604ac09d807b00fe04b41d081930b460de42d48145001a06a47f780230a7600a2044c01f0032197c11a82ee8033185c00c808581de011a00cc0c7026e0db406c83d70742035471a80b71e56194407c4015802a021430b8061003204246ee81310112368200cc019014a021407b8a4503fe2652052c085040a006402088b2810b046c00cc0190ce6021405280f7141502960428019015608d4062408580321d6c398873d0e0a1be404280a517e608ac27280ef1345029607b808500321d6c399871301560f7408480ef14a6095c1e082e6810b029400cc3dd0156021435c87350e5e1ccc34087310e0a0ea430b80610212029c098819b033a13ac09c80190286210445d4019810a0ea41ee80ab0d721cc438287330d021cd4397861700c20054053810902620674234819b09d615d40cf8ddd1bb2059c007801902ae2f0a053c3dd0f461e9c07788f3030e062474a408587ba23bc0a880ef0e6224b43828084802b185c03c861700c2042408d80ab002a029c4778a83131e1cc438280f714163984062c0ef1531029e05583dd014e23a406280f71409031635c87310e0a39840778a86814f0f7405586b90e6604242bd8106802b185c00480150ace387203cc0f700f203bc084800903fa3a74108818d034a065c0fa891f0cbe291203cc0ef008e0f7408481fd0262054439e87370df21d841238165031e08a4275846900f2062c7e484dd0036004c03981ad079e01b40f586c900ae0724062811880f312bc07b812c80330da408581dc8013002421d80e301fe01e405381dd00260daa00ac10b001e0062004c20b01c601840dc81bd018215d40fe80c5003e00240bb812d031a03d41ea83f10e661a0407281090c3e17e40c04009803e018400480f104a60054096818d01ea0f541f887330e261a040a680e592d222e44d0822b0305005600a800f01e5038e2f185e50bb2044a040c1b102160202068c441020902be0ff8178810736743918da48103040c007824501050176122810280b300c43ad87370ec20f54098801f01de011402a817d044a3da437284b11d16020425e813d1d7a360a02ac229099900c607280af00620154077817a80ab007c11a822d03560342018c3b700aa00c402e85b100b20b42018c055015e039400f82350061015600f80e5015e07642668229009e139437b89391c9a0652027c055046a013a057c0e501c6048c07380af019e049414380e0824b197c17741238262033c077871f01c1039609180e51daa02ca072c123024a037c072811f026204d40fe83df007202f2072c0e503b202f2072c5c301ca037a092ced50247049471a812301c500562e4801480b7016c00a410d821a00520b0c161002901de03b87e4821701dc0858014823301dc08c4103802a01dc08141b580ee0b3a0d8c203002903fe07f801481fb03f400a41af80ee0aaa090c077024103c603b80f100290006000801481eb01dc07a4011802200520d5c7c3002903960728014835306d400a41a7875600520d0c52d0029067e153801480d701dc035419d87e600520cac0770329066e0eb8014833301dc3e940bf817e005201fc03f0029065e03b87f283270f6c00a4191853e00520c7c6a50029063603b85a483170cec00a418989d200520c3c4e70029061603b88488173005403b80b883071bcc00a417f866200520bec46b0029029e053801482f701dc28a409f802a01dc04f417983a60052069c0d3002905d614c801482e7121c00a409d80ee027400a4091802a01dc048408d811a0052045c07701160052044c077011200520b3cddb002901e603c801482cb188400a41638f1e00520afc01500ee2e9a0aecfc7002905467bc8014829b1f3c00a4143937e005209fc259002904ee2768014827311c400a4133832e0052098c199002904ae2778014824b01dc515411f80ee28b208ec0771015045e03b8806822b12cc00a410989720052082c0771d520052080c077121903e603b8a7081cf01dc56a40e380ee2b5a070c07715b1037e03b88d481b301dc38d40d580ee2392068c0771211033e03b8904818701dc40440bd80ee28a205bc077140102ce03b8a24815f01dc43140ad86420052055c3350029026e19c8014812b0d0400a409380ee2882040c52f002901c619f801480c3057400a405f80ee29ba02ec07715c1016603b886a80ab01dc457404f80ee))) (q (q (ReplayFast.packedGroup 6 0xe200cc019000e00d401e81031b7a011c6008c0302a6191432583011b5d00660038035007a040c6018dbd1802011c030806d006e01ac1e8805b0c960bac2f48018806f340c2e18c01180600dc0a78db3060236bc02282eb0bc201746dd4035812a00d401540198106006200ac01500b20062001c4ab000501be0a4800280d3034c00c406582ea000a031c1730031017e339800280bb00540e8405389ca0062027c4f9000501363c0800280830104001404b9cee0062024c2550005010e1668002807f0f54001403d8262006201dc22b003100e600a8224806b02b4001402f802a2bda016c015130900ae00a8aee805300545744027802a2c42012c2470031008e10080188023005448c400d802a2482005c0151221001e0018015003200040038131048a0f9c00780e9172e07e4058802300a2015c00684ab005206644cb839d009a16d4588865f148d001e00a8007000208e4234824507ce00444908199111a002c0a283eb009602c41ce40118022000c00c846902620dc412284ab07aa054439b8761027e0b4c1e7823f04820c2a008c00300320f9c1228001043a08e4234813106e212ac1ea81510e6e1d8409f83cb05a600440468003002a0064000846902620dc412284ab07aa054439b8761027e0f3c1e58239043a0c6c1f380b101920e740fe85a302f20f0c3378a508023000c00a83d50f7622e405880c9073a07f42d1804b02ba24aa005c003003200540008131063613ac024875f0eca1a4449c875b0a262c42003c019000600540008131063601ec04b83710d1224840cc8aa91766090411f81b3148d00061f38001000e0914074800b052a0a5c02b8019000611a4028809b026212ac00880bb01821ecc0aa843f005236f401f80fc802300640018051026212ac05d80c10f6600a41ce8f8f038e175c05f400d8032005400181310021002e00c80150006001c074824502620004005803500ee00340da8051002312ac490400b803200540018e9d0262000400587bb1242002425580510049002e1428007800e01cc005807500c63a72005c01900062e5c00080070056026c0988011122609546848db31a8605640138e0f0c7e1ab434b80a3001600ea008c01900062e5c00080070056026c09883d502a212ac39980530e26398c0168255078e21340bf8e110aea08442588010805b0004458402b8032000c04d8131024205545cb8db304aa244c25580531161001e00080190006005409889210956014c45c4001800e00040aa80190006005404d81311b4a36dc0a781b71b01001e0ad8001800205640034001800e000400980a1010e03ac1548313011e01d41c2802e800f000c00a80190002026c0988da51a56001c0a980190006110c04d813107ce00ac1d8812f017218b46de4001802a0064001809b026200046d28db3056e34aa003cdb71a063ab431f400180020564001809b005a379469c8cf1000e01f408a814b00d23612016c003013600b401c8d428077000c08a814b1a1218bc6c54039802a000c04d8e0f044a1ba473d863f1a1100b600a82250dd21b9473d8e8b0e1e00e2000c0030032026c0b6802d1bca34e46f0822b0002331c0b48d65021e00f407d80d680030064001809b02da37841158d391bca030473b8dcf0ce600046f681270e1e1ab43708208805b00540018019013605b411286e90dca39ec74580390e1e380c1178673005a08ec0608dd4805b05a401640398006026c1fd814b01b63482016c003002a026c07784cd09ba26940168b18802b000c00c80150212185c03c80ef008e026c01d8039080a102c2b78e1d021608fc0a3403b8006006404d861701de011c03c8015021216cc0488e1d021609047f740398006006401d861701de011c03c813d002a132c1278251003605bc0b680390062040c1f583a30f123a3201dc003003204c430b80ef008e01e400a8109163607bc6e3856f013d00e600c8003013604c46de810902b23872014c35d03d500863ad8002803303bc00c8029151d0066077800300be12c405580390052019401d885f150e263c39e87370d1e1d8403f805d01020064234804f008500660148047007201bc00c805104fa040c010807b009e0262040c0470072034404e8ef280bb000c03f80ab005200e401d885f150e263c399871300ca01bc429805f09620f5425384c905ce040c01882cb07ce0d64120802300a2017203fc03b00720194037805f056201fc30584a709920c2a03fc003015600a401c803b10be2a1c4c7873300be12c40238a9b1a1638441b081068077000c02f80ab04ee003c221803b007239340868c59013d019602f806500e604a2032c00307aa1d0c3998713015600e4014885f150e0a4412a80470216384202fc00300ca01fc08182fb0eb61cdc3b0805f007200a4328813d153604246ca896b026605940c7844f1d7a1bfc27b407f8006017c014816301de2a6a032c08500bf182401c405d8956013e099896a808b194c0c24039805203bc216403182160172014c003005200c431c801f008e0edc01c805f021204f40228229009e15d410885f10bde168c23481a100ca04ec0038b3b1b290196023856f076e011c0d185f1071a027a027c0030bf60f74084861f09c61e14503845711d501160188639008e007c0148039027a1eac0a08665008a022c082809d0ade030404040458006) (ReplayFast.packedGroup 3 0xf41db888300421cf437c860b003608a401281fd007a02c460f8002800f001c0778009007601040cb8f410de2014c4ca4009800a01040038ed51489001e2e38005800e0014006810b000200ac03480ef004d001601f80070e861cd438683a702160004002800b00be00bc1b68029009206440164005800e01c401f87430e621c5c021804d00ca3cb4027807b09d600440028b96800f021400e80370032001c0818155006a005c12e8013010e012c004812e802f040c00b807702d6058200bc103022201dc0b0801702e200ca00ec037000e00d4221815f003900de0038103006a00640aa8d4b1c2237d438786ad0dd6)) (q (ReplayFast.packedGroup 2 0x3400183b701d2247c024827b0046169c0d3400d8006002c000890f01ee23643d980b1019207f403180ef1245002e00187b301620014018810b01d2003c004806708d2000c07b88d91dd6244c01e83750192247c0fe83a511663bbc3bf86f900aa0092004c0030f66015c0544007800e000e0028015000a) (ReplayFast.packedGroup 1 0x3800500063bac489800b0002243c006805100de0022006c005003e000c775891301ee23640058001121e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26904 : (runProg 6 (evenMask 217) (s26904,get4 s26904 0) p26904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h64 h76 h78 h84 h87 h90 h93 h110
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u74 := (R u90 (R u78 (R u76 Z497 76) 78) 90)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u93 (R u90 (R u78 Z1551 78) 90) 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u80 := (R (R (R u78 (R (R Z720 u74 74) u77 77) 78) u94 94) u110 110)
  have u70 := (R (R (R u78 (R (R Z722 u74 74) u77 77) 78) u94 94) u110 110)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u6 := (R u70 Z247 70)
  have good : Claims4 f s26904 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4477,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1420,(R Z5664 u96 96),Z1420,Z1420⟩,⟨(R u49 Z2505 49),Z6470,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 Z3117 45),(R (R Z7795 u64 64) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u8 Z309 8),Z4684,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u107 Z1818 107),(R Z5775 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2660,Z6781,Z2660,Z2660⟩,Z3333⟩,⟨⟨(R Z962 u23 23),(R Z5284 u79 79),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2018,Z5857,Z2018,Z2018⟩,⟨Z2819,(R (R Z7229 u74 74) u94 94),Z2819,Z2819⟩,Z3635⟩,⟨⟨(R u87 Z1192 87),(R Z5399 u84 84),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2226 107),(R Z6212 u74 74),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2971 u26 26),Z7572,(R Z2971 u26 26),(R Z2971 u26 26)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4498,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),Z5680,(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u113 Z2521 113),Z6552,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3180 u64 64),(R Z7842 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4728,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1864,Z5792,Z1864,Z1864⟩,⟨(R u113 Z2712 113),Z6808,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3464⟩,⟨⟨Z1001,(R (R Z5305 u79 79) u112 112),Z1001,Z1001⟩,⟨Z2052,Z5970,Z2052,Z2052⟩,⟨Z2847,Z7417,Z2847,Z2847⟩,Z3708⟩,⟨⟨Z1254,(R Z5415 u84 84),Z1254,Z1254⟩,⟨(R u43 Z2243 43),Z6328,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2993,(R Z7651 u64 64),Z2993,Z2993⟩,(R Z4208 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4570 u96 96) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1636,Z5697,Z1636,Z1636⟩,⟨(R u113 Z2553 113),(R (R Z6600 u64 64) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5213 u22 22) u79 79),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1885,Z5813,Z1885,Z1885⟩,⟨(R Z2759 u22 22),Z6846,(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3519⟩,⟨⟨(R u87 Z1072 87),(R (R Z5324 u22 22) u84 84),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u8 Z2069 8),Z6006,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2873,(R Z7467 u64 64),Z2873,Z2873⟩,Z3767⟩,⟨⟨(R (R u90 Z1355 90) u94 94),(R (R Z5467 u22 22) u96 96),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u45 Z2310 45),Z6386,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3047,Z7679,Z3047,Z3047⟩,(R (R Z4254 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4624,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1755,(R Z5759 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2614 113),Z6682,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3292⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5257 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1964,Z5837,Z1964,Z1964⟩,⟨Z2781,(R Z6873 u64 64),Z2781,Z2781⟩,Z3585⟩,⟨⟨(R u87 Z1176 87),(R (R Z5376 u84 84) u96 96),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2175,Z6140,Z2175,Z2175⟩,⟨Z2890,Z7525,Z2890,Z2890⟩,Z3829⟩,⟨⟨Z1392,(R Z5491 u22 22),Z1392,Z1392⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6428,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3089,(R Z7770 u94 94),Z3089,Z3089⟩,(R (R Z4329 u22 22) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4482,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1437 u12 12) u26 26),(R Z5668 u96 96),(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨(R u113 Z2509 113),Z6478,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 Z3139 109),(R Z7814 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R Z4696 u112 112),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R u107 Z1830 107),(R (R Z5779 u96 96) u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2668,Z6787,Z2668,Z2668⟩,Z3392⟩,⟨⟨(R Z986 u84 84),(R Z5289 u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2025,Z5862,Z2025,Z2025⟩,⟨(R u87 Z2823 87),(R Z7272 u74 74),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3644⟩,⟨⟨(R u87 Z1197 87),(R (R Z5403 u84 84) u112 112),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2230 107),(R Z6220 u74 74),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u90 Z2976 90),(R Z7601 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4502,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1572,Z5684,Z1572,Z1572⟩,⟨(R u49 Z2525 49),(R Z6568 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3185,(R Z7850 u64 64),Z3185,Z3185⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),(R (R Z5196 u79 79) u84 84),(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1870,Z5798,Z1870,Z1870⟩,⟨(R u113 Z2719 113),(R Z6820 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3489⟩,⟨⟨Z1005,(R Z5309 u79 79),Z1005,Z1005⟩,⟨Z2057,Z5980,Z2057,Z2057⟩,⟨Z2856,Z7426,Z2856,Z2856⟩,Z3722⟩,⟨⟨(R u93 (R u90 Z1281 90) 93),(R Z5445 u22 22),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨(R u43 Z2248 43),Z6340,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3011 43),(R Z7656 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩,(R (R Z4216 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4578 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5701 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6626 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3239⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R (R Z5218 u22 22) u79 79),(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨Z1889,(R Z5818 u112 112),Z1889,Z1889⟩,⟨Z2764,(R Z6851 u94 94),Z2764,Z2764⟩,Z3545⟩,⟨⟨(R u93 (R u87 Z1083 87) 93),(R Z5354 u84 84),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2087,Z6012,Z2087,Z2087⟩,⟨Z2877,Z7476,Z2877,Z2877⟩,Z3794⟩,⟨⟨Z1360,(R (R Z5471 u22 22) u96 96),Z1360,Z1360⟩,⟨(R u109 Z2320 109),(R Z6400 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3073 u64 64),(R Z7686 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R (R Z4274 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4640,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1771,(R (R Z5763 u96 96) u112 112),Z1771,Z1771⟩,⟨Z2628,(R Z6698 u64 64),Z2628,Z2628⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z5271 u79 79) u96 96),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R Z1969 u6 6),Z5841,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2786,(R Z6880 u64 64),Z2786,Z2786⟩,Z3601⟩,⟨⟨(R u87 Z1180 87),(R (R Z5380 u84 84) u96 96),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2202 u110 110),Z6156,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u113 Z2921 113),(R Z7535 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3843⟩,⟨⟨Z1397,(R Z5495 u22 22),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6436,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3096,(R Z7778 u94 94),Z3096,Z3096⟩,(R Z4346 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4488,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 (R u76 Z1455 76) 90),Z5672,(R u90 (R u76 Z1455 76) 90),(R u90 (R u76 Z1455 76) 90)⟩,⟨(R u113 Z2513 113),(R Z6490 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7822 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4706 u112 112),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1850,(R Z5783 u96 96),Z1850,Z1850⟩,⟨(R Z2678 u84 84),Z6794,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3412⟩,⟨⟨Z993,(R Z5296 u79 79),Z993,Z993⟩,⟨Z2043,(R Z5868 u112 112),Z2043,Z2043⟩,⟨(R u87 Z2832 87),Z7401,(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z3671⟩,⟨⟨Z1201,(R Z5407 u84 84),Z1201,Z1201⟩,⟨(R u107 Z2235 107),Z6298,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2983,(R Z7622 u64 64),Z2983,Z2983⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4508,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1591,Z5689,Z1591,Z1591⟩,⟨(R u49 Z2529 49),(R Z6580 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R (R Z3207 u94 94) u110 110)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z5202 u79 79) u84 84),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1876,(R Z5802 u112 112),Z1876,Z1876⟩,⟨Z2734,Z6833,Z2734,Z2734⟩,Z3496⟩,⟨⟨Z1009,(R (R Z5315 u22 22) u84 84),Z1009,Z1009⟩,⟨Z2061,Z5990,Z2061,Z2061⟩,⟨(R Z2865 u64 64),(R Z7444 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z3758⟩,⟨⟨(R u93 Z1292 93),(R (R Z5449 u22 22) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6356,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u107 Z3031 107),(R Z7666 u64 64),(R u107 Z3031 107),(R u107 Z3031 107)⟩,(R Z4232 u79 79)⟩⟩,⟨⟨⟨Z141,(R Z4585 u96 96),Z141,Z141⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5705,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2578 49),Z6646,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3246⟩,⟨⟨(R Z747 u16 16),(R (R Z5248 u79 79) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u109 Z1924 109),Z5827,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2772,Z6858,Z2772,Z2772⟩,Z3557⟩,⟨⟨Z1128,(R (R Z5358 u84 84) u112 112),Z1128,Z1128⟩,⟨(R (R Z2100 u72 72) u112 112),Z6112,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2881,(R Z7482 u64 64),Z2881,Z2881⟩,Z3814⟩,⟨⟨Z1368,(R Z5480 u22 22),Z1368,Z1368⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6410,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R Z3077 u64 64),(R Z7737 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩,(R (R Z4294 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u70 Z283 70),Z4652,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1779,(R Z5767 u96 96),Z1779,Z1779⟩,⟨Z2646,(R Z6712 u64 64),Z2646,Z2646⟩,Z3318⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z5275 u79 79) u96 96),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1981,(R Z5846 u112 112),Z1981,Z1981⟩,⟨Z2795,(R Z7139 u94 94),Z2795,Z2795⟩,Z3614⟩,⟨⟨(R u87 Z1184 87),(R Z5391 u84 84),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2212 43),(R Z6168 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2937 113),Z7553,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3854⟩,⟨⟨Z1404,(R (R Z5500 u22 22) u112 112),Z1404,Z1404⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6446 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3101,(R Z7784 u94 94),Z3101,Z3101⟩,(R Z4357 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4493 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u93 (R Z1515 u77 77) 93) u94 94),Z5676,(R (R u93 (R Z1515 u77 77) 93) u94 94),(R (R u93 (R Z1515 u77 77) 93) u94 94)⟩,⟨(R u113 Z2517 113),(R Z6536 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3167,(R Z7836 u64 64),Z3167,Z3167⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4720,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1858,(R Z5787 u96 96),Z1858,Z1858⟩,⟨(R u49 Z2682 49),Z6800,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3418⟩,⟨⟨Z997,(R Z5301 u79 79),Z997,Z997⟩,⟨Z2048,Z5872,Z2048,Z2048⟩,⟨Z2841,Z7406,Z2841,Z2841⟩,Z3683⟩,⟨⟨(R u8 Z1221 8),(R (R Z5411 u84 84) u112 112),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u107 Z2239 107),Z6312,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2988 90),(R Z7643 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩,Z3886⟩⟩,⟨⟨⟨Z88,(R Z4560 u96 96),Z88,Z88⟩,⟨(R u87 Z1616 87),(R Z5693 u112 112),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2549 113),(R Z6588 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3211⟩,⟨⟨(R u107 Z558 107),(R (R Z5206 u79 79) u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1880,Z5806,Z1880,Z1880⟩,⟨Z2748,Z6842,Z2748,Z2748⟩,Z3503⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R Z5320 u22 22) u84 84),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u8 Z2065 8),(R Z5996 u94 94),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2869,(R Z7455 u94 94),Z2869,Z2869⟩,Z3762⟩,⟨⟨(R u90 Z1337 90),(R Z5453 u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 Z2299 45),Z6372,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3041 107),Z7675,(R u107 Z3041 107),(R u107 Z3041 107)⟩,(R Z4244 u79 79)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4596,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1746,(R Z5755 u96 96),Z1746,Z1746⟩,⟨(R u113 Z2602 113),(R Z6672 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3261⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5253 u79 79) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1943,(R Z5831 u112 112),Z1943,Z1943⟩,⟨Z2776,Z6869,Z2776,Z2776⟩,Z3574⟩,⟨⟨(R u70 Z1137 70),(R Z5362 u84 84),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6124,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2886,(R Z7503 u94 94),Z2886,Z2886⟩,Z3820⟩,⟨⟨Z1385,(R Z5487 u22 22),Z1385,Z1385⟩,⟨(R u45 Z2334 45),Z6420,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3082,(R Z7758 u64 64),Z3082,Z3082⟩,(R Z4304 u84 84)⟩⟩,⟨⟨⟨(R (R u70 Z296 70) u72 72),Z4666,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1784,(R Z5771 u96 96),Z1784,Z1784⟩,⟨Z2650,(R Z6752 u74 74),Z2650,Z2650⟩,Z3324⟩,⟨⟨Z936,(R (R Z5280 u79 79) u112 112),Z936,Z936⟩,⟨(R Z1990 u110 110),Z5851,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2815,Z7159,Z2815,Z2815⟩,Z3619⟩,⟨⟨(R u87 Z1188 87),(R Z5395 u84 84),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2222 43),(R Z6188 u74 74),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2957,Z7558,Z2957,Z2957⟩,Z3861⟩,⟨⟨Z1410,(R Z5506 u22 22),Z1410,Z1410⟩,⟨(R u49 Z2492 49),(R Z6460 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3105,(R (R Z7790 u64 64) u94 94),Z3105,Z3105⟩,(R Z4473 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4479,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1422,(R Z5665 u96 96),Z1422,Z1422⟩,⟨(R u113 Z2506 113),Z6472,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 Z3119 45),Z7797,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z326 u23 23),Z4686,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u107 Z1819 107),(R Z5776 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2662,Z6783,Z2662,Z2662⟩,Z3341⟩,⟨⟨(R u87 Z979 87),(R Z5286 u79 79),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2020,Z5858,Z2020,Z2020⟩,⟨(R u87 Z2820 87),(R Z7232 u74 74),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3637⟩,⟨⟨(R u87 Z1193 87),(R Z5400 u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2227 107),(R Z6214 u74 74),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2972 u26 26),(R Z7577 u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩,Z3868⟩⟩,⟨⟨⟨Z35,Z4499,Z35,Z35⟩,⟨(R (R (R Z1542 u14 14) u26 26) u29 29),Z5681,(R (R (R Z1542 u14 14) u26 26) u29 29),(R (R (R Z1542 u14 14) u26 26) u29 29)⟩,⟨Z2522,Z6560,Z2522,Z2522⟩,⟨(R Z3181 u64 64),Z7843,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z4730,(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1866,Z5793,Z1866,Z1866⟩,⟨(R u113 Z2713 113),Z6812,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3465⟩,⟨⟨Z1002,(R (R Z5306 u79 79) u112 112),Z1002,Z1002⟩,⟨(R u8 Z2053 8),Z5972,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2850,(R Z7422 u64 64),Z2850,Z2850⟩,Z3712⟩,⟨⟨(R (R Z1275 u26 26) u29 29),(R Z5416 u84 84),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u43 Z2244 43),Z6330,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2999,(R Z7653 u94 94),Z2999,Z2999⟩,(R (R Z4213 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4572 u96 96) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5698 u112 112),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z6608,(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R (R Z5214 u22 22) u79 79),(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1886,Z5814,Z1886,Z1886⟩,⟨(R Z2760 u22 22),(R Z6847 u64 64),(R Z2760 u22 22),(R Z2760 u22 22)⟩,Z3521⟩,⟨⟨(R u93 Z1076 93),(R (R Z5325 u22 22) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2076,Z6007,Z2076,Z2076⟩,⟨Z2874,Z7468,Z2874,Z2874⟩,Z3769⟩,⟨⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R (R Z5468 u22 22) u96 96) u112 112),(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨(R u45 Z2311 45),Z6388,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3052,(R Z7681 u64 64),Z3052,Z3052⟩,(R (R Z4256 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4630 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1756,(R Z5760 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2616 113),(R Z6688 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3295⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5268 u79 79) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1965 u6 6),(R Z5838 u112 112),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2782,Z6874,Z2782,Z2782⟩,Z3586⟩,⟨⟨(R u87 Z1177 87),(R (R (R Z5377 u84 84) u96 96) u112 112),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2176,Z6142,Z2176,Z2176⟩,⟨Z2891,Z7526,Z2891,Z2891⟩,Z3830⟩,⟨⟨Z1393,(R Z5492 u22 22),Z1393,Z1393⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6430,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3091,(R Z7772 u94 94),Z3091,Z3091⟩,(R (R Z4330 u22 22) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4483,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 (R u76 Z1442 76) 90),(R Z5669 u96 96),(R u90 (R u76 Z1442 76) 90),(R u90 (R u76 Z1442 76) 90)⟩,⟨(R u113 Z2510 113),Z6480,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7816 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4700 u112 112),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1837,(R (R Z5780 u96 96) u112 112),Z1837,Z1837⟩,⟨Z2671,Z6788,Z2671,Z2671⟩,Z3393⟩,⟨⟨Z990,(R Z5290 u79 79),Z990,Z990⟩,⟨Z2028,(R Z5865 u112 112),Z2028,Z2028⟩,⟨(R u87 Z2828 87),(R (R Z7282 u64 64) u74 74),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3653⟩,⟨⟨(R u87 Z1198 87),(R Z5404 u84 84),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2232 107),(R Z6226 u74 74),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2978,Z7612,Z2978,Z2978⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4503,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1578,Z5685,Z1578,Z1578⟩,⟨(R u49 Z2526 49),(R Z6572 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3186,(R Z7851 u64 64),Z3186,Z3186⟩⟩,⟨⟨Z512,(R (R (R Z5198 u79 79) u84 84) u96 96),Z512,Z512⟩,⟨Z1873,Z5799,Z1873,Z1873⟩,⟨(R u113 Z2720 113),Z6823,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3491⟩,⟨⟨Z1006,(R Z5310 u79 79),Z1006,Z1006⟩,⟨(R u8 Z2058 8),Z5982,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2859,Z7428,Z2859,Z2859⟩,Z3735⟩,⟨⟨(R u90 Z1283 90),(R Z5446 u22 22),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2250 43),(R Z6348 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3016 43),(R Z7658 u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩,(R Z4220 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4580 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5702,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6628 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3241⟩,⟨⟨(R u45 Z631 45),(R (R Z5219 u22 22) u79 79),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1890,Z5819,Z1890,Z1890⟩,⟨Z2768,(R Z6852 u94 94),Z2768,Z2768⟩,Z3546⟩,⟨⟨(R u70 Z1124 70),(R Z5355 u84 84),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R Z2096 u112 112),Z6020,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2878,(R Z7478 u64 64),Z2878,Z2878⟩,Z3800⟩,⟨⟨Z1361,(R (R Z5472 u22 22) u96 96),Z1361,Z1361⟩,⟨(R u109 Z2322 109),Z6402,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3074 u64 64),(R Z7687 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R (R Z4276 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4642,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1772,(R Z5764 u96 96),Z1772,Z1772⟩,⟨Z2633,(R Z6700 u64 64),Z2633,Z2633⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R (R Z5272 u79 79) u96 96) u112 112),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u70 Z1973 70),Z5842,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2787,(R Z6883 u64 64),Z2787,Z2787⟩,Z3602⟩,⟨⟨(R u87 Z1181 87),(R (R Z5381 u84 84) u96 96),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R (R Z2203 u74 74) u110 110),Z6160,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R u113 Z2924 113),Z7541,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3845⟩,⟨⟨Z1399,(R Z5496 u22 22),Z1399,Z1399⟩,⟨(R Z2456 u64 64),Z6438,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3098,(R (R Z7781 u64 64) u94 94),Z3098,Z3098⟩,(R Z4348 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1503 93),Z5673,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2514 113),(R Z6492 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7829 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),(R Z4708 u112 112),(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1851,(R Z5784 u96 96),Z1851,Z1851⟩,⟨(R Z2679 u84 84),Z6796,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3413⟩,⟨⟨Z994,(R (R Z5298 u79 79) u112 112),Z994,Z994⟩,⟨Z2044,Z5869,Z2044,Z2044⟩,⟨(R u87 Z2833 87),(R Z7402 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z3672⟩,⟨⟨(R u8 Z1218 8),(R (R Z5408 u84 84) u112 112),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u107 Z2236 107),Z6300,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2984,(R Z7626 u64 64),Z2984,Z2984⟩,Z3883⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4510,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u93 (R u87 Z1609 87) 93),Z5690,(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R u49 Z2530 49),(R Z6582 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R (R Z3208 u94 94) u110 110)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R (R Z5203 u79 79) u84 84) u112 112),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1877,Z5803,Z1877,Z1877⟩,⟨Z2737,(R Z6839 u94 94),Z2737,Z2737⟩,Z3498⟩,⟨⟨Z1042,(R (R (R Z5317 u22 22) u84 84) u96 96),Z1042,Z1042⟩,⟨(R u8 Z2062 8),Z5991,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2866 u64 64),Z7447,(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z3759⟩,⟨⟨(R u93 Z1293 93),(R Z5450 u22 22),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2276 107),Z6364,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3033 107),Z7667,(R u107 Z3033 107),(R u107 Z3033 107)⟩,(R (R Z4234 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4586 u96 96),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1731,Z5706,Z1731,Z1731⟩,⟨(R u49 Z2579 49),Z6664,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3252⟩,⟨⟨(R Z748 u16 16),(R Z5249 u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u109 Z1930 109),(R Z5828 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2773,(R Z6862 u64 64),Z2773,Z2773⟩,Z3559⟩,⟨⟨(R u70 Z1131 70),(R Z5359 u84 84),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R (R Z2101 u72 72) u112 112),Z6116,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2883,(R Z7485 u64 64),Z2883,Z2883⟩,Z3816⟩,⟨⟨Z1369,(R Z5482 u22 22),Z1369,Z1369⟩,⟨(R u45 Z2330 45),(R Z6414 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3078 u64 64),(R Z7747 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R (R Z4295 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u78 (R u70 Z290 70) 78),(R Z4656 u112 112),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1780,(R Z5768 u96 96),Z1780,Z1780⟩,⟨Z2647,Z6738,Z2647,Z2647⟩,Z3319⟩,⟨⟨(R u90 Z926 90),(R (R Z5276 u79 79) u96 96),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u70 Z1982 70),Z5848,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2809 u23 23),(R Z7141 u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3616⟩,⟨⟨(R u87 Z1185 87),(R (R Z5392 u84 84) u112 112),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2213 43),(R Z6178 u74 74),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2942,Z7554,Z2942,Z2942⟩,Z3858⟩,⟨⟨Z1407,(R (R Z5501 u22 22) u112 112),Z1407,Z1407⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6448 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3102,(R Z7785 u94 94),Z3102,Z3102⟩,(R Z4358 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4495 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u93 (R Z1516 u77 77) 93) u94 94),Z5677,(R (R u93 (R Z1516 u77 77) 93) u94 94),(R (R u93 (R Z1516 u77 77) 93) u94 94)⟩,⟨(R u113 Z2518 113),Z6540,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3176,Z7837,Z3176,Z3176⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z4722,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1859,(R Z5788 u96 96),Z1859,Z1859⟩,⟨(R u49 Z2688 49),Z6801,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3420⟩,⟨⟨Z998,(R Z5302 u79 79),Z998,Z998⟩,⟨Z2049,Z5960,Z2049,Z2049⟩,⟨Z2843,Z7408,Z2843,Z2843⟩,Z3684⟩,⟨⟨(R (R Z1223 u22 22) u23 23),(R Z5412 u84 84),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u107 Z2240 107),(R Z6314 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2990 90),Z7645,(R u90 Z2990 90),(R u90 Z2990 90)⟩,(R (R Z4192 u79 79) u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4564 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1626,Z5694,Z1626,Z1626⟩,⟨(R u113 Z2550 113),(R Z6592 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3229⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5207 u79 79) u84 84),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1881,(R Z5807 u112 112),Z1881,Z1881⟩,⟨Z2751,Z6843,Z2751,Z2751⟩,Z3505⟩,⟨⟨(R (R Z1068 u23 23) u29 29),(R (R Z5321 u22 22) u84 84),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2066,Z6000,Z2066,Z2066⟩,⟨Z2870,(R Z7456 u94 94),Z2870,Z2870⟩,Z3763⟩,⟨⟨(R u90 Z1342 90),(R (R Z5464 u22 22) u96 96),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2300 45),Z6374,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3042 107),Z7676,(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R Z4246 u79 79)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4610,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1748,(R (R Z5756 u96 96) u112 112),Z1748,Z1748⟩,⟨(R u113 Z2603 113),Z6674,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3262⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5254 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1949,Z5832,Z1949,Z1949⟩,⟨Z2777,Z6870,Z2777,Z2777⟩,Z3575⟩,⟨⟨(R u70 Z1140 70),(R (R Z5373 u84 84) u96 96),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6132,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2887,Z7506,Z2887,Z2887⟩,Z3823⟩,⟨⟨Z1386,(R Z5488 u22 22),Z1386,Z1386⟩,⟨(R u45 Z2335 45),Z6422,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3083,(R Z7762 u64 64),Z3083,Z3083⟩,(R Z4306 u84 84)⟩⟩,⟨⟨⟨Z300,Z4668,Z300,Z300⟩,⟨(R u43 Z1789 43),(R Z5772 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2651,(R Z6754 u74 74),Z2651,Z2651⟩,Z3325⟩,⟨⟨(R Z957 u23 23),(R Z5281 u79 79),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1996,Z5852,Z1996,Z1996⟩,⟨Z2816,Z7160,Z2816,Z2816⟩,Z3620⟩,⟨⟨(R u87 Z1189 87),(R Z5396 u84 84),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2223 43),(R (R Z6198 u74 74) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2958,(R Z7560 u64 64),Z2958,Z2958⟩,Z3862⟩,⟨⟨Z1411,(R Z5507 u22 22),Z1411,Z1411⟩,⟨(R u49 Z2495 49),Z6464,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u45 Z3108 45),(R Z7791 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩,(R Z4474 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4480,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1431,(R Z5666 u96 96),Z1431,Z1431⟩,⟨(R u113 Z2507 113),Z6474,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 Z3134 109),(R Z7807 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u87 Z342 87),Z4688,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u107 Z1827 107),(R Z5777 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2665,(R Z6784 u94 94),Z2665,Z2665⟩,Z3357⟩,⟨⟨(R u87 Z980 87),(R (R Z5287 u79 79) u112 112),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2021,Z5859,Z2021,Z2021⟩,⟨Z2821,(R (R Z7259 u74 74) u94 94),Z2821,Z2821⟩,Z3639⟩,⟨⟨(R u87 Z1194 87),(R Z5401 u84 84),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2228 107),(R Z6216 u74 74),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2973,(R Z7599 u94 94),Z2973,Z2973⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4500,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R Z5682 u112 112),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u49 Z2523 49),Z6562,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3182 u64 64),(R Z7847 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u26 26),Z4732,(R (R (R Z482 u12 12) u14 14) u26 26),(R (R (R Z482 u12 12) u14 14) u26 26)⟩,⟨Z1867,Z5796,Z1867,Z1867⟩,⟨(R u113 Z2714 113),(R Z6817 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3467⟩,⟨⟨Z1003,(R Z5307 u79 79),Z1003,Z1003⟩,⟨Z2054,Z5976,Z2054,Z2054⟩,⟨Z2852,Z7424,Z2852,Z2852⟩,Z3716⟩,⟨⟨(R (R Z1276 u26 26) u29 29),(R Z5417 u84 84),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u43 Z2245 43),Z6332,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3005 43),(R Z7654 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R (R Z4214 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4574 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5699 u112 112),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),Z6616,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3237⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R (R Z5216 u22 22) u79 79),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨Z1887,Z5815,Z1887,Z1887⟩,⟨Z2762,(R Z6849 u94 94),Z2762,Z2762⟩,Z3522⟩,⟨⟨(R u93 Z1077 93),(R (R Z5326 u22 22) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2078,Z6008,Z2078,Z2078⟩,⟨Z2875,Z7474,Z2875,Z2875⟩,Z3773⟩,⟨⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R Z5469 u22 22) u96 96),(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨(R u45 Z2312 45),Z6392,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3067,Z7682,Z3067,Z3067⟩,(R Z4265 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4632 u112 112),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1768,(R Z5761 u96 96),Z1768,Z1768⟩,⟨(R u113 Z2617 113),Z6692,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3301⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5269 u79 79) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1966 u6 6),Z5839,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2783,Z6875,Z2783,Z2783⟩,Z3598⟩,⟨⟨(R u87 Z1178 87),(R (R Z5378 u84 84) u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2177,Z6148,Z2177,Z2177⟩,⟨(R u49 Z2898 49),(R Z7533 u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3831⟩,⟨⟨Z1394,(R Z5493 u22 22),Z1394,Z1394⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6432,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3093,(R Z7776 u94 94),Z3093,Z3093⟩,(R (R Z4331 u22 22) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4485,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1443 90),(R Z5670 u96 96),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u113 Z2511 113),Z6484,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 Z3143 109),Z7818,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4702 u112 112),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1840,(R (R Z5781 u96 96) u112 112),Z1840,Z1840⟩,⟨(R Z2676 u84 84),Z6790,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3395⟩,⟨⟨Z991,(R Z5291 u79 79),Z991,Z991⟩,⟨Z2032,(R Z5866 u112 112),Z2032,Z2032⟩,⟨(R u87 Z2829 87),(R (R Z7289 u64 64) u74 74),(R u87 Z2829 87),(R u87 Z2829 87)⟩,Z3654⟩,⟨⟨(R u87 Z1199 87),(R Z5405 u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2233 107),(R (R Z6232 u64 64) u74 74),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u90 Z2979 90),Z7619,(R u90 Z2979 90),(R u90 Z2979 90)⟩,Z3880⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4504,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1579,Z5686,Z1579,Z1579⟩,⟨(R u49 Z2527 49),(R Z6574 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3195,(R Z7852 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z5199 u79 79) u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1874,Z5800,Z1874,Z1874⟩,⟨(R u113 Z2726 113),Z6824,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3493⟩,⟨⟨Z1007,(R Z5311 u79 79),Z1007,Z1007⟩,⟨(R u8 Z2059 8),Z5984,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2861 u64 64),Z7429,(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3738⟩,⟨⟨(R u93 (R u90 Z1286 90) 93),(R Z5447 u22 22),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u107 Z2270 107),Z6350,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3018 43),(R (R Z7659 u64 64) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩,(R Z4224 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4582 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5703,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2575,Z6630,Z2575,Z2575⟩,Z3242⟩,⟨⟨(R u45 Z633 45),(R (R Z5220 u22 22) u79 79),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u45 Z1892 45),Z5820,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2769,(R (R Z6855 u64 64) u94 94),Z2769,Z2769⟩,Z3553⟩,⟨⟨Z1125,(R Z5356 u84 84),Z1125,Z1125⟩,⟨(R (R Z2097 u72 72) u112 112),(R Z6028 u64 64),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2879,Z7479,Z2879,Z2879⟩,Z3810⟩,⟨⟨Z1362,(R Z5475 u22 22),Z1362,Z1362⟩,⟨(R u109 Z2323 109),Z6404,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3075 u64 64),(R Z7699 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R Z4284 u84 84)⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),Z4644,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1774,(R Z5765 u96 96),Z1774,Z1774⟩,⟨Z2641,(R Z6708 u64 64),Z2641,Z2641⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R Z906 u22 22),(R (R Z5273 u79 79) u96 96),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u70 Z1976 70),(R Z5843 u112 112),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2789,(R Z7106 u64 64),Z2789,Z2789⟩,Z3604⟩,⟨⟨(R u87 Z1182 87),(R (R Z5385 u84 84) u112 112),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R (R Z2204 u74 74) u110 110),Z6162,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R u113 Z2928 113),(R Z7545 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3847⟩,⟨⟨Z1400,(R Z5497 u22 22),Z1400,Z1400⟩,⟨(R Z2457 u16 16),Z6440,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3099,(R Z7782 u94 94),Z3099,Z3099⟩,(R (R Z4350 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4491,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1510 93),Z5674,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u113 Z2515 113),(R Z6498 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7833,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z4712,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1853,(R Z5785 u96 96),Z1853,Z1853⟩,⟨(R Z2680 u84 84),(R Z6797 u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3415⟩,⟨⟨Z995,(R Z5299 u79 79),Z995,Z995⟩,⟨Z2046,Z5870,Z2046,Z2046⟩,⟨Z2834,Z7403,Z2834,Z2834⟩,Z3675⟩,⟨⟨Z1219,(R (R Z5409 u84 84) u112 112),Z1219,Z1219⟩,⟨(R u107 Z2237 107),Z6302,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2985 90),(R Z7629 u64 64),(R u90 Z2985 90),(R u90 Z2985 90)⟩,Z3884⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4512,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u93 Z1611 93),Z5691,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2531 49),(R Z6584 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R Z5204 u79 79) u84 84),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1878,Z5804,Z1878,Z1878⟩,⟨Z2742,Z6840,Z2742,Z2742⟩,Z3500⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R Z5318 u22 22) u84 84),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2063,Z5992,Z2063,Z2063⟩,⟨Z2867,Z7448,Z2867,Z2867⟩,Z3760⟩,⟨⟨(R u93 Z1299 93),(R Z5451 u22 22),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6366 u94 94),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u107 Z3035 107),Z7673,(R u107 Z3035 107),(R u107 Z3035 107)⟩,(R (R Z4236 u79 79) u112 112)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4588 u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1742,Z5707,Z1742,Z1742⟩,⟨(R u49 Z2588 49),Z6666,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3258⟩,⟨⟨(R Z749 u16 16),(R Z5250 u79 79),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u109 Z1931 109),(R Z5829 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2774,Z6863,Z2774,Z2774⟩,Z3560⟩,⟨⟨(R u70 Z1133 70),(R Z5360 u84 84),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6118,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2884,(R Z7500 u64 64),Z2884,Z2884⟩,Z3817⟩,⟨⟨Z1371,(R (R Z5483 u22 22) u112 112),Z1371,Z1371⟩,⟨(R u45 Z2331 45),(R Z6416 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3079,Z7748,Z3079,Z3079⟩,(R (R Z4296 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u78 (R u70 Z291 70) 78),Z4660,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1781,(R (R Z5769 u96 96) u112 112),Z1781,Z1781⟩,⟨Z2648,(R Z6739 u94 94),Z2648,Z2648⟩,Z3320⟩,⟨⟨(R u90 Z927 90),(R Z5278 u79 79),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u70 Z1985 70),Z5849,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2810 u23 23),(R Z7151 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3617⟩,⟨⟨(R u87 Z1186 87),(R Z5393 u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2214 43),(R Z6182 u74 74),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2946,(R Z7556 u64 64),Z2946,Z2946⟩,Z3859⟩,⟨⟨Z1408,(R (R Z5502 u22 22) u112 112),Z1408,Z1408⟩,⟨(R u49 Z2490 49),Z6456,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3103,(R (R Z7786 u64 64) u94 94),Z3103,Z3103⟩,(R Z4366 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4496 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u93 (R Z1517 u77 77) 93) u94 94),Z5678,(R (R u93 (R Z1517 u77 77) 93) u94 94),(R (R u93 (R Z1517 u77 77) 93) u94 94)⟩,⟨(R u113 Z2519 113),Z6546,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3178,(R Z7839 u64 64),Z3178,Z3178⟩⟩,⟨⟨(R u1 Z414 1),Z4724,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1862,Z5789,Z1862,Z1862⟩,⟨(R u49 Z2694 49),Z6803,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3460⟩,⟨⟨Z999,(R (R Z5303 u79 79) u112 112),Z999,Z999⟩,⟨Z2050,(R Z5962 u74 74),Z2050,Z2050⟩,⟨Z2844,(R Z7410 u64 64),Z2844,Z2844⟩,Z3688⟩,⟨⟨(R u87 Z1231 87),(R Z5413 u84 84),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2241 107),(R Z6316 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2991 90),Z7646,(R u90 Z2991 90),(R u90 Z2991 90)⟩,(R (R Z4196 u22 22) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4566 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1627,Z5695,Z1627,Z1627⟩,⟨(R u113 Z2551 113),(R Z6594 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5210 u22 22) u79 79),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1882,(R Z5810 u112 112),Z1882,Z1882⟩,⟨(R Z2756 u22 22),Z6844,(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3506⟩,⟨⟨(R u93 (R u87 Z1070 87) 93),(R (R (R Z5322 u22 22) u84 84) u112 112),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u8 Z2067 8),Z6002,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2871,(R Z7457 u94 94),Z2871,Z2871⟩,Z3764⟩,⟨⟨(R u90 Z1348 90),(R (R Z5465 u22 22) u96 96),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 Z2301 45),Z6380,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3044 107),(R Z7677 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩,(R Z4248 u79 79)⟩⟩,⟨⟨⟨Z194,Z4612,Z194,Z194⟩,⟨Z1749,(R Z5757 u96 96),Z1749,Z1749⟩,⟨(R u113 Z2604 113),Z6676,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3263⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5255 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1955,Z5835,Z1955,Z1955⟩,⟨Z2778,Z6871,Z2778,Z2778⟩,Z3578⟩,⟨⟨(R Z1143 u94 94),(R (R Z5374 u84 84) u96 96),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6134 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2888,Z7507,Z2888,Z2888⟩,Z3825⟩,⟨⟨Z1388,(R (R Z5489 u22 22) u112 112),Z1388,Z1388⟩,⟨(R u45 Z2337 45),Z6424,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3085,(R Z7765 u64 64),Z3085,Z3085⟩,(R Z4322 u22 22)⟩⟩,⟨⟨⟨(R u8 Z302 8),Z4672,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1807,(R Z5773 u96 96),Z1807,Z1807⟩,⟨Z2652,(R Z6758 u74 74),Z2652,Z2652⟩,Z3326⟩,⟨⟨(R Z958 u23 23),(R Z5282 u79 79),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2006,(R Z5854 u112 112),Z2006,Z2006⟩,⟨(R u87 Z2817 87),(R Z7162 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3632⟩,⟨⟨(R u87 Z1190 87),(R Z5397 u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2224 43),(R Z6208 u74 74),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2963,(R Z7563 u64 64),Z2963,Z2963⟩,Z3863⟩,⟨⟨Z1413,(R Z5508 u22 22),Z1413,Z1413⟩,⟨(R u49 Z2496 49),Z6466,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u45 Z3111 45),(R Z7792 u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩,(R Z4475 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4481,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1434 u12 12) u26 26),(R (R Z5667 u96 96) u112 112),(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨(R u113 Z2508 113),Z6476,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 Z3137 109),(R Z7811 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u87 Z345 87),Z4692,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u107 Z1828 107),(R Z5778 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2666,Z6785,Z2666,Z2666⟩,Z3388⟩,⟨⟨(R u87 Z981 87),(R Z5288 u79 79),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z2022,Z5860,Z2022,Z2022⟩,⟨(R u87 Z2822 87),(R (R Z7261 u74 74) u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3641⟩,⟨⟨(R u87 Z1196 87),(R Z5402 u84 84),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2229 107),(R Z6218 u74 74),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2975,(R Z7600 u94 94),Z2975,Z2975⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4501,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5683,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2524 49),(R Z6566 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3184 u64 64),(R Z7848 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (R Z5193 u22 22) u79 79) u84 84),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1869,(R Z5797 u112 112),Z1869,Z1869⟩,⟨(R u113 Z2718 113),Z6819,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3488⟩,⟨⟨Z1004,(R Z5308 u79 79),Z1004,Z1004⟩,⟨(R u8 Z2056 8),Z5978,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2853,(R Z7425 u94 94),Z2853,Z2853⟩,Z3719⟩,⟨⟨(R (R Z1279 u26 26) u29 29),(R (R Z5444 u22 22) u96 96),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u43 Z2247 43),Z6336,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3009 43),(R Z7655 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩,(R (R Z4215 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4576 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5700 u112 112),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),Z6620,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3238⟩,⟨⟨(R u76 Z611 76),(R (R (R Z5217 u22 22) u79 79) u112 112),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1888,Z5816,Z1888,Z1888⟩,⟨Z2763,(R Z6850 u94 94),Z2763,Z2763⟩,Z3525⟩,⟨⟨(R u93 (R u87 Z1082 87) 93),(R (R Z5353 u84 84) u96 96),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2081,Z6010,Z2081,Z2081⟩,⟨Z2876,Z7475,Z2876,Z2876⟩,Z3793⟩,⟨⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R Z5470 u22 22) u96 96),(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨(R u109 Z2319 109),Z6394,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3068,(R Z7684 u64 64),Z3068,Z3068⟩,(R Z4267 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4636,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1769,(R Z5762 u96 96),Z1769,Z1769⟩,⟨Z2626,Z6694,Z2626,Z2626⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z883,(R (R Z5270 u79 79) u96 96),Z883,Z883⟩,⟨(R Z1967 u6 6),Z5840,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2784,(R Z6877 u64 64),Z2784,Z2784⟩,Z3599⟩,⟨⟨(R u87 Z1179 87),(R (R Z5379 u84 84) u96 96),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2178,Z6152,Z2178,Z2178⟩,⟨(R u49 Z2902 49),(R Z7534 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3842⟩,⟨⟨Z1395,(R (R Z5494 u22 22) u112 112),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6434,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3095,(R Z7777 u94 94),Z3095,Z3095⟩,(R (R Z4332 u22 22) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4487,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z1449 76),(R Z5671 u96 96),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u113 Z2512 113),Z6486,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 Z3145 109),Z7819,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4704 u112 112),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1849,(R (R Z5782 u96 96) u112 112),Z1849,Z1849⟩,⟨(R Z2677 u84 84),(R Z6792 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3399⟩,⟨⟨Z992,(R (R Z5293 u79 79) u112 112),Z992,Z992⟩,⟨Z2038,(R Z5867 u112 112),Z2038,Z2038⟩,⟨(R u87 Z2831 87),Z7399,(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3656⟩,⟨⟨(R u87 Z1200 87),(R Z5406 u84 84),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2234 107),Z6296,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2982 90),Z7620,(R u90 Z2982 90),(R u90 Z2982 90)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4506,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1582,Z5687,Z1582,Z1582⟩,⟨(R u49 Z2528 49),(R Z6578 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u43 Z531 43),(R (R Z5200 u79 79) u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1875,Z5801,Z1875,Z1875⟩,⟨Z2731,(R Z6828 u64 64),Z2731,Z2731⟩,Z3495⟩,⟨⟨Z1008,(R Z5312 u79 79),Z1008,Z1008⟩,⟨Z2060,Z5989,Z2060,Z2060⟩,⟨(R Z2864 u64 64),(R Z7433 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z3756⟩,⟨⟨(R u93 (R u90 Z1287 90) 93),(R Z5448 u22 22),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u107 Z2271 107),Z6352,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3028 107),Z7661,(R u107 Z3028 107),(R u107 Z3028 107)⟩,(R Z4228 u79 79)⟩⟩,⟨⟨⟨Z139,(R Z4584 u96 96),Z139,Z139⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5704,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2576 49),Z6638,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3244⟩,⟨⟨(R Z746 u16 16),(R (R Z5221 u22 22) u79 79),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u109 Z1918 109),Z5824,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2771,Z6857,Z2771,Z2771⟩,Z3555⟩,⟨⟨(R u70 Z1127 70),(R Z5357 u84 84),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z6102 u74 74),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2880,Z7480,Z2880,Z2880⟩,Z3811⟩,⟨⟨Z1365,(R Z5478 u22 22),Z1365,Z1365⟩,⟨(R u109 Z2325 109),Z6406,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3076,(R Z7735 u94 94),Z3076,Z3076⟩,(R (R Z4293 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),Z4648,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1778,(R Z5766 u96 96),Z1778,Z1778⟩,⟨Z2645,(R Z6710 u64 64),Z2645,Z2645⟩,Z3317⟩,⟨⟨(R Z907 u26 26),(R (R Z5274 u79 79) u96 96),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u70 Z1979 70),(R Z5845 u112 112),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2792,(R Z7109 u94 94),Z2792,Z2792⟩,Z3613⟩,⟨⟨(R u87 Z1183 87),(R Z5389 u84 84),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R (R Z2206 u74 74) u110 110),(R Z6166 u64 64),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨(R u113 Z2934 113),Z7552,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3848⟩,⟨⟨Z1401,(R Z5498 u22 22),Z1401,Z1401⟩,⟨(R (R Z2458 u16 16) u64 64),Z6442,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3100,(R Z7783 u94 94),Z3100,Z3100⟩,(R (R Z4352 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4492,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u93 (R Z1513 u77 77) 93) u94 94),(R Z5675 u112 112),(R (R u93 (R Z1513 u77 77) 93) u94 94),(R (R u93 (R Z1513 u77 77) 93) u94 94)⟩,⟨(R u113 Z2516 113),Z6524,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3158,Z7834,Z3158,Z3158⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z4716,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨Z1856,(R Z5786 u96 96),Z1856,Z1856⟩,⟨Z2681,Z6798,Z2681,Z2681⟩,Z3417⟩,⟨⟨Z996,(R Z5300 u79 79),Z996,Z996⟩,⟨Z2047,Z5871,Z2047,Z2047⟩,⟨Z2840,Z7405,Z2840,Z2840⟩,Z3680⟩,⟨⟨(R u8 Z1220 8),(R (R Z5410 u84 84) u112 112),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u107 Z2238 107),Z6304,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2987 90),(R Z7642 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4556 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5692,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u49 Z2532 49),(R Z6586 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R (R Z3210 u94 94) u110 110)⟩,⟨⟨(R u107 Z554 107),(R (R Z5205 u79 79) u84 84),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1879,Z5805,Z1879,Z1879⟩,⟨Z2745,Z6841,Z2745,Z2745⟩,Z3501⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R Z5319 u22 22) u84 84),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨(R u8 Z2064 8),(R Z5994 u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2868,(R Z7452 u64 64),Z2868,Z2868⟩,Z3761⟩,⟨⟨(R u90 Z1335 90),(R Z5452 u22 22),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z6368 u94 94),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u107 Z3037 107),Z7674,(R u107 Z3037 107),(R u107 Z3037 107)⟩,(R Z4240 u79 79)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4592,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1744,(R Z5753 u96 96),Z1744,Z1744⟩,⟨(R u49 Z2591 49),(R Z6670 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3260⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5252 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1939,(R Z5830 u112 112),Z1939,Z1939⟩,⟨Z2775,Z6867,Z2775,Z2775⟩,Z3572⟩,⟨⟨Z1134,(R Z5361 u84 84),Z1134,Z1134⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6120,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2885,Z7502,Z2885,Z2885⟩,Z3818⟩,⟨⟨Z1383,(R Z5485 u22 22),Z1383,Z1383⟩,⟨(R u45 Z2332 45),Z6418,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3080,Z7757,Z3080,Z3080⟩,(R Z4302 u84 84)⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),Z4664,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1782,(R Z5770 u96 96),Z1782,Z1782⟩,⟨Z2649,Z6742,Z2649,Z2649⟩,Z3322⟩,⟨⟨(R Z932 u84 84),(R Z5279 u79 79),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u70 Z1988 70),Z5850,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2813 u23 23),Z7158,(R Z2813 u23 23),(R Z2813 u23 23)⟩,Z3618⟩,⟨⟨(R u87 Z1187 87),(R Z5394 u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2221 43),(R Z6186 u74 74),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2947,Z7557,Z2947,Z2947⟩,Z3860⟩,⟨⟨Z1409,(R Z5505 u22 22),Z1409,Z1409⟩,⟨(R u49 Z2491 49),(R Z6458 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3104,(R Z7787 u94 94),Z3104,Z3104⟩,(R Z4368 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4497,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),Z5679,(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u113 Z2520 113),Z6548,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3179 u64 64),(R Z7841 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4726,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1863,(R Z5791 u112 112),Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R Z6805 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3463⟩,⟨⟨Z1000,(R (R Z5304 u79 79) u112 112),Z1000,Z1000⟩,⟨Z2051,(R Z5964 u74 74),Z2051,Z2051⟩,⟨Z2846,(R Z7414 u94 94),Z2846,Z2846⟩,Z3707⟩,⟨⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R Z5414 u84 84),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨Z2242,Z6326,Z2242,Z2242⟩,⟨(R u90 Z2992 90),Z7647,(R u90 Z2992 90),(R u90 Z2992 90)⟩,(R Z4206 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4568 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1630,Z5696,Z1630,Z1630⟩,⟨(R u113 Z2552 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u76 Z599 76),(R (R (R Z5212 u22 22) u79 79) u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1884,Z5812,Z1884,Z1884⟩,⟨(R Z2758 u22 22),Z6845,(R Z2758 u22 22),(R Z2758 u22 22)⟩,Z3517⟩,⟨⟨(R u87 Z1071 87),(R (R Z5323 u22 22) u84 84),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u8 Z2068 8),Z6005,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2872,Z7463,Z2872,Z2872⟩,Z3765⟩,⟨⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R Z5466 u22 22) u96 96),(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨(R u45 Z2309 45),Z6384,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3045 107),Z7678,(R u107 Z3045 107),(R u107 Z3045 107)⟩,(R Z4252 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4620,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1754,(R Z5758 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2605 113),Z6680,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3291⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5256 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1960,Z5836,Z1960,Z1960⟩,⟨Z2780,Z6872,Z2780,Z2780⟩,Z3582⟩,⟨⟨(R u87 Z1175 87),(R (R Z5375 u84 84) u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2155,(R Z6136 u94 94),Z2155,Z2155⟩,⟨Z2889,(R Z7511 u64 64),Z2889,Z2889⟩,Z3826⟩,⟨⟨Z1391,(R Z5490 u22 22),Z1391,Z1391⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6426,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3087,(R Z7767 u64 64),Z3087,Z3087⟩,(R Z4324 u22 22)⟩⟩,⟨⟨⟨(R u8 Z305 8),Z4682,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u107 Z1815 107),(R (R Z5774 u96 96) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2659,Z6779,Z2659,Z2659⟩,Z3328⟩,⟨⟨(R Z959 u23 23),(R Z5283 u79 79),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2017,(R Z5856 u112 112),Z2017,Z2017⟩,⟨Z2818,(R Z7169 u64 64),Z2818,Z2818⟩,Z3633⟩,⟨⟨(R u87 Z1191 87),(R (R Z5398 u84 84) u112 112),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2225 43),(R Z6210 u74 74),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2968 u26 26),(R Z7569 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩,Z3864⟩,⟨⟨Z1418,(R Z5663 u96 96),Z1418,Z1418⟩,⟨(R u49 Z2499 49),Z6468,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u45 Z3113 45),(R (R Z7793 u64 64) u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩,(R Z4476 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26904 ok26904)
