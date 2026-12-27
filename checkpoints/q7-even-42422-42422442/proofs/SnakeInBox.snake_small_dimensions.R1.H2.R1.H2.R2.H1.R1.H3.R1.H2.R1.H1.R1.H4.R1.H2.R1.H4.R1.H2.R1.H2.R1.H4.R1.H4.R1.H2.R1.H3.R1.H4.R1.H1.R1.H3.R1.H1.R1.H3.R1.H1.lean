import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s40098 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105473) (lf 1071946878649925644) (lf 57349)) (node (lf 2751782921) (lf 1008900885470511148) (lf 9445669822222513602628) (lf 2751782921)) (node (lf 614467) (lf 7527172385566955733016) (lf 614467) (lf 614467)) (node (lf 876645) (lf 131956428636256) (lf 876645) (lf 876645))) (node (node (lf 84122371432581) (lf 3195173) (lf 7010528438015769264142) (lf 84122371432581)) (node (lf 103365704237220) (lf 1008913531800387648) (lf 103365704237220) (lf 103365704237220)) (node (lf 15772262603) (lf 8265006123018195828766) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040680) (lf 8855446067257749012544) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 12013756563) (lf 3490133) (lf 7231979450987862016036) (lf 12013756563)) (node (lf 135802102669479) (lf 86871083286558) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353743) (lf 927836086473179180) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826438094895) (lf 950362886474530852) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12617728148) (lf 107214598701110) (lf 9445669807928862441514) (lf 12617728148)) (node (lf 105565801365676) (lf 1080976070419546188) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510288921) (lf 1008916274136809518) (lf 6510288921) (lf 6510288921)) (node (lf 2023667) (lf 7010510420318724866056) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1204363) (lf 141304358772929) (lf 1153014971685486604) (lf 1204363)) (node (lf 101716168319113) (lf 13087244334) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670172896167502018) (lf 92369580261406) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 9371810780636921724982) (lf 1925315) (lf 1925315))) (node (node (lf 2885787659) (lf 3211569) (lf 9445615749340171108366) (lf 2885787659)) (node (lf 25841409253391) (lf 927853686511222860) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301381) (lf 1080950780309930014) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175145161) (lf 1144024264971616328) (lf 16175145161) (lf 16175145161))) (node (node (lf 2080579607) (lf 3195235) (lf 7010528451209908797478) (lf 2080579607)) (node (lf 1405158271937331224) (lf 837764098355052588) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 8855446076609906966672) (lf 7600878308063751618604) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7584211053) (lf 1044951123436044330) (lf 7584211053) (lf 7584211053))) (node (node (lf 8191210140077751713934) (lf 878307490654584856) (lf 8781496956978144444472) (lf 8191210140077751713934)) (node (lf 69823216705583) (lf 7822131139562495524888) (lf 69823216705583) (lf 69823216705583)) (node (lf 1007691) (lf 102266795671606) (lf 1007691) (lf 1007691)) (node (lf 16443580601) (lf 8707691939896383438856) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11074084997) (lf 3178761) (lf 936853181466918924) (lf 11074084997)) (node (lf 129205167038635) (lf 14228676692) (lf 129205167038635) (lf 129205167038635)) (node (lf 1646665) (lf 10603577374) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 7527172404258653405242) (lf 6778560549) (lf 6778560549))) (node (node (lf 1207006484530044932) (lf 3506491) (lf 8707800032884510294036) (lf 1207006484530044932)) (node (lf 1369155862459154472) (lf 1144037463741677664) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 100949364644900102929432590) (lf 116559507521576) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 9372026966613175435342) (lf 16040943819) (lf 16040943819))) (node (node (lf 3825410069) (lf 3375473) (lf 9445579733737291612198) (lf 3825410069)) (node (lf 34638576115755) (lf 12214992950) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003002018649834406084) (lf 9371864818334892130348) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074449) (lf 1153044112905076798) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10773096719422698307588) (lf 878301993499017246) (lf 7674728343549600366652) (lf 10773096719422698307588)) (node (lf 864796144299327646) (lf 7600833261072361553944) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9224371956932425629850) (lf 12483264570) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114816755) (lf 7674728314962298044424) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13355835527) (lf 3277077) (lf 1153052355081388044) (lf 13355835527)) (node (lf 59927477723179) (lf 1080963977066709046) (lf 59927477723179) (lf 59927477723179)) (node (lf 119310502109321) (lf 10604216350) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 8855337980866691924032) (lf 6912794663) (lf 6912794663))) (node (node (lf 927820697673220230) (lf 3424585) (lf 9445498667844487168036) (lf 927820697673220230)) (node (lf 1499191) (lf 918817896531591192) (lf 1499191) (lf 1499191)) (node (lf 53331750412365) (lf 864783495753891880) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307900154029) (lf 1004406080123928584) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1269787) (lf 3359103) (lf 7010591503803715354666) (lf 1269787)) (node (lf 9224227824150619963546) (lf 1080966174814896186) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023641) (lf 1015854) (lf 2023641) (lf 2023641)) (node (lf 16846315699) (lf 7010402333927667777544) (lf 16846315699) (lf 16846315699))) (node (node (lf 88859811120685952419553314) (lf 1008898686447255592) (lf 9003074060844199149628) (lf 88859811120685952419553314)) (node (lf 8657575997) (lf 131951596797976) (lf 8657575997) (lf 8657575997)) (node (lf 1040479) (lf 139651399532616) (lf 1040479) (lf 1040479)) (node (lf 114852675792886373586534460) (lf 1152999578522468364) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 155655) (lf 70927023743073) (lf 855775192826560524) (lf 155655)) (node (lf 2751766537) (lf 107213927448620) (lf 8707908152260916215888) (lf 2751766537)) (node (lf 1613893) (lf 900803496679899160) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 139654083887216) (lf 942187) (lf 942187))) (node (node (lf 92919001391241) (lf 3326245) (lf 7674647253467540111374) (lf 92919001391241)) (node (lf 1062952877763674276) (lf 107215269625920) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8634004080183119200394) (lf 7600959365160463040542) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282160193960214593576) (lf 9372026958916594040896) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1243006692703223812) (lf 3473751) (lf 9445588739837034741796) (lf 1243006692703223812)) (node (lf 9076653869361651925158) (lf 837761899331797032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178579145) (lf 102266124582956) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735759) (lf 1062965521542905892) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 120958896783508) (lf 123158389719136) (lf 9445804915917683802154) (lf 120958896783508)) (node (lf 35738356244511) (lf 1080987065535823968) (lf 35738356244511) (lf 35738356244511)) (node (lf 1777877) (lf 954876376337989678) (lf 1777877) (lf 1777877)) (node (lf 17114783987) (lf 9445480638052814864392) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 7158066364012550996100) (lf 141303419248833) (lf 1062950674377408524) (lf 7158066364012550996100)) (node (lf 828755251310133384) (lf 13087752250) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8412670172895966150788) (lf 756691607138664478) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1597603) (lf 918834387863830582) (lf 1597603) (lf 1597603))) (node (node (lf 10403045515) (lf 3162419) (lf 6936723450620822208532) (lf 10403045515)) (node (lf 3154485289) (lf 1144026468625399884) (lf 3154485289) (lf 3154485289)) (node (lf 8707854109071898132676) (lf 11274666024) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855486620552901755048) (lf 1008918475039309900) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10671562903) (lf 3211625) (lf 7010591501604692099110) (lf 10671562903)) (node (lf 101717107875993) (lf 1080958478233501740) (lf 101717107875993) (lf 101717107875993)) (node (lf 696403) (lf 7600896322462261133356) (lf 696403) (lf 696403)) (node (lf 62129722695761) (lf 1153037514493132842) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6510092313) (lf 1008895936929988632) (lf 8781532985775163473976) (lf 6510092313)) (node (lf 69823216672799) (lf 92369177608216) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810643) (lf 113261912113206) (lf 1810643) (lf 1810643)) (node (lf 17248755897) (lf 7674692286165279014920) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 13221798021) (lf 3326217) (lf 936856480001851404) (lf 13221798021)) (node (lf 1053936882281627786) (lf 15033983072) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729259970569) (lf 1008893184392413214) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 918836586887086138) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961593097067773902854) (lf 3244349) (lf 7010510435711887654948) (lf 9961593097067773902854)) (node (lf 63225878470707) (lf 1144046259834699888) (lf 63225878470707) (lf 63225878470707)) (node (lf 114912858267791) (lf 6863008542915004121128) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224444023324234301610) (lf 9371954912317672259668) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84122774184073) (lf 3277173) (lf 8781505954281794551846) (lf 84122774184073)) (node (lf 105016045559979) (lf 13691387980) (lf 105016045559979) (lf 105016045559979)) (node (lf 9003002017000365523092) (lf 1008900882853265452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347153) (lf 1071986467847127148) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10773348923200854310916) (lf 900827138461597726) (lf 9002893916859104002108) (lf 10773348923200854310916)) (node (lf 1144019871287656606) (lf 9371720692151699734552) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8389402717) (lf 113262583201856) (lf 8389402717) (lf 8389402717)) (node (lf 16846250171) (lf 9002947931467330224136) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1122313) (lf 3424537) (lf 6125057700878335901710) (lf 1122313)) (node (lf 7315234853) (lf 878307492936286266) (lf 7315234853) (lf 7315234853)) (node (lf 8560262142083443769540) (lf 8264961087021922041886) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 8855355995265201438784) (lf 15638257831) (lf 15638257831))) (node (node (lf 114908697059465) (lf 3375437) (lf 8560118002699601379364) (lf 114908697059465)) (node (lf 34638307680295) (lf 1143997877900525592) (lf 34638307680295) (lf 34638307680295)) (node (lf 62128917192783) (lf 8265060171711282511912) (lf 62128917192783) (lf 62128917192783)) (node (lf 130307497500845) (lf 1044957718224109576) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3959644171) (lf 3473791) (lf 8560136020396645777450) (lf 3959644171)) (node (lf 35738222026797) (lf 927847086018904128) (lf 35738222026797) (lf 35738222026797)) (node (lf 1728663) (lf 864793387331960878) (lf 1728663) (lf 1728663)) (node (lf 68727329300565) (lf 8707529810309797806088) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 127005875314855) (lf 1144021519011135528) (lf 7674728344649111994430) (lf 127005875314855)) (node (lf 106115691421881) (lf 819738703387082776) (lf 106115691421881) (lf 106115691421881)) (node (lf 2089183) (lf 131955086458956) (lf 2089183) (lf 2089183)) (node (lf 115457138711704186097745982) (lf 1071938082556772364) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1138821) (lf 70926889525313) (lf 1071947978161569804) (lf 1138821)) (node (lf 7046897705) (lf 107214866432046) (lf 9003074071839315427408) (lf 7046897705)) (node (lf 46734412128261) (lf 8265096191712208519192) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990885) (lf 837769594571014198) (lf 1990885) (lf 1990885))) (node (node (lf 6198790635083801870468) (lf 3309863) (lf 8560136005003482988558) (lf 6198790635083801870468)) (node (lf 3154468879) (lf 927851485340483656) (lf 3154468879) (lf 3154468879)) (node (lf 59928820162629) (lf 8265060166213724373022) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257833) (lf 8855355999663247949896) (lf 15638257833) (lf 15638257833))) (node (node (lf 117108257235091) (lf 3490139) (lf 8560226089090658467876) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 927833891879370792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132505178579089) (lf 113261241024556) (lf 132505178579089) (lf 132505178579089)) (node (lf 1144046262788374758) (lf 1004406082137194534) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 4228112399) (lf 878288798956634136) (lf 9445579740334361378866) (lf 4228112399)) (node (lf 69823350956087) (lf 1144046256412147824) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272217) (lf 1080980466318344238) (lf 15101272217) (lf 15101272217)) (node (lf 16577781943) (lf 7674611221371986198536) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 882808885621522444) (lf 2483101701)) (node (lf 1044936279962452104) (lf 13087801408) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6912860231) (lf 6715389548831227346974) (lf 6912860231) (lf 6912860231)) (node (lf 7852597349) (lf 9371954895824997842998) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3506487) (lf 9445498659048394145812) (lf 13624500363)) (node (lf 7583686697) (lf 1080980471888609364) (lf 7583686697) (lf 7583686697)) (node (lf 1062970472097464516) (lf 92367298609192) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315742763) (lf 1144026463994871884) (lf 7315742763) (lf 7315742763))) (node (node (lf 12282159251) (lf 3342697) (lf 9445561719338782097446) (lf 12282159251)) (node (lf 12953526441) (lf 100065222246446) (lf 12953526441) (lf 12953526441)) (node (lf 1728659) (lf 7600959372857044434988) (lf 1728659) (lf 1728659)) (node (lf 8657969257) (lf 1044951124644003900) (lf 8657969257) (lf 8657969257))) (node (node (lf 319523) (lf 1144021517937393688) (lf 9445777902016500924472) (lf 319523)) (node (lf 140200686117051) (lf 756688308603781144) (lf 140200686117051) (lf 140200686117051)) (node (lf 1827019) (lf 139650191573046) (lf 1827019) (lf 1827019)) (node (lf 1153056760913395896) (lf 9002857859474782650376) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 2617319431) (lf 3260685) (lf 1044949469739221004) (lf 2617319431)) (node (lf 3020251173) (lf 1597564) (lf 3020251173) (lf 3020251173)) (node (lf 99135754527527676485877768) (lf 102265185058846) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 1008908579434659898) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365067) (lf 3178821) (lf 8707610890496253411364) (lf 87420906365067)) (node (lf 11289920815357025861650) (lf 756688309945958424) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 131405532684431) (lf 7084387486198430908456) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930605) (lf 1080987064193646688) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 119307280490633) (lf 3187075) (lf 8560226090190170095654) (lf 119307280490633)) (node (lf 138001394393259) (lf 16107307120) (lf 138001394393259) (lf 138001394393259)) (node (lf 974931) (lf 12482723886) (lf 974931) (lf 974931)) (node (lf 1153054011731837136) (lf 846751500762972168) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1026915284316102818) (lf 1080971123556745246) (lf 8781587031169715273788) (lf 1026915284316102818)) (node (lf 4362592317) (lf 100065759117336) (lf 4362592317) (lf 4362592317)) (node (lf 15101305045) (lf 12885917760) (lf 15101305045) (lf 15101305045)) (node (lf 70926889558077) (lf 8781713103371979554824) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 9740205152083657170950) (lf 3359007) (lf 7674584203072756809742) (lf 9740205152083657170950)) (node (lf 33538124849165) (lf 1008913531397734458) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443769480) (lf 7379535385880762466334) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 8265069192104676802624) (lf 16577781927) (lf 16577781927))) (node (node (lf 114358941237384) (lf 3408207) (lf 7010609514903689986084) (lf 114358941237384)) (node (lf 105015777091763) (lf 10604380190) (lf 105015777091763) (lf 105015777091763)) (node (lf 62128917192777) (lf 1008898683830009896) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080994218401956012) (lf 129756532932620) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1532059) (lf 89620399390744) (lf 7231979454286396899370) (lf 1532059)) (node (lf 1423172670715281452) (lf 1144019868133081152) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1630359) (lf 900825483422728238) (lf 1630359) (lf 1630359)) (node (lf 1675407238955302996) (lf 7674584199774221926408) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 8486322021408760414342) (lf 13087637548) (lf 8707908142365311565886) (lf 8486322021408760414342)) (node (lf 106115624304824) (lf 7379562404179991855128) (lf 106115624304824) (lf 106115624304824)) (node (lf 106390194929471084095537232) (lf 123159127523406) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 141304358985919) (lf 801730896981164044) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 1138823) (lf 17249067233) (lf 846770192460890124) (lf 1138823)) (node (lf 128104447402149) (lf 123156241842222) (lf 8781713156148537688168) (lf 128104447402149)) (node (lf 117111747322053) (lf 1080947481775046680) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 7822284278442500816950) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793767399558) (lf 3244331) (lf 9445579720543152078862) (lf 7379454317793767399558)) (node (lf 7449468967) (lf 1080973874818842696) (lf 7449468967) (lf 7449468967)) (node (lf 100344827939109294114947140) (lf 954849990743326750) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388457) (lf 1008916276016054344) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 117108257235077) (lf 3440993) (lf 9445795905419894161444) (lf 117108257235077)) (node (lf 31339772715033) (lf 1144006673993547816) (lf 31339772715033) (lf 31339772715033)) (node (lf 132506252353681) (lf 11543740460) (lf 132506252353681) (lf 132506252353681)) (node (lf 1144045712696983758) (lf 950362886877184042) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 999886538786652302) (lf 10939990040) (lf 7231970454783723536440) (lf 999886538786652302)) (node (lf 34638576148527) (lf 86871619387416) (lf 34638576148527) (lf 34638576148527)) (node (lf 1007709) (lf 123153624596526) (lf 1007709) (lf 1007709)) (node (lf 17248985321) (lf 6936804508817045258248) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 1071960072789655564) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 13691805772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512007) (lf 7600833264370896437278) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 8265006138411358617658) (lf 7315693637) (lf 7315693637))) (node (node (lf 1207006482449645572) (lf 3227961) (lf 7674692292762348781588) (lf 1207006482449645572)) (node (lf 7583834157) (lf 1080987068958376032) (lf 7583834157) (lf 7583834157)) (node (lf 61028331806735) (lf 105564391079976) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846266603) (lf 8855446074954330406990) (lf 16846266603) (lf 16846266603))) (node (node (lf 6715326495144419672198) (lf 3260781) (lf 8560136018197622521894) (lf 6715326495144419672198)) (node (lf 1531963) (lf 123154966773806) (lf 1531963) (lf 1531963)) (node (lf 102762089264516544363790356) (lf 9371846803936382615596) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 1153037515701092412) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1368227) (lf 107212987285534) (lf 8560145037491505184828) (lf 1368227)) (node (lf 105015911309471) (lf 6715389545532692463640) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728667) (lf 113262180548666) (lf 1728667) (lf 1728667)) (node (lf 2056315) (lf 8560145008904202862600) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208302727) (lf 3293455) (lf 1062977062656868364) (lf 11208302727)) (node (lf 33538124898341) (lf 878307492667850806) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912455614601) (lf 113260301500446) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 7527172407557188288576) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124972175) (lf 3293509) (lf 6789167521225479897124) (lf 113810124972175)) (node (lf 1089973376620322978) (lf 819738704729260056) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8781650092566125265038) (lf 7600923341861002149928) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016382146554406048989228) (lf 116009886015530) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 972878684850667668) (lf 3416479) (lf 9445795906519405789222) (lf 972878684850667668)) (node (lf 102816351084699) (lf 864793392700719162) (lf 102816351084699) (lf 102816351084699)) (node (lf 103367511432038938879508502) (lf 13825065006) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852679219) (lf 1152996279987568648) (lf 7852679219) (lf 7852679219))) (node (node (lf 1368103) (lf 11275624488) (lf 8781695117560772362300) (lf 1368103)) (node (lf 4362575929) (lf 112160387203096) (lf 4362575929) (lf 4362575929)) (node (lf 1810645) (lf 116561655005256) (lf 1810645) (lf 1810645)) (node (lf 114852675792889672658419772) (lf 882783596853706764) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 110510650499207) (lf 3522847) (lf 6936723447322287325198) (lf 110510650499207)) (node (lf 103915460059301) (lf 900827140743299136) (lf 103915460059301) (lf 103915460059301)) (node (lf 7181279307) (lf 7379562407478526738462) (lf 7181279307) (lf 7181279307)) (node (lf 62129454243913) (lf 8265096213702441074752) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10134659219) (lf 3375445) (lf 8707709969688055742500) (lf 10134659219)) (node (lf 105015777091751) (lf 900806796556959774) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912858316945) (lf 1144006672785571880) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826572574799) (lf 1071979316391034894) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12550627475) (lf 107213927612460) (lf 9445588743135569625130) (lf 12550627475)) (node (lf 106115557187757) (lf 1080973871396290632) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510288981) (lf 1008911876090232878) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 9445471630853560107016) (lf 2023543) (lf 2023543))) (node (node (lf 31338833174565) (lf 900827139401121836) (lf 9445795919713545322558) (lf 31338833174565)) (node (lf 140750441922744) (lf 8265006119719660945432) (lf 140750441922744) (lf 140750441922744)) (node (lf 1153045214564942040) (lf 123159530176596) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445881521099733975230) (lf 882795691481792524) (lf 9445881521099733975230) (lf 9445881521099733975230)))))) (node (node (node (node (node (lf 90117) (lf 70927023841393) (lf 1098968476816801804) (lf 90117)) (node (lf 7046766631) (lf 1008913530458210348) (lf 8707908145663846449220) (lf 7046766631)) (node (lf 1614019) (lf 7600959361861928157208) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 15033401440) (lf 942181) (lf 942181))) (node (node (lf 92918464454789) (lf 3227941) (lf 8707628892800135020558) (lf 92918464454789)) (node (lf 1062952877763674276) (lf 1080969474624847936) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980235) (lf 8855301933377975222302) (lf 13758980235) (lf 13758980235)) (node (lf 108807456308923179341512744) (lf 1008911877969543232) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7748434236364146507923) (lf 3539285) (lf 7674701308757696561188) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 1144001176435408926) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085573265) (lf 1008900880973807660) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735787) (lf 1004406082002976804) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14765211796) (lf 107214867136570) (lf 8707908131370195288106) (lf 14765211796)) (node (lf 1564735) (lf 112159850725452) (lf 1564735) (lf 1564735)) (node (lf 5973286937) (lf 109959484866606) (lf 5973286937) (lf 5973286937)) (node (lf 2089207) (lf 7674593206973476683784) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1335435) (lf 17248952545) (lf 1071954575231434764) (lf 1335435)) (node (lf 128105521160357) (lf 139651063988270) (lf 128105521160357) (lf 128105521160357)) (node (lf 7822338331541218279556) (lf 6862945487022662680606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 8265042165009354391606) (lf 1925283) (lf 1925283))) (node (node (lf 5033271307) (lf 3244337) (lf 9002947934765865107470) (lf 5033271307)) (node (lf 61026049810471) (lf 1008918479804039244) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323589) (lf 9372026940224896368670) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145129) (lf 8265069198701746569292) (lf 16175145129) (lf 16175145129))) (node (node (lf 3691192343) (lf 3228003) (lf 9445498668943998795814) (lf 3691192343)) (node (lf 1405154423445192728) (lf 900814493138354220) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 8855446076609906933904) (lf 8264961094718503436332) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7584211049) (lf 1062965521945559082) (lf 7584211049) (lf 7584211049))) (node (node (lf 4362330137) (lf 900827138058944536) (lf 9445579743632896262200) (lf 4362330137)) (node (lf 69823216705567) (lf 8855148807692109463576) (lf 69823216705567) (lf 69823216705567)) (node (lf 614427) (lf 105565330604086) (lf 614427) (lf 614427)) (node (lf 16443449529) (lf 9445561702846107680776) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 13221568645) (lf 3211529) (lf 1062953972912341004) (lf 13221568645)) (node (lf 129204227498123) (lf 15033172003) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535120453641) (lf 819741997224280094) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 7822320309438543102010) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 3522875) (lf 6272640672762163413028) (lf 1171471)) (node (lf 1369155863667130408) (lf 131952335093872) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 100949364644899552838074382) (lf 123156577386536) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943787) (lf 1144027563506499662) (lf 16040943787) (lf 16040943787))) (node (node (lf 31337759285257) (lf 3457393) (lf 7231979452087373643814) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 12483428410) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8117540287063797563540) (lf 8265069181109560524844) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363537) (lf 1153044114113036368) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10773348923201055662114) (lf 878304192522305566) (lf 8560172059089269456956) (lf 10773348923201055662114)) (node (lf 1144019871287689398) (lf 8264916047727113371672) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1810525) (lf 139650460008506) (lf 1810525) (lf 1810525)) (node (lf 17114816747) (lf 8560226073697495678984) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11208417415) (lf 3293461) (lf 1153055653616320524) (lf 11208417415)) (node (lf 59926403964941) (lf 1080971125167358006) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595131529) (lf 139648580960286) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 900825486912454720) (lf 16040927463) (lf 16040927463))) (node (node (lf 927828394321764490) (lf 3457353) (lf 8781451909986754379812) (lf 927828394321764490)) (node (lf 34638441930803) (lf 1008889889079164952) (lf 34638441930803) (lf 34638441930803)) (node (lf 62127843434573) (lf 9371810772940340330536) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823949) (lf 950373879711924232) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2080595987) (lf 3383707) (lf 8707691958588081111082) (lf 2080595987)) (node (lf 9224218816401005428890) (lf 1144016569598197818) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777815) (lf 17046683694) (lf 1777815) (lf 1777815)) (node (lf 9224480056519836713138) (lf 7674485120582419595272) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88859811084653856798556166) (lf 1008913530189774888) (lf 9445795918614033694780) (lf 88859811084653856798556166)) (node (lf 532537) (lf 10201563160) (lf 532537) (lf 532537)) (node (lf 778271) (lf 113263388508236) (lf 778271) (lf 778271)) (node (lf 2089087) (lf 738671705165299724) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 155659) (lf 70927023743041) (lf 882796790993436684) (lf 155659)) (node (lf 7046766629) (lf 1335342) (lf 8781695128555888640080) (lf 7046766629)) (node (lf 46734412161093) (lf 9371846792941266337816) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 17046683772) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187435657) (lf 3162407) (lf 7010591488410552565774) (lf 110511187435657)) (node (lf 129754989961380) (lf 1144019869408149568) (lf 129754989961380) (lf 129754989961380)) (node (lf 1679437) (lf 8265042151815214858270) (lf 1679437) (lf 1679437)) (node (lf 16175145191) (lf 1144019866925105216) (lf 16175145191) (lf 16175145191))) (node (node (lf 1243039678052057092) (lf 3490135) (lf 7674728330355460833316) (lf 1243039678052057092)) (node (lf 9076653869361651925142) (lf 864783497096069160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 114912724066449) (lf 105564659515436) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773485263) (lf 1062972118612672548) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14765490324) (lf 131954482741360) (lf 9445831937515448074282) (lf 14765490324)) (node (lf 69823350956091) (lf 123154967003232) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564368537) (lf 1008919572671741998) (lf 14564368537) (lf 14564368537)) (node (lf 16577880247) (lf 6789167505832317108232) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1089541) (lf 1157564758318907584) (lf 1071957873766367244) (lf 1089541)) (node (lf 1044936279962468516) (lf 12885426211) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1630279) (lf 9371702681051725103134) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 927841587118587958) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3195187) (lf 9445480644649884631060) (lf 11476787339)) (node (lf 4362461229) (lf 1008919579315667022) (lf 4362461229) (lf 4362461229)) (node (lf 990906280989769924) (lf 819747494782418984) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1925227) (lf 9371954907919625748556) (lf 1925227) (lf 1925227))) (node (node (lf 10268893319) (lf 3228009) (lf 7674674288259443916838) (lf 10268893319)) (node (lf 12416639145) (lf 94567664681004) (lf 12416639145) (lf 12416639145)) (node (lf 1745107) (lf 8855274919476792344620) (lf 1745107) (lf 1745107)) (node (lf 7584194665) (lf 1062965522885083192) (lf 7584194665) (lf 7584194665))) (node (node (lf 158336117096472) (lf 1008913529116033048) (lf 8560226100085774745656) (lf 158336117096472)) (node (lf 69823216607263) (lf 7084306412609045069848) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810635) (lf 123157516910646) (lf 1810635) (lf 1810635)) (node (lf 15638143161) (lf 8560136001704948105224) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 882795696851320965) (lf 3178765) (lf 1062957271447273484) (lf 882795696851320965)) (node (lf 8633913990596238000266) (lf 16107462768) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874249) (lf 86869740470302) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 9371864826031473524794) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961593105863866925062) (lf 3277117) (lf 7231871364596804927524) (lf 9961593105863866925062)) (node (lf 11289668611578869858322) (lf 139648916504700) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 131405666967695) (lf 7084369471799921393704) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 1080980467123880020) (lf 1941613) (lf 1941613))) (node (node (lf 101715094462613) (lf 3309941) (lf 9002866883166711824422) (lf 101715094462613)) (node (lf 138001528627387) (lf 13825605710) (lf 138001528627387) (lf 138001528627387)) (node (lf 729171) (lf 9371954890327439704108) (lf 729171) (lf 729171)) (node (lf 141303419314385) (lf 1153051255569743955) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 95119098552453) (lf 918841536971112478) (lf 9445615774628938547260) (lf 95119098552453)) (node (lf 1144019321196298398) (lf 10200924184) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6241820749) (lf 116561118134336) (lf 6241820749) (lf 6241820749)) (node (lf 1144052310303654074) (lf 9445669789237164769288) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 40134926082057) (lf 3473689) (lf 6936714440123032567822) (lf 40134926082057)) (node (lf 4094009357) (lf 900827140340645946) (lf 4094009357) (lf 4094009357)) (node (lf 7969930299079227113608) (lf 819742001921966110) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577847527) (lf 918839885421969472) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731948680) (lf 3391821) (lf 8707691955289546227748) (lf 9731948680)) (node (lf 93694038668630720082395158) (lf 756691608480841758) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53331750395977) (lf 8265069178910537269288) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218402152652) (lf 122605076070412) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1302683) (lf 3506559) (lf 8707709972986590625834) (lf 1302683)) (node (lf 68723839311931) (lf 1008911879311720512) (lf 68723839311931) (lf 68723839311931)) (node (lf 2023647) (lf 900822184887795758) (lf 2023647) (lf 2023647)) (node (lf 1675407238955417700) (lf 6125057697579801018376) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 819747502366670982) (lf 94568939110444) (lf 8560172060188781084734) (lf 819747502366670982)) (node (lf 141300197744829) (lf 7379535382582227583000) (lf 141300197744829) (lf 141300197744829)) (node (lf 1826975) (lf 13691224140) (lf 1826975) (lf 1826975)) (node (lf 115457138711701987074490430) (lf 1153002877057400844) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1204357) (lf 70926889394241) (lf 1153012772662198284) (lf 1204357)) (node (lf 7046766601) (lf 107215269134382) (lf 9445795929609149972560) (lf 7046766601)) (node (lf 97926681079912863791333380) (lf 954846692208443416) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 9371783759039157452854) (lf 1876163) (lf 1876163))) (node (node (lf 7379382255801213173892) (lf 3326247) (lf 8707709957593427836942) (lf 7379382255801213173892)) (node (lf 7449468971) (lf 927851487487967304) (lf 7449468971) (lf 7449468971)) (node (lf 44535388872717) (lf 918821193724297246) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608430249) (lf 8265069196502723313736) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14295408787) (lf 3318163) (lf 8781587017975575740452) (lf 14295408787)) (node (lf 1515577) (lf 1008898685172187176) (lf 1515577) (lf 1515577)) (node (lf 132506252353737) (lf 116559775957036) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080995317913796814) (lf 1004407181648838694) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 86441664369572064459407374) (lf 774708756306296856) (lf 9445588747533616136242) (lf 86441664369572064459407374)) (node (lf 35738356146207) (lf 139647641436284) (lf 35738356146207) (lf 35738356146207)) (node (lf 1777865) (lf 116556554731566) (lf 1777865) (lf 1777865)) (node (lf 16577896633) (lf 8707628889501600137224) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4630585349) (lf 3260675) (lf 936852081955274764) (lf 4630585349)) (node (lf 1400875) (lf 13423108168) (lf 1400875) (lf 1400875)) (node (lf 5302181895) (lf 6862963501421172195358) (lf 5302181895) (lf 5302181895)) (node (lf 7047258181) (lf 1144014369366966326) (lf 7047258181) (lf 7047258181))) (node (node (lf 909820593553129611) (lf 3522871) (lf 7010591491709087449108) (lf 909820593553129611)) (node (lf 7583834159) (lf 116561319788628) (lf 7583834159) (lf 7583834159)) (node (lf 1062970472298815684) (lf 1144006672784932904) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7449960491) (lf 8265096221399022469198) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671546503) (lf 3178861) (lf 7010609516003201613862) (lf 10671546503)) (node (lf 12953526425) (lf 102264245534766) (lf 12953526425) (lf 12953526425)) (node (lf 1744981) (lf 7822320301741961707564) (lf 1744981) (lf 1744981)) (node (lf 7584161873) (lf 1062965523153518652) (lf 7584161873) (lf 7584161873))) (node (node (lf 352291) (lf 878294296917508126) (lf 8781713129760258621496) (lf 352291)) (node (lf 106115691372703) (lf 9371702677753190219800) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826971) (lf 105565599039546) (lf 1826971) (lf 1826971)) (node (lf 1108019664322756792) (lf 9445579717244617195528) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 2617368583) (lf 3293453) (lf 1062963868517138444) (lf 2617368583)) (node (lf 4094009387) (lf 17046986878) (lf 4094009387) (lf 4094009387)) (node (lf 99135754527527676485861384) (lf 105563719991326) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 9371954898024021098554) (lf 16443547813) (lf 16443547813))) (node (node (lf 113809185431691) (lf 3195205) (lf 8781397866791225835556) (lf 113809185431691)) (node (lf 102816619585683) (lf 774702708455473176) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125297862) (lf 9371783751342576058408) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722466349) (lf 9372026976508780085344) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 119309428007061) (lf 3219847) (lf 9445669805729839185958) (lf 119309428007061)) (node (lf 105015911276715) (lf 1179772) (lf 105015911276715) (lf 105015911276715)) (node (lf 974919) (lf 12885426222) (lf 974919) (lf 974919)) (node (lf 1153054011731804368) (lf 882780298318807048) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 8412490009117514285188) (lf 89620801880094) (lf 9002947960054632546364) (lf 8412490009117514285188)) (node (lf 4362592313) (lf 102264782405656) (lf 4362592313) (lf 4362592313)) (node (lf 15101305037) (lf 139650862661696) (lf 15101305037) (lf 15101305037)) (node (lf 70926889492541) (lf 738668406630367244) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 9740205152083657170948) (lf 3408159) (lf 8707601871202370748430) (lf 9740205152083657170948)) (node (lf 59927477723173) (lf 1080971125435793466) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443753096) (lf 8264979101420431556638) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 8855365002464456196160) (lf 15503777959) (lf 15503777959))) (node (node (lf 13959831688) (lf 3440975) (lf 7231970443788607258660) (lf 13959831688)) (node (lf 101717107957927) (lf 819742003264143390) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912858317001) (lf 9371954888128416448552) (lf 114912858317001) (lf 114912858317001)) (node (lf 1067481769849749676) (lf 140752454680588) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671579283) (lf 107212585435160) (lf 8707718980185845383210) (lf 10671579283)) (node (lf 11658900736126696767532) (lf 918844284810657864) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2023575) (lf 918839882200645678) (lf 2023575) (lf 2023575)) (node (lf 16443662549) (lf 8560027915313891016712) (lf 16443662549) (lf 16443662549))) (node (node (lf 1035927981061849222) (lf 819749701120606252) (lf 8781695118660283990078) (lf 1035927981061849222)) (node (lf 1153027620231151800) (lf 7527136356769936703512) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345441489) (lf 131955220676686) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304358887615) (lf 828752495148040204) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1204359) (lf 17249067201) (lf 855777391849848844) (lf 1204359)) (node (lf 101716168335497) (lf 123158389325870) (lf 9445795942803289505896) (lf 101716168335497)) (node (lf 125907840344261) (lf 9372026936926361485336) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 8265006136212335362102) (lf 1892547) (lf 1892547))) (node (node (lf 7379454317793767399556) (lf 3309867) (lf 8781505941087655018510) (lf 7379454317793767399556)) (node (lf 4228243471) (lf 109964250021960) (lf 4228243471) (lf 4228243471)) (node (lf 100344827939109294114947084) (lf 8855446048566051340318) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241481) (lf 9371954905720602493000) (lf 15638241481) (lf 15638241481))) (node (node (lf 14295408773) (lf 3473761) (lf 9003083054849314373668) (lf 14295408773)) (node (lf 35737953443865) (lf 94567664042028) (lf 35737953443865) (lf 35737953443865)) (node (lf 8855446076609906966728) (lf 139649520484396) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1974385) (lf 950363986388828202) (lf 1974385) (lf 1974385))) (node (node (lf 999903581552459926) (lf 13087473688) (lf 7674692312553558081592) (lf 999903581552459926)) (node (lf 34638576148511) (lf 6715326495137909162008) (lf 34638576148511) (lf 34638576148511)) (node (lf 761883) (lf 1144037459110920238) (lf 761883) (lf 761883)) (node (lf 17248985305) (lf 7010591485112017682440) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 1098981670956531724) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 13825761358) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503843527) (lf 8264916051025648255006) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 8855301948771138011194) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887797121270128132100) (lf 3277113) (lf 8707709960891962720276) (lf 9887797121270128132100)) (node (lf 7583834153) (lf 123156242071648) (lf 7583834153) (lf 7583834153)) (node (lf 100949364644900102929465414) (lf 109962437656616) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726091) (lf 1008919574550937678) (lf 15906726091) (lf 15906726091))) (node (node (lf 1253401) (lf 3309933) (lf 8707709970787567370278) (lf 1253401)) (node (lf 34638710399027) (lf 131951059927086) (lf 34638710399027) (lf 34638710399027)) (node (lf 102762974726248130400632852) (lf 7600977387255553949740) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363565) (lf 1153044112770859068) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1400995) (lf 10940039198) (lf 8707718990081450033212) (lf 1400995)) (node (lf 140200551866551) (lf 6862963498122637312024) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056395) (lf 116560715481146) (lf 2056395) (lf 2056395)) (node (lf 8523849851) (lf 8707718961494147710984) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13355786375) (lf 3178773) (lf 1071986461069115404) (lf 13355786375)) (node (lf 24741897609229) (lf 918841538581725238) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 116558836432926) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 7600959383852160712768) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124955787) (lf 3342661) (lf 6936741473815424745508) (lf 113810124955787)) (node (lf 1089971177395601554) (lf 837753103238774808) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8781650092016033906830) (lf 7822284270745919422504) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623630434348) (lf 950349690455752712) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 7969822186296669536392) (lf 3441021) (lf 9445804913718660546598) (lf 7969822186296669536392)) (node (lf 7010609527555859234970) (lf 900822189719748666) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777875) (lf 14227767342) (lf 1777875) (lf 1777875)) (node (lf 16846332147) (lf 6051171642093026263048) (lf 16846332147) (lf 16846332147))) (node (node (lf 30239724216359) (lf 13087604776) (lf 9003056046445689634876) (lf 30239724216359)) (node (lf 4362575929) (lf 113259898847256) (lf 4362575929) (lf 4362575929)) (node (lf 1810637) (lf 123158724870216) (lf 1810637) (lf 1810637)) (node (lf 114852675792889672658288700) (lf 936826793187459084) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 92919001325703) (lf 3211553) (lf 7010510423617259749390) (lf 92919001325703)) (node (lf 130303739125925) (lf 918841539252813888) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181295691) (lf 7527136360068471586846) (lf 7181295691) (lf 7181295691)) (node (lf 62129454227529) (lf 8855392024062220468288) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403094675) (lf 3391829) (lf 8781496945983028166692) (lf 10403094675)) (node (lf 105015777091735) (lf 918821195066474526) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085573321) (lf 11543101484) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826572574767) (lf 950352989795991572) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12550627467) (lf 13087408174) (lf 8707746001783609655338) (lf 12550627467)) (node (lf 12953559227) (lf 109960827469896) (lf 12953559227) (lf 12953559227)) (node (lf 5973385289) (lf 1080969471201902638) (lf 5973385289) (lf 5973385289)) (node (lf 8523800691) (lf 6272640657369000624136) (lf 8523800691) (lf 8523800691))) (node (node (lf 22542605918217) (lf 918828892922937388) (lf 9445804926912800079934) (lf 22542605918217)) (node (lf 140750441906360) (lf 8855301930079440338968) (lf 140750441906360) (lf 140750441906360)) (node (lf 1153045214564942032) (lf 131955623329876) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445881521099197104318) (lf 936838887815544844) (lf 9445881521099197104318) (lf 9445881521099197104318)))))) (node (node (node (node (node (lf 155653) (lf 70927023841377) (lf 1153011673150554124) (lf 155653)) (node (lf 57727112241161) (lf 1080958479508570156) (lf 8781713136357328388164) (lf 57727112241161)) (node (lf 1630403) (lf 7822320290746845429784) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 139653010145376) (lf 876647) (lf 876647))) (node (node (lf 110510650499205) (lf 3260709) (lf 6936777490517815869454) (lf 110510650499205)) (node (lf 129753983303844) (lf 1080971125838446656) (lf 129753983303844) (lf 129753983303844)) (node (lf 13893197963) (lf 864777998195752990) (lf 13893197963) (lf 13893197963)) (node (lf 13282128667113555558440) (lf 9371954901322555981888) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1220629) (lf 3359063) (lf 8707718976887310499876) (lf 1220629)) (node (lf 105015642742935) (lf 92368640786472) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178595473) (lf 1080958476085477420) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735783) (lf 1044951123033391140) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 120958896783508) (lf 107215269789760) (lf 8781713122063677227050) (lf 120958896783508)) (node (lf 35738356244535) (lf 1008919575893114958) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272277) (lf 1008918473160097838) (lf 15101272277) (lf 15101272277)) (node (lf 2023655) (lf 8560036922513145774088) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597579) (lf 17248952513) (lf 846777889042399244) (lf 1597579)) (node (lf 128104447385737) (lf 12215148598) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412634141899923931268) (lf 7084306415907579953182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 900819989354315830) (lf 1990851) (lf 1990851))) (node (node (lf 2885804043) (lf 3309873) (lf 9445669792535699652622) (lf 2885804043)) (node (lf 61026049810447) (lf 1080976073842098252) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960662733) (lf 1144001175227432990) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789159081) (lf 8855365009061525962828) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3691241495) (lf 3309923) (lf 7010564480006927826982) (lf 3691241495)) (node (lf 106115288719513) (lf 918828891647868972) (lf 106115288719513) (lf 106115288719513)) (node (lf 8855446076609772716176) (lf 7379535393577343860780) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8657969263) (lf 1071972721200316458) (lf 8657969263) (lf 8657969263))) (node (node (lf 6509813785) (lf 918841536568459288) (lf 8707718987882426777656) (lf 6509813785)) (node (lf 34638307647519) (lf 711652312329994264) (lf 34638307647519) (lf 34638307647519)) (node (lf 104576584825608356753915930) (lf 109963377180726) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17248887001) (lf 7010609499510527197192) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 11074183301) (lf 3227913) (lf 1071961172301299724) (lf 11074183301)) (node (lf 837764100167843978) (lf 15033720928) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729796874309) (lf 837756396002197534) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 8265042167208377647162) (lf 16443580645) (lf 16443580645))) (node (node (lf 43433863667727) (lf 3178813) (lf 6789149506826970382372) (lf 43433863667727)) (node (lf 1369155863667114024) (lf 131954482577520) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 131405666967755) (lf 11275305000) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250155) (lf 8855446078252865290324) (lf 16846250155) (lf 16846250155))) (node (node (lf 3825410057) (lf 3482023) (lf 8560145025396877279270) (lf 3825410057)) (node (lf 94905178124558541550600218) (lf 12886081600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003002018649834406036) (lf 8855364991469339918380) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419347177) (lf 1062977069569114216) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88255274378863047984037892) (lf 864780749256523806) (lf 8707746011679214305340) (lf 88255274378863047984037892)) (node (lf 9371810785588751548574) (lf 8855211858086892765208) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510321749) (lf 109964048269376) (lf 6510321749) (lf 6510321749)) (node (lf 17114816699) (lf 8707800026287440527368) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13356032135) (lf 3375385) (lf 6936642382528994508814) (lf 13356032135)) (node (lf 4094009381) (lf 107214598537270) (lf 4094009381) (lf 4094009381)) (node (lf 119311039013001) (lf 6863008537417445982238) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577798375) (lf 9371846814931498893376) (lf 16577798375) (lf 16577798375))) (node (node (lf 927828394321764486) (lf 3490121) (lf 7010591500505180471332) (lf 927828394321764486)) (node (lf 31339772796967) (lf 1080947483117223960) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750412361) (lf 7822320299542938452008) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823917) (lf 1004417075240370184) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3959676955) (lf 3408255) (lf 7231970447087142141994) (lf 3959676955)) (node (lf 9224227823600260169882) (lf 900825488254632000) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728711) (lf 864791188308672558) (lf 1728711) (lf 1728711)) (node (lf 2007157) (lf 6272559592575707807752) (lf 2007157) (lf 2007157))) (node (node (lf 88859811120682653817520134) (lf 92369916493864) (lf 9445804925813288452156) (lf 88859811120682653817520134)) (node (lf 8657575993) (lf 139648178307096) (lf 8657575993) (lf 8657575993)) (node (lf 1843423) (lf 116561923440716) (lf 1843423) (lf 1843423)) (node (lf 115457138711704186634747998) (lf 846758097832804364) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023611969) (lf 936839987327189004) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 1597486) (lf 9445777915210640457808) (lf 57727112224777)) (node (lf 55531042054213) (lf 8265060162915189489688) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892581) (lf 7084387493895012302902) (lf 1892581) (lf 1892581))) (node (node (lf 110512261177481) (lf 3211559) (lf 7231970431693979353102) (lf 110512261177481)) (node (lf 3154468903) (lf 1144021520621748288) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921925) (lf 900806795214782494) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789404841) (lf 7600977402648716738632) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1243039678253408260) (lf 3359067) (lf 8781532974780047196196) (lf 1243039678253408260)) (node (lf 9076626847213796245654) (lf 900812294115098664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132506252353741) (lf 109962706092076) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452495) (lf 1153044111160246308) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1302559) (lf 13087408252) (lf 7674692309255023198258) (lf 1302559)) (node (lf 35738356211759) (lf 1144037460319125600) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101272265) (lf 113258019799086) (lf 15101272265) (lf 15101272265)) (node (lf 17114783975) (lf 6936741458422261956616) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 872488965) (lf 3187075) (lf 1153022668266995724) (lf 872488965)) (node (lf 1044928033423917192) (lf 12886237248) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302198343) (lf 774706000413687838) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 8265096208204882935862) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3408183) (lf 6789167512429386874900) (lf 13624270987)) (node (lf 7583686701) (lf 113262784905294) (lf 7583686701) (lf 7583686701)) (node (lf 1062963875027697860) (lf 837761893560336424) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449976939) (lf 1080976069077368908) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282175639) (lf 3260777) (lf 8560118003799113007142) (lf 12282175639)) (node (lf 12416639129) (lf 1144008873016803372) (lf 12416639129) (lf 12416639129)) (node (lf 1728707) (lf 9371783753541599313964) (lf 1728707) (lf 1728707)) (node (lf 8657969261) (lf 1071972722139840568) (lf 8657969261) (lf 8657969261))) (node (node (lf 158336117375006) (lf 1080971123154092056) (lf 8781587028970692018232) (lf 158336117375006)) (node (lf 106115691405495) (lf 7527028270378879615000) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056413) (lf 131953610063926) (lf 2056413) (lf 2056413)) (node (lf 1153056760913527000) (lf 8707709954294892953608) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 1105927) (lf 3195149) (lf 1098986069003108364) (lf 1105927)) (node (lf 1053944578863022218) (lf 16107724912) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135754527527676485877828) (lf 1144001175226794014) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 927843786141843514) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961593105864873598986) (lf 3350935) (lf 7674593222366639472676) (lf 9961593105864873598986)) (node (lf 11289920815357227327522) (lf 139651063988348) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 113813078204559) (lf 8264961092519480180776) (lf 113813078204559) (lf 113813078204559)) (node (lf 68726792478797) (lf 9372026969911710318676) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 101715094462601) (lf 3252619) (lf 9445588740936546369574) (lf 101715094462601)) (node (lf 103916399648939) (lf 14228258900) (lf 103916399648939) (lf 103916399648939)) (node (lf 729159) (lf 9372026947921477763116) (lf 729159) (lf 729159)) (node (lf 1153054011731837160) (lf 1153052361456877678) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 125905692598437) (lf 954870333990141982) (lf 8560226102284798001212) (lf 125905692598437)) (node (lf 1581121) (lf 1008889885857529880) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 123158187999296) (lf 8389369941) (lf 8389369941)) (node (lf 70926889607229) (lf 8707908112678497615880) (lf 70926889607229) (lf 70926889607229)))) (node (node (node (lf 9740061028098481635332) (lf 3490073) (lf 7010501416418004992014) (lf 9740061028098481635332)) (node (lf 7315365933) (lf 918841538850160698) (lf 7315365933) (lf 7315365933)) (node (lf 8560226109437932765320) (lf 9371765731446508404766) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 9371864829330008408128) (lf 16040911047) (lf 16040911047))) (node (node (lf 114358941237384) (lf 3457357) (lf 8781478931584518651940) (lf 114358941237384)) (node (lf 93696104730989123407855654) (lf 774706006990356510) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62127843418185) (lf 8265096200508301541416) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080994218402152620) (lf 116009885581324) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1269907) (lf 3539327) (lf 8781496949281563050026) (lf 1269907)) (node (lf 68723570860077) (lf 1080969473349779520) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826967) (lf 1008908577555300398) (lf 1826967) (lf 1826967)) (node (lf 1675403390463279188) (lf 6936714436824497684488) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1035927981128999074) (lf 107213926809644) (lf 8781532989073698357310) (lf 1035927981128999074)) (node (lf 141300197744825) (lf 8264979098121896673304) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 139651667968076) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 747687700647411724) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335429) (lf 70926084087873) (lf 801734195516096524) (lf 1335429)) (node (lf 101716168335525) (lf 109964249595950) (lf 9445804936808404729936) (lf 101716168335525)) (node (lf 97926681115941660810297348) (lf 8855446045267516456984) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 7527136373262611120182) (lf 1876131) (lf 1876131))) (node (node (lf 7379454313395251101828) (lf 3162411) (lf 8781496933888400261134) (lf 7379454313395251101828)) (node (lf 4228243495) (lf 954873085252239432) (lf 4228243495) (lf 4228243495)) (node (lf 59928820162573) (lf 927828392979054622) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145189) (lf 8855365006862502707272) (lf 16175145189) (lf 16175145189))) (node (node (lf 10268876933) (lf 3375457) (lf 9445669804630327558180) (lf 10268876933)) (node (lf 35737953558569) (lf 1080956279210246184) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709085524113) (lf 123156845821996) (lf 123709085524113) (lf 123709085524113)) (node (lf 1144046262788374734) (lf 950357389318963242) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 105014032031887) (lf 878296495538143256) (lf 9445804920315730313266) (lf 105014032031887)) (node (lf 69823350956079) (lf 6346391613663047041048) (lf 69823350956079) (lf 69823350956079)) (node (lf 14564270233) (lf 1144030862041055278) (lf 14564270233) (lf 14564270233)) (node (lf 17249001705) (lf 8781415865796572561416) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 1044938474622779404) (lf 2483134469)) (node (lf 32438747504683) (lf 13423370312) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893181639) (lf 7379472335485979164702) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 7527136375461634375738) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217674763) (lf 3178809) (lf 8707691946493453205524) (lf 42334217674763)) (node (lf 4362444841) (lf 1144030866671910996) (lf 4362444841) (lf 4362444841)) (node (lf 1695823) (lf 100066832859176) (lf 1695823) (lf 1695823)) (node (lf 7181262891) (lf 8855392031758801862734) (lf 7181262891) (lf 7181262891))) (node (node (lf 12282224791) (lf 3195245) (lf 7231970444888118886438) (lf 12282224791)) (node (lf 12416524441) (lf 105562780467246) (lf 12416524441) (lf 12416524441)) (node (lf 64327135043605) (lf 8265042159511796252716) (lf 64327135043605) (lf 64327135043605)) (node (lf 8657969233) (lf 1062972120223285308) (lf 8657969233) (lf 8657969233))) (node (node (lf 417827) (lf 774708756708950046) (lf 9445804923614265196600) (lf 417827)) (node (lf 140200686117047) (lf 774702701878804504) (lf 140200686117047) (lf 140200686117047)) (node (lf 1728715) (lf 109963645616186) (lf 1728715) (lf 1728715)) (node (lf 1153056760108089528) (lf 7231979435594699227144) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 9597689991) (lf 3326221) (lf 1098992666072973324) (lf 9597689991)) (node (lf 3020251149) (lf 17047249022) (lf 3020251149) (lf 3020251149)) (node (lf 110514274869385) (lf 109961766567966) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 1080966173472718906) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365063) (lf 3227973) (lf 9445480653445977653284) (lf 87420906365063)) (node (lf 133603213631667) (lf 83572547764248) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191291231262545068174) (lf 7379562412976084877352) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792233005) (lf 1144037459111149664) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 828746454143238280) (lf 3375485) (lf 8781695105466144456742) (lf 828746454143238280)) (node (lf 105015911211163) (lf 17046831230) (lf 105015911211163) (lf 105015911211163)) (node (lf 581655) (lf 13422362670) (lf 581655) (lf 581655)) (node (lf 1153054011597586640) (lf 936823494652559368) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1026913085091496068) (lf 107212987924510) (lf 9445669817824467091516) (lf 1026913085091496068)) (node (lf 532543) (lf 105563317338136) (lf 532543) (lf 532543)) (node (lf 1843421) (lf 112163608428616) (lf 1843421) (lf 1843421)) (node (lf 68727329366077) (lf 846754799297871884) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 84122371432583) (lf 3473695) (lf 8781388847497343172622) (lf 84122371432583)) (node (lf 59926403915789) (lf 107214866972730) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 837756400431480862) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 927847084676726848) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 3457359) (lf 7674692301558441803812) (lf 1204243)) (node (lf 101717107957911) (lf 837756401773658142) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085573325) (lf 1080956277868068904) (lf 123709085573325) (lf 123709085573325)) (node (lf 1080994217999302828) (lf 950352989393338382) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10671579275) (lf 107212988088350) (lf 8781505956480817807402) (lf 10671579275)) (node (lf 1423205656064114732) (lf 927851484065415240) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 9076798002143725928598) (lf 927847081589604398) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443547861) (lf 8707601867903835865096) (lf 16443547861) (lf 16443547861))) (node (node (lf 1384489) (lf 878301994438541356) (lf 9445777905315035807806) (lf 1384489)) (node (lf 1153027620231151800) (lf 7600923333064909127704) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9445746397716005191888) (lf 13825441870) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 140204578824383) (lf 846766893925957644) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1335431) (lf 141304358904033) (lf 936842186350477324) (lf 1335431)) (node (lf 128105521160359) (lf 131954482479150) (lf 9445804950002544263272) (lf 128105521160359)) (node (lf 117111478853765) (lf 1143997876692549656) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 8855301946572114755638) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 3326251) (lf 7674728318260832927758) (lf 1138699)) (node (lf 7449600047) (lf 1144024267454660680) (lf 7449600047) (lf 7449600047)) (node (lf 130306155323595) (lf 1008893186271871006) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638241449) (lf 1080973870054113352) (lf 15638241449) (lf 15638241449))) (node (node (lf 954846693886673028) (lf 3490145) (lf 9445804912619148918820) (lf 954846693886673028)) (node (lf 11511056563710617518104) (lf 11543904300) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8265082710607389065360) (lf 6863008545114027376684) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856946281) (lf 950367284923760682) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 999903581552459918) (lf 878301993096364056) (lf 8560136028093227171896) (lf 999903581552459918)) (node (lf 69823216705591) (lf 7379409281792660979736) (lf 69823216705591) (lf 69823216705591)) (node (lf 680011) (lf 131949717749806) (lf 680011) (lf 680011)) (node (lf 17248985273) (lf 7674674271766769500168) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 1153024867290284044) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 13826023502) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893165191) (lf 8855211861385427648542) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 864793391358541882) (lf 7852564549) (lf 7852564549))) (node (node (lf 1207006484530044938) (lf 3359035) (lf 8781496937186935144468) (lf 1207006484530044938)) (node (lf 1369129474180087848) (lf 123158389555296) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 100948774286038799349235726) (lf 112161460944936) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726059) (lf 9371954909019137376334) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677910025) (lf 3342701) (lf 8781496947082539794470) (lf 1677910025)) (node (lf 34638710399019) (lf 9664692270) (lf 34638710399019) (lf 34638710399019)) (node (lf 119311307415701) (lf 8265060173910305767468) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107217) (lf 1071979319612260414) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1466531) (lf 13087522846) (lf 8781505966376422457404) (lf 1466531)) (node (lf 140200551866527) (lf 7379472332187444281368) (lf 140200551866527) (lf 140200551866527)) (node (lf 1663131) (lf 123157785346106) (lf 1663131) (lf 1663131)) (node (lf 8389615675) (lf 8781505937789120135176) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10134610055) (lf 3195157) (lf 1099008059235991564) (lf 10134610055)) (node (lf 59926403964965) (lf 954870335600754742) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 123155906297886) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 7822320312737077985344) (lf 7449927719) (lf 7449927719))) (node (node (lf 113810124955783) (lf 3375433) (lf 7010528450110397169700) (lf 113810124955783)) (node (lf 1089973376418857106) (lf 864774701003046936) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1712209) (lf 8265006128515753967656) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623227781164) (lf 1004392885984198664) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 972878684850667656) (lf 3506557) (lf 9445534699940041080874) (lf 972878684850667656)) (node (lf 9224227824150620029098) (lf 918836588229263418) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827033) (lf 15033172014) (lf 1827033) (lf 1827033)) (node (lf 16443662515) (lf 6272532570977943535624) (lf 16443662515) (lf 16443662515))) (node (node (lf 30239724199943) (lf 878304193193394216) (lf 9445777904215524180028) (lf 30239724199943)) (node (lf 532541) (lf 116558433779736) (lf 532541) (lf 532541)) (node (lf 794719) (lf 131954818023496) (lf 794719) (lf 794719)) (node (lf 114852675792889672121417788) (lf 1062927584632881164) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 110511187370119) (lf 3244321) (lf 9445480641351349747726) (lf 110511187370119)) (node (lf 130304812884139) (lf 954870336271843392) (lf 130304812884139) (lf 130304812884139)) (node (lf 99740291179273090748661770) (lf 7600923336363444011038) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129453998121) (lf 954868682440998976) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013707411) (lf 3424597) (lf 9002857874867945439268) (lf 12013707411)) (node (lf 135802505339063) (lf 1008893187614048286) (lf 135802505339063) (lf 135802505339063)) (node (lf 132505178595529) (lf 819749693805674540) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856700463) (lf 950352990869733412) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12684845205) (lf 1335440) (lf 9445615764733333897258) (lf 12684845205)) (node (lf 12685107373) (lf 1144024266179592264) (lf 12685107373) (lf 12685107373)) (node (lf 5973385241) (lf 105561438289966) (lf 5973385241) (lf 5973385241)) (node (lf 8523800679) (lf 6789149491433807593480) (lf 8523800679) (lf 8523800679))) (node (node (lf 57727112241189) (lf 918841537910636588) (lf 8707800059272789360708) (lf 57727112241189)) (node (lf 1597507) (lf 864774699660869656) (lf 1597507) (lf 1597507)) (node (lf 1153045214564909264) (lf 14228095060) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 9445881518900173848766) (lf 1044925280483049484) (lf 9445881518900173848766) (lf 9445881518900173848766)))))) (node (node (node (node (node (lf 90119) (lf 70927023841345) (lf 846767993437601804) (lf 90119)) (node (lf 3825541157) (lf 1080971124496269356) (lf 9445795923012080205892) (lf 3825541157)) (node (lf 1663171) (lf 8265042148516679974936) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 16107143280) (lf 942183) (lf 942183))) (node (node (lf 92919001325701) (lf 3309861) (lf 7010564466812788293646) (lf 92919001325701)) (node (lf 129754989961386) (lf 105564056027200) (lf 129754989961386) (lf 129754989961386)) (node (lf 15772246155) (lf 9371810767442782191646) (lf 15772246155) (lf 15772246155)) (node (lf 13282160193960348811304) (lf 1080969472007602240) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 46730922074117) (lf 3424599) (lf 8781505953182282924068) (lf 46730922074117)) (node (lf 7010591510958326464662) (lf 11275468840) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085556937) (lf 100067101294636) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192058063) (lf 1044957720103157796) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14765490330) (lf 112163273441356) (lf 9445795908718429044778) (lf 14765490330)) (node (lf 35738356244527) (lf 116557897236564) (lf 35738356244527) (lf 35738356244527)) (node (lf 14564368585) (lf 112158508154926) (lf 14564368585) (lf 14564368585)) (node (lf 2023607) (lf 8781397851398063046664) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1597587) (lf 17248821441) (lf 855785088431357964) (lf 1597587)) (node (lf 128105521160329) (lf 13087719478) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670170696942895236) (lf 8264898036627138740254) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 8265060179407863906358) (lf 1990819) (lf 1990819))) (node (node (lf 5033287691) (lf 3326257) (lf 8781713106670514438158) (lf 5033287691)) (node (lf 61026049777679) (lf 112163273277516) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 94569274638376) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638012073) (lf 8855446073854818779212) (lf 15638012073) (lf 15638012073))) (node (node (lf 10268893331) (lf 3178857) (lf 6936804525309719674918) (lf 10268893331)) (node (lf 12953526455) (lf 927836090902626348) (lf 12953526455) (lf 12953526455)) (node (lf 1728595) (lf 7527109346167288709164) (lf 1728595) (lf 1728595)) (node (lf 7584211025) (lf 1098994318964588586) (lf 7584211025) (lf 7584211025))) (node (node (lf 6510092319) (lf 927848735823216664) (lf 8781505964177399201848) (lf 6510092319)) (node (lf 69823216672815) (lf 9371657641756916432920) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827037) (lf 112162400469046) (lf 1827037) (lf 1827037)) (node (lf 17248886969) (lf 7231970428395444469768) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 13221666949) (lf 3293449) (lf 1153025966801928204) (lf 13221666949)) (node (lf 1053944578930204834) (lf 15033172035) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535120437257) (lf 864777994169073694) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 900822188377571386) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961448981879698046982) (lf 3195197) (lf 6936723459416915230756) (lf 9961448981879698046982)) (node (lf 1466419) (lf 1144046257687216240) (lf 1466419) (lf 1466419)) (node (lf 114912858300559) (lf 139649252048936) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772246187) (lf 1008922873085821012) (lf 15772246187) (lf 15772246187))) (node (node (lf 84628054252196339615170568) (lf 3228021) (lf 8707718977986822127654) (lf 84628054252196339615170568)) (node (lf 105016045559987) (lf 13422952520) (lf 105016045559987) (lf 105016045559987)) (node (lf 9002984002601856041108) (lf 8855446056262632734764) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856721) (lf 1153049062921994344) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10773348921001831055364) (lf 878307491057238046) (lf 8781532987974186729532) (lf 10773348921001831055364)) (node (lf 1144019871287689374) (lf 774702707113295896) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6510321741) (lf 112163071557696) (lf 6510321741) (lf 6510321741)) (node (lf 16846315707) (lf 8781587002582412951560) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7305658333200028598407) (lf 3408153) (lf 7674512145478718750734) (lf 7305658333200028598407)) (node (lf 3020201997) (lf 1144021519950659638) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035209) (lf 7084369466302363254814) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 8265060184905422045248) (lf 15638257863) (lf 15638257863))) (node (node (lf 927828394254614662) (lf 3244363) (lf 7674674287159932289060) (lf 927828394254614662)) (node (lf 34638441930791) (lf 83572548403224) (lf 34638441930791) (lf 34638441930791)) (node (lf 62127843434569) (lf 8265042157312772997160) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057627309) (lf 1044951121154342920) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3959644179) (lf 3441023) (lf 7674692304856976687146) (lf 3959644179)) (node (lf 1548349) (lf 918839886764146752) (lf 1548349) (lf 1548349)) (node (lf 2023635) (lf 1008906378532012078) (lf 2023635) (lf 2023635)) (node (lf 68727329415253) (lf 7674512142180183867400) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 100616656707719) (lf 107213659013160) (lf 9445831947411052724284) (lf 100616656707719)) (node (lf 1056833) (lf 8264961083723387158552) (lf 1056833) (lf 1056833)) (node (lf 1827023) (lf 123158993305676) (lf 1827023) (lf 1827023)) (node (lf 115457138711704186634616894) (lf 1062930883167813644) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1106053) (lf 70926889525345) (lf 1062940778772611084) (lf 1106053)) (node (lf 3825541129) (lf 107214597963822) (lf 8781713142954398154832) (lf 3825541129)) (node (lf 46734143692805) (lf 918817895189413912) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925349) (lf 8264979114614571089974) (lf 1925349) (lf 1925349))) (node (node (lf 110512261243017) (lf 3227943) (lf 7674692289463813898254) (lf 110512261243017)) (node (lf 4228243499) (lf 918844288233209928) (lf 4228243499) (lf 4228243499)) (node (lf 42336231399437) (lf 9371846796239801221150) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257865) (lf 8265060189303468556360) (lf 15638257865) (lf 15638257865))) (node (node (lf 10268876947) (lf 3391835) (lf 9445615761434799013924) (lf 10268876947)) (node (lf 9076653869361651826838) (lf 918826692624613416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709085556881) (lf 112161729380396) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372026984762366017742) (lf 950352991003951142) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080563215) (lf 139651064135806) (lf 8707709977384637136946) (lf 2080563215)) (node (lf 35738356211743) (lf 131951060025456) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843417) (lf 1008922871206674478) (lf 1843417) (lf 1843417)) (node (lf 17114783927) (lf 7010528434717234380808) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 855787287454646284) (lf 1409359877)) (node (lf 1044936279962468488) (lf 12885450816) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6912811079) (lf 94568603549726) (lf 6912811079) (lf 6912811079)) (node (lf 7315726437) (lf 1008906380411404342) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476885643) (lf 3424567) (lf 7010528441314304147476) (lf 11476885643)) (node (lf 4362461225) (lf 1008922877850550356) (lf 4362461225) (lf 4362461225)) (node (lf 1062970472298815690) (lf 1008898681950552104) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7315742795) (lf 9372026965513663807564) (lf 7315742795) (lf 7315742795))) (node (node (lf 10671546515) (lf 3309929) (lf 8781478932684030279718) (lf 10671546515)) (node (lf 106115288604825) (lf 1179694) (lf 106115288604825) (lf 106115288604825)) (node (lf 1990867) (lf 7527172396562072010796) (lf 1990867) (lf 1990867)) (node (lf 7584194641) (lf 1004407183125233724) (lf 7584194641) (lf 7584194641))) (node (node (lf 303139) (lf 107212585271320) (lf 9445669815625443835960) (lf 303139)) (node (lf 106115691405471) (lf 8264898033328603856920) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810587) (lf 12214829110) (lf 1810587) (lf 1810587)) (node (lf 1153056760913526968) (lf 8781496930589865377800) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1006706695) (lf 3244301) (lf 1153029265336860684) (lf 1006706695)) (node (lf 1417261) (lf 1335420) (lf 1417261) (lf 1417261)) (node (lf 99135164195684672269221896) (lf 100066161770526) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 9371873833230728282170) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961593105864873598982) (lf 3547567) (lf 8560036937906308562980) (lf 9961593105864873598982)) (node (lf 11289920813158002606098) (lf 711652313672171544) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 131405532717199) (lf 9371765736944066543656) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930637) (lf 1144030862041382996) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 101715094446217) (lf 3449251) (lf 7674728331454972461094) (lf 101715094446217)) (node (lf 103916399583387) (lf 15033565280) (lf 103916399583387) (lf 103916399583387)) (node (lf 974937) (lf 12214255662) (lf 974937) (lf 974937)) (node (lf 1085498367919587536) (lf 738665108095467528) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 774711505958748292) (lf 1008913529518686238) (lf 8707800054874742849596) (lf 774711505958748292)) (node (lf 4362592317) (lf 83571205586968) (lf 4362592317) (lf 4362592317)) (node (lf 8389369933) (lf 131954281152576) (lf 8389369933) (lf 8389369933)) (node (lf 70926889558125) (lf 8781695088973470040072) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 9740205152082650513412) (lf 3522841) (lf 7231862345302922264590) (lf 9740205152082650513412)) (node (lf 7315234829) (lf 954870335869190202) (lf 7315234829) (lf 7315234829)) (node (lf 8560262138234951729288) (lf 7084387480700872769566) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911015) (lf 7822347334334842257472) (lf 16040911015) (lf 16040911015))) (node (node (lf 13959831694) (lf 3359055) (lf 9445561718239270469668) (lf 13959831694)) (node (lf 93696104730989123407757334) (lf 86871082647582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62128917192781) (lf 8855446054063609479208) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 122606955347980) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269899) (lf 123158389325859) (lf 9445579735936314867754) (lf 1269899)) (node (lf 68723839311917) (lf 105562780958784) (lf 68723839311917) (lf 68723839311917)) (node (lf 2023623) (lf 1144016568389681198) (lf 2023623) (lf 2023623)) (node (lf 13724936101522781798484) (lf 7231862342004387381256) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1035920284480454790) (lf 11544059948) (lf 8560226103384309628990) (lf 1035920284480454790)) (node (lf 141300197728441) (lf 837753101896597528) (lf 141300197728441) (lf 141300197728441)) (node (lf 8657838161) (lf 116562057658446) (lf 8657838161) (lf 8657838161)) (node (lf 141304358985967) (lf 765702099425329164) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1597573) (lf 17249067249) (lf 828755793682972684) (lf 1597573)) (node (lf 92919941079177) (lf 112163272884270) (lf 9445831958406169002064) (lf 92919941079177)) (node (lf 97926681115943859833552900) (lf 1008889887736987672) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 7600923349557583544374) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793297612932) (lf 3195179) (lf 9002857862773317533710) (lf 7379454317793297612932)) (node (lf 3154436111) (lf 1008916280780783688) (lf 3154436111) (lf 3154436111)) (node (lf 59928551661581) (lf 8265096195010743402526) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789388489) (lf 8855446071655795523656) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14295441557) (lf 3408225) (lf 8781695104366632828964) (lf 14295441557)) (node (lf 35737953558553) (lf 92368641425448) (lf 35737953558553) (lf 35737953558553)) (node (lf 132505178546321) (lf 131952938975276) (lf 132505178546321) (lf 132505178546321)) (node (lf 1144046262788341966) (lf 950360687853895722) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 105014031999119) (lf 107212584632344) (lf 7010609525898806263864) (lf 105014031999119)) (node (lf 69823350956063) (lf 711652307095502872) (lf 69823350956063) (lf 69823350956063)) (node (lf 1777817) (lf 1080987063388209198) (lf 1777817) (lf 1777817)) (node (lf 17249001657) (lf 7674647250169005228040) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 4630618117) (lf 3293443) (lf 1062952873400696844) (lf 4630618117)) (node (lf 58827831894059) (lf 13691543628) (lf 58827831894059) (lf 58827831894059)) (node (lf 15503794375) (lf 7527046288075924013086) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 7600923351756606799930) (lf 7852630117) (lf 7852630117))) (node (node (lf 1206988890263601156) (lf 3211577) (lf 7231970434992514236436) (lf 1206988890263601156)) (node (lf 7583670313) (lf 1080987066810892384) (lf 7583670313) (lf 7583670313)) (node (lf 44535523106831) (lf 102265856147496) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040960235) (lf 9371900865823608832078) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282159239) (lf 3244397) (lf 7674692302657953431590) (lf 12282159239)) (node (lf 864792845495894168) (lf 112159850332206) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 102762974726248130400632900) (lf 8855337969871575646252) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111225898279995991999184976) (lf 1153024867290472508) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1351843) (lf 878296495940796446) (lf 7231979464182001549372) (lf 1351843)) (node (lf 140200686117023) (lf 94568200896536) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056403) (lf 112162668904506) (lf 2056403) (lf 2056403)) (node (lf 1153055660596461752) (lf 7674701293364533772296) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 10134560903) (lf 3162383) (lf 1153035862406725644) (lf 10134560903)) (node (lf 7315234859) (lf 878304194132918326) (lf 7315234859) (lf 7315234859)) (node (lf 128107132035271) (lf 112160789856286) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 9372026955618059157562) (lf 1892455) (lf 1892455))) (node (node (lf 113809185431687) (lf 3260741) (lf 6567806592340562624548) (lf 113809185431687)) (node (lf 837769598262853778) (lf 10201727000) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8781650092566125297806) (lf 7527136365566029725736) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824881924623630630956) (lf 1144046255204171888) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 972861642219094152) (lf 3391869) (lf 8781713119864653971494) (lf 972861642219094152)) (node (lf 138001528610987) (lf 864791193677463606) (lf 138001528610987) (lf 138001528610987)) (node (lf 974871) (lf 13690830894) (lf 974871) (lf 974871)) (node (lf 1990771) (lf 1062924286097981448) (lf 1990771) (lf 1990771))) (node (node (lf 1026915284114751620) (lf 1144021518340046878) (lf 8707908141265799938108) (lf 1026915284114751620)) (node (lf 8657575999) (lf 109961363914776) (lf 8657575999) (lf 8657575999)) (node (lf 14832804045) (lf 113263120072776) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792889672658419804) (lf 855761998686830604) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 92918464454791) (lf 3490079) (lf 9445471634152094990350) (lf 92918464454791)) (node (lf 59927477723149) (lf 1144021520219095098) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302231115) (lf 9371783745845017919518) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 9371873836529263165504) (lf 1908841) (lf 1908841))) (node (node (lf 3422724115) (lf 3490127) (lf 8560136017098110894116) (lf 3422724115)) (node (lf 135802102669491) (lf 864777999537930270) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178595533) (lf 9372026945722454507560) (lf 132505178595533) (lf 132505178595533)) (node (lf 1957999) (lf 1004407180038225934) (lf 1957999) (lf 1957999))) (node (node (lf 12550660251) (lf 92369916657704) (lf 9002866885365735079978) (lf 12550660251)) (node (lf 1423205656265465900) (lf 1008916277358231624) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1777753) (lf 954868679756480558) (lf 1777753) (lf 1777753)) (node (lf 134706416615636) (lf 8781388844198808289288) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 2751782949) (lf 900814494413422636) (lf 8781713133058793504830) (lf 2751782949)) (node (lf 140750441922748) (lf 7822284261949826400280) (lf 140750441922748) (lf 140750441922748)) (node (lf 1013431976714764496) (lf 139651802185806) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 9445881521099734106334) (lf 855774093314916364) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1597575) (lf 141304358904001) (lf 1062942977795899404) (lf 1597575)) (node (lf 128104447402121) (lf 10939760686) (lf 9445804952201567518828) (lf 128104447402121)) (node (lf 117111747289221) (lf 756691601904173086) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 864791192335286326) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3178801) (lf 8781532962685419290638) (lf 1006739467)) (node (lf 7449468943) (lf 1144024269602144328) (lf 7449468943) (lf 7449468943)) (node (lf 130305886871749) (lf 9371954882630858309662) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108474212521) (lf 9372026963314640552008) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1237015) (lf 3514795) (lf 6936741474914936373286) (lf 1237015)) (node (lf 1405158271937331240) (lf 819749699845537836) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 8855378520966094717072) (lf 7527091331768779194412) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856946257) (lf 950373881993625642) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 999903581552427150) (lf 878304192119652376) (lf 8707709980683172020280) (lf 999903581552427150)) (node (lf 34638576082975) (lf 7526983234382605828120) (lf 34638576082975) (lf 34638576082975)) (node (lf 1007699) (lf 139646433460270) (lf 1007699) (lf 1007699)) (node (lf 16443580633) (lf 8560117987306438590472) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 882809985133166604) (lf 10000343173)) (node (lf 102815948431499) (lf 14228414548) (lf 102815948431499) (lf 102815948431499)) (node (lf 8486430125394151096454) (lf 9371720695450234617886) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 9371810782835944980538) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887797121270128132100) (lf 3391803) (lf 8781505944386189901844) (lf 9887797121270128132100)) (node (lf 11216124835161132335144) (lf 1144037461594194016) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 100949364644900102929465358) (lf 113260972589096) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846282987) (lf 1080977168588996686) (lf 16846282987) (lf 16846282987))) (node (node (lf 1677893641) (lf 3285391) (lf 9002857875967457067046) (lf 1677893641)) (node (lf 33539064487979) (lf 139647641436206) (lf 33539064487979) (lf 33539064487979)) (node (lf 134704470204565) (lf 8855355984270085161004) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363561) (lf 1153037515835310142) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1351717) (lf 819744752982736926) (lf 9445588753031174275132) (lf 1351717)) (node (lf 140200551833759) (lf 7527046284777389129752) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056347) (lf 131953878499386) (lf 2056347) (lf 2056347)) (node (lf 8523833403) (lf 9445588724443871952904) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11208351879) (lf 3227925) (lf 1153051255569743884) (lf 11208351879)) (node (lf 33538124898317) (lf 1008913531129298998) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912455598217) (lf 131951999451166) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798631) (lf 8265042170506912530496) (lf 7986798631) (lf 7986798631))) (node (node (lf 711647915559436422) (lf 3408201) (lf 8707628904894762926116) (lf 711647915559436422)) (node (lf 8929061901273685835922) (lf 900803498022076440) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523156041) (lf 8855301938875533361192) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057873069) (lf 950352988990685192) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 972878684850651272) (lf 3539325) (lf 6936804527508742930474) (lf 972878684850651272)) (node (lf 9224227824150620029082) (lf 1008908580776837178) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777863) (lf 16107044910) (lf 1777863) (lf 1777863)) (node (lf 16577880243) (lf 6936615357632695353352) (lf 16577880243) (lf 16577880243))) (node (node (lf 88858040197222780681601030) (lf 918841537642201128) (lf 8781713131959281877052) (lf 88858040197222780681601030)) (node (lf 8657575997) (lf 123155503644696) (lf 8657575997) (lf 8657575997)) (node (lf 778319) (lf 13422788680) (lf 778319) (lf 778319)) (node (lf 114852565098911132447113276) (lf 1071934784021839884) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 110512261111943) (lf 3178789) (lf 6936741461720796839950) (lf 110512261111943)) (node (lf 130304812884133) (lf 1008911880586788928) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893214411) (lf 7822284265248361283614) (lf 13893214411) (lf 13893214411)) (node (lf 13282160193960349040712) (lf 9371900858127027437632) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013723795) (lf 3473749) (lf 9445579732637779984420) (lf 12013723795)) (node (lf 101717107859607) (lf 1080950781652107294) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912858284177) (lf 837764092583591980) (lf 114912858284177) (lf 114912858284177)) (node (lf 69826438324271) (lf 1004396186398179364) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14832607381) (lf 1597584) (lf 8707800044979138199594) (lf 14832607381)) (node (lf 12953559213) (lf 1008918476381487180) (lf 12953559213) (lf 12953559213)) (node (lf 6510288969) (lf 1144019866924613678) (lf 6510288969) (lf 6510288969)) (node (lf 8523800631) (lf 6936723444023752441864) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825541159) (lf 927836092177694764) (lf 8781587035567761784900) (lf 3825541159)) (node (lf 565315) (lf 9371810764144247308312) (lf 565315) (lf 565315)) (node (lf 843877) (lf 139652204838996) (lf 843877) (lf 843877)) (node (lf 9408965512754617893054) (lf 1062939679260966924) (lf 9408965512754617893054) (lf 9408965512754617893054)))))))
set_option maxRecDepth 524288 in
private def p40098 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20d442f88510216002c05b483f907e21ba3b7c76f021620e44a541d5836e19240ea48d5a4da3ea41ef8fc9036e0754324864f1f863f143ea88d50eaa33144128dd1055e358246ac3df1f9249b47d48fc50faa1cac703477187be3f243b8863d258a3f023b8d2dd24da3ea41ef8fc91dc61dc43e88fcb25da01240228fc11ece14d49778fc30e8a3b8c1ef8fc925da01147b380491f8214d49778fc324da3ea41ff802b002e1dc43e88fcb25ba193c1ec81b71dca4a440ff8f8325ca19a43548441082a235446b92d1106220d47cb88c912920c0c1b8876d1f6e1d5c19e862b0d7a3e42948c04500924a42977c04500920844948d29119814bb696e92eb8c9e4ba60db81d4a5cf23141b852e58cd207c403180650f4a1e542ba46ab814206cc46288cb105a20d444a8851047602fc35586b309163f1c39d86ea8ee34b7432781b70ee20752214c40308511dc69368fa907b20f7c7e48049008a3f047b3853506ee232441889470ee14b8e0328574a5bb4b1496e52df8fe61c4296ed26d1f520f641ef8fc91f8a1f5496e8f55036e3f0496f8f67008a0752970c93f12914b7e24b803707fe1f5431b853506ee105c93f88c8a5bb19247e1821119894b463ac88d7106a25243b6526d87be3f249628fc10c7a4b44324864f1f863f143958f55095a125c68782791f224a6c35881b30142125c93652d187be3f249628fc10c7a0ffc0db81d103aa09e413f802b008a3e4494d8f551f8a3d9c0d980a10d62125c29a823b082e22544a888d087bf06dc32983df25a23ea413c81d0a5a34b441ef92cf04f63d547e292c51f8212b424b8d56a5b7017c0f752d9909a4b5e4a988a0a5a30f7c0db92d106724b5c7c192d503de006402f87171ec60a7c7e352d7836e0a6414b8fc71ec602ac38b52d5836e185c337824d1f8e02ac14f8f62a5a707ac0f680190c2e0932968c3df259e194c13d81b703aa3d547e28367009201147e084ad092e36dc0b88180a59f194c958c1b703a10f7e32981b703a23e441ef8fc50d624ac494d81b3258a3d547e080a1092e18e4936d26d04750f7e7c88653036e09fc7d483df06720cfc7cb927d0026075294dcf9124be0a44967805f1ec50f7e7aa827f1f523e440d98653036e075400792cf25360f641ef8f9d0f3a3f2a967cf91036e497c14981ef0cde3f1a966cf55005602840d992a525972254416884b016d49d60db9274a4d706dc935493d81fa49f241dc83b12794b264a8888aa58f3f141378f54a58b06dc024865503a94ac69588fc4a57b088c95e52b9913e4ae2954d2a9111549ce7e08f551f8a12b494c488f9062223a934c1b703ae19547e0864f1f8a3d54256849724e649a2961c24f036e00440eb92c19eaa193c1378fc4a57f1b642458497249a3f0295ecfa91f863f14198872b07ba3f147d4879d1f961d543e98e86a577101403084d10cda10fa95cc3dd057d4ade38d87310e221fcc7e552b58dd64ace35c86bb0b814ac6395872d1f861e647e552af9f22497c14783031f6d4ab60bf85c0a557222c4a8889ea55320b44938680a54f1b6424584971f824a542208686a54b3d5411cc0a104aa08e2951c6b71f89225e4a98896a54303dc165529f836e00440eb529d82e20d7a94dc0a104be0dc411c928f11894a6624b8d0ea52f06dc0eb52958806012432a842490c7100c0248655084d20e641c8862a52706dc32481d0a52317642a4528f92a22252946c6bd0ddd12ce00c8248895b12cc2d584aca517120c2575289a48e0622943c93b10a7244c42952858b0e4a0e2ec8544a503213c93fc94d11a949f63ae82dc839f06dc0e7527b836e012432a81d2926f24dc93cc94d110549de36380b1049549d6329875d05ba004c0eb5273815627ec0eb860f049149c635e86f2924720c4491860aa4df0a5c14c8f631f8e02ac3618248a4db1b6444a8951126549ae16b82d9002618440eb526981da2c9237ac5d10b0a17da378c6f10c1e1bd2438c1b300a60a840f140e592c621c2071c0e3003203927cac1bd02da05c416e4f8f80a2196c0f14f819f020a4c1478fbc9f033e5414e8f8e9ef73e047bd82951f1d3e06146828f1f01499e2ae855b02de3d8605885c09ebb3d747c782911ec13d7614d828f1eb949962ae855b015202b42e0526381561af412652618d6e1c622aac555028d238e4a288e2a4bf3e0c1468f90a4bb17942c685150bed496e06a92549ee7080c0fb8f72a4b317942c788230bf1495e00d800f023a060a92ac16b033148e62f39238a4a71b0c38952518d8a09223e4c7c90f8e18aa918d2310342493e0ba802888e710dc21c81f288db11cc2af846ca49b100c29f86510851492e0db865503ad492636086bf0b81491e0b6816f005149162ca815ca487245c344c95911f51a1e34485ff0d0d49060ba80b2a47f256448b48f7890a136a41ec83d11ed48f61dc8d66a477179c21a847f09e6135291cc43509b148de3e287fa8e2f1b0c12647158e2e185c38a52358f1e0f1a919c32d0b2e05721aec877123e25aa0afc245049205c436286c70b8105560af856302a90d3e1a780af04950d6e1ae85bf06b548c60978173034148be0bb819aa45b15bc2b0808f08dd48ae0b5819aa4533d9c0a08f9ca44f3f1c3908fc4a44b188c3079223808a075a910c0fd05b53fe60d781c49ea73fe401a80311ea53fe67fc802d1edd) (ReplayFast.packedGroup 6 0x18fc0e143df813e02da1ecc5870ae90b3632286a8847b1ce4354423780ca07c20ebc6730ae90746023924c82f707440fa83df03ae3e440d98831042a3e740bd82371f520f6411e8fb7067a4a9446a8894847b074441882151f3a08dc7d483d902f6180c10c8fc303ae0f7c0fa8287047a2254416889f057e1c8c7e3866f0d6e4ada11ec17b0c0620c40eb8f91036606dc39f92a51f2e0ce418182d705b2006c30c81f2846f05ec0e88603106208647e182151f3a075c7c881b307be07d413f8fc51eaa1ac439580a104762254416889f07c60afa0bdc60303a220c410c8fc3042a3e740eb8f9107be07d414788ab1f6e0b84957817b1f2e1edc11e833f046e3ea413f8fc51eaa18bc18f88b7117620bc41a8935125a4a9a11ec7b703ae22ac9578f971f220b8430181b307be08f430486b1059a3f14454827f105a4b9c7d4423d8f6e075c45582e103a220c410a8f9d1f2206cc1ef81f51eaa028411e87d311291ede0e88831042a0f8c7ce47af8f5e15843db4603916a3edc0eb8f91051e180a45ac8b51f52074441882151f3a180c0bd88ab07c620c418281d1043208541ef8d171a160fac3aa864f06ee48cc9148bb69257228c462c94d125522ae41881d71f2206dc455417b9062075c7c882931f8e19bc0e882191f861cac95192b682f305ec0bc8028916b074441882151f3a0f641b381d71f220f7c0db8d0b116a3e5c19f8d0906b60eb44558cfa916b075c7c883df116a3edc1478cfa916b20c40eb8f9107be06dc67d830311570a4c1488fc71ec619bc42dc05f03e520c60eb925f12651cfe0eb8f9110621cfa426c953109920c60508f548fa720b445a831e8e7f075c7c881b307be4a9411d833f0d623ea413f8fc48daf0df41e1460387be33ea1f6c05f0492185c0f94373853a0afa174c6bd0dd9075e45581d71f3a0f7c0e881f5036e09e413d8fa907b20ba400c823f048602ac7b183ed01da3e0c5978b4504320a6c14f92d51f863edc7e392b703e60b145a882e10766228c3aa8af1106220a445c8b4f034a0c72174c1d71f3a09e47d483d904f63f140e883df03ea06dc1748f8304323f0c395837301da0b145a888a10e9e20bc38b88c706720dc21b9c27b1f8a07441748f8304323f0c395873f03ae3e7413c8fa907b2072c0e681b700be180c7e3874f1abe373c14e8fb70dae185c0f983b306e51b5e0db82e91f06017c0e881d71f3a09e47d483d904f63f1410c8fc30e5607340e5873f0c061d3c6e78fc71abe0a747db824d075e0dca301c05f0cde1b0c38b81f30c0618ac16a86d68e7f3d547e284031f8212b424b8a388daf18943e3802902f20d7a301c05f0cde07cc38b83b906e703cc06f42e983ae3e7413c8fa907b209ec7e281d107be06dc0ec822f05d21b0c38b83391dc60a547db83531f2e1cfc7e587d30e5a0dcc46288cb105a20d4454893910b6180c30486d68e7f198c39f92de9dc7075c7ce81d1039a09ec13c8fa903b208bc17486c30cc60f640db8a0d1aa618ac7718f9705ca353c1d6878b06113b8e1a982d51f6e0b9c6a7485b83620b9416642e983a23f1c91382990d46357a0ebc1b705d20ce40eb86c310b609324a4c88b11ab254444f82bc90b7074410a8f8301560fb20ebc1d104463f0c7e3872305d20ce41ef81b710b6345c3a7864f0d7a075c008824a85d3074410a8f8305d2235442dc27b10b50ba61748f9703a208547c1894907d9252e32786ec9293074410a8f83036e02ac38b83531f6e0a54499c0f3165d216e0e882231f863f1439582151f063f1c3a782991abd0fb67b180ed052e2cba174c1d1042a3e0c11188d504f609e47d4885b05d23edc1f68755126523264a688c887db0fb407983dd168924ce0e882231f8608547c188d504f63f1439582791f524af47e487d51c0d23561ef81b724de33ea455c3df036e49a4008804924e621be35e824890b7216c0e882231f8608547c1865b03620f7c0fa81b7059a4a8416586030c121d647b380091f9201140f2865303ae222c13d882d1f8a3d54499872b257d216e0e882231f8608547c1865b036207d4455882f111a216c7db829505d2078242dc1d103ea08547c182231f86196c454882d124e06dc42d829705323d8c7e380ab0d86092413d8fc50e5618bc340485b83a207d41118fc3115220b41ef8d5119f60d2413d8fa91f8a1cac95c4771832e037a3b7c7230d010f7e96383df1ea91d5e95582c28d570ffc31e8535082d0f7e12781b704aa3e4435e92c304910dde0db922286eb129c24f85c083a306dc1ba824f03a24b041bac3df1f9249b47d4877111aa004c0158049008a3d547e08f6706ea1f547e2864f24da3ea41ef8fc90ee22354009802b1eaa01247e080451ece0dd43e88fcb0faa3f147ce81b706ee1d5c3ac886f1f2e3edc16e83cf03a20ce413d83711f224a6c3554377a4da3ea41ef8fc90ee22354009802b1eaa01247e080451ece0dd43e88fcb0faa3f1429a81b703a209ec7c8929b03661aac3b78fb706ee3e5c07b833f02160b4442d885f92a222a23b7c3cf067a0dc21bbc3df1f9249b47d4877111aa004c0158f5500923f040228f6706ea1f547e2827b25363e447ce81b705e20b5c19c92cc86eb14d431e8f9d036e217c1bb8375079e0ce47db886f0ede03dc7cb82f105ad21be0db87570eb23e5c17882da90bf14d446488cb1062)) (q (ReplayFast.packedGroup 6 0x48de2f4923691ef179c47b471783761c5a210c4030841109e20184268ec714bc3b1434f83760d3a081c5310205074e0db81d283e306e40f841f3837207ca122c1bb048917ee2f285fa8bef17942fb45f58bca17d20f7c1b903dd07b60dc81ec83d706e40f545498a5615222a1c52b0a85151e29585468913101c24444238806108a212c403084913562f384d48bfb17942fe443f880a10fa126c1bb0499091e0dd8246849706ec12542498376092226bc5e709ad134e2f384d289b3179c26c44db8bce136a3ffc5e90ffd1fde2f487f68ff717a43fd4f7182f63dc216ec1bd05b90b7e0de82de85b706f416d42d9837a0b62910c1bd2441067e2f5819e833317ac0cc419b8bd6066a3fcc5e90ff11ff62f487fc8a0f163428353098f124c2293bc1bb24ed4ea601492d1024e055a9d3c08b01e54cbe2ea932ea74b17542fcc5e50b1a17e29d1c80125994e862f2858f0bf14e7e02184aaa73b04140c1539b86ce061a9ccc50b01e506862f581a0a45717ac9155397886e15d29cac5db03054e4e27786cf24254e4621a84ff08e14e3e01f8097271b006c08e538b88fe12ba9c4c6a10f5906762f5819ca70f17a409a83bf24554e162ec811b03054e0e2b98158a703179c21a8574822305640ae811126794bb62f592eca6ff116c2ba45078bca141a9bbc5e50b26208c9bb49019202257295fd2bf11d54df632486a8a6f7076c8a05379a58211329bbc5130bf94dd606880d50051141e2e985070bed4dce272845091c3253c47053718252022c0ab536f89be34f24b0c9630bc225843f3536d8f7e17841ce877f0fcd4dae3c3832d0f694da62988574a65f179499752ff8e6e12ec36592fea60b17ac21a84ff260948a62f583bf24514d9e47788dc8a7314a429c53658bca17e2228c42d08a14d8e3da86670ae94d863c187b0a6bf102c2264837801a244c41b535d8c8618aa919c5e924654c4621a9310a6b715c40ab486b91c621aa480c91f12014d662f285910bf13e1e7e78f7703fa3e1a477c96311dd4d5e15d8b2890df06ec4375349874e4d227bdc06b1ef54d563d69309254515062958540a4d314ac9345353883612b24a1c94512854d462b1934f8ae61ec29a6c7850d161eb2939c3bd0bd249ca9a5c5eb24e548be2f5922ea693076c177534788fe1702184c4590ae90c1e183857306114d1608b812d0b1605629a1c5ad0b5e0d7a1dcc5eb077148ce1dd9232a683022c92248298bca20a4997533fa48e060a99ec08100ea00a299dc5eb02d6066492d80d101d24b440ab52858a564a1245fc959117d4ce6294840b0a6d4cde3dd92d4a5af176496b490592c624142ac53358f121e3431553338bd24c341db85730ff14a0e2959282a66325a447ac94511e94cbe28c85faa65b17ac1de922ea5eb17841d592f4a6570eb4994c37b07e14c9e0b592f2a64b15fc27885f0a64714bc2e053218cd21aa298fc03f00ea491c0c352cd8bca163c966531d8f0e1ec298cc5eb26314c6e2b5857326330ebc9174ee38a563b8a43cc8cf10f14c5e2e9850f0bed22be4a788aea62b2464434c94f10d14c4e3c287810c55251e4a68946a6231c24269530f8bd20edc3fc85bf03354c362f483b724554c2e3e187c10c554c2629787c10ec54c1e2f487c5077a1ffa982c0d909a9151629585448a8310642a053038bb613e423f84aaa603190c37652ff88ea12c248ec52b0a81026e48f891c81330264007809aa5471a54951423d8cc6190c11e52fd8f7a0dac3ed52fb86660fea97cc7030e0a18aa97bc59702b14bd637d87e8a5e717ac1d9813503354bc60409246a543165c95052ef82d6061a92dc13324b54bb60ba80d1033122ce46788b2a56f164c35087b491f74adc47d52c78bca163c96352e7922a4b964b18960a5bf17843bf83910fcd4b760bb85eb245e0d7c097813505b54b5e08b8184a5ab17843bf83a90fcd4a6e3bf839125354b4608a810f00514b362ea85f892af25644ab52c78baa209c2fc52c388a64b0647d92bf92b2237a95ec59706664a9247ec94f11f90ee61dc8135245d4a6e2f087bb100e4a6c3f392b992ae4ade4ac8964a55f23ec4ac8866a54f1f143c185e910360ec43fc52a58252056291fd23f12ad4a8e3c185e90d1618ac3e187030fed4a86096815890ef247c43b529b900e4a463dd87daa4e704a491746f58bca1bd2937c5890f61071601e81c4a4db161c2ec8542a4d3175c20c8542a4bf01bc445c88b12a22102926c6c30e2148ce3e292298f1e1fe211bc1b90ce608da0ebc78503ad040630f862302020b72913c6230c2e01640f7486d923e21b2911d2d71101216e334885a9f93192c37948c9815e1702304c1bd0c11220e46488829f8b164c2ba44b38cde1b0c25981f29f87187c3764fc1825a48ca7cec5970f061eca49ec1bd12790a9635982a5014a08ea7cbc0df1f2301742ba48cb927e232a7c1c0fd05af06f416b4f67962a2c4c4078b169ec7198c3884ee59102254c45b4ee38ba2151249cc5930d4e1eca49ac11d126717640c3492d87fe125c20b48d9837a1d8416d48d59226236245ac6430dd522ae964887e915316ac0c348958c22187c37948359b6620c61d18c52905f1994315482d887200a220ac3ff0a6a10523e9c1bd00360b6a3dbc29b0322310239fc1bd0c2e187c0f9801b05bd182600c802103e6186416f4603835e) (q (ReplayFast.packedGroup 6 0x539e02294e58ca64a5aa71cd5f1b7e08d468b54e18022008408e54df97a6069462854dd81d6536e0618192a9b3011c21454d78efe199e3f592e70be1199633386650ae953562e2853aa9a713b496154d18af215f42bd8c06a99f3784a248dec9837306c0d28ca2a99b069456b48839106070aa65c4ef12c153263bf896192c217c2a63c1a517c153162f585e90795530e07e811ca98314a4216946aa97f102c29c490192024a42a5ec1a518c152ee04d85f0a9731d7c91054b78eba4882928c35f24a20d6aa5ac5db030d52ce120862a916722cc4b64897912e2282936c1712905107620e811b24d952c641d86d8a95f0c9c3c3949692c3258448a54ad8b261a8423454ab8cd207caa54c51101d9529e0088092a63b0c9c98e48ed8af623b2a52c0ab005111f6491847c87db02ac1f654a389aa494a69cc4f11a7152863538524a93f1b0c124494b8d7a252aa4ed3fb0981526e3df83a10fcd526620385c0a92f209495b54958e12134aa49c40b23815246331930aa91f198c322862aa7f30e849fc548da6161fdaa45c64b29131adc315548790364d82a42c78f0e1a51eaa40c0112901520e3e2835ea903176c944547fa502104aa3ec6a70f6951ee1da930b0ff151e62c8946ca8ef1a8c3d754758e1a1c2c31554738c9a1092a38c79d02a951be21f8574a8db17549b249098f7a2422a35c125266e51a63bf88e712cd257e32884209187230c4af5467890612c2a32c7c50ffd518e21a84d2a8c304b40ae545f8256055aa2ec08b02a9516e38487f6a8b311dc48454578a2212baa2ac7810ec5514e2b0857302ad51462de84aea89f1944213544d885a4b4aa25c5970d460cd43da54498b8a15e4275840b27a1511e06b8028a88b176c981847f2887109c32684aea883017c0f9543f902e1e0c3da417b888a19dc224817aa87b0cd4a1dc08902a950e636584b0a86f04a4976925b25a150d63c187f6a86702240ae543185aa1d8aa17c77f279150b634e862aa8571954214542982524952a13c57302b9246e47a891aa84b04a40ae542382564ea2a10c4350a414cee094933aa83f1374079541d8a164e9aa0dc3bf0335506647a89690fd5505e3318712a587102c2e592c30a714e6e2ea939aa82b1784091877f106625ac3f2541389764cc43f2541181ba4952a07c5d5030d50362b9819aa81704d492a54098086024aa03c6a70d3a1092a02c0550125500e1de94018f8a1fe29ffc9670246239a9fec53308164fa490353fb91ea21d29fcc6fb0fd14fde3dd87e4a7eb15bc3da53f3a5ca23729f8c4810c5549262d087e488a7114c9608536907b20f44ae44cfa492133c24453ef886a13529f6c48309554fae21684bc82f705ec118490b8d02242c49453e98086108a9f3c64b0f654f9632586eca7c712042e053e18b1e208c2fe53df8baa4972098c13702614f762c79316a7b702340795243a48614da99fc5db267d4f6604685930d4e4e429ebd331097523b62058539093223b447f53d589824cc43f453d38236044c01480d101d54f4629c8689122e17c29bcc5cb08164de429c53cf82d6060a95fc44d257e12629e6c5d5267d4f2e0978028a7931eec3f353c7833205dc1e153c58b261a9c918d23108dd4f0e3288424a78311fc26953bf8dfa13029dec58f277717542fb53b99ff2488c16253b782d64ed62ec8182a6af04bc08153498cde07ca988d2490e254bfe3448538906f20dc30552f58c8e1092925c04924954b4e23b84baa547086418652318ade1eca7c7c5890f5e24742a2869d1ee7011c212496388fe13524acc6fb074e1faa4a9c6f9097525463dd92f4929f221c42980c0929b1e1c3d94945807e010c2a1493f80b615d2098c131005124c627186cf125b126425d88ef11d124962ef92fe8223162c08849218bd648c20afc1bb02bd247e3bf93489227205c951491189fa4c42487c2b526ad071632081c4921b06ec96943ed83760fb2467c639125912ce0dd84b2859f08047b94239840a3e3a0d9c1b30471077e0d881de836b06d416742d1836a0b42165c1b50595078e0d881e283c306c40f0423b836608ea209c3ff0825105e1ff8416838706bc0e141c9835e072225ec5df097914ee294853a8a6f14a429b45f18bba17c23f3c5e10fcd064e2f181928fd317843f447e58bc21f923f6c5e10fd9130e2ef84c28983177c26044bb8bbe12ea25fc5df097d071e0d781c6838306bc0e048c3919e230a2d2c91f0b4920ce48f883291cb247c4724845929a211245cc94d1171242e4a9890a91a7254c46948c792a6231a42ec95310b922064a9888091db251447648e7929e239a483c959120d23ae4ac88ea9213258c48448bd92c622f2466c8cd1261236e46688da90b3244c42c48479226211a45dc93f1175218649f886090af254442b460b924a182a485c9210c15169648885a4921324342d24907921e16922acc9090ab1239e48385589067242c2ac447d91ce11f2006c83300194ece32d81e583620792992c5dd26494ec601082dc81ff1d7407f82f505b515062c385d70a814ebe0b593ad8252066a3f5c5e10fd54c5e2f29316a6d7165c9b553718b2a4dc2950c32d254149b6295926c8d5700ec355485b8372216a152c1b305494b6e0dc92daa4b717ac92d52558bd64952931c1bb24c549f60de927c88e706e423953ab8cde494a928c1bb24a1) (ReplayFast.packedGroup 6 0x593e33481ec93c71d6416849e193c6278499e564d8d4620aab25c649044a01040e9563f843e58fab24c887108e01b2aecc847110d3c1e12a95d89e07125c6974ee99dae20347684ee19dc208247814edd9dba3ba41048f069dbb082c76e56478cde07c2a78d4f107bd591601a809f2c87586c0e44b6398fe102c63c4b0396060e245b1561d8bd217acb0e96432c263c4e7898c86ac8758742f485eb18ce3884b20c3a31c1958fe334963d80b207c276ec2131db958ee37c8d8cac731c0475f56378cde07b2b1ac05f03d558ce1d58e3eac631ab436c562f872e0ea46b2562d9026201c6cd562b9af220146bf4f119e0607dc7885629807e0252b0cc6692c31589e02c81eeac4b01640f556238cd207bab10c04f00d93cf693c95e89df3110428d4ef79df20a7477b4ef99df20a6c79e476b8c7e1d643b5561d8bd65874b0fc39707220e2c632561d8bd217acb0e8e13071231b2b0ec5e90bd60e141c78c76ac3753c405b561983de007c315561790a602dab0ac3a319c5584e1d4839d18dd584602895f89e270e6c71f4ef7853e0a6477b95e71e25583e33781eeac1b0b9c0f0560b902a202c4088ed4ac1301440f2560788961a0ab02c5e70bd6580e02a80e6ac031acc11d55ff8e46196434155fd80a60a9cafc4c1f995a32cc1d18c1ea557001c95555fb828a01b2afcc65d03c557de38d95baabeb1b8431555f38cb6078aaf8c0ab0e2d57be2708b0eabdb2bac568cb13034a2b4244bc0a50522225c15e55eb8cde4b6aaf4c0350381579e2f385eb2bcb02ac02f80e685db165c3da42eb85da155c17555e38b26165c04b55e1829253a2aefc0ab0491577601b8413250202e2aedc0311ff124de31d95d5126e1b62a99c6592a65576605095ceaa6718d4a9995d4abaf1adc337873d09961c4aaeac0351ff1574e94a8425008608c2ae8c45f2529573e35982930582225e44b823aab97014cae555cd85824b6405d55cb8cb6572614b82c125574aac0f155c78bfe181436c55c581420a3411d55c38b224c5aae0c7010fd156fe21684e5097956f637e84e9097d3a960d281a717ed0c162b987f70ff219bc18281f29d2b065c1fc4e919d2a3a442728ea49d1b13bc7464e8f89c6139c7474e8d89d213c47464e9589c213ac74a55bb8d6e1baaadcc0e90a494e4e4079392ab6f015c0a490daab6b036c92055b388c6191c0218426a463164c91855b18c86192c3d655af8afe13942f840a981f602a401455ad8afe56ae2e485f0a7f31efc9fc55a9826a0ecc0cf55a789d21be4ad287e50a9e154c2f8891b097556964b4896b11ea026c25d854d0be1506637c89530efe506208cc58b010204640ab55a3822e4ed2ad0c57f09e22582acfc28b048d5676021864708c61092acdc6bd0c9e09ec3774c1b98363b4aaccc27b2af9565e08b8542ab2b082c10182131ed5564eac990f704ce40d2ac9c26b04ca3ff2ac8c7090a3a1d528a2c39903b6451286dc03f012d09c613890db203209747fa50db84c6436a138d03721f2096c8b5425984b2097c13890de84b3407c12c8ffeab1f007400f9334ab1b5634ac78a9909de2a3aac7c4f109d62a92ac6cab9152e139c5554adb96be2b6c0d28af4ab1743d41339032a1b709d486d558984de45caac3c39b07323102ac2d00504de4462ac1d17904aa411aac0c5ef225555fe6ae82351b79435e3618246810f021c03d80289fe309541288ff0a02b405413390d6aafb193c958557b8cde5102abcc5d10b0a4d92570cae509de2b82abbc047005155d62e385f0aae70edc9ba55718b8e13bc2f8556f8b8e13ac2f840dd81ba036c014556d8eaa132c3a6556b837206dc1165569808a01242a155678c36188438955658c1e1c4aab1c5d91239558638485050ea5557e2e485c71bd55576aae86d10d9e343aaaecdeb2ab71b4c68c54fb8bb253eaaacc171030d555e2d084baaaab25a447a8952aaa70b643b0875f0ff1554628b86a508e1553e2428028a4d3161c934554d84921b0c35e8750aa97207caa4c3b707ed551e1d393d68317176408d818aa7af1c04216847727ae1fb29bad51926e955161b68e02aa87190c1164933a48e24ca9bad375249f54640cf819d0266493aaa0d3350ff954fe0b7816d2a7b020c03b8028830306042d7818aaa771ef43ed553986f60fdaa9bc0d901dd54d604680f0aa671a0ca98c8cd111154be2ed8184aa5b13a44b0552b83e608b2a94c04908dd549e1d783f6aa4b034438b55238f7e2582a90c1770339547e2b1857108dd547621e80d709a9546e28b8c8ca9db0234a76551982e604bc0cd55178a2e03ca9abc17326ad54560979318aa2705ac0c255118c6a4ee2a87c68300de211c497531b8f8a4c6c3fc550d82e61702a85c4cb0a41542623b84bea79704cc9e5495389da11dc21689529d6f0ebc1bc83f68bf7174c2fd4821904254226caceb70dfa3652a84d40d26ca4c3e2b08563261d541e1459263050150362d785ad076e5034a82c3b70ff1540e2c685150bf917ee28785faaa031ef436787dca9ff05b424485c0a9fb0314a4ed49d032553ee0b8837b030953e60d28be28b4b16944ae54f781ce140c06f54f5873208d48bc54f38f861ffaa78d279109d53be36a87dca9db1a9428b846ca9d753ac128826704ca4062a75d4eb1fde09ac86d54eb84aa094c7fa54e981f204e29c6c00f2719)))) (q (q (ReplayFast.packedGroup 6 0x1c40008072ad931be43f593312a1124260b28908823325bc941811927855b1e0968089065205724dfc9bf138200a2b62c9d313aa00a2b61c12b00fa055ab60c08100ea4f32941c11725054fbe27f93eead7f163427d85f6aa6b145ca9a56bd8a0617dc2af856309aa16f40cc54bf8b9652fa636c385071631b2567cacf034e2b8ab0cc1b92c3124de13a8936ab97080cae555a79012569aa80c5cf2a01534e2bd94d2899f16ac26752c38af64b0a9bcc57b26f15a76198969cac270e44b09562f875658baae2c2552b893a467468e909d1f13a474749598efe2562b59c12f03314c6e1de931a92a3200c4a854578bb6515ab36c5e92d6559a62e2966ca85b1944a1652df8f764b7a182c0630609578602b95e0ab6b1214ada53ed8bb64fb2a0dc135283524462f48910838b06bc0e248cf806e233a3b0c75f0c3e186438987610ffd555e0949318aa9f1614b34478d8df2555c3f444d989b2135c21e954e8f131e343c4930b25f21fea1ecc52b07b112ee272842d09755aee29585d90b82133e05684ce925b11dc496493188ee173c49856b982ee0662b5bc12902ba4bb499e56b588ee56fab59c52d080a165c3c18574ad631efcad356af86d65402b56d19f204a125c8cc56a986fe0a1a9e2c0ef01d6023428d4a298b0215f45574923880625bc312861b0c261ddc2cb93c514525174a1d892302b21aa42b987b2a78b0dec9e29597904a0fea9e2c17106f652d49e280170c264ba431086eb051627c44ed82b714994f161bd8171080625bc31286130eee4b1c044943b278a04141fd8801030e176c5208a391492512451a4aab86fe0fea504caab14122a9c3698ac49247165c4128922a9830224354534f8c42184c54a86ed1f9f100c20385db0a2212aa514cfcf049e100c4b78a29148229441b687bd269e200452885cd0c42184c41292c70dda29345248a952aba15e451c87dd09de52eea5d895ca69f1ef4199840312de29042e68105080e51e452485790b2e269c3d88a550ae61de43c388052682289c51a839d28920fec4b08a3902fe13742554fcf93e24d3c3108025049a005c309837f1f9e0a04974808901e61d24375837f0806176c98192ef29814d3e3108025049a005c30989f106fe0fec140832f25d1472619983f0a2ab47248f0849720753f3e310802506fe09341434f878b12558a555caab0d9e1b545034aab954a1b444fe4a958bb6482a4b7c5d92b2d250e2c285d1123924962038621080a186c28196a892474d3c97b47e79f9e3e1c102820d21a51dee199878310360bb233cc50b2d2111ee3e585c087fb4b1c20186210c261bac2ed84070dda12ac26e837f030e05c42df8161049e0f341fe86250c52186c2f187e7027604840d296a312de2ae45388abd2606142cb3b87bd15562a5c2c1842d22aa2b041d186f90fd252744b38969018a23d44a18925097619f433c867b0b3a11ec15e88e711461dec49147e78806188430986eb0bb61bb41bf81870b7e1f9c54a930322ab1e0c40d9154a983005c31080250c26007c12680e7050203ac04492e8952b100c31286132d46565c3bb89a78666165ca4347e792fe100c31086130dd6176c20386ed095613741bf93030a16295431086250c52186c30987e7100259dc1fd833313591f9e0c38171155a16cc0b081810a5a101454a891501ca4b9496a87e70ef2155ca6083a30fd2064c06180eb134e165c0a48574934f26b437c89a6a983267cb458a56955b1efc3dd8a748fcf1f9c96a838307460fc41938a56952b100c2f196ad2b2e5a2c54a8abd15562a5c5578a5f0af6530254aca95155a2a6c55985c52b5d2a562e495ad2cda2a52b56c9af135656b44d156ab849a0a02905c403080e12c2904d2090e42482ab54c71109a55a9e28584aaad4b1c4426d56a3931206944b95155aace1fda88bc6fd0df2288a7e7cfcf22aa07ec88b56a18a2e5a42167d595059e433c1048f84ad3f100c202859508dd5a76351822e84e706fc138827304b15a6e1aa85c0ad3309441349162ad2f567c141569586620feab49c33125d15a263c7968895434234148916495272a8427084eb15252a8655084e5151d565e2c59596ad23100c202808b0b2a11aab43c5052929524e26f9492ad0740a412b9016a92b101c2029494a95b100c20294acacef59dc4048815101e18ac4008a892d0e2b34b41940d279d5a0e2f484030f065a0cb46c5890bb2150ab41c9d50eee5a0c2cb81a5135d5a0eb41968cad1f16242a1568d8a5a009c202801f0aea1ec41998138ad0f2024407871b10025a1ab45c5970a5a10143c39689825a15d2b43c62b002e009c56687832d0e045c4d781a5131a27541db816b0ffa067406c9566ad0f1ddc08e83330b2e4d82b42c33325ed5a0e19387b0ad0306944e3567f825215d2b3ec1a3139d59ee1a382dcacf31e1c3fe5677949218aab3aca7b081629f254fcaa9153e102c55a567381a6121426a5671902e50d2b37d5bb0dd61ae43fb566d8af217c2b35c6f70cee1d32b34c5d10a8550b629f8426a5bf201c96f47e18d2250b23ecc7d90b321f82b33c0ab293d59961d483a31a39598e007801101cd5986741965f990a06945fe565d837a06ec1b155c98ec618aa11cc0532b9106c60d88238acb7016404856598c2e0922b2bd5310d0159560d18bae9877068c61d56538346069c5e1565185f2) (q (ReplayFast.packedGroup 6 0x5f529a3c47f09ee12ba2a1c5e7268d107e20f8542b05347543ea9212b04f234c49458258bb61ba414586550961608e9cf818889e711fc2799462a64718ac3e49322b0431e3c1da87fcb01b13c4c065811b0222592c0fc4e91cb50d761ae8192ae3f171cb8f581d822e0552c0dd30925f1509e2b0942691e723cc47097f2b03310240828538b02f0eac6bc5815811a4e62c09c4ed12a61be423b842d11e6504c2cf88e68f131e243fc4e5989e213bc72c5811917e0d12c07cfcf150960362728e729ae313ac6b8580b8c9a10a2c04c1712cb9601e2058c10a85b011ca16406783ce019ac02c5112fc14f0e6f694491bfd15162a193c30a89600e02281cea88b13e4a22580181d603cc27f80e6afff03ac07980c309ba12f2709c3971c255ff61009610aff706f40dd835aaff30114b8557f78dce0a2abfac5910a324eeabf9c42d09be113abf8c05f03e15fbe2718e70afdb1934325891cafd74e34073486b828e21ac228549d89ce10b4062949cafd31934376496389f2258abf3c39f1afd5f9630b86ecafbf05c4bef57e3876a5c3abf0c08901e55f7e1bd94b4a73f176c2de939f248d5f761da83f8afb716f40c3549d873e1bf4a4e57d9a58a12c2bebc6cb04de5a0a9dfc42d277d5f561b687dc9f2301847c857d392ba026c99257d18b2a142c23857cf8a2203ca5c3cb8716f6102c5c15443a88612aabe6c08902ba08c4114812b29555f2e28786f4af93144425657c7878e0c2abe0c5112f815f1628880eeaf8711fc27c84ae8a1b174c28685f6921f243c8608b14af834e54a9f80f2af7f017c06f57bd89325e143eb544d89be5132a2fd5a30b16045c4b7816f02da107c014933d28bd5eee20c8587105a01e423557b985662d42bdbc4f50bed5ed60b894b4af670e04bd8c6e7095d5ebe2e787dd0b421262bd6c5170ea95eae95d8574af5350ac23757a787120e3c6d057a592de5b8408b804302a959061d49640af47102c71657a186fa0622bcfc78f07765192bcec64d08415e5e2ca8117083a5b0c4b784032f2d5e6e1be8180af3310d427f96d0af2f491cad154ef8b9e0dbca77407180e2211443e579588ea241abc9c88f109d12263638488af231754908578f8d9e1b4c5954ee38b0a3b8abc6c55325a520b6202882caf1721344215789a16a0a2abc3c78f0fed21ce4838872aa3b140ca8e578588121d944a157838a061bd2bc0c2ad16695dfe12890feaefb1eec3de8e3e903b20749974f619ec2057abbdc47700e55bde2e796f6aef306c4028925eaeef5ddc6cb82bb195d5dde15782b319dd5d862d69760aeeb32bc1558ca6aee70e5c1c98d9a91871ef42e788c2aee30e4c1c78d66aedf068c6e6576d89c603148fe576b8e2e5cf40b785c0aed323d447f5767aece38e41cb8e52aecf0e241d18e84aecb38e40d18becaec703cc26580eaaec316fc0c4575f87260e246b6575d81e603ac28280e6aeb70934142575983462f7a21dc1f3087619bc26d572b8c1a5caa23dc6250c42101c23d57578452216c11856a58c36101431084072d495d5618783070f160b72a8bc08b2a2d50ae024942aaea7108c0238180aea31cf43fb574f80e62592ba6c04525d15d2e0229716ae93183c30887caae8f03f416e5745887a15d2ba1c1eb03da018c0eb57418b0a3b8c9e1954eae7f117c4a28424ae7b02c412643d988720f62b9dd2770b815ce635e824aae6f01dc0f38228ae6b06dc0dd82809f430dfc3784f699ed23e82b99c3a317c94bd622e92f4ae6305c43e28360ae5f193435d86eaae5b1af4375572b8c2e1baab94c04502395c9e2b0856306155bfe2b18561061a5b54b7f572587460d12b91c05501215c863de87bb19a53da60a081451ed1395e3de87bb1cad42d6308861f0dd53e8685a813f1f4124262f18908ae3f11dc27087012e3b56943f5571b8d7a091ab8cc4e12ae95c5e3279296ae2b0cc4117571386f65c4640f96fca88f034ca23570f903e0fe2b86c23f06c15c2e32992e8ae13030c0755707ae0e0e8c1d58d6cae0f394c1cf8d9aa50b17642a4d2850a915c168b7826521c15c0e2ec85c0ae030ed440f83f6adff079c01456fd87620fdab7dc37f030151ee1bf828aa8b7207ca2d46278f16189c30c881f28f5230eb7b836d046a230ab7bc7bd2ded5be636f862aab2356443a648c391860d12b7bc36d29dd4fbe06193eeadeb50dc9b856f381b24952531c3b701b20672530ca6114c600a2a10c46f284211b2b78c7bb12c15bbe7408c83034a2feaa6cc64d29b159ce21a9672addb016404a524389d6102c92185f0add7135c26d84350a495ba632594f3ab7653cc3754549a52a1522941c58b25055b9e11a8344ac3f0e8ca91550985762c5a908c17106fa061a709c38f0712384a636d61f18da31da8fec6fd2a11430615d82b9194d3d2690890c10a6a47f234cc113023600a2346c68d0d324c2a7a2cf450e463d22b72c16f030d5b8e202852d0ae953fe010853129fd5b864b7858b27864a0aa11c56328455b7e21e851a8207049c08153838ac24e0ab6ec5ad2db716fc0c156d99f7e47d41069108adaf05bc24280b29fc73f9c1348fe2adab06f40dc830cab130954ac4535b8abe4d6ab69c3e307ba468a8cbc3e307aa0f748cb4c6d871231b2b68c47108d6191c21456cf969e5b360d38af0ad9713bc2718b8480e714a42e5890680e3) (ReplayFast.packedGroup 6 0xc9c3c3830ab26f04b418557b78ba65edac9ac60d0cd264ce3bb87b2a9fb10b4a7e48bf92ca22fcb7359318afe13acb7b923fa47e55d2c97c1ef00b23f0279fcf3f2e864532b73c7bd06da5b9ac96c70108ee5694ae0592ba45216fca0d44c38aa6130ac94c5d524b1649e03281eeb24b244c3e09670b2470cd449c5921903251e2c8fc59127756476c5f8914a48b04d4915407d825601f49224945a9c24e340704545928a1512ba0c5d1128a5d02c8dc6430f5d6286270957531422452c8cc7830ff9645e3f98714b22b19a496d4e899d123a0474288031d05644e3238426b2231174210590f8b2217f211bc56305fe08dac86c6170d51642e37384ac846f08dc0f880630ae94f1e9e383c8b2131c9439a872d241d1c7e32e81f7047118f600c80110129105e13d964a87ff053c0c0426180320044048425984e2096413b82611fdd06be3909630821743cc0fb9134816b1c7cb18400d8a6a06bc31e83ff3216072405a9909001902d605a84170215642e29a88853213218408555d98066576403741c78c6a071ac6ec2e531b9641e0fc81c6913b224c44e990583c6001c11d41a18b7e0682bddc807309920b62ca882d005201f4235526981e603bc0c38181010a01e405444198a161074934841927da044cbdd8698b2070dfc977590187525062c7fd2e527f1611697288ef0df262fc0c89844a73b1a249ce58fd82520574b5b80e931f705cc0cc56bd8a065af2b9fd28312de194408b85d90b160554b9f86f4b1f3162cbcb945f023153ee08b94faad93138cb64441791ae105ac7bc2f105ad63d656981a315d963ce07b8108b1e35b3c5a25421b1d650842924acf959e2b72c77cfb30892472ac76c43708dd63ae2c9858f0a4963a659d82bb1669639e00d802101c16396391872b243d638e00880ab30b55766aec81c49dbb5d0c0f686691db96386118822b2eeb01640f94d03aeea0abc15a8d02b1bf0ef40bb9401246e15ccb3381a0b1bb4b2442f96090c0e06d2c6dc0250046006449958d9a5d60a1c0e751f582524c32884c0d5141a282c0144fbfa29a080c10081f723ea3efc88498d780820752c6acd5d2afe63541cc9120b1ab36ac6ae81db1985634e0558244b1a350ec04483770451633e393872324194e769ce94beb19b0594092839b0325632ebef85d90a5617ac0b5925b25de4e5434c837f01a2120c92098a30b81632602798c7805a01bac62d507008a4bac97482870c1e6166055824ca1f3616487c560d83fe5832c17c15502ba04542b4856d025660bac61c5eb02d65262c60c115030162fe47792e5313162f61929344b1774ebca8983e9254962e68d7820722295e3697288ef0e025e343f258b78b1e17f2c5ac6bd0d720d82c59c5970f6162c6b478776b11b09e4c4658af84165752c56c053052e078ac55c059042e025a874d0e904064312c54c16b03396166134826504ce40da87cd0f904da616287ccfff04d643e2c53c1d728dd62963bf82eeb1471b14123475b8eb65d243bb58a18bbe171ca2c589f8efe20344b0589d8a5614bc3bb589b8f1e1ffac4cc4c1097e154c92442d385a60bcc01481cb0459625e919878f049a1b143fb56bd81b25af42d585af09aa15c40cc5895864a4d02c49c7eb2662130ac48c3a703b64522c47c7c50fed620617c9880b11b0d24122588b82e224d2c44c02d0c5e125cc43c449082562161a98716b10709ecb8b5881842a07aac3fc05d00c215d40a98589271961f619982ec90531754414587b8a324f82c3cc58f10324d92c3bc783102e512a363c6c7049161d606c8d00b0e7163c40c946cb0e335f44078d7a9c3b38744078e1eb0df04b4b6ac787065a5b5234dc69b0d1e4c2a727ce4f07460e2473b4e4f9c6e0e5c7274e3b9c7e1be471d586db0da20344098eceb0db39f44028e7eb0c3618440288131cc960ae3f087b4ae7b0174a7451fd8b92203cbea4e1389c647f2636ce1318d95abe40896ae899f16f426754d58af25352b97c579305550c63c59430ad87127cb9754bf8af652fab59c5952d851cfe0b996b28c131b1cb9e430386060d4c304873f04994ff622093fc93c302244f055a1901256829ebc4df27ad551e3bf95469267062c499546b8bc251aa229c57b08a54b76bfd92dcad632024b5856af8b9e5ababf4d7e9095561ae2a987ecb0d31204364475d8eba1dda9fac55f27e90d7e1e4835eb0cf10ac2615865ab66010c21386510f65618e3d9874b8e961d14256552f82e20df4a97583bb0763072c30ce63101a3a82c2fc531023961763298776b0b70a1c9758280b0b309bc7fa5857804e005c08e572981fa5ca2c2ac64906ed614e1a3830eb0a3192c3bb584f8da261363dd87dcb0971a8c11858498a6214bc16d53538a164d4ac23c393072e358ac22c7eb0aa61e32c21c8170f064d843d698418d460cdac1fc81724653a26c1f8e8b101e3a22c1fc809100a3a1ac1ed83d1c16203c704583d90122014703583b9012201460c581f8632247ac06d81f301a3982c0fc4f1303d60e627c80ec8c171d9c3b4860aaf1b1384bc6567389fe59cac1bc39f1c1960d628897b2b067120c05958318dce12bc240973d050d52662969498b05f491c2e057c7896212b423f8522aea31d24ba84329825a0ca4be352918b924a42c16c47f09ad5e860b897a091af218446b582b8b8a14dabeac7bd0da2))) (q (ReplayFast.packedGroup 6 0x464ad789170d12255c09492550186245447796b5085a139426095bf0b4211d472b8441020a289497b87650a761f6c6fe4a25825249549d78383020615fc27281170232030cad7891511de56fc2d089170d12255cb5a842d098211d472b92e5077228946e88e0b313e36ba512c3b902064ebc1c18a25286e2d549b8d42f2b82353a512ca53285e289297bc103022a05640949255275e0f0cb6a94370b2e0cb43c38fc10f621ecc02a964d0129395e0818117023204148a7812924aa05ac939966d1cae1f6c3b292f732be282c51b86fd0bb652d4c1a8a4aa5ef04a4b368103286e4bda3edc53b0fb6372c1b58dbaa5ef2cbc37b86fd16a2165c3bcc7830ef1395e37b8d61149e37f437e85970f06535470387650ef3205cc9287ac8c7b50dc5a9410382525a14081451f8efe666a27dca35146613846ea88ff168d04662e28e568207056409492f7066a65648a78103169604a492a859702ae01548a7810302d6060c2ed85a925ee0cd4070863d254258d43bc81190a3e2d542cb81290bd61e0c2ba8459029a205c5a08b07165e2d240ed84e122a50536bdc8b2e82071de409492f7066a165c0ab92a1229e4ebc0b585eb272a4dc49768081030606042d4810324e61e0c27d8381029a205c30686172e564ba4bad410394aa294c1e1933d068e040a28fc80110262d4c9b884fb1c15046609492f7066a4a8492a96350b2e368c6a98cb903b62d14094815724aa05ac9ca937101d204646e38dc527d2372c270851e8ef304a497b83352542453c9d783830fc665ec1e1997f0ef25b245168a311b46354c402877f2e3e371c47f8b448ef34ebc8a792a102524bdc19a997b0fc60f0ccbf9411101a4ebc950812924aa165c0ab805525ee0cd41c1816b0bd64e549b892ed0102557c0c0834702066674ccf87790efe5b8c5128028b33f4f243f587011ac166764b5809b2b5e35541578cbab2ff372465f82af1ab165ee09492f7066a0564caccdcd32a7330cc5dc2af1ab95eae5278a5125a15b2698c8dd0a29f04a492a80d9229e4bdc199833528232d1459792fd855e2c1a8a7c12924aa036406d941112fe25f49684e578b9237f2487c5d9022e162cc5d451f8816453a27dc12924aa05ac2f585970f065b740c194350b525eaa0acd92102b2382c0ac991f09ba51e440085d50252495406193af0706208c5278a511c0e13ec6ef851f1bea1be421684c111ea25a43f487eb0f7e1dfc6e083b91b5d147e2ea812924aa05aca0880db32f513ee28396bf1bd637d423b86f92d9212fc3bf88f51b5e25a41dc87e90f7e37020acc5d524b26484a3c818d0a3e294c27d8a3f25061e740ac451fa58e647c26e947910026484094925501864ebc1c185eb031a243c19692a11f825a2c1dc815901d2015496880db32a6373c6fd8e091b7e357c72b8df30b9a5704380896512d2255c47a92fd0982147c21685071bb9654e5a282b3165d243e09492550b22243c0ae991f01d24b1c2ea816b030e65fc1be995332b2373aca9cb4505725cfebdc8cfaa79f05ac2f5852d31860d2c23d490fa58e647c2ea94790b2204a492a816b0bd61e5c3d383352dc64ceccbf9635149a04540a7818706fa073c167890f197129362ea93ce89f751e4400991f0b2204a492a80c3275e0e0c52596d5144a13ec082815701d225f227dc4dd0efe50bc4b289690d1223d427d8a3b2d921be451b84c10a0e10b451944fb89ea13ec51b94bf1465147e3b2991f28f216444118c5f1496293409498fd254a65fc92a815d0f0e01543d992d108ce036c28f4159822e17542c8973f02b24a9420f9952b33756bc380891511de4b94924d2490975666647c999791de5132ccac7832801664e3d687b10fc20cdacc8c7832805663e35399728bfb163c41385fcb31b1c043f6598b8f062064a015989904e4e82cb1c7af316619dccb156b78666165cb5b598780820552cc2c26f1f59660e40683952e3d6606941879d2e7d65fe2ea987932fb0f0c9d7597ba5a2060acbcc5930f6965de30686630eee1eb29c0c593270164b62e384e13259640e2ed9902b2eb508c0ae4903900251e247fc5db02d650dc0c148e3a8be5e5cb70483f87421c043df87ec8aab102c27594bf11fe240c471883f0aaa113acb9c59308e165c62658714b2df176c9084c2b8bb65f6c2584c2398460e7c1d08c2a9847308c1d58cd288b715d422d815cb2db20244018cf0b10f18ccc43596b82ee1f141de8360b2d3002c00382e5036a181c0f259058cba1acc1519904a5534aa40f14f5380663d4acb3cb6b100a2dc2cb2c787065a165c9b587b10c8a1d72a08c12b2821658e9c19427020a01a49615961a4ee1af4464824ab2bf007401180e0b2bb31542058c5ab2b704a40cc5959af72357acabc11503055e9e05680e098cb5e9ccab8c65070e310acabc385071a3112940d281017d654e4dd89bd32a55a262f49688938b05ac4e389c5248d6556095893eac87027c13a863b2c855f9630697e4b2a704ac9e64c479ad2311c1cd8d64b2a31bec3808d44b29f208ca3c594da58e342aca5d2333293628c86b87f69f8b1aa43c38fc4b28f045c0c05945ae864502ca1c0fd24420eb416e570d805205e4b865941b0fa19144d3414d80ea022c0a6946eb27f1d04c924f6182e20d447b0593d8c7609d4aea56b982525ae2c9dc8ef25ca4b4c2a987e4b273) (q (ReplayFast.packedGroup 6 0x439aa48c20703fe4332a45c75529161d4a00ec01d2ffd3d76091981e9d2b1ed43c387850f02638432994e50eee1764ab44d39820a060267fc3a7073a33fa618c6190f220b741854bc39a7235325dec08b268201f40aa81272aed007600e8d18932700ccc434627851a44a200ecd151026342c3c194911786200400e87b5261e668200ecd151026342c407878329222f0c4008bbd0f3e189c4c98c311d2a00740dc8015037628144f589b5256e1a8c1db89f7012e3dec6534e958c8a20046a483b7185d30c695387830bd22f0c400801f004a005c50389ed136e5b8c12292b70d460edc74a89f9012e329c0358f5c93273454a488bbd034a189a09cc01f004e04e4b7146278c8a204c68592a7101e1e0c5e18801132a264c5e289131a92649495b862707060edc37b87092daa2e525decd151026342c953880f29222f0c40093610b264c3c1fc8383076a5d6c618899513262ed45dd8b952f562ef4c9281650dee1c245e084e529f930c668a88131a162f0c400949107f20ed44079361261e5d6c351964f194e069461689b5136e30c4c9f831903b65602badd75b178966a62c487b4b34f1e0c2c9869b0f6965ee36791a4b06b082c89654919a2a60d44f79490b06b204c6858bc3124625e2a48c783178620044098d0b328247d43bd92a71a920ed4a48838318764adc37b8709185e5b566838d090bde05940928cfb1a2253f46865491901e345a8a2c50b095d35263c1991929221fe261dc783324a0bb25e1d83530e6451419683271a162f0c6a49145065a0c9c6858bc3100260d4409992b18752f1e2df819a97872f1c4098bc2a28b5b54653914519f62004c1a997b0b2e4c3ccd15145b06a5b5440099a5228a33eacd2c5e92c6e5d0cccfc5b7286945168a29835333e0ccc1db99a39a2a6686cac8bb6b33f5b54653997b855e342a8a2d97b306a5b546538801332a4514684599d83b60e64890833f22654516cca95530f061fe43e0991913de341c0ed839913e2345c48992f925ee4514329820b219144960ed9124b33316fccbfc5ad030d65ee68a880f1a31657e17c9636b2b30694617592382da647601f811cb1bb011c21152f5a5ea1eb2c1ac801259a5ffa5dcc1a517715ffe68a97ff1a35609e1d79538afff201468c414b82a6052c2ba5505833e06742b985bf2a095ee60f6963503d6186c007924ea24b0e64892546389fa518abd5cbb9024a2e52957d2af028d5b569d18331066a342cb6a8bb6aeb7351c0d28c3c9a9306a46a4536faeb613949b7575b9a6a138469756d583523452b64d5b10de521c632187390dd90a86150805310e2031c42c8890acdb2f6436a8be2882b37344038e04807700ec20a564d81ee637246bc53511ad58a6ba38f95030556fe0219472a99315bc3d6541189262dca9ead8270d0d235e46b810ca78702243ed4fc79f8e11248ff53718b261e1c195947ca6ab10b431e52fdb33252fa8a7c82507f129069e58574859b1e1c2cb936b059a1ec23edc5970fb528de21684772ffd056604480ea8207056408184fb14922914a1b8b4e897f1e0c25e84bf08561bdc2ba85b72ce128ce70288071c0528963ee92b90fd118f638093d489f7040c31e84fb144a28cc51b4a2589f6040c5128a0b1481289627d93c3229e04a492a8a25145a657c9a08335055e276227dc4fb221304a4b364a258206045ca1b8b4d020650dc9e18a2526aa44242748b5125fa61dc27d510989f6040ca1b93c326aa4dc40829669122e1a24a6a87650f060abcc918b0689f713ec88453c389f604a49e1537189f604a49b893c3a61a44229b8d37126ab040c5168a3126a94dc64098b53020604a492d92ed2f5544260818a5514a650dc5aa497db23a59a2416c7bf299113ee27d863d025220b44be8a2d14660ccc9a0482d8c7a040c4168a35146f50dc5a3482d89f628dc4168a3f900a2d4a51bc10302524d04a1b8333146120b627d8a37147e17142bc8a25275e0e0c5a293272aae2d045a1877f0f7e5c7c4b084dd105928de081810f022a04a492a8a37148350dc5974a37804a44244bf44fb944a18f44068a4109ba13a427084fb147e15e42e28a37105b20b4b48897e946f1f8c8a7861d037206dc311897d146e292c045980514161c644ec87010d421f9a416ca3f02060414094925501864ebc1c19437165e2d24380882d081214e447c88ef25ca1fa43f584c38b42130a520c80d144a18f40949255018628fcb348915317e1c045978a0b141a5bd46aa4a3f8206045c5208a3f286e2d32512c103229e2892416c10f022a4fb4416463d8206453c31e8a25947a28eca1b8b4a8fb70cd40ae463d8882040c09493af0fb628941db966d0c7a204c5169355a86e2d1297bc78326a918f62208a25025259b40818a4f0c7928965128e57944e37444068e0a944f20144098dd2944b165cc1e88010206043c08a812924aa4c9c199815d00aa2894b1492ed12465eac99e880514a52896199969528961a8c1bf87850f5e5394c7047db8206045c08c81050252495406193af070656bc48a88bd11de4b94adf85a30b421f6caab930d144a382cae08d60944b4c9c9b893c31b86358cc8196e71a351f6e09492550186040c08b81192b5e245447795bf08ea168421684e509825ad448b89570d124b942bf93af070617ac72b87db14aa2944a17968b144d1f6e2bf8103022e) (ReplayFast.packedGroup 6 0x4946a568a48a37b52b48de51ed8bb611ea8deca490672273285fc7bf0f7a2b324e6c58f0bd614b42ea816b28da206423d4385a95a273c5148991329e009c00b801f004a1794b4589bf070a0ce4b62836b24a2273400f8025002e009cb6285cd13a226fc2f283cd147a100c310852d0c361754c9089d70e1e0f1423d86f9253647b48de853502fa42faa56d4ad2d215be69739668ad6f0e2cbdd5691834e26f2a56ca29295a44244cd54adad6e28a419c8a3d0c421894a5687bd0f9613ec4d8838b3186176c4d2992d132d52b6b5b85eb14520ce43108625159a26bc3e5968b14ca4db44b5809b295a170cc6154ad947a56bc54d96f909ba13a4a569691171d5be6201966912de2acab5bc81314525adc88489aead6f20342f58a29079a0ce44d8968b32f928a60d48a2927462922479c40b0afa4bf4a26813f11e552b651e84e509ba52b454d54698a2652b2514ca3d2d6e5be41b58a2928d2068c0d48975139e61ec2c789d1262e272c2e793768a1b163c28654698346275a514c6252d6e0ce431087cb31861754c5a8a3d2d6e189419c86212df21f2cc6185d90baa28a42ed85c306d61ef41c581a9155e2a8c2949377157251a452f81352362164c54b842d09be637492a80c30c7951a62ef9469085a2a5c4c498fd8a2e52b2b7cd6b70672188431281a313aa1f2cc6185d52df163760d48a1aa8d3048ca34936cb1af4db4bdd8dacb16b06a456057bb8f7e1be43f4567d835259f2bdcc81728ed5adec3996b6adf306a455e56b783522922a4cc7c526e717942ea817129314c663c39318a6cf16243c396e2a63705c41e253198bca163cb7152af844a635a928c40312dd46c63c385eb026a5b8a8a5c105254145261998922a28f169c2d48664a26715fc9b95129810a03ca892c26704a2406a891c6bd2bbd44866cd83871ca535fe73b86fd1afd405e37296f89fe74acc980403b8c62112401d4d4d8b1e20643d64931885a102c498475d8ca61d726a5c72f058934b6110970a8c4f1ac4ae2428f851e189a5e1c6f10d6e1bb4306864d26061c4a175c2eb165d11f63bf96f0885f10b4217847c946f0ccccb14a078af64abca5f4a05ae161eb2501cff304a2405a500d8dd030527e6216840b08ee5fcc9b384bc85df209497d42eb85de0baa46ec5df0ab310b4294840b120a156446e88f5146d0bbe4fc8bcb076e358c2c08a01070635842e4877f100a1eeca17896112d6137404d95371ab256bcb8c8d551aae640c9cc808d05dd28061d98d4e93f304a450583332d0a248ca1b49f7840645024f6c6e70ea117f60b594b486333db410090c685df283450582ef02525eea177cd6102d60ebc1db80ff06320e0c2fe89ed0bfa0e0ca5a939507d60fa402282ee86330edc1c189f707d60fa40e785fd05df358c3bf93c912ce22bc5e5877f024632a418c90ef03ee0bba4fbc16b075e0edc1c180ff296a17f44f6cd631aa21f563bf93c912ca255cb7b8d568bfb358c40282eba58e357207fc0ff19f5044692882490c3e0b6a07fc9ef0222329c17085fd2f7227e4500881b03b627dc89482b107de546407f89ed05d6067483d81750522091489042eb83b60b8406c98d322426674149912522920b7c30c99ba81ff44a41f79133003a05dc98c95211a32034492882c701fe0bac8a588af0faa259c8a3942f316a3534124873b22420a4c8a44a0193f2206c4fc83a7194e20941588d4c93f3329c2fe82e113de5ee40ed801d229a0e641d389f9304e34b24fcc01d229a4c6ca8298d3051e448a2fecca702220e0c1db83af13da17f44fbc319176d27b600e8bbb1a5a048cc0f88af12ce50bc68c45fd876e346c1c18ca703b6044400e877f26da259c45782ef02462eda088cca7003a0b8409481110666165cb42882502ba0204b1285fd13da50dc0db89f713d527b6653801d0c2627b40e989f783b6081c86a45fd994e0074898820303ee46c40ea90ee822304a497685eb0666165c2fe860d0c32186c30e87852d6e044429887770cca1eca2fec12905c20ccc2cb815d2c4a4d048fa96851a32555c65389f72c9617f435449f782520b84199859702ba5894040934123ea5a1468c9557194e073c4fc85fd8c261854c7e85fd225627dc5e18d4a93f304a419991f52d0a555cce188271a3627de09493410efe33fc3dd89f71406281cce289f893ef04a49a0877f286e1eec5008a0513ee67162e495a0b3870ccc09493412d0a61f43d78781285a25bc3bb54ab845252ac11859c182524f0acdfc6f9327566f627486f912f966ee30f8718b3731a8c3aa59b7874e5c7acdac4fb176d66ce4b488f5289966c63c386a306561ed2cd7c117276d660e1929460af7750dcb42578f8efe660ab5fc08f0fb54dde27186cf0f765eec37c8b2db27625522d2c5a52a0117e62fc8b2d1a6e61ec5914b2da58e342c595c2b319f517e69bb92c70b1a17542fb84dd2d7e17e49ef85071a1600745958b252f1e2c9c2e78819165a1eec37c993b12aa0f74bdd5377a6ee4f7c59459ad8d9e487a51bd7f300d228dacd5c77f074e4f5acd0c3bf2cf121ce0b288733199174e2e99358b14f55a4a72401da7460072c43c3052fff4b8cc5357ab964a13ac591550d8a625432badc93d06195b56096830d075a24f2ac0c12d2c4e0572abbc12b02b953f63c2868b0f6952463c28781291544aea48912b03ee))))) (q (q (q (ReplayFast.packedGroup 6 0x56baa56d8fd04e628f437b95a72b52272c4e485c7289a23bc48a95af295a4a9c4eb9689900a2752ad4d689034e56a453d5689b1fa171c51e84770dee2a4c20181a5034e56a453c89a10afe51344b788f111de29f4b3a88eb0d12245424c972f0be21f3c54455a98c42186c9538718ab4f270cad2c1a5034e1e363c6899e8fab0ff43ea55818f06205cc4753598e0226e23f2c5c708ee5694c9d87e5122a153c2f8524993961b3c4ea51ed93ae29bc4ea4a8f8b2611a24bdc59308dd1f563ea82731306261c54792a7131e28f427085ed080625d4b51898d12de20143dd8b4d2cd225ecbc689148fab09cc3ea8982951f261413989830faa2a3a537c5c708ee1eecad343fd87fa25fa3eac025003e4d64012801f23da26141d780e12a4119e63bf8a6e87fb3f3c9b3827307fa18f453543fd947a09cc9b38a7309d2189431486130bda188430d9677249219e44cf87d514ee0ff447789152b5a29d21fec42d2b0213a431286290c2617b4310861b2cee160426084bb018616842ce941514ae56a41fe89c2ab031bf45085249a6ce09cc33c899f035229a2537c6f9249119e69b38273147a19e43c6d14914d119e631286290c2617b4310861b1f9e29ccb3b867914d61394201896f14de59a448a92e511de10b4ac08a570f1a29dc88481a713851e361c8878cab03189431486130bda188430d8fcf14e659dc33c8a6b09ca100c4b78a6f2cd224542e285970a5a10148d896892b02611453b558db1fa2872ac0c403080e165c33c968b1f825b1c4e485a700d226cc2bf84e52b5e12ac48c851111c22744ab1c67d08a1553e2eb968eaa5b0ccc1fc54ad93aa204c4e3549d94ca2014533547d8f064fecab39306a8db51b44068813159951b65448805151951a697292dea7f71e0c40b9402a6cf18843098fcf152a65bc376535981c25ae29a7c3252fc54c6655e8aa7325a2b32921c2232e9947b60d489729e97161cab14f4990165ada2d2c7bd0bbe11dc2d24a9f8bf655e454f4ab19f9e2692547c1a712e929560d389ca94a31444c8544bd89be11dc216944d053e12f251cc6f711e528d6aa794e7128528260b2949c83430efc91481350341276e2c9833128f925f69938dac870b15e4921427392fe0e141398a550672005c31080250c26206c126897d06fe2aacb498280938b206c1fd497d8c421f5419c802514723d2c12680170c36007c4be98fd138a5c3c193833103e6025c4cd8a0d146a3dec4ed49c5876e26f4547899a92fb188430986f30f06206c2f48403002e189401386290c361c4c50498210ffa0edc09c85890b2604743bb958d0a36484c7a4967715611f567e79567103650d49a785bf06fe52d21c2c385146118f620184070bb65a9a139cf4b14720e1419c8a3d0f7e09cc54089a1130a16043ea89c70c7a29643bf839d138e2a043f18a3d002e188431286290c36184c00f89c514a229ec2e393fb150a63f454985c712fa2582528c5eb0a5a47b24bec805151118f62f58a810f7e188431286290c36184c09a91b126ce164c53e8a79085a139491592550706030c509863d0e0259dcc0788f314f51f567a5838504e6268451c81a5150109ce13993190faa26e49938a0e8fab09cc98c897d26b225ec1ce877f0b021efc51c8a3d0c421894314861b0c261f5450e93fb0b9229423eac39d0efe1efc00b8027004a007c7e787d5139613842e38961100a5b123eacfcf104a0e7417583f907ee0cc4510837f01fe20143ea53fbacee54b29acc2731472286a98cc97d14722a3e0d28a4893bf173c55e43fd952a3f3c1fe497d84e63d2c4cb42739e9625fc139899a907f13944be4273947a28e41398a49034a26f2139d327107e048c139483f87421efc19c82730efe20fc4b3896b115e026cc0f8a490b0217ac3f1852d02d6294423d85c9100a176c2018405325a56bc4b08a8f13be13742c986a708d109ce52f83a10f7e2994402992d14b6640c9a7425984e60962892d12521ba09547fb4f4b9e9625fa956c3cb07e149460be92aca37b023c353969ea17f206cc8c4f4b870a45245184a5d8b2e5b1c52e8dac9567209419985970f0e4a84ac096d52639297641283330b2e512c2b9943294730e149638a3094531be4498490390f225b443a88f50df20e8cc3584c0870b28a451c89af070a28e492885e52d1629921c2ca3924a246f41c28165071228a451e82e1135e240c52e84770bbe100ca3c896f3242208c55990bf159a5d3cc6b4a5d954e570c4c649039452494451c8903135d28e6928858f0bca46f41c28389145228f451c8a5d133a04e43c189b1100e25cc9ef931730f6268c4d29419135929762c78a5d134a4c5c4b94a5d8712059452e836b0c42184c24584770b9e4c644d686eb26ee5abc36789b112aa20647a58908a63361ec4b94a5da632047c40889ad0a1a51a44d289a3132e11dc21684df018a12f49fd8192947349442f28a3d2d1628e452e88111b5a2ad6c3d898094bb0dac2f2968b080651e44b79921104629746d68a670b9a4ddc4c095c314b528e692891bd070a28f455a897f2b8628e255ac7bd02ca177c23b85cf156a14a4039890912ca255496f96af28f220644118ac8956b0dac201935928f22064411896f0b9e2ad49bb8ab0a6b320044089359156261ec5a653598ba24d6229bc5cf0a52102c2bd890911d223e424c87cf0a6d) (q (ReplayFast.packedGroup 6 0x64f443f888711024b2442f885311420b143969195236a65a405b43fd875e0364a90438f8a5a11ea139c701072a1faa0c7d3070ae64cb209cc18f258e0ff413981391386063c2c78a3d138e64a44e8838f13ae1be440593730f7227542a693bb262e5e4426e89cb136e64ec4aa94ee8a9b04e41fe89748273063c2ea8139146266240c741398a9a063c2f281392d1615640d1987b135915660c781390bca5a2c0d189728a9b063c13981390bca5a2c15c81a3133e5e444ca4139831e163c1398a3d002e009c012801f0272295c55a8a61071e299c1cb86f9101629943dd87e912ca255c4c09791262e27d4a778a5a871f063c310861b0f062064389988e85470ae468c4139941a007c30d81f3004a0ff4073838f079a063c2c785e504e628f43108625004e03142a682df07820934843907b21020b940ed82a32116277484d83350e321e0c09c454d947a03141c783cd031e526400f861b03e600941fe80e70c421c641e4909b053241ea260c82507ed063e0c78a4887fb063c1fe898909820ff41398a3d130626340bb998b131e1534c94898a8a9b15344c3996f057225e22a6c5cf10224e6c9bb44c187fa130496389848983063c540818f04e629c41d7817707fa009400f80e103390ff60c783fd149209cc2c79317098215342ac8a8d331629a22acc6130c42163c98b987b0dd628f4201861b1042209c3878ac9159a540c54f91170d9e48122a6caa9104229ea260c58f23624c5cc3d8273147a188430d87e30e1e130453d8aa5154e29b452d83af104e1be440191fb074e285a260c58f23624b1c4e6937327be4eec52c87b914f21374aa38a1287fb063c1398a3d07fa13042a6858f30f646c44e693732f224f7c9dd87b909ba15646d68a1d2a8e2a622acc2b91655153651e8273031e0ff426087e30c42186c53883b914be286c38c877f07221c0424587e3079a18843098abd100e1eec9eb8a9731fa2ae4375882b335913062608a7126ce2a8a260c58f30f64c5c5368aa5262e0ae4bc889fc87fb063c13983fd28fa273453843fd831e2b04c3d8ac90566288a0c7c3fd0faa063c260854d0ab216642cf93fb035213ec4d8459f89821564a3e85990ab228f4310861b15921c3c88b8a230c4a18a430985ed0c42186cb3b85eb003e0ee453381f3035226c42cb812933825b8c4f4831503b644bc3cb915a8b3315640bb8a3d08ee17b431086250c52186c309859928fa2b2454696772aae0ebc0ce89b11446030c2c095bd123655c22ccd3fb151a0ebc41295388ab309cc00b801f14ee44244cf855914d20edc40d991907f25414a928327066255ec4ee8a112ace63f453580971ef5156688481a9133d15361fe87d5031e13042a68a3d04e615642708599155a1f922ccc701142115664028a748a9b1f8c1fe87d5031e130451e854d0b3215641dc949c8b3320143808a208ab30b8440286210c3620043f1801f0e3207cc510946d075e62444f3833107f1153627085c708ee16643c6877f2e3a1dfc2cc854d09c2171c2ef86f9132e160409185f112c224542cf8905085a15624cbc54d133a15fc27085c70be2245447796b501865ae44cb499d932e2874b508a148f1b15341dc8a0e8b330e0c2a684e10b8e54849a58997018616042f8891511de62fcb5a86f90ab3563450a454d89c2171c38087e50f761534b8f999b07060e9ca9080c3317e245454d97190b2616048d8934b1339153627085c70a9e154c2f8891b25a513061398a3d14da16641dc8a5b28fa285c5548701074e1dfc3c685590fd625a44b588f5013617c42a685810982269406196b88f1b20145534599947a13a454998fd154915662f685990b924c620c7c7d507fa063c3c689b3034a069c2ac49b387fa1f540c7878d04e65694309862107fa1f540c789b913661e3437592a7147a009400f80e72ace26fc0d38a88937f1b3c0d38a13018a1bf485349b993661e341398a73254e069c54249b38f1a26cc0d38a85034a45244d649b38c42186c51e84e10f1a17b420186250c52184cb3b89b3034a069c4d08a8d12de611453e89152cd126ce3c689b3034a5a424d9ca3d14de0694ad7478d84e628f44e589c313a21e344e88a3d138e26cc37e89b89367559c0138017003e00948f689bf147a272c27089d10bda188430d86130dd649244dc81f3241e455c28d81a903b626448de89b2a3db188430d89d1147a272c13989c326b2271c8f6870f0bd24e728f6d79f23d94e76b4581a913214d664e88a3d04e6270c3c6d2a723d9063e3ea83fd04e628f4c7e8a93295a569c0c789c32b024d644eb418f947a09cc1fe87d531fa2a4ca5695a7080606940d385592aea15fc3c6818f2b5226840b8968b12de3f042d38a7d2cea01a49ce88df91be5fcaad4c825064e0eb41fc418f834e0694ac0818f2d222a320c7d8fd034a069caba85590e02063aabad69314f1156653d91491349063e2bf842d034a177c2ac96892aea245447796b5031e283c972877f25aa167c48245598afe069c0d285df0806268452c896f024a1dfc2ac8a7cab4f63f4ad395812b52069cb478a7914f615fca2688ef122a51b4b8c568f834a5a44b479693a292268ab48d14913615a3e0d296892aea245447792e5317e12ec0c885a10fd155d62bf95752b5a2a9ab44c8052b5f45244d755a9b1fa272c4e489d70b8e513447789152d12) (ReplayFast.packedGroup 6 0x2478b85a90ab63c7c2fa832310c30824342c73308961a1a328c52b0882112478e84a32f3918fe002824f00123c5c7fc863f0c6a3c9c3d08f208c0f198c17343238f4e3c8218ec52b0a620b460a7991c800b002478b80051e4e2a4c7918269003a1e747944005800a099c7764005863a002478b801d1e520fbc31f852f0a621e9c790820b194e0cac16d83811e2a0ce43ac81c310fe221c42f885305a2001400580b71dd90c7618e8f2104163c6413280091e2e329c19883dd1a150c7678c8265003a3ca400487a71e2d0b9e297852d0c865222165c281194d002600480f683f716e42d4818283f3013c03741e5ab8e1a0201ec5670ab61eca004ceed006a002478783130ace156c01e8f270c7e079412781c9110a221c10383e31176214c1ef87b3063e3bd4170885a83cb07ec0fc83e303c907e61bd81f883f70c4c2b3855b0f6107e6297853105ba3c5418985670ad20fac78d830b04ce0b8c68341e584ce342a0e3c1a9034e66d461741b5837e0a1201eceed037e2a4c7918275050a2a4c7918eed0b6a16a4c4e86511e3a12c494c400983f214ac1738887108e0024320863f0c6a3c747938f212b663bb476f803500a201bc0368441028650b477d400983f2071c173887f2592217c0fd8f1d007a1a144428861117600241b380f78b7216a40c3400983b20c4c2b385691e322b341868f1505ca03dc30381e500120b2c19c81b51df60504c7941b58a5614c401f811d0276040c18e83cd078103de172852b0a6206d407b8efb007e047409d8322959b14bc298967a8d0b0b9c0fd8f1d007a221c42381f90d0a3b7a0fdc887108e3bb444488cd03f214ac0fd8acd1dbe56cc22f93e91e42128c32d8f230e561a02566c03503f21a1602895fa83f73bb401a81f90d0a010c0238edf1df601440fd46859112233444388470b6a14ac2d48acd1e42196c34284412886108a566c52b2b66644c76f84410bff014403742e785ce18b431f989d1e4d071e0fc81c7111a220477682672bd10b9ec8380351dd9071e78d82e703f214ac566885f10fe071c9d981e51e4217fcc83803d00623c74ad98ede838f07e4295800100a2641c0e38edf0c823c84ad98f1c959b3c6c17381f9159a0a540f04acd9e360b9c0fc8607159a3c540da8009052a077a566c567062615a40ec830f309107ee0fd803102865924c834ac9909a02e255ad5fd155b224442c80ca9553111c2498b0f0d4a2dca553c253206d2a96beb968304aa458a54fca9f04ce09bc12a90de953f2a7c7ff8251203d2a7e12b82691fdd2a6e133826f1e112a6694a97f912392a4e325989c95131834307871094fb14acb8140df803e009406f4a778af64ce253ac5db288529ce539904f2402125490344cd8bce159426685c094e729cc909849320bd29ce248849720ad29c605580de94db1104a394a6ba46a0f02534c7870f060f22417c3572d351e2e3c5882e94cf2ce41598b889407280c133825521b129960bb94828a0314049f04a61820a512211bc573046d296e6328c46801b00e40064a57806a590a51ec02d2c41288e13c862894430edca824a1d8b0a5d0250dc78f3295285e3c19940942b2094b4a4a1384ce62ba508c73131c9106631e8418870b171c1c24023804a008a4a5c27b1295277e2e389de941f1e0c6a648718d6e21c24fec0691ea527d602098aa93d30874b2849e7ad4a04e2492c9250271133e2da84ce8913010469640b181621222363c0b10d8d2776a4a8138939b5a1c09c49cba5b6185caef49c38bc2604a4dfd6c72f9921ae2c1886a93731b0cbb549b3a90a60824d6c48b27f923b62e588ec8047008ca4049a5900a4a424cfc08d2aa126761cb9640932b1e0c4ce83b5132a353a4cec81b0f0665043bd8a0d141635224cac81b06660fec5058a0d254e35442cb8333290e1d943bd881b06ce26543fb99250b5a669c6b08d5f30f235546ae880f0b925f4ca9d4995903665043bd833305c21fd44ca8d5f0d464adc3a0945b2c6e32a46aa990f1ab23574272912b165e265e95780f2932b1fd44ca8ca9056e265a4cac5970666206c4ca899786fe33ea4cac24f165e50cc18298d0931f53140f9806325c52636334898b843e589a4c4c7850cd20bb24c3c60d0c321e143488985b3521dda4c1c5cf091661ec70486cf323e4f7c26e85031bc237dc23b842d33021f1e6ff857b081623b495f81050cfa50f466343d78f8e50c21b9c3d706e526062ed85d9085125e61e182eb079525d631d8ff8883f175c20f497392e607dc101911092e7454410590cc904320844b98211041e3e124b9c8211efa084c896482183fe08041018f9e8fab1f540fb81ff21d11f563ea820730691f568628211219d066e2f585c10ad2066a3dcc61f0c1e1dda3c6cae115c51c3e0dd8011004a02ac9274629a562073c307801104951536c69824502ea067223dc63b2bb50b7e1bf98d331520dfc1e682eb07660fa41f5971b048e634c12290d70c1e187c008802105be11ec94b862888f711ec1348267201e0a6482d447b803a153423d8299243d15362a690aa88f70a6423d46298c521c3c00e90d505324472387c26f1fda0a648004629a1a20a5c839459f96322c4c4028b168b333fe42ff98ac8ab3215c425454d80724564809964320f911ee0fb863b08f63fa4815902300720b940a08ff91dca0c7223dc1f7006a))) (q (ReplayFast.packedGroup 6 0x406a7bdd043220a096c8b94f538b261e0c40b93889e632094a3b94910f693b8e4a18f731dc51f6636788110fb12b3e5678f310352068c57e4f3196d6069457b4a65877a2992794c055099603a4070471d8e3a58c2793c639006e104a070c0ab01c13c9619b92b6911701b4445961095932b244214f238c6a08347fc4f219d56201c7544f1f8bd2179c38a4f1d805a5de278dd89d0f593c667818d791b2e20446cc4f1783766214ae44f158b1215d2787c1a517953c26bfc81809e0b0bec2ba477180ba1dc2781d871102620546ce4f01843257aa773c64f04fe0dda141c80f1dcd09c6141827100393bf64078cc29deb561c77a8c4e9ddb46fc77691909df71f043e192f92a813bd61cd839f1a9d3bb61a0916e9dcf13bc91f9500975b5fe45d64ee58d9e3a0276fd7ed0dd53b6ebff83108c8b16243224ed9880a04e44e680df0e12136a322c6450eea1eb2192c3b506491916323864512390c9619283f89cbb004c04a4d4d825a62526a0cdbf070e357a699c28129d60072696c0530cb60a5c9544ce58ca64c2a332c5e930de5a2c3324ca9a67a055a623d57b22812eb6962865331612cae02281d495cb193caa14a93afd21bc2332c7c10f8616dc2f4812d065a165c9b599a718761f8433282cc93072c7468c95c31a82260ca3c49058c8e644246dc29f0581235696c82c082870a640a1476f8e421ab424b86d88a5b06ec297852d0edd2346780820b1e612186430820b04123b9a430cedb04263c123b7c6bd26b91dae33796268e87080c0de41c1a9e20702359c21532bd198610197930379149e13c85268cbf0a5c4a44651852a583231fc1ef0bff006438b45278692435a1b9c52f0a5a523a191c62f0db10c762658743322d0b9e32c863104221dba16ec2f92c6908761ee837083c3085cb13414383fe0b9432e81e081774b2c01ec2932c0100ee14986b30476226c42980ba800b001477e803b255e001477e803b008216d429585a902863c74776821d1e4e00f418e82211df64bac29a8f230962125c6f2403d800a3bf401e821d8a5e14acc2e41438a56001477e88630076117ca1580f70b6a16a4257827f249500ee0028efd01ee050c78b803b0c921e8411181fd1e4e4a4c962974d00563bb4127827f1e3a3bec79184970d5607ee46d8855018100ee0028efd01ee3b7c79082131dda00ec127827f1e4618bc39581fb1e3a1124c44849711aa24ec49795c70d0507ee0028efd0b6a14ac2d4942b10c612bc284850b16a100ee79080051dfa3b7c2b2855b24963c74237844903f62a4cba58f2700763bea0fdcf1d1dda16d42d48f23096209bc781403b9dbe001477e81431e2e492c78e8449042614ac29a803b19ca34cc4688331042a4b2472e8f0f055606c20a1c21d1e423b7c0028efd01ee0c4c0fd8efb0286156c2b4815b0a56159416e942b10c6492c238827f0a12142c791872b15c90b7676f821d1e42001477e831303f63bec0a1855b0ad2056c2b28f1d08de11245eb421d9dbe001477e831303f63bec0a1855b0ad2056c1078eed043a086477680f7000a3bf42da85a925264b1413f8f1d09623c8c24b8bac843b3c3c028802d041e0c4c07b814300da210410e964d1e29087629785310ace15a416e985305b507f611181d483f714ac29885690ab601140ae811c83bf194c3d941bd8cb662b20dac0433015002631a81fd0cb61a0a002c0091e2e001418e81fa800b3b7c0188005049e002478b82090c7e21fc44488812592233445081bd1e3e06d479287270bea0b04787829d1e3627a47908635089657fa0dacedf037a3c7c01882090c7e222446681b510c23c820dacedf037a3c7c01882090c7e221c423852b0cc606d417381b9002a3c3c028806f0882111cc898f1c837b3b7c01882090c7e22044508887108e2214970887f259200140df84dd16561944790821d0cc60c8c77a804f00da160c0de8f0f03720b9c14241bd9e42001412780091e2e3b6429398ad052e198432f81df057a0b040918905128206f4791872d0bfd06f679086630dee002478b86cb05ce1cdc3d081bd10223c9c3b58f1486473b7c59586511e4208743a084410062082431f888710a60c8c002824f0996146c24580c11dd9087676f8b2b0ca23c842208031041218fc43f92c900123c5c79285f51e1e08743348acd06e61c847914b2b9dbe00c4104863f110e211c00280091e2e06fc0fc8ef5050a01bc0288f0f188e575c7908f2516560dce7908edf00123c5c79283730bfd2cae39285ff8f4e3ca2191cedf064617fc79086511655311e002824f037e3bb414295d71e4a1c8ca994651800a06fc328828496573b7c01882090c7e221c4238853000a093c7768b1780de2b8600380b68bff00c4104863f110e211c43f92c900123c5c57081f91dea17fc79285f51e1e0874c8a45ff841200c431f8887108e07e477a80091e2e2c5c2ff8f0e962f0874af54ae188822b821b9c031041218fc44088a110fe4b24002824f00123c5c2fa83731e1e27a478d4ae1864600c4104863f110a4b840048f1715c23c943318741036a2b341738331037a1e9c3d08f151e523c9c3b58a2d1022292a0dac1b500092b8601882090c7e2204450887f2592001412780091e2e17d4787821d0cd22b34791872105820a7c96d8ef4959b190c3a386a88beb0a64bfe43238062082431f8889119a) (q (ReplayFast.packedGroup 6 0x4f6475d55fb8e0266ccae055f58a565fb495a559fb0da3b22138d59f04e1576e6c28e2703b633a2666c4d502710c6e18b831b199957264088e02ab7b36846a881db196d56be37096aaab530c5c6d855a7a5661bb24fcc57b09be27e29e4d2e52791569637c92fca8b3102c8e545df8bbe51629afc08b0a2e65ca1a6c4eb26bd0c2e1a4834d06151e063c28781202d56361ca83971891550eaa18daaab0f0cb43c3859730c6524241fc701107d561628b8468aaeb0cac1185569865651da6b6c395071635b2261c3950e0209cc26195c0aacf1e1cc9b53f383ae0c329f8c12b00ea0572920c0eb2482020ca9e93cb31f5106eab184ad095e106c9f841d78aea075cc934f499e924fcc22854d39942324c61494d319192406480853a9dd3582c7748813100e3b4aa69c67d29a5558e37495f4a6f310b426f937887a746fc1e991a2aaa3092400881d2a8df01540704bc784fa5c6a1b2c5610ac62f1a0bbc3bd02ee0d928a8c7172be2454216bc32d0272165c40b87830bd21a843d0891325ee14bc16b8be78036049ca374315862a2f9a76cc4071db12f1e5e387f8862b0c545d7550f8c32543a332c6652869551e9859434aa870c5466142bb85762c4aa9cc5930f59543e30f871292c703644b153d789ce4f5aa82d50f2a09549637e84baaa1f20544098ca0aa0b32744088c9aaa0736b440a88111c5d53c60fb90f49d6b165404597989b2b026c7c54d91a5724fe234bc6e50d2e1d526c4cd951b223ad437d8d889b2b36547664d918e021be46c854c980820a02a60c783295b56c4b37549d8efe66da77dd6eb0a410d760b287bf07460d723c4cefb0f115266c519434a92b0c9c40d97dc956720945595491865a1e1cc59548f808612c28a4c77f22915226008824ca90f14443738a512b661d52a42c08b29812ace9b586a30666165ca7e8ab2a4530efc77d9228954f2a9c1424fa39f461f528cac80912b12ace559919483bf19240ef548394a24b14bfb548189b604e2a3ed4910f5d1ffe3c187fea8cf0cc41f8545bb1be65aa798c6a31e613e7e0458f9ea8670a2c14097ed2e5950c6058882ea82b1bdcccb541385fe5ffa2ced4130b3a50529fec6f90f76173c3678477327623a44aa97bca7c30e8cbdd53d78b0601acab153b3a7663b0c37e8d9ea7671becb1d4a99816217022a4d56915325c2c2a441578b22055a266c0610aca170426697a6a7134e24076804131b14e260db9388859753ac16553b180824baa9cec04130b54e6e18a8bd0a71354f40785385901a204c7055373b0da39e29b7cce3100a33729b3c0d926bb141407753598b5e0d8a801d00304ca099c81d5003a1fa09ac80153518b16053c2a2534b8a86039a99cccab22494056197943a9fe33fc480a532dac6a5894075531d88924c1a98cc203037b0a5c3ab81bca60f014432d950e9a5b18c469652f9a2da0a7c83f51bd880e46f2971c5ab0b5e02ca898c70701cd24ae49582c2a23f17d488f50efa1de45bc1359020a1df0954129903c9f4743bc7d1963f040e07dc89850efa1de083c0ff8f792c7e435296ccfa321de083c7bc4fa38412081c7d152cb90b2229295fd70504a65dfa269c405080e134c09c52a9a55209ac1369028a5534094137919ea523101420381390a0a4a4294fc22107f54a4694884d2a533157ca645291acce1b1c26a5275815603ba53bc5cb14ed49269b78d431a7613ac69850c3a186094c863425184ca094488f51bd880a46f409c5005a49209941359004a49340f413390fe98e731ccb838c490742327a91fc5df2ef52a9e07695f10ea1095e12b923f04aa2a9a91fc25722d609ac80f425784da09bc12b9018a46b1c643a651eda3da5c5a916c297223d3c3e7878c40a40f330c0d28c20a40b073c8f6c04101d546f628284d4a36b26341864995932a2f2a8d8c0412e2d46562cb931d025a4a8449e993898e75c1c6395163aeaa0c3c07e9382a15b073cc0190229f172024ab84f659eca04fc0a08f8a9ecb3d940a290aca2af0914c699151815e06628a4c7bf046a0e84c08949aa25f0104b2594e50f5d44b60208217039d44ae12382450c1e4a7a88ed7171549445ec53891ca223445c855830724ea444288bc7870f5e1ed493a8563327144463c39351061d43a6128825722314386128826720413d8e35b87391ec5353e8708d51073a353a870c3a1074e368286cd69921b2095c87550df811e43763538230a1a3401412a90e0a19f09bc87550c58c1e18449d8824aa157086494950a78082073a84dc47711d9422e1988230a10f421c134826f1e9d421e7ba82671ead3fde82182691fed4206ac2826904ce417a83dc78332f1334e0eb9626999f5be49fc48f781b623da46cd7f9255e1eba1b0c35b11b20d82664cb1509de2c3a656c0452e8e18449744c238f061fe260fcc23183d32ae6648cab195a0e746594cc999920e841cc8cce999333241d38cd288fb13bc23e5073901e33e277ecefd1989408e0408154a03716ec3fa84da9fff175c2c4891c9fdf163c2fb4fe98bae519a7cfc59527213e1604498d104521924117435d89a6135437b80c306ba1fb27bec0d931513dee9ba8a5b82d64e12043c32f010e05521c8c391313d055e0948156869f0d3cb9d469f8d3e48b2131cc6514b6098c1cc83a518dd098ec1b8c6684bb3dec12e90dd04c63fda12ec27504ba) (ReplayFast.packedGroup 6 0x5d4c5fc91ca95572b0455f44c59cce29fc5408e5f12665d4c555430589fe42642b98571096a3cec80d83050fee4504262805314fa5d4c64591cb049e40f401b809f0ab302dc2ac80c888b70f0c8df82a108b6383c6bc4d9793ee33a65338b6a96bf2dac5af838716713056b438e6693ef27dcaa48c07980e1c548f28a6394c61becb754a639d7a1bf46cd49f7969e496c993816b01b2298cc5489e7182a13fc55f89f71c012afe55f8eab12665d4c67491ca982b0364b79857109aa16ac9774b7f96fe2e22603ceb91da61c548f287011b2d2dfe29091d52d962dfa4fbc2eb0df647942659099033204cc9a482972281116e7298e310732366a166c2cd13ee116a5fccc0d300e301a22dd9292e3e31743c18f391e76116c60a818117f24dc419599b128ee5b4c2c481d11cce2aac72f4bf9aeca2fe40d1975f2da62ebc6a391be97f335e466e8bf9073e46fc6a391a3256e05140ff8fb32282016486d4d4785f22b6c8a04c739af208d46854c158f0661dc2cb9491025a0cb4950893d27e527de4fb82cd258e31cc8df8c15079533a6764840b1d353056193959693ef4b1c1668c1513ee5254623ca151986309e56d932d22812b6e10181f704024774b4790fe95a32ddc0358b1293ef4bec50a8ad115b6309c350859323ba66944fb4c2795a202647d98ae300d62dda60ac2cd18922b6c6348a151192309c8b781db121a450256dc3b507ed2aaea2c8e7891930a341488293188d123635e86091192093222dc263078246fa166c2cd25f61232166c48d059a2aaca3c8c9d2e0e116c8f14aab891a51e4b8f42cd859a1234a3c903d030204546f387830b2e116c8f18495092e47548e581d125e9116e2cb94c0859b1234a3c82cc865350ac8e58037092e02ec8f142cdaece46fc1e2812d1e723cec2cb8787254252449b5832d26c624f422d83290599123e0b285a4891b5cec247848d258e326c6488aab15f91236247973b258e12347008adb1557322c60a8aab1b31322e378955b23c52aae5558331056233c260ad4950f061b3c60a91e3155659bc198864f265a43fc8a081f719852b6e7548ea7182a2b6c6c24c158de2351c8f14adb95560cc41588ce8891b2b6c5c48b7f17163cdc2e786cf2a02478c4aa848d12112fb63c198eb295912363c1966f2b621934c7591cb091a4752247d73b17da61cc81e8181020a3274b8391e319221e0cb37864b0c9a56c48e58f870b26124c2478c9711da322a5f6d7732e763cdc0d192cd181a2fb460b8c150f065abc36785cf12aa5dac8f15773aee64b346405773ae764b3479b8e671d023a0c71c8ee50b9e54048f189550f065dae484966f0c9a40f424791ca95eb0e2c57a57558b9e6132ba0cc7b0d9e3212725d7411cda0e24725574f87460e5c71e573ba59a5ceaba0c397074638d2b9dd71f07ee0fec19383caae0f326c3678c90aab7351c768955b1d5102ee378824f2b36193c8b795bb014202ec8f24ee59dca399a6a3d7071a8e1b3c69e571f878e31cc8df4fc38c223f0ab8ec6c50f952d8e5b18c7aae1f1efc91f896527c15c1e36886d51d4d5c1601f97ceae075fb4ad356f984024352b75c6f91b15433e13390ceadc7429c0e7804502a95b7e4c482cca51b093c94656d581ca536ab62c3a7285d1b4eb6286d10da639aab62ce870daa39a2b5ccbf327fa2fd2b5bcdc708163712b5ace61081639a2946d0f929d65fb4946533192a64cc49f04e499c92391cc808e4ca36b0ccc0968787330665948da936a9af735ec739c6fb0df235d26bdce730e0235ea71dce3b1c6d5aae4b388af123d5a9e41299b0ad4b0e9c8d356a3a2de57c48f24e0f87420e9c70756a18dd65a5ab4fd69b1abe1be46ac569b8df61c046f9569989ce16762c1877f0b395a4e1d095faa7fb138c9fe459d8df210b42ce56918e02624a9e4cda3073a36ca2a7c54f27922552b47d2af1f655a263678bf2ab1b611c63183951881327ebb9958d193d5a1e75382b31b095a0eb1380ec988f47946239098acf708643a7565199da0abc6c7564d9aba0acc7005649827203648de89e6a6ef51cc14543d98a560f64b6f85748c8f004432352f796720abc5895121872a0e2c6224aa78c9e56ea48ec6e7290e2a9a323c483288517462c285d1123a3b8c94a864704591f9627087e49a9709bc6a54ee98b9e448226cc4d309b11c76317871c846f15a411b4e899dd23a220bbc7c502ed3c8e0188f229e4f125c7934a179036285a509c05f310116c631a8a128047006401144cf8b62133a74ac7050e061c2409c862a897f3a543d742d3aad60b4a217c5e9097d1006200842e88b7165422d4f418c3264d279fcf411e7d19e6404867892071efc4815121900e4dda5dec403177930ee40b8c3a8aab15e42aa4fcf902e4bda7b0c37d1ec13efe0fa8fbe9adb3f3cbe042a19ada4482052c0a50541590e0d18ca4ac83068c62a563f8e4247e251ad24b146909ce38099b304e558ee9ab8ca8a51714449455639899215d218dc477063532a609492ed195158c699a9750ac4310142039480986330c4b1347d9af0a1f62b08c74701e5583609c850509a51dd62c487750d2a1eb29f5c5112f610c6e26f93ea862b0c6c18a535f8d424d7aab1c5d730d2558cc53559fab3e61b44038ec6ac1758e46ce53e3902a204c5c747c98f0a4c4c3e493e2aaab0e2caaa97baac03)))) (q (q (ReplayFast.packedGroup 6 0x3cec8f1826f10d206ac8ea851d14ce472c94a90ff0516082423d888710a60f7c05b9099013a0284ab6916f120a057e2ec815e94cf01c47d9886904de00b420484970c722dcc06098ef10aa477441d87410ede47920d5d03d23c609bc24a97ab16e60a2c22381aa943316acbed49a9888a26a205ac0c1250e02d24d4c4930c6657724afc24f0de12376bce818b28e521a62f6852523aa12545c084f116e5156624a849323c656fc8e544c5892a125c8ea845b88be472a18ad1e51e524262150c66926f907761e682af31d106ae94a91ca80e34b3403882a1169e496c1dc81ab03d645040ee98271c3635e40ed8cdc83bb6644b2481dd1a060604b9a943683bb0f341dc831483570a845a7807124b60774c138ae3098a5b4c19a83b93322592492d982715c613141ea91bf26ce2aac4d481ab08b648f41558d2288b71dfc09185591b0a28646c58d811266116c6c74559855634f46a182731a6906ae92d999115c626a4c1384c507aa0f8cb698aab03ea0ee438d81812422041481e81ab0bb20364ba991cb1b2e29dc01b88c90efe048c8b782410d4647742ac91412692086c8f298ef0e023a4a2acc633053247943f5871912ce1864335997710d215dc98e8146859b1764aac41dd854201c41dc80711916093c150818d059a496ccc89211207a301c2d585d9096a03649829753213210ec8e5809f2282365c53b803703ba1562166ca67304e2daa150c07105422b44166485b97be0c5c6d5445b8af62372166c2cd18ba216c5348afd26e266c4ab4944b0b12257c22d4afd9b9a5b4c6a3832d2ca927dec01818090b73174166885b0e360f243e2980914d25604382870913ee2dfc351987715fa468c95b87b531c2162494a8bdf23960c5c53b4afd95fa594c1558bcc95fb0b3479c8f3b179a23248b7823f2862176457e979a96ff550c8d183372b0258dc8a095db1a061c2437b817125ae545cbcd9651184e339c08292fd19d527de1e495810e1229a44e68f391e7635e470d8e71018a42644fb957b0d464504146916f06a6599c11f919101ce0b9402e806100ee468c2ba822d0f460734c0d4afdafd606aa568c0710542216c1fb83ad188d29de71397a31c45216e0b88f391e76216c56782cd14ee0f240968a69065a165ca2593f325ae659253bcafd15a2426453b80e290b7216c1d6832707e52b6e13d886e90b73ce479d83fb142a0ccc42d95ed0b262b6cca24ad1967203145c28a778e125602194c68914ed0a861508ad116fe30546348071207a05c40c385d906520cac9b896d32e6e1312568c2a116fe312403882cd079231cc03887c516fe30546348c8b02e2061cbcd8bcd0bb223248b79435207a0ca4568828b23aa5cac64dc4cb24a52f366bc81a32da60cd45e64c7380e22dfc634817118e5312664d8c4905663202639d099030e03bc07585ab0bb2023403b93e90a3610ec8e59141052e365a634d77719ba3a041588d7896ff01c4645903d02e25bec1fb818707620eb42ec8c072d2a4cb48a095db15a20ca48ea90ff051613fc0fb979d19da51646734ad1892612548e594d923c5116e8e58bf903460e367338e790816397a182d96527e50aee5c482bb16d50a861508ce8859b46fc16683052466327cc0b8e84860b5dc4b1799951d090b366248c81193e0e349198c6885432e241fd833116720ac45894071859a05aca078070835742640758221044e086c80291dd0267572c8a04071859a0a841828ad100e25b4c195813516fe4952038c2cd060a0a8456883cd24b6116c4e6813300e25b4c1ea91bf032e06ac5718e0f22de23246394e0fa2a238c20d5c3cd066d01c6166830505422b441e6845b026605ac0c6813b25ae06ac43e92792da62dfc0fa8e8f01125d4c7d991cb00e2365c22482ab23ba071411190fe96ff340cc6281808267273492d942916fe54d40998c73943224ccba98ea296ff0f3418a4ad1a4b62b4409a932732565bcc91592551af23a147338a7f150238e4738838312661efc38095c11cf247944b285cb2be2255c8b78c73050e3a0c365984c95a32b4422d83f712f22324099916f31a66164931818128f65a545afc60f2e992b4692d8ad12a9213144fb8ae38a2e4f6a568d25b24aa28842b185711af2131470d899f16fe337218ac3151c1d216e571809915a23eca150cb5f060a0b3442d8e531d560a848df96d305f22ce48a08299051a5a8a755c85b264e2daa751cd972395394ea05885b88b60fdc17588c922de04cc93195f10e9a479442d8abe82674264099925496bf0b347299327077e2d7c8df45ff8bfe4d22729c2cd060a394c59c88c922de57c47184e8f888207d409d808f00e23eca729d09924aa2ce4099c133053e0a5c8f29349228138c636296708cff231433f4d979b0a36042058d8e96ff07ac9bd4abf853245024fbce1b1af258d49bd8cdc860b4b3418246c58d8a6162182c2cd13ee0c1455f91d516fe365c7408ea71d72137c74b93db2eed365e8ea8d9705665a1c2718d8a9c1f0cdc8d14d9b9d1e3a4c2768ea29b2f5fbc7334abf860a301c182851b059a05ac6cb903d030e17646458abf2d0e0ca4a834abf8b262afa6cbc30516fe0b3428d92550ac62afcbbb808d01d501c603881aa957f27dc7418ee52982478a182c2cd13ee05ac0c68d972de603640ce8571026a22a426a830508b526a64d589a91266) (q (ReplayFast.packedGroup 6 0x32413a8071239619340fd8049310645bc0508fb30cfe26040db802d0806110405d91d508ba477405b884f108a295c0378631009a479c0e89288817709d47d981fb00e2472c024867f207a032422080bb098a24bc8ee87330d0d19fe0fa92ea898b3ecc81e8071239607ec024802d04ea032422084c5109e2114c63805125d608648a044c5816e02740508adb22dd07ee81e8fb3005a032422090ff200a08240fd90ff2bd240f205dc02d017512561ef978b03f109d603891cb019240f48f1849508be567426291d523ba1ca413a8755170202349624275a3ba478c8ea8729207a43fc13a828b0eaa34fa24ad1e300e2472c20180c9088240f47d9802d0cfe06dc02486552856260413786af213212548ea845d23ba084c395862f260e450402f92890d3202ac143924a892b3ecc81e80c900e2472c8f1867f04de1abc84c865500922604a1581b7005a100c22084950182213c42292e9249607d414398c70156013434c92889093093c92546af80e2472c32a8049207a00b4064844107be213c42298c903ea4ba233fcfb3005a110487f8275041211ec0fdc8870177214c4238b1680e3032481e80bb03f6010446791e310d2032405d844103f640f446791e30d5e119c8ee863300e217b44d4916f014228f484c80e9109247943918659007a19fc44c4a3d814200dc1ef884f1096223c9478743007a45043b591e49353193c35e827b0de51abe81e91d50d5e093c877964b2b3647743a989a92cce027c84c46af892600dc35780c10c0218cc42591dd251e105c2ac916e919f11042634641813e26a20fdc0bb207a00dc064844100e217b487f864103f6478c80286af23aa119c8ee85b10416221c4448853119a0f7caff909923ca03a4424c73d2a151abe01b849328fe030225dc0372502104a0fdd0ff006e11042628f2704ea07ea05dc4090192110481e8fb30976131c8f180bb21de566c38d8a3d0d5e11b205dd03d019211047d984c723c612ec01b88cf01764774109863314ae213c1ef80b72132001c050806f22de212413d9667119a57fc8f24a578426231442295ff00de07e48f280512132575c8a040bba07a03242208fb30976233c26391e3006e1d1c05d48cf8882131c8f180370812475423684930182213c425927f251e104c300855922de566c357c6a52b31156605095c504764504148866904324b6c84c44c7806e09bc24b81fb1e4d12ee81e803721fe401410481c52bb2221c0039616835701140c040c9a07a03240d591cb252a4fa4021959d21fe4014b7091dd006a16c4443885307be1abc84c91d501d250120d5c0c9207a06ac25d84c700821564434c24f2e2d1dbe04f874300a62ab22acc0410e3615648ea87470e7a47748f2876f1096214c94788a510d2426402a88cf11bb03a404a48cf83ea085c55f82c090d3193c152829f22de0b0413d81f503a51dbe32c8041006e0f7c84c805501d202540fa821722820a6405b92ab0581156601b85590d5e213c425927f251e1dbc8ee8633088a104a3b7c739082e4794383d16f014200f2263c4bb0e3606ac81e8037019201c42f68f391e7643fc80286410392221c444888110a6233445083df0d5e42648ea80e90e8e1cf428e91dd23ca131c10595ff01820b04783840b053a45bc5a69263237e176441741c9a1fe190401b81c8897706ac81e8037019202ec81e803700e217b487f90050976221c42983df21321abcadc91d48d5f156406044bb838a16c40fa81f723ba45043219320835740f401b80c900e2478c1378639092e06ac8ea88690e36237438380e90a0a030484c884f10aa027c93f883b2bba233c3b786d92cd21abc48a88ef0976378a383c71b23c618e4137803700e217b428e8a5721320f7c42a883b0ede47943a0870723ba07840994a5780820154ab68225012923760d591d5207a478c06490ff051623740748a57213123768f1849704de2c92434c1ab23aa40f48f184970c7209bc01b80c900e217b429280e901824264427885524f220ec3b791e510d2057c8ee872b2b9645043b5c2170ed5057e331815e90d340f48f1826f039243fa0d5d03d23c6125c31c826f006e032405a80c123ca213c93c927f1e4e11148ee8663255e40f48f1826f21fe07140fa81f72c4e45020afc22526f9032606491cb11ba3ecc06491cb252a43fc1049005207a00b479c8f3b23c60a2c23d888710a602dc04e80a122de057cba940c9835647547d9903d0192478c434871b147b1d1c39e91dd120a4792434d03d1f6606ac06491e323aa00b403885ed0a3612d4434959b22de43bc05080b710964a3c42b803d23ca132c84c804f0522032a434c409207a3ecc01690ff200a08243208ff9110e214c42380b7000e0284037916f31de1af445a91dc8193475401680710bda09bc31c84970182213c425885524fe211442b883b13261dbc8ee91e50e82146c25a84cb2132013c04f80c901960a5c14d9141237e27a48d1820f034a28f20d5d41f207a3ecc03885ed1e723cec0d5886923aa14943a3873d0e3647748f282131e0e45bc48291cb2f3a19342ec8f732ec206240b8848c920b084c783916f0d7a112431995ff125224bc44088470b62632487f909904f6577a434d03d1e723cec43491cb252a5e7432690050bb23dccbd597a12ec212341404869888e50420d5d03d1f6600b403885ed1e72) (ReplayFast.packedGroup 6 0x1d0c14b92c9113e0b0c1e9882f2e3502fe32d87330c661114341892712524b244698743082642640009667060102ee03891d5017247743998043007a02d40188009091640f405f916f0176028405e884b10a64a3c45281b3058207d410182112282468c02c96470d660bcc77640bf8c9e010413d966703a6426410b813281730c54021d00521fe010c8ee800909160792021d0ff016a00f4021824f10e1010e0048031007a02e48a081f70916010c8b7903d006a0304427884b24f24a3c7fc86012b89010e01e80b500620024245903d006a03044279279111e010c84c80b9228207dc2cc40b98cc6262a021c1bb1e723cec02a95f101723d8c8a087c503ee07148e58403008605e41ba403d816a00c401e824f2362401201ed1e50012122c05f916f207a02840af803c817f02fc05a80310082620a0afc5d7113502fe004848b21fe08ec87f807123aa479439380bf2132057c38f9140817f01c48ea91e50e4e002424580bf228207dc14c903d006a235406040bf817200c2038c031035e02d40208869016a06bc0188041001240f425191cb006e122c0e491e50e7a01c48ee863304ea45bc05080bf0976213c220888f0ed645043a1909901d2132ca0285d30a4509d601881af0392479403891dd016a193c0208009207a128c8e5803704f63ca40e99099042e0f7c3309140839302d40d7864f00620104004903d0946472c01b84a5093a122c79c8f3b007645bc35e841704f647740e9872303ea085c110914104ea0a64417824b013a573201dc0a1007506be05a8009200a40f425191cb006e122c4a781c88173087cc8a40b58062002424591e3017206dc02084c523ba1cac317845b23aa40f4256826f080602d48f2876b2282080c32d95cb035e42648b780552be205e4a5a40b58c5e1c7405a893b0006175e42980bc88b7478c26291dd0c5e1cac05c80310012122c81e826f08b6175c8f286052282080c32d81af22de3ca4ae590988c0b016410b964726d627d22ebd1e3001200c405c84c5207a116c13791dd0e56122c38e893b1076214c45385d72282080c14c82c08baf0104004848b042e09a484c809f0179116e01888cf08b5156612781ce898b02e418ad2af006109a602a88dc80e3119c03840b9a3c6002424590ff04d202e411dd1dd03cb40f401a894f0b6106be358828d2962227205cd1e30172475439790ff04d218ec0188009091640f414584ad006a56cc06080b50bae21548f284af1076120c36c86b1293e45ba05cd1e321fe09a4004848b207a0a2c01a80b92282057c8ee872b041616c449b88870d5a1ac442991e522de02fc04e949e817300d4134863b0062002424581f712ea21fc4438889251e214c41d86270171057e4c6803081730f7c0d7831522dd01b60a790da806300242458fb3006201b40f2824f02be475481e90ef0d7a02e48ee8213089608ecaef9098847700b404f8ac9319102e67d9803100da079412790ef2156450411d8009207a00b424585f5111a213405c809d10dd0c8e9ea899282bf093c004848b0946472c81e90ef00661af40af91e50e7a599c84c804f013e02e4427884b24fe215c4c991dd0c6e198c8a08297019612d4389415f8d7a002481e84a32396057c8ee87472601079603680311f66002424581e523aa40f401680c1109e231419191dd04261a12191c009006201b47d981e5207a00b424580c1109e223c425928f064613148b785590c0a18dc8a0805104020a340f146378e72198c35b8f01043208f491d8712898b01b400480311f66079481e802d09160304425928f06461ce44a54323a07a479438391e523aa09ec891909901da60b425c8b268603078c146916e83cb002424584a3239640f401980c1109e212c429888f24fe211494788a5132647740f2914100a208042fa91e5098a45bc2ac828d0c0a078a0f2d03d0946472c245866904322b3422084130c021564acc916e80db00c47d980090916478c81e802d04de0304427884b10aa214c462888f108a4a3c41d88a5060245bc0f291d5095a1cbcae3806d23ba18bc109960680db40f4137802d0012122c06088551076212c42788c5111e211442988a5251e0c048b781e523aa1cbcae380490646450402882012c12352c036831703fa468a191c21925890c0613786b10ab24774395832283cb122c137830123ca13148ee872b0c5e084c0f246318cde1b0c26595f12af648cc38c44c590ae00b43a0866319364264027809f098a4504100829700da0af40d180c6898b198c32493ab043248ec3544301835e17d438e86390c6e45048ee91cb23ce0864024970a84eb0f4c1f98d0a80633ecc004848b21fe00c4104903d200a030479e884e847721c48f241fb8062586c791415f8e462412064c45d252901c63a0815e809b0c042ba4009a07a03242208071239609d4026845f008656748ea91dd0012620c8b780a10e6619fc87795cf23ca02ec16088a3113e2314947823b0c02181434140bb85220a3484c9141042e57aa004c071239609d4326903d21fe0024127825b24e245ba004c07123960134ace91dd0c6a40f401a80c908be475413a81b50bb2010c326840308823cec10587330b6254cc443888923ca214c46686b707be02dc00486832132027405091410cae0154267916f03721c5c9239322809b01c48e5827503f60124c4190ef207a))) (q (ReplayFast.packedGroup 6 0x3d4c95b865309123a543b9942b2a3e49545674513836e17545078653119d0c5601e800909761b0c03885130c761d5450a8a3d062a13f438c8593131a01244c24a3d8d86141444d862e862b28543aa92c70e361474ab683fb064e0cccb1b8099062a167a4dcc82f137118ee00480710d461a543174513801212ec038803d0c761d5451e8513258a13f43618719130b164cc7680411319144e289893b0b2613f436181b726e2295c32a804913024c4c78d92970f5a0744bb097a113720f0c4c24a578d861c642c998ed044253f251ec009007a18ec3aa84bb00e21c6c94a8a3d0a92295c9978505035e29dc5564ab9a36e46ec24b902e955b1c7c36187190c1a55441278a671556567c205986119ce0abc6c04aab8d0a102c9b94a6794ce470a52bd92914ad0c561e98315094e3dfcae58faa94af253c97b8813101a2e4a51ec00900e24a5401e863b0eaa12ec38d86f714ae4cbc28281af0e3e28f411080eb14ef1bdcaf881812ab204142ec83e70d0a4dcc97e8e711cee201473a4a3d9276137403881b7045e5ab4034807701d20f9449981810d0a4dcc082840b258628f4533d08d2b9644d252bd92912e918ee03887410d461a5435098b70a9210840d78997129e0f94acf96ad0f425d3497b863b30c213ac8e04a41b0ee2b3a51ec40b25fa471436a8e74932717ac520498dae164d324c5d3cb24a924eea368ac1157a201c49d4985ac3a3cba4bac3e7129f659c5b7493ba8da2a0249bc1cd1d2a4c2c297996f137124be04b80190036622c12649298e1204e43828703266a3c5c3c44905827217a40db95f12cce02ac31881812ab266440e6822f0b52039c99a987e91bb006412448cf8e1204e438285e91d2a4c2c3c4852f119d235650d84b291a71c2409c87050e0617a474a9335261614bcc4348cfa86226e244ec0e3280657c244cc89920fe0a3483c489b8c1a1c6244cc291245922267af82911f191dc6115866f31c11dae863906b21ee34b487e471f8d8619bc38c46af8082596a341ccdf19de204c67a467f950a2b144098ab888b704c418641af8d0619fa021c22307f500f601e81af0012116c02186af06620c02060c8a1017b2134001c0bd00060302357c5db27423a24262c4c52869010e1fd80428baf2e445c788051711010e9668042898b16fca5a4043801206bc22d8043098915be2128e88808700f400481af08b63a2432485db241606dca1a95470d22010a0f4c7c50f864c2caa081e9078115565b68b91100e2e3a22dc03d0e9a06bc3518301a58a30aa021c5db0b765f6201ec009035e00f418080410aaa010ca3c845b27be55e438f809688b7010ca3c855508b5010e2aa80410e9a010c35785d70c5e0fec32a865303023e1c199938d023a578c04b80f90f5a15bc3c1846901d24954700876b18320694650476b900a306a2ebc041098a3a2424485d7286a1e0c0a7974d0b5a19143d68729a71a578a357c55500821d3435783fb09120ccc96280911f0e1c7e9c681808d5f01042628e890bae50d43c1814f2e9a16b4322938d0121155696682210e9a0fec11084c58e0e3a22180c03d001206bc35784c50e9a12ec021871f0c5e0fec306860f0ca60c4c07580f303020fdc96d80ab020a600c12695590762609cbc885d906664e3407384ff03ca0c041e98ead1d3a306476585551da1079667a81e519dd1c7e966874d1d12175cc8c94350f065fe4c0187c50f5a63142af859301da406c28d44c58d5e00f43a681af098a51e42ea81812af2061c022849e898b002402192c5284211b426246afad2a1aba383d4350f061f04383471da0720a6480346af807a00243a692cd0d5d1c1e3da87af0b12617236cc55f0ac21ace33a948c8d6302acbdf46af9d121ab6ccc9434807b06bc957803c8d0b618472f46839e42204c4068eb08c7718ec29a91548cff39ac73688051ccd18ee85d8fe5092e42da2a4c5890bb2152201ec1af007a18e65958180807b1a9c0d7822307f600f205dc0bb227a0a5c84a403d801206bc10c8223252a18e41f28649008606dc3518691150a551c01e46399f32409495491a12d5a449c01685f52f26030231bc0ab0ee118beba681808b3316647cc81ff1efd166610785988c0b44fc89a85352151175e74497612869174e2e98f511f5a3e647d383e5092e2d9a2e9c5d307ca5ab458782af166d174e5858b67041e5ab22ccd1272d5a080458744c5a52a14945c08b79171213ac81991cf092e470225dc28704ae0072253d9851ea1127e0b6811c88b74e9404c44258f5e50d43c187c11309105e04a80990b2e6552180c4170602084c8ed441786021f3c10991d688270f9cb7743d38426080489c43758abe1eb218ccbaf100a2eca15fcf8d1f5e3dfc14682bf1146227c447928f32090c567af821321210c067d687cf1f6109d6b158d7c847708ec7d5820f233908ee10982111f3107964028cf683934be41498291212906ce8b4829323b106be038800882bf057c7b6821321ed057e10582091f5504ce18c820903ee3dfa065c21b07f502fe14c95f881770a6414f907881731014a4040b588821092038d0f905160072027c3e72771010e396872523bd00f69668e888063013c06540098012122c79c8f3b006202d403891d5007a010c020864f0172477439980bb049e074c0fa82170442450405f91cb094e127c87796672132) (q (ReplayFast.packedGroup 6 0x2dfeb11964f0032625c744498996fe493246ec60d0c1e23740f746ddabc6281236dd36b131207ca300c6db0c021b72657c2eb15dd1d5e11383fa8e3b1c743ab8f510bea40e264fc297211d322e2f791cc98e7198c64d493f812e015e02b893e98d31a84624d2fb0131311e020970a984f4ee487a4c1b840608047d54bcd840207fc7cc4baf84c21c5a5c0c0410f061dec5c08a04950716242c988628b5f16bca2845d38bd201042e9841683cb2f340f24a7f94fe2a0a341cbaf0d0530566578cb1100a32ca603c0631f892f36cb6907319e52ecea818e1d1c352dceaac8b72975f2ebc408881519e12ebe66e880f19c12e462ed97c296ff19bcb1b8b7f03dd18fe953890d304219bc31f4b858f6a2e062c9809896ff006491987168d3b4d0caac44538f063c7c36181bb0cc61a74229871296f3176ccb78b73adca1c5a54ac78315292aeec1e8e00956f5a343bb4a8793263e5a53fca7f1022205455d4a7f94fe203c5434a8395862adc4098a8281c3017c0704685a7ea663a2afc55f0d090c8e224832295a306dc5684b63a3b20a948484997932e3eba59fcb3f2386112c7d34b3f888a111c7d54b379faa41e48488abf20d5083655f865b041a3d4258bc5ef162524de49b936f1026201c6794b0f83da07ac306800f03a52c363d794e703012bf6ccc978695b7567c9b94ad18f0650d43d793f50cea3392564c90d03d607b4120988f0c1a563a562c65904192afe32d86350d0254c4aea4ab9ab021b14a1a4aad83d607b400c9658952b1fdcc4798a28ff748dcc5187fa94ef5604a4c4a57866657b218cc3191761276ea7e81f28abf61842af88071d35083631a820d2cae3c8a4cbcf8d054a3d7a4c6c78705f21ed249bccf119f22034670427584ea58b46cc880d1b3d24a62958f14920b667c2f496790ffa1584ba148cf89b625ec28e48ab9556102cacf47f9a70a380a385c70b28ea59dc33f455fb0c23a6225dd70b29120a1a248c79f0ae90c5600c8011012d0c063b9926e84e308fc9e5407191561d0a01ec03d03ee080c87b403da18e082c89c4023807a002418082710bb6008cbe192cd062a12ec36180710abe494c306890509225d322afc5e90bb61b1c1238249096245143e281710022195453e84268923008c96683150f0617a403881b709762a540e681cb08a6494c3318599044252d40c080f701d6104ec3f92468577541464140238bb64e8425d86c300e206dc2ed920b1e3e0aec18a8783254e091c1268609004612bcc1284530a46276cba6431580e2143449b42bb9e3e1b0c0db85db24163a2415d84130f06073422987130cc60c5450744538bb611fc3869475261614bc4c64413803a283c15c978084e324a4c398929060200f4004827100e2104c22992a70c5e12ec30786550ca6285c0c0824d1f0e5382229c41318d23c0c24884530975124640a880f05623382229c071082631a478187830d060abc74384531cd201c4781855f0fea03bc2f495f12bd648cc0b88e1d2d76076ca15913b226e124489a445398d20abc73485c70d86114c3fc87130a36198c33685930f5a1224a94970a8ff339a427f84cb0a924a547308e7b0816423414d82971572657c89a445389ba1b0c229859309fe505c3da44539cd2152494a8e611cf65ab42058211041e47143e784528abf1b0c3c199950ff209342d696e484e3002425d8009007a0c0449486c308261e0c15d92a704e257c4126860907f60044199970b04c2075496292e90f5a5084306855f29450aee15d8f03141e20541588b0a882761ccb4a84bb00e2104c3968735062a473c33182230432326c8cf913b21260f9414b8f031af1104e4cb80710f06233c044822504421ed42b18a5724aa104a52bc0892be2664420948cf932e01c452b8223119e03aa533c61932ed233e07984cb119d295e4cb80eb2be248ccabd822f0cc65d8c9294997ad2a265a51ed167051a44da4cbc997141f2e249f18b6c932f1cb439a83152942473a4c6c9b90ff1261691995f087630ec4af84929860200f40048071125224de544862e925f2dc44018b6e92534b34286d6951d110c56396873123ad0c0601e8009062a143403884bb0602176c49486c7249612c2494c1b70e1204e438285e90bb624da286c50d060201c2482c0232a5e0932286ca150d4614343aa463ba49630aa286c5110a1a25d22ccc9870f5d144e59f8b3d100a2ce218ac03d001201c425d86c3062a1c1431d8513258e4a9c97d8717048e57c400c801103de174c04b80eb0b3256422e9d70b1ea5166638487410d42241494a85490b322d345868b1129262c3a289c63b007a0c5400484bb0d8601c42e987550a26145c494804103025fe43d7814f125d24a601e800900e212ec18a863b0ba6144c07587090f0617a4af880ab03026644aac97f901ce16a4c3f87ae8a27144cac88f091ea5174e25d80710e82265c36186952aa224143509295255e174a482c709027206dc34a87890e0a4c2c3d089293036008411f98f68c77285401e800900e212ec18a86a30a261d540db87050e1204e4c3b871b0c76145c94a88cf120a010403b81e1044244bc0c0893307ce093ca708a6713160e345b181a51d4a2fc42058bf2920b00f4004807109760c5438486a30eaa18ec07588cf8d8603a4482463b807a002403884bb062a1a8c28981b70e1261dc3c1889d2b22) (ReplayFast.packedGroup 6 0xd5c07384d101e629f456881b5151d2816011803b057e1b9439c86390b3d19d69ce8d328c7300f41e9860580824ba2085c023057e1b9401d873d0e721014085827b25d20044009804127121812085c023057e093c14683cd00761ce438d803d166e042c1628c1511460a5c93c90c70b6244e215fc0230cea46c415f410ba00e042c81a42bf851a281415f420d807a18e410642bf804600ec39e801d29d6599c077803b00461ce415f4a05804600ec39c8cf28ceb0a34b4e86748ec709548194757a2d2095481a4675804600ec35b86750c9e1bcc39c83d32f9e167a33ac02300761ce41e9801d0e7a08b4a75966701da167a315ccc5198e2014661428d804600ec39c86750ec61b94373893b04ea06bc3ab80550c5606dc13d8d9f0f02088495b87b52ba6157c2c488ab226a0a348b2462b8cea008c01d87630eae015437381af12761b9412787390e361adc01e893705025cd4055878112ea020c046953d257656fc2af8531140a22ac2c48509132644c43154a05a06244d48798abf23851d8e33a80230076599c3b1476ba00e0a3480c47638ec646c469947638076008c3abc73d01e625d2356c297226919d6011803b0e7a03bc4ba420d807a0834ac945098b121dcc3d6440782d64c6a202c405080e333201dc6ad007502ee35e81bb266a623c93140438e8e03ba01dc0230076010c05d894a808714240218cf3008600f405d81e48c73099c3b5420d841a400a284ce89017700ec01180bb092709ec0ded883002221ba05dc043004600ec05d86e70ea6144428481bd045a08ac19a886f06330064a5341bd8176010c3a98511057d02ee0218753037a08b4115831901d202ec19882748633010c0de822b066225d2106d0071a5a3f520dec043007a1d4c38d803b0376008c49b81bd0926583417785050a2e1e0410683fb2df6016e01f806d2b6e4e3400d805b125216cc49a420d808600f418c80230076093c49b820d01d602ac1fb9263182a3adc1aa966301ce04fc00d89351a69124e02182bf807a167a106cf6d1efe08347d541bd808600f449b802300761af4379864d0c9633bc19981811f0e5384124410b837a3f5205cc02504c24c4cc3e40438076008c05c810b1d12010cacc410b80461a8cacc40b9857e02e43ab810a85d3200c702410b85d2008c15f80b90c72042c25183fb06661e847ff96fb324652d2085c675004600ec15f810b0c7206ec32184930db919d615f80b9021619d42338c488ceb33dc2eb4639804600ec08586432e590ba608580230c860ba401d44938c3604e427986a8821702e415f8757007606ec01186bd0e8e134c32180b902161a2c315931307f61e841fb80ef24c60d5c1a9876282170afc63480b99d120afc011803b0d7a06ec3a3868b0a5a02e47888ce90cea2814373959d035e042c249863895a303bc0c0805521b5281601186bd0c861bcc3a384d303761b7607794b500aa4e7a33ac6a10abe190c3a384d326261a8c04c84170b2e655401f86750dce06bc2758b8d129d19d63a384d30c861bcc2ed98228c73401c0fb8ff4857f18e415f833104510afe15f813303c918e674482bf8266008c351874701e6167a05cc6a3126d00ee699803b01724a7c6cb403b81720f340118d330c9e00ec33a85e9333e50d42d685bf2b4e093c31c871d057d19d601d80b90c720f4cb8a81e48c7302e4b4a86391a6506fe33a8809171100ee05c80231a66193c0db969d00766464a1a83b70b5a1ae43e08ed90c566494707403b804634cc05c871b079a06fc12782bf0046584405c969d007618161e9859e837f5a74abe403b804634cc05c969d0c9e06fc3a3859f179a5d343d087ab2afa4bac962824f0056151c5a68d850c0a08047c68faf1f4e3dc4249803a8173008c699864f183602e47448ced255e1e0c36c822108491b6602086dc817334cc60d80410046193c0db8b0d0f0602e4b0699250db22b441108a04817350d42dd8783333e01042e98225044261dc568907b280a02e2586cd331836008c70d8b0d01d24abc3a94b0d80aa24ec02081b71a7a367c1108b0d0f024adca259404961b010402a8d3d04422c326cfc0410c9e06dc0e995e30f02281269ec6a30d42025260dc0231a66306c3278e89286a16fc3c194b52cdd306e6cf8d3d049e306a70dc89904e934f60118d3d1a65383e36c8bad2699367e0118d330c9e06dc35187470d421a2c2699547126e157c5e6974d0f421eacabe86e7035e4a542a38adb115618141008fa698371c741f382be8e3b1c9439891d8857f0f4c15f871c87a7306c1e942a5a07240641528fd49b2f34cc6c0cd8b00450f4e1e98f7e857f0b1415f88a3111e360489e916d23b20a340d84d8b8c9e18ba6c2cfe5206214d481d4d819e0e447a5e6cbcd1efe083c8934d238bde348a6a5d57d0045351e36f8d43a66a66643fb471d8e3a401a69ec64f06ee060269ad0a9053242f2691ce5f09be39c2359d3350d650c262c983089a072cd459c8813167933de39a872523a133ce198822a8ceb2e4c4078b8886eb0dd433a4b8d971a201c5c54cef8c96646a5c4cb8d1712200c5c54ced80aa226478c4ceb803a0aac5854ce9a9e244da673c81117152dae5b5880f16dd33963248c07980e593a66fc66f249912ce25983ad21ad32ce1d681f29963086423380412dd926164c2957a980f19a4b118065180d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x234adf83fb07ce038c6a182c58dce06bc3c099a91555038e81890f301c6470a152c0b9004606f401d86e7049e1c6c0fa80ed0e8e08c413d82a507ca0aee8d090251e0e457a152c71b03ea34cc07682190a2e4a5416288a3113e2314422928f054a265c15d82bf0c661124aff98c921290afe8e38f0722c90aee5b19168847b2f945f1880517bd06f605c823d0045042e848829122d1038e01a9510817300ec01e80b92c42143401d81b9004633bc0608669084903066779546817300ec011803d0cde1adc67795bb0e2613e423f80ed09aa087c9fa404fad6a39ea01ec21b01d500ee060810b0076013c38480e3057634cca3780230076013c15d8d330e7200f4060810b0d6e06f405c824728b65bf452040b98076008c0278739057600f4699873d037a06ec07180c102162774382871b0d6e093c37286e7202e02e499a8cf31a062afc2848b37036a2b4417286ac8577038c060804f0216008c01d873d13ba1adc0db864f1d2a4cd429785d3004600ec027810b018206dc39e89dd0c9e0aec07182210d6e4cd439c83568577042c01d804f036e008c3278e950a5e1adc39e89dd266a038c06085d30046193c0718041018208841fd82bb252d038e060804f0216008c01d873d13ba1c2439c86b707a6038c1168d3312ee06f444e96670dca4cd20dec10b0076013c0608b050e122c4458980230e7a1ce40de90d7254e33aa0dec71b049e1b9caf780b881c7008c01d804f0e720f4c39e80c10216277438486b7036e193c99a8789037a227407183b71a0628f458b80230076013c39e810b036e1adc4ee864f266a030438481bd113a1e2407183b71a0628f415f803b009e008c39e80c10e72492c2368b3f0bde2dda15fc1b70e7a277432787890e12038c0ca98e7039661dc146c935030106f6011864f0076013c39c83d301821adc0de8b05113209ecaa841bd8046030414682bb1a0606f444c42bb84f62264681428dad3a013a060c2bf021600ec0278709051a015406082bb1a65030615f80c12762008a172c641200d0306085803b009e1c240118739051a03041168d3300ee0aeeaf880ab3322039a060c2bb00460afc046808304425c5c01d8023009e1ce432786e704f6093c1f3810b036e3a5439e89dd0d6e4cd40fa87090e3650fca3b85090ac61d7418682e5147a348c06042e5804600ec02783e70e7a0b946b98d711af10b9689b919b231a0f9c1728d64857f013c011803b0e7a03ca15dc04f0216008c01d873d07f60afc1d8428d809e008c01d823d8e7a03ba05cd08f239a572c89b404f8172083411e80b9009e0a34341423d8076008c027823d0d6e22d433187132732118c981420d941e2dac9f18ce6809f02e41068413140a283c05c820d0826281433f804f02161e0c53f803b08a634cc116822b2be201a402a808d01120c4c195940317660aec1f386dd030224cc0928e691cc239ec5fd8491820a281a229c20d082602e4011803b02161adc32786ed0dd6072c2298713057e1662229c78314fe1c34385847f27b2142453a4413804600ec085804f01721e0c53f85e90d6e190c33186070d4e1c4c95d870b0c4a1f046a4841308a634cc31b80ab09223c5a229c413004602e478c820d1296187450744138216008c32180b914fe00ec33186b70e261c2c31288b508a60894bb1420d809e042c05c8783004600ec35b84cb02721c4c30686632e561bb425284a30b320834291889d0e6a34ca106c78314fe17a4074822d039603dc0c08413030d013e02780b9041a283c3178f18841b03bc027c04f041a02e478c8abf0e62283a106c023021602e45f6849d094a29fc2f4803b0c86198c30386a70a461c2c78c86250f8222644dc8d48809f008c01d86b70ed6013c00e86ed27ca193cac987310419013e05c803b009e3c645bc8898809f093c3b580b903ea008c01d86b70dd618b43278f19157e2c348639007006a1cc40274b0d957e2b463988297166d2afe89c829721211dae011803b0d6e198c45a84f90e251cd683d8593044263b2099ce911d2e3a9c26f8eb8817300ecb4a87350172042c69983fb02664a9c1998bae826704cc7b340b98172042c01d873507630ec46994735ad2a360231cc04101e50ec61fb83b101dd114e2298d328c5f1cd464f91368c3b1cd451e45d78bd21fd44dc40c18ed6030416244cf80da0602165c64f0dd502e6085802300761adc95384cf0ef65a542eb862f09462afc38985230c1a18742c998ed0c722e0405c871705952afe265923b01320f4c7b3462f97da008a2ebd6950216133c3bd92a7004600ec35b85d709f2142c389860d0c5e00f416595f10e2e0c5407545d7804600ec35b85d72e561c4a2ebd6950216133c3bd8783004600ec35b84cb09fe1bac3788cef2df6016c07544cf804600ec35b86430cc61c4c2659695099e2b32268c7832a7109c60dd924f278e09c41e1435784561ed417680410b265012085c10b2d2a0d5a0dfc1bf0bad042e01184d10c9e1814011803b02163d8c1e981e489a3042c01d80231ec61342547d1cd1f5211248e04a058e6a2812146c28d0045281639891cc8ceb3a346cd44d1807a0792267d23b0dd50d5e0858e88851b362c01e410b851a285408542bf844203ca085c023057e1b9c146803b0e7a1ce40858a0505de03cc33a98e301e60fdcb028055099e008caf88eb706aa) (ReplayFast.packedGroup 6 0x164c2b086a3042e0fec0fa8d332246498c37381b501721ac4a0181af23320f944a740b9807a00ec0118d332246093c38d81b901d21d4c1f3898501c624ec162404d80861a8c01d9695009a0854195817b017106be18081ae817300ec01e957b0ea6017c0f986710ce6186c306871b0372008c6998ab901c2448caf384f709fa093c0d780b91ee6060205cc55f1a6602ac05c88ab0a5616245438699009505ee011803b007a010c351804d042a0cacabd875300be07cc30d86170c1a5a5438d81b90a22145c3798d33049e2ae40d7817b12665e720bdc55f037a02e2085d9b113b5013602186a302160134118969507ce1c1c4a7410b809a010c35182312d2a00f401d80232bae55ec34299b102162a0c065cb3f151d0136011803b007a010c3518231034233bcb4a871b03ea017c0dc804d0ea6583428885172ba60f9c15f80cb02f61bcc2c48617336207ca0d0c27b224505ee67780cb0de6185c0608aab035d032e67786a3084a0b12026c03b007a032c0114043807600f4011804d042e086c02183fb1d1206843c19435311e1b146994043804600ec026821b19de087c3d7821703ea00f40dc804301d2023404186bd22460fec50283e7049e2a147308e812626322c3da8589289e39ec071840f081a1114613404d807600f402f8023009a0cc4195957b03e618343388e89098a59ba026c04d07f60832026c023007a05ecbab804d2466498c699417b87f600ec10c804d0b32008c01d803d0372032c38e867f0181032eaeb80f2809b0fec7444043842e34ca01ec17b0076010c06596270ce219cc33780592c46589401e936b0db2026413085931a66625c4c687b5126e09d477b88d1009905ee01d8043019600f4b13867100b2588cb1283270db62e12065c0430076085c6998023007600f402180cb02f658840e480590436087c36d8cef03721af41ab931328120c643da824d10de1624c4786e715b609d42af81af0816423414f91c68393086c10b83f31a66016410d821f0db606e435e8357063209342cc8cb282f7008c065873d080a00ec021821f042e086c3b8866f0d6e00f40dc956933624fd40bd948b1a6648cc16a871f2e4e13541aa88a88197008c01d803d0086068410d821f00b21b6c0658e891e321e0ca1a907b0392623c35c83190499068610d8217043e1adc33787710e2248cc0bdc77126d64dc418c824d1a65032e02180cb0075019630682e4808705ec021803b004600f403281a12b02075c68181c915fa24320ebc1b92c426494482877b0c7e07246578b39034a2b520d0d6210372167c28981c90d7a5664770815f0cd2190cb11964f2c3214b43c5801900c6075c126879f07ad010e0bd962100ca00f401d8023057606fc31f94350392010c38e8b3a82f700ec0329637007a008c0bd873926d607a419181a1159d07a6b8083270476167a0bdc065007619bc0f7801f2c6e008c35b81b90e261c4415d82a51365042e5bb8b6510262dea032c0652c4200f401d81b90046042c3c19435311e16ec35c87c10fc25a541068d030ea6072453b824d0dca1b9c0f4901700320044cd086730876233c28e842909a214fcbb0410b80ca588401e803b0372008c0df85130d4607243a989750d7a0cc467783f304624c4c13d87b52e361b1c379855b0aba12944174065807a00ec01186b72d2a0834681871b0e720c8c032801d11aa53ac327924b0de6122c17f4065807a5a5410683230f06008c39e84050e7200ec33786b703721b9437390170f1214240858d3304620c0c195981b26921e8c00780652da2234a085c023007a083437384051a0600ec0dc821504f650ac1ab810b154205ec5c38b7710262d92191c03d12e90bfe444810b03ea0c8c550404d85fe01320f4c6e50dbe06e40f4963086af33bc98992b6860322ac2af42bb807a0832152c32719dd010e0dc86690c861a6c354403d87620a9401e803b00460f4c3a9851100860aec1808d3314362ab2180c64f161e1bcc35c978685cb185c37942bb87620a9401d80230dca58840dc8d4700870d5c1d882a5007a00ec01182bb00860c043a98517126e55f4209404385760d5c1d882a5007a00ec011893700861d4c28b82e50827057c02c84ce85cb008c01d803d054a58841d8804303721e0407580590db10aee1d882a5007a008c15d83010ea614446a58d330d7a0b92180c3b10086008a15dc35707620a94b10803d007606e401186e7126e06bc3c092b70abe0c04176823b0f6a27d4adf858911560aea180c02307620d5c1529621007606e43c092b70abe1b9c0d7803d126e19a43a3901701da0c04ace88ab2332081c95790f287a719a43a3968287630a9401e803b06ae3c640e483b1120a2a541e982f915910f4e01d8b7f004633bc2b743b19d120d5e1fd803d00760c9c99642bba386082c87942a5807a00ec011866f054a1cf4b4142a5807600f401186b7054a19bc389962730710a961528aa71a650a963378988837b24cc45540b9a38e43cc8e18ac51f4d00f605c803d007502e6152801d037a02e401d80230576085c10f94eb0ea61af428882e599de1bca15dc023017206f4152801d0e3607d407694a90e8e145c11892950c9e49c40e48757057e0aec1f2892b0c661a1c34084490cb23eba15fc2bf20610a960de80b9237a1c6c0fa803b0372008c12786e50dbe1b9c1528217043e)) (q (ReplayFast.packedGroup 6 0x342c05083350359083636986d10a1e2dba0d6c2b7197102f6612961519a1028617f80a1258e175404c882310024f3c191837d0b1e50942ea8fef0bca0f0c09a878724aa0c7405e8b4527be496cb5e93dd2e56374c21f8d7b1e5a15d205ec135049e163c2ea816b031a17942f6820d27be5af49ee82a51402374c6bd91b3205646a40d68497017a21ea106cb7116de2cd410686fb16ce1b3c8d943238baa3fbc0b5838306ce0c8c2c785e50d961bc416293dd09ea2dc45b78b4d16d21eec2e686f914490c8e685838106922a9218cd68917f90bfe963882305fe02641be80a106460df41a48318864717547f782bf857e1bc218ccaa51a150bfe96383c701410afe2878b44827b4ae4c2640a1a58e175404c88230bca04f40b593ad008648ac2f985690ae602841be8d0b057e0c6417f8e8a8633010cc54922b248a05ac9d683191c3e35f4cb886fb2d490c661be8d0b05ff1b441be8d0b20520bfc51a90ce85ff05ac2ea818306fa342c2b485e530ae53847b0816b030643640db80452795028609e92c70132374c922818d0bda0e049e48f9b204e093c0d6802d10fa21ec93c884d016e02848b0827904fa43948d2820908f50a8e1518f131c410b960718b70857f3fcc9f395a6827b04f4963809910460afa162c52b2e050afe2ea8fef0b1e0df468581710baa17945a293170a061bc43698f2b04ea2a9209ec2bf258e0264411880106ce04f47458e3f16e202ee9ef97cb2f06399473680eb1cee540406180ba827b0e04127981d0dea13741628f9b05ca5f2cbc180eb01860bfc71e8bfd1cea04f4642830182ca240c0c942ffaf0616142ea85e52d7204fc859817d2bea46943909971234d0b962c285d50bca2b745b78af716b204f409f90b302fa409c1728b672bea65ea172c48b0a0e5edc0018b6516d2214c0358a09114a0af2162c0e32f965e0c16282d585aa31ec16ed3fd18f90b5672593fd1c9d038e0718af6857f4b1c2ea8099057d0b16ba78c848547267415142bf9002314c6d98dd31b9605947f78b450a1e140c6e3970f1b910aeeb3395208547584c63341b58d9e255c3ec82a282f70e5c57a409985764f7c0bd85d50132208c40c858f124a38245298fef1bc24c5c26e85031bda37dc2e786cf08ee10b40da8be50346318c0b5925b0306041447693d31bfd06d60da87c6857705ec40c8b54854b05ac0c1925b25da0982106c58f2f6e05ac09a8787041a0662151c8eb12ae5eba13ac351153108ee09a83c282f70264411880106ce163c0bd837d04764eec98b850304ea0ae46888ee91a1d09d62c793170f76345c6f494ef12aa4b9496f8dad07723f040d94273986e3ba461c423b82f60df44118b5105722c720fdc6cf2ea905ee04c858f0baa20041b3817b03f605ac7f784dd020605349ef93170a0608ec09a924503320e0c06187bb03ba09ccb578ee912aa63fc6ac42739baa355c9aa8de28477137411d4261abea1a640db81bb050908ee3dd81dd04764b7c4b289572a022f646ea859d1bc50536411814c83af075c4b2420d8baa17942838183041a24a44a2420d80c2133421f86170c321f2a0fdc17b01320d9c0fd991f1f820834ae1850303ba078c11d92df12d621dcb8498cc8477369c7748da8841b07ec04c8fc10b1e06d40bd880106ce0834bdb8b4316822d2496f92b92d5d08365788b4b1dd208342838b48841b2d1c5a08b4d085a14a42bd946a83f705ec04c858f0baa0d9c7f781c9262e140c0f181e983462f6c7748bd883c731647748c5683bb36e47748db683af255cbaa41c995e2068c56b41bda5be25943dd8c5f1b7e2d446fd81652b86140c6f4923f1be506d6941811728e105ee04c88230b1e1eec400817b27be4eec98b85031bba37a46f98d412bf6357a0d9cbe10346317a0bdc82316a1055e0db8a9e81330264c8f8591104605eca1293af28521e9c18e99210baa4ebc9e7815702521f6c0d99509286e5af40dc81b713ca4ecc3f341b382521f6c2c8991f158633d499d81dc82f7026441199211002381c70581b31f8231845a9991f2b864f7c281817b1bea37acc808dde82f738447158e292662389204cc823013205ec0d9880110323b5c5c783b91b5a1dfc9ef96bd27ba3a7475f8d9d04e63ab20bdc09902f620642ea816b0bca0e3c5a993df2d7a4f7492d816b0566060c075810501a2360c6c68a1f2766361c34c92fd1b2505ee04c88231002395440c8ed707161efc5c793df2d7a4f7474e8ebf1d5a57ec6ce409990322f8c0bd809903670df415141af8aca4f0204ccbe32c86163c5f1817b0baa20047f7809927be4c5c28181a1834631d46468c932aaa32520bdc82302bf068c650410b85fa3c12071c3a316b103862f0877f27fe4b7a05dc83d063502e62e78de48133068c580404d8b9a2402021c5d52456158c2fb403d814207ea004c023001100ee4a481e2804700ec01e805f0046010caf5804d25b658d4b1192270c1a186c05c93b101761d4c0748d3301c24dac27e8098817757ac74486ed01760a02026c03b007a010caf5805f01c6588c026815f126e1a0c55c8d32809b00ec01e80432bd6017cb119635009a241417c8706809b008c01d803d0342010c02f962301c657ac13a89370476284c0268f8081c700ec01e804301730fec16e83f6809b084c0d94043804600ec01e8043009a086c02f810b0b12) (q (ReplayFast.packedGroup 6 0x47c09a8e091bda06d443395a9028e160c6f041b38276318c0d0c16b04c249520afc1a3025e4f7c41180970baa00f403488190b1e05347508fef194a4c5c2c184dd0a0603a40b58eb103063b0c92a8105085a047c09a8e33062e051c435886511de1c8c9694015a72a00542de800f14e9053640c8ed6825f20645aa8097829a025c01e80810fc6208c492812f10020d9c0af81a1037a4f7cae180812dc2647c28184dd011201a40ee81e31dd21b3c6eb8a3b1bde06cc1d841e39bca32f46ea8de30cfa15ec7a441bd8f764f7cae196e1323e140c0de92a1020a317c6fd8ddd1b7e37a46f985290b9a52fc0b2820c83434f7cae180812dc2647c28187e3124a01a40d081e31b8237f46f580991be9078e9ef95c301025b8404480691932274ca6981b3820a5b020d0ce5519423ab475f8e9d1d961efc0b2857b081648fc46f415f807a053404b808906fa430401e8097029a647c2ea8171030604141be93df2b860204b7084dd104620041b3815f1bf6377468b8de90daa0ec20afc8231c0d025e0af8823012e0d9c0978357029a17547f7850303d206ca0afc823012e0d9c0978357029a17547f7850303c6317a04bc14d104617547f78503012e0d5c0af409786ae0534411812f0baa0d9c1be8fef0a060f1404b82730346068204bc03d02e205342ea88231fde060c01f850306ae0df437893df0bca0f5c9c6811d012e14c413a8a9f04420f8c12d43c590460df40978d19078a068c5f143d78bca14ac51a83d384ea2a7a1e2c2b919410d5e9ee814c84e72efc5e08ee9178906861398c3c82bf04bc9ef880117c606840af4015a72a16f49cf801514e90c663f487eb0f761efc3bf8e10825f00f40a688270fc617547f780e924aa04bc09a86d7008504be4138381029a00f416a987b27ba1bc40b585d51fde060c02180e924aa04bc01f8349023a28d454f8cfb0566345a16ad91f01d250a20ded91f1c0e06f46d642a5872e4482130c183025e647212dd11d140508362ef88f8835b208c5fd40bb8e461142021d8a901d2010a04cc1652e1d00f696380991046373c96380991ba20f1415293df100202649638819104617547f784dd0a0600f418981ad06ce0c0417f858f0bca0d5c36785cf041a0df4bbe87dd12aa0c6405d816b2bea1c5405e82608177173c367977d0fba255407280bb27fa0b5463e812102ca5372106c52b0baa179468583810de2083451a817104ea096a1abc3c501324b1c6e342ff9ba2371c13f8dd31b8a3724739893084ff39fc3dd827e835b17547f7850309ba4f7c1b3981d035a055417f810506fa0d5c68586d31b8e372c6e283b18b9e52fc47688fd0b42256c3ee430197fe2ff45f98bf527fa0c0217fc5d51fde140c26e89250b1e4f7c1b38fc1303a05540ae82a3020a05f408a83572efa09fc17f8c7b18fa31e4ba0909a85ff5df413f85cd0a52047c17f87dd12aa039445e92e5063205944848193068a0ec423a80c304662a2c0599422878b4f7415243579d1639f47318e752b4a39aa18cce3f1c6a38ecc9d8e3684ff39fc6f2827f1cdd0c065ff8bfd17e62fc45fb8a2917e9096e0a28f9304b63dd2106cd0b0da61bc410642ff8d9e371a13fc6f9165a07ea130c1451fa108360a28f56835b1644a12403d903200f2050c7bf2d2500f69638823007a02646e7403d807a0a9441192c701421e9c04c93dd2d7a17547f7816b0bca02f438a81ad06fa342c378820d1e8a416c13a8255230906b6b5e80eb0e2a03440b585d503064f7492d89250b1e17941c08261035a0c0419582ff04fe0114b95952a860317542f283371972491417c87e7008a5d341ab811c84ff1754195827f03960bfe195956b07864f2c91542a581324b1c5a2427f82d60a141e1860931521b140cd41ada75e3f041e140bd9af635fa01ed2c7014200f4195832d035a0df42ea8fef09ba1e9c3cb858f013217945a293df0a0603ac06180bd054a09fc167886128250a9626e832d0656140c07580c3017a163c98b93df0f4e200415285491ba620d417f97410632048418043578c1e5d24a7f43018186140c26e85d50602060c0b081930e4221e44b6887511ea1fa4c4c87bb0f7e3932180d4e1271a53da17fc4dd0a06030c05e93df06ae0c7418087230df20bfc7e643019fa2084c90c42a5850a0b3c055805f29ed02f66128cd119c602f45d58cd902420c0201ec1ad06fa093c41192c70baa3fbc05087a70b1e02645a28503262e0a94b95827d04fe03ac01e8cb92fe20b3a01ec2a3078a08b46e9957b1ce63ef482291f3220e00f48ba42a5a58e208c04c81ad168a17547f7850301421e9c3ce8797054a0c8e1918cb887630ec49b693371c910ec670b8e151c1a5c3c70c43579f76084c8f843238562354a152c58f262e24949ef85d50bca0cd4ab580eb054a08540e585d1057e060c9e685b91f210afea7097ea854b0a14af2822c835b208c96385d51fde028404c8381035a0cac15f85d502e2060c7f78d0b041a0a9217fcbf500d6396a152d8031a1617542f28a9f1ec2076654d8ef0835b208c04c92c70baa3fbc15f8099258e17547f780a10f4e0e040b887970b1e20040d6833703b217540c185e5146a01141bb9257023a1834a7485310aea2d149ef8503087d0766685822d153e07641f680eb15ee2dc45b78add16ae04841d49337116662920d6c099258e) (ReplayFast.packedGroup 6 0x2bc2317c1a51b7914ee2ec97350832161ca1992c52e163d2a284c5db0a1649a2200d6b3248d0cfe8c9833f22f1082604280eb01e613fcb3141f783ee0824b7c4147a58e051a1bcc1ed2c9e5d0c30687851e3507de7bc81f71f1109cea64985a828f1004193862f242217642e185ab2df60de40b894b5028e0cc4953833304e60e0c6618c5d271a2f7c7018d5d1b5604141898e050f76181c3bf8f5d00461f4440188ad115e1a244b387ed0a121bdc29d8eb31d8a1414a31806d01e514ee2be853a84e70ccc1bc934307ee03f49108825126a184402282728c5f051c5a7461d83da07ac30c87d2828f051c200d827075e05c41bc8825080265fc96e4401b2060cc41bc86110c5e060211ecad915d22b541d3861d123d051e193823d0c7e100431f8581047a0cc41898123254e06946258c29194a3d7445888af10da259c8ca8b0119425bec082814700d201aca8d80f28c830694580463f847a18fc1998be88c7f08f495386410c7e48442ec85c32df604141bc8171296a17741988313024a0ccc5e78bb1183a303c609877f123e14a42bc88ad116220cc344809b085652fc29c8f8b1812102460c85930d425612320c23d0c6d18fe1998ba48c6f0ccc573462fae9a09ca11ec23d0c5e0694627462f847a4a9c198862f034a1702317c1a518c631043128c20847b0ccc5e8833306622e645d48333254e0c4c11e8be50c0e2f2a316cb3107562bca312cf5d074e1876459942e8c0f0494b5593368be7589476e45ef804a006400880210bdd037e06f89e68bdf5fecb86427385020a2c12086ea82b724f493e85df02b50836373851114a20834be297e1258a09ca2e9c5d318a1177e00d8e5c8ba731049fc8c62847b17b4953823c8ba31fa4a1786fb188516662cc8ca5101232822e0cc61100a4a9c63145a5a54e60f22cfd23b1d69167641294970d4251f22ccc80f100a328a2c2c4e517ad15bebfc8c4702a9104620885388ac313bca9144d38c36188438884d28abf0184494455d89d656b22aad2fd2cd64de22a5c51b01e505ce0b98ca88a931e9c16745378f2a4dfa228ca3f16a905ce09485eb02e64d5c0cc82d901b218643af84508a5f6314075452d8c121702291c785272d003ea3b86a331c2194c94b912f001e07ccb4e451396862d545a893f9165d07760ee854b0505143635097ac8a131dfc1d3998c822304441b044fda52a4dda0c7c3bd031d04f609e919489ef58dcb27874c85771c043f2418f831e0aeccb5417b89c666fa071c17b01c502f638d80bc89eb086467244d18d221662226c5670899133e40499bc899b0cd486f412f89be04ba099c6750265131601683de80cf04dc03344a5842e1aba24ec32d2acd08de2b68236892f00f40c0448f8c2e558a23dc5670f910b5e34582d688c70c9c888445386623cc2228c53117cd08161029306889b156c78d443f8f0a3d0221dc80327f9094612890c2884b081478e432f865e3e12209d4eb2e7243e2207c08d21b90c6637d8318881b4eccb058ed6804720040114405956620941e5952c8803069463543f38dce14442d743e7834632421f2c24f07ae5c6c84043d7a1c243421e9c1a9034a321a1e2c6d522e50ec62bc8b4c86af0e2c41843178a2e44a2180d255047662a217fd7d323f90b763b28f5285ab21c454f41fb901e07ea151c4f10cfa1004226427f902e435c53b41e382ca078a12ec39904b909d6b79857112c509ceaf8828484c3051c98a85f0841b14444f641fb8b9247f427494ba83d31b542e787de83c70e7cb7341dd8b9e16920ded0e9230d06d62c08282825f102c2e5812e8367435c3fd41ad8e7a435c54f415f900607ea04bc555012e24ba01ec03d259904be216892c8177418412a9188817311dc26f8536812f155440588111725010e63682a2807b17941b38801007a209c2ea8097008606cc0af93df035a6484c8f808901020b5426e85190a065b840da8dcf037a02ec05c827f0a5204bc7368e77091e38fa097c0bb04fe06f409792a1020a371c36781fb07622554c228e5a81773a2c05d8e6a837b31ec6438c7918fa31fc5148c84836b05c41be8d0b0de2429c36981d907a506b69ef85d5100220640d68fef0a060c02097cdc71ba2314c6e781fb12aa4b9499b8da2817738f47438e7d1cea026464240439032057c9ef812f012e1754413803d00d220042f283670366208c7f7858f09ba140c0da8a1d02fa57d40de977d0086371c2e78dcf0d9e1f744aa895d11de23940ee8e651cee160c05d944c83bb173cbbe86cf0fba2554972850327fa25446ba40438baa3fbc2818dc70086320c16e8c86808717547f780e9008608ec92a41bd812e1754413837d07ae342a0dac15f104e17544118fef0a0613740d993df012e20041b382ff1b9d06ce9ee815f812e209c5a2414da6da36b205cc5cd017104be4138dd1012f175401e880106ce025c411812f27be057c40c858f124a3fbc98b84dd0a0605340d980812dc206d40de81051bda1b3c6f083b11bfd06f652996c0836b4f7c04096e1124a01a474f8ac71d9a3abc76096c10b9a102c2bd81050a724b04bf941b3812e057c40c8be4829b24949ef8069029a3a845658c1d1d625b040448105022e33e4767867d2585057e09793df1046025c2ea803d10020d9c0d1815f1032163c7f7931709ba03a40d9854518c604149ef806924aa)))) (q (q (ReplayFast.packedGroup 6 0x133460943158f7617242bc89610efe2f42139c27309a603ec06f806d07e25cd41fd881b10024b1c1e58787062a17462ec818b31b61624a1981df25d2157c310824d0dd65aa22afc5d9030e16cc0c58933026254fc1ec80f2862b0c540d28c5718be1604ab8891525ca174a18acbe517b22f845cc84ef17ba59a448a8bcb25ca254207dc0df00da0fc41fd881b2df652d407d85b30bb65b942899735062a0f2c316953f0f0e072c075811d248e04c42af44d381be165c03693f12e6a5bec49192d12dca16a4c609247296a0fc41fd881b258e0f2c3c3812d1a9a5b1c26998c501dd09ce2e4806d07e20e0c1fd881b10024844bef932b0bb2047c139863d0b02318c62b8c5f0f761744ab8463d973e2e9c5cd8b9717462e84266c77f0df613bc2bc866684e706945f28bd917c213bc5ee867517a1047e06f92110bb216acbef806d2e6a0fec40d96fb258e63042cb8923021e4fc413992d1023e638c06984cd0a3518de271817b0df2250439b45f38be61f5222dc013004e03f422d44bb83de588c30b972b09761eca316d5af0515134e036851b0bce4fccca18cad2f1109ceb9a84d301e600a4044823f04e5047e4f3802902f2047a2e8d2e70ba10c56316831501d603cca8398e309f2598cc2d92e90c1e093218ac31504e6093435e860f0c0a0a2a316d3990a1609cc07780ab2be213ccb01456f8f7650bc3f48dad0df6359a239c593011a1a9c117856f08e65ea2284c63d0a11144e20193030271132607580f30992039a1d8c08d30010e9e31b93f881bf4b1c06f41238b125a9a06fc0df02464c9c57840df86fe01b4acb80df02460dfc1d381be823f08fc05940df969e0ec40d28123023e0dfc036862d2b2e037c56b98bd169a15e45aa8b510a262d2431bcd9512d5047ec37897081bf0dfc0c094b50b6616e42ed96e502464c9c036959701be1e1c08f8ad68c5b048c036932a8a9f1e1c2cb812d317a3f0423ec30f07eb10fcb1343b182460dfc1d3c06d076a206c1fa4123a58e048a166cd39297d048e0918b4082bf057c2a7828284c313bcb344123969e0dfc03682612b2e640c1668581024618b45c9877f167a2e3c0df8b83074e1bec2e384ef0ccd0b36316812304c2640c1bf806d2b2e0b343bf8b3d15ce2e3c0df8b83074e1bec48785c709de0ec433342cd824618b47054261824611f458041238b9211f4316837f04c20b3431b88050c822bc4c81877f0b0219cc1ce81228ce71dfc5ae8b61166613bc37d83a70ccd18de3168b54859b0b3427d8ad6859b11f4578426186fe01b4acb8637059a11f43dd877f100a16042e4837f00da65bc13083af07e10b3623e837f00da18dcacb837f059a1eec40285c90ce519d63dd877f100a17242bc8961074e2f2a339cb4d0af265bc3bf82612aae2b543c683a712c109861308aff29962bea329c37f0c8301b4acb46378c5a11f41bf806d0c6d047e036811f0b2e4b44caa99748c6f0fc41d78c6288fb069423e44cd8d4e5afc266808f2856547a23ec37f0c6e18b44128b5315ae06341bf806d255a53eccb78b4d0af22cbc5a883a5100217245aa847d169118de03683fa8c5b01b41bf89c48b335334578456f845610fcc7045618c321a443c299328a4701ecabb426184c22bbc1d3862c89fb1ebc4108c470fa912ee25d9696883b164c29142e985d23802200c5970ade1ebc3d892af284d09861d4862c828f171c2e28de482472d445a48b5509de048a08fc37f318101b603685610662047a091c5c72a45047e5a98b0700da047c1bf882507ee0bac963954b264e0ccc5a78b55100a2d043128ad680db047c091833100d9048e091811f03ea194c036d6fb06fe051c1999483318a14bc077803f0a2e016c27e806d0f263e1c9c641e5822e1074200411f86fe051c193833306624b1c08f8599320615840f28cc5161209845d441e5900255240f24261996a4b1c66185c90b0233242f88261122a4b949b68cc68b33047c96383310666481c5d44123a58e0cc452b411f8246158408f8b528ac30cc4199837f028e5bec97797350bb2615ca708561007e63144c54561adf60cc41bf81470a5d14ee40d940c823f047c11ed2c7169d047e1938b410246640c1bf853b023e08f44078b50847b2d442c085c904c22d545a4877f073a158208fc333023e203c5f0411f86660c9c1bf826117c2047c15882ea823f0c4c915811f047914ee0a38b4284c305ac40d940d030d048e9638333024614ec31b82611c0660ec0d285988c6f14ec9638b8b0a76190431b453ba58e048c33982610a7519ce55d8803101e381229dcb5102464b1c4078b4e82474b1c199812306132f8c63081a51c05048e9638333024619cc5f04261adf60ccc1bf80f706620c9c0a385e90f0614bcc6295e100b60c240774123a58e0c9c29d86750ca60cc4b7d837f028e631407784dd0a5e01a429d8105258e0c4c091826105623572130c5c90b02098233acc4f034a36aa29dc333064e2f4432983312df60dfc0a397350cea631407784dd0a5e00fc1c192c7066619fc5ef85c917a61ef45f28b990efe5684b0f8bd70af214ec5ee467f8562265233ac32706664b1c1fb881b17a22f7c5e98b990f7a1724092839b02ca266c5f2877f26da56844b58bd710ee14240c98bd9018629bc07784ff17b519ce7008671834a317a329d2c7066618fe56b8b4f034a) (q (ReplayFast.packedGroup 6 0x14cc00e86250cf2329a303c0f107ee181c34586830d0d1a2e00e85492cd215e4ab884e90d165f7c697468b86f605c429994b5164a19d469d468786f615242bc8533003a34dc59497df0cea34fc342d7191a891a0e30380f10d030dec1774675b1823ad2303c0f1003a1524b34857915a65f7c5df84ef2e322f145e083fd176a181c5ca44f38b26145c41286a10a1a1d4c35b96c881e32c742798d0701e2345c3bf83f70a9215e42e285330a52177400e8d0926da0e744b59523096e30bc07f86791a1903c61fb85490af2171400e80f10be22454972936d1a56349428b867481e30fdc2a485c50a52177400e84dd01e234dc6958d4526da10d44b286532a6e30f2329c7bf0efe194a078c4dd07ee14cc68c867501e230bc07f86792a6e34c233cd4ed0d4a02348459399285503c600e936d12d621dc4b287bb09ba1dfc2a485790b8a14a42f685dd024a06940b2946b319a241c21580c308ea5f14078835d2492022c5e046758a923494694953718660694a8b8bba896f21dc0928165032612dc4194653824a0594bca835c89e7341c1fb85490af2171400e877f09e6349468c87bb1642194c61983a9034a25845dd84dd274d194e1fb84f31a4a1dfc2a485790b8a007407f8cff011a25849cc84ef1a4d13ce3bf871b07ee15242bc85c5003a0e74a9184ef09d22c746878d111a1a13cc5e18b9087ef194c33a85490b8a00741fb9325122a4b9458d801d12b22c7a329c65307ee15242e2801d264a245433a8b1b25ca00749fc8b208ceb15242e2801d07ee4c9448a92e51a3219d49938327265633ec4a893f9186519d668c85490b8a00741fb9325122a4b9447786751a0e4cdc61746758a92007433a93f912b23474bef83fd1a3e29bc69046758a9233f4175867930ea62a21fbc3f7163913f60b592f3104a0cc427e43f78cea345c41283f706f6549c61743f79a2e209400e8c2f02d64bcc92d83f70cfe0cc41f48ca701fe07ac67e8d1d07423efa33fc82501be13f6268800e81bf007465381eb01be4a4c27e43f782d64bcc41283f7142a0e0c68c87bb003a05ac9b382eb01fe52d469095fb1a3d19d633a85f9176d181e4128d190a9200741bd83f72b2e28541d68313194e181c5dc46759a2e1f8c33a818d080b0bbc1bd84048ceb040c22085330a92007457689b5136e190461b84eb070a1d944128a368c83176c28897cf0c8e01d496880148bf306942a4cd15329a15243208d151a32163cc94867527ba4eec2fc850319f60e5c3dd801d32a21fa44b488f5056634fca268d448ceb3454c94973e8c8334542a486730cfe17e42ea86750b1e17dcc7a93dd0a0630dc3208c388cff174c68a46758baa496461e45498a92345433a8983179119d668a85490baa00f40d192ef187d19ce0818c2e8a9361cc68a41f78a9207da329c3ad064e4ca2320cd1908761be44988d128c7b1724b78462da4b624ca30cd31f1f81174e2ea803d25dd1746068811088e701f4a2e967325a1118623984ba88ab115423085748adf045ca89455f837652ca297c7910c320c3c18683472e8d134ec67921d0e66485225dd2090e4e1cbc90c44738e461ccc907445b8e4a1cb490c414d825a30c40a643a7afca190ca42437fa4965f2218cd24b222d09ce1f994b480db194c036414d825a458c183406d86fe01b207dc787025a5b7cbad949081bf3e8cb1292d8813319bcaf5962701d501b606f806d01320fc41db83af07660bac1fd83832c922004c81816b2df6496c07d8187020a24cca1b85c30baa047c13984731c0618b422d85810be2245497283a70632053472a43a79d623b3ca248ea084e705ac0c385d50b86592407d943724b624cc0828383023e11cc13983a7076225944b586890136116c25d8df9099b1604ad544bbacd2133222dc4dd2a6e04ca1d8c319285e36b21d3ce05299e37fa139cbe517ba09cc4b2831917c109cea6886890a722fe45ec944917ad047ea1b925b1266538429790db318a02144c540fb8c2a06dc31196a0813303ec08f84d304e6037c03683f107065bec08283fb1036200496383b1074e32747548ed1182e3b546cc8ec71ca2178c090809927f214a42e581650f7e3aec4b2896b120e1a2443b8475297e064c9f78e988763047c03680df07f6206c1f883cb0f0e03ecb9a92c70ba10e9e08f806d01be0fec40d83f1079603ec26982732df64b1c70281051c020e9c62e8df91bb6379c6ae94bf11f625421d3d38d29c21e1cb9a859304120ec408e84bb08b503ee07d811f84e6037cb7d810500da0fec40d8801258e4844bef932b023e17641d38c9d1d523b4460b8ed51b3238bc763895912ca259c4b48689115e23d4a5f8f5d2eda3a64b008cf0874f037c90885d9023e01b499597df04e60fc41c196fb020a0fec40d8801258e2f7c1d3856f12ca1a246fc84cd9bce3574a5f8dab1bb618942398cc2874f4b1c702427381be5cd403683f107f6206c9638273099a134c2e983a70bb2636c2c494330b12062c1e5878703be4ba42af89af034a27521d3c5d3099a134c139806d07f6206c400862d0b0206946528c9318ea32841d38c4a8c5b303c5f78c1d18322f3c60984ef199d174e26680fb89a603ea266c27300da0fc41c183fb1036200490897df2656047c2e185d9099a16040d28ca5192632846258c6b09de1beca6b44cd981e307460c8bcf17d2) (ReplayFast.packedGroup 6 0x37e5a880df080a2004036801d1c0e1694c1e85c91b7e0c948fa89a70f7a0db46d68c5f0eca357c0f188c1117a21dc4aa98cd0fbe07a406286cb1bd22e446f940df97c219c406f8b5114960f141db983c878b005c0b585eb100248acc548f7b0ac615a42b980d9307a1ff4a068a672621037e5a8806d298e317c993816b01be005ca638c5f16a2357c4be816b1c0e01b400e8a4b1b7e538c1cc844526ea153423985db1bd21bc41e2447380da00740c1804522491116a638c5f16a2357c4be8dbf073201b4a71816b1c0e17245f08581003a0edc704942f0efe548c4b284dd12ae5bdc07795371bd2634cb4d8715296a0fac8c44443802e0cc4c15440596a2005c703806d003a292c0818c5f080a36fc2218dfb28be5e5c6f499311bb9110e00b8e070206317c2028dbf0f7a0594036801d149614a42bc84431bd264c4c508ddd1be60ccc239444380da00740818c5f080a110c7048a4b0bb60ccc40d89a707c2539c1f24443834e373c6af8017080a36fc1d18e07034a2f84199859716a201b400e836d02ca292c8a488c31b5a29746f498bd28c24a848da854f0bb60fac98f4405a98e10146e78b510b4a381c1bd97df29f637a46fd92a71c1206043dd8d5f020a0eacc9694491be619d46ee4405879a069c6e7440383522f821fec1a917310fde00b81bb29490f8eabe825687c3005c2cb93f102aa4bc40c14397804646fa1c7c017149e04e46e8810318c20e3c70381a71c0600f4ae1991f28f264849ef8503030a37ac4008e0b1bbe37d46fe83970df2506497e914b1b5d0e5600b803d0726060408a9246871f04e46e8810318c25fd40d38e0286fb0df400e4259af36007209cc3331ac204e4662822980da0aa400e4139811208a47e08138845302240369015003e0ddc30682291f8207ca114d01500da022400f805f02b104e6044975702b1007e11798550451005e00b8a31003e09640d4899a803f007c8848139071d007e4bf8a0d003e592412c82b3034e274212cc139149100961ee83e3233d005e00f897f0a261884309806d0dde009412480168273007c4bf81390a06249440c98b6803f04e42808259003e25fc4e69649072a5a04540439592fe144c310861300da4a44379801684b3007c4bf89cd2c9209644d884051519096600f897f139a592412c89ab080a2a0212cc259003e04e44bf8a0d139a592428285e70806144c1ca968b12de10141e48a5914f659d427591e9074a271a1cac97f0a26096400f81390a0a18843098ab1134213ac036801d104a1bcc4d788050daa484a12cc01f12fe2734b2498fd14f22a5c4e48405034a268a00fc97f139a5924c7e801f152e069c4e4401f92fe2734b24801f1582069c4eb401f87ee0f344bf8a0d072a007c12c89cd2c92144c52a4259879a0fdc09c897f141a0e5400f880d0afe583437b89cd2c92179c4ef84eb034e199c4c8877f2d162702013c57f2add007e2f0813912fe2834b0686f7139a592428285e70806009c012861b003e26ac4e7968b12de144c1f08a5f04b207cc1e48aaf154604943f68529081615ec4b5914323d220cc0ed844313c23ed21fbc97f139a5924b3e43e18f762af21d8c4451f71005e036801d002e184c94b8a9e872700f4a074287a1f2007212bc257050e00721c7c9bd034e2922144c3e10045096652f877f158102960c880a4838f0a2412c801c81ff03fc6228d6f072e35a207fc0ff072658ca07fcc77072a31ba078c389070e313206fc37b2a2a0ebc2e89520803b00742a485ed1a3627bc4f880f11a16206c06f99a3264e4ccc9878d070f861f0458e80ff0fc20cc425f40df803a346c0788d0b10364a9c3c189f113de165c19989a70ef6285c0e38d49163a4fc4c4e80df065e1a444c741c790360c920c2c18b11c5036e53e94e0803b2c7400e8549038e069461780db1a26636c2ec87e302d6496c0c2964913de1a6200ec0db1a2615240e381a501e2342c1fe854502d64bcc299837b01b6344c2ec87e302d617ac1c7925b06ce34642c483190a9200741c182eb07d2037c33f94ab076202344b28957134a1d941fb8f8e8a8b1524cac81c687fb03c4685837b06ce34642a481c7034a160441283eb07fa15146198c3d050630da2a2c0f11a16036c68985d90fc6152400e85eb02d64bcc52d98a9071e03649ba89ff13e627eca4e89ea8a6730bc4f889ef1ef50ff606d8d130a92071c0d280f11a16144c61783f793de632a0e3cbb701e2342c06d8d1329f662f40e39665163a03c468580db1a26045c4b7801d202a329c93d89ef022e25bc20192830b161764a2f979711c65e942a2818b07de0fa43d096d8838f036c68980f11a16243c61740f1838e152206dc0db1a1615240d48bb70ce6036c68581a70a91036e1fb8d0d01e2036c6a68b1c81e32edc2fc80db264e30ba06dc01d01e20dec683877f01b6245497285331a324cdca1796c527ee0e0c1fe8d010df2130468243fd87fa30b2299cd191a0e007406d891525ca5b1458d40db81e20fdc2a485ed003a59a430381a52fbe036c61a8b2307fa492206dc549003a181c0d280f106f605c42bc853315da2c94a8a83af31525c6459380db022114ce00e85490c0e0694b3480f10af214cc33c957109d230dc1fe8d3a8cf3152400e8c3d1a7e0ff434245339a0e152430381a501e20dec2998c2d075e519c07f45339a32))) (q (ReplayFast.packedGroup 6 0x1ecc2b3856b069d050600b840f00da3f0c052801d039e05049f298510b121adc35c86bd091e0f5a12acf0d04ce3bca0a0c06d0282103c00e83d70d7a4c043d74141881e01b4052924b2e2e252c773802b008201b400e848b0282462c8588f65082e45f20a0c25520c6413c7f58417205a05047f5441791ae1aaa207c06d100233bc15b83248247005c036801d153e073c25f953f02450ecec70877100ca14443a9412387d20fac35184d1097e63840468077075a0ecc091432f81125f843a3823086433bbc1338efe824701b41f483eb19de1a8ca3b84d131c211341da81230eb61ddc30f86f30a22176c323934b2f890b5655994c505aa0c843c1810307950c8600b806d022e045455988250b2e53f400781cf003a525c17698b3285a1a54c4e87770c3e091c54f8acd1f924fb4320841732e90b560368ab3104a007495e93832dba0f2c176943504fe0b5215bc0172fca1bb431186b72a8d081e224842483bb187c55b41d9abbe05620dac06d003a09548959186814b037c052803d00da0074086880f055a3582052c06d003a037caae80391f42029496794e729ca0cc402082ad02aa0ada052cfa10072037c0ec83ef00da007415680a5040e06d40ee92af06410776036801d04aa55740ee9182864301b406f955d00723e84855985525260cbc15bcf691795081e0ec83ef00da5574925904b20ba416495798551fce3da40aa8535250a2f72052c0df00da007415b8fa1007207641f583ef2aba492c01e86770e661c8c10383212086414c82d901f081e3f74052900f225a03aca1040a58cb60292207c40f2a150c86036801d1f4200e406f81d907de557410387230e6619dc15683eb249600f412a81b52b1245fc8c28321081f132c07492310a350c8600b81cf210603ac0c88041249e3102103c1dd0071079662b81a517b10776036837b225506d6036801d007a2d3c1bd81e503690766036801d2aba417c12a918700da007415b81d91422486c3249293252e0cc4008988d07f1076603685272cce0fe41989205160d04e6a5e8be2821b0ab46ae40399f4201b400e8a9f0072153c19288010f06652201cc5450a92037c7d0803880fb44141338ff6807301b400e8a9f046642041f5803d06ce0dec2a680391bce380c6de8c5d0b9e05943de97d51036255470288bd2e4900e6207806d003a2a7c84083eb0a9a0dec0e783670072314462b8c6132620a0c62a85792f2e316a01cc06d003a557c207837b153e08cc1b381e5027200e46db81650f7a47f44aa895d117a026c1a29325073637546a68da68073103c036801d06f6079409c81d9153e0d9c01c807d040e15ea03ec105022a045c0878dbb289236d4045807d07ee03aa01cc017027601b400e8a9f0466073c1e681650f7a47f4c98828303ba25542bb8579117a4fc41a2839b064222dc42e80390a66045c9688def2ce6376201cc0390219079600b81cf06ce2d4c5a48b4332620a0c5a38579169a176408b81e50305103e036801d153e42041f5854d007a103c31f454d86f601b42a6458b98a218bc5e9440f86f601b400e82ad081e35420ecc37b00da00741568d5100da00741bd955d153e076415682b70b1606d4207c5a5081e35822d2c03d1ab9103e15b955f23fa257404d9325081e375465e8bd9011a0514843440f89de13345d4840f17ad06d601e836716a62d3c5a48b43036a2b5a2c5cb2f1e1601b41bd92770af6628c928457b80da007409c837b007a517480a8cbb198632f4c988cb68a9f4a9c19245458a92037c7d08544864b00f4192454580da0074aae854504ce40a22a4c06d003a3e841f79081066201b400e80df007a152415b8cc28a930cc4036801d01be203c15b8cc48a8b01b400e803d21d6151419882b71df9151687583ef223114ce1338fe28a43169c2d981828a2701b454f801c8a033b9ccc39716897f0cc4c254473802e073ccc944698f061e1c1e1442d802e496c9768698839f055c0e78a2c880b0a1400e41cf839e10142164445826a5bca1b4c23506d245ba216c1a7137510160e7810303522662201c7c530110b7e2ea803d2ab1073e522803d037b06ec0db973529d600720abc623037a185403682df00da00740dd8156837b06f44ec806d003a0aa450541bd839e00f45228a4f00da007431181bb036e06e430a833104561a8c06f86ed101e1b440de42df904a1bb20e7c06d003a06ec0db94ea812710140c08405149a4c9c0498d611b5e380c1cc8581039e005cab98b52839f2934701816b01be382cc1e93950f7e1dfc6f5955f2995018e036824705be455c30b806303e5024e202932700da007406f86d10126091c2a68bc705be185c1f497751ed1024e06f806d003a1b449938403002e1014526816b020601b400e98a92a324dd4915805d01ba158c2b881830bb63e842908a9f2496073c94b8649066211a40498f68880b05ac08185eb00da007406d84052a3248ac08e85630bb20c641628a9e880b01b4993801d01be100e1db82ad12f10c96c1e82e91c05036e93b98a301b6091206fc32518be037c2e98e00864b005c2018e0901be380401e8a4b0baa0c945f0991f28f220045a8925d030a140c6ee8dfb1c0e37cc2bd8529085a51ac6d6861925410c9619280df258e3802201c0df30e63802192c1a31b9d07a6306956481bf037c6e7840301be373c08181a718bd) (q (ReplayFast.packedGroup 6 0x454c51824724ee151430784b1095e117c2134307849e0c1a146c0210519167601191e28b3701b400e89f721f10e862ce83a127f2166c45f459d9b225f5220cd7cf0a225f1402a84f7272a00e42c4841908a6436a2a0c1cf0a81065628880ef01aa034401c806d003a429c209912507d206542ce90db2729005e00b8f7a830b005c0c2411f802e047a316c0170c59157e00b855e8837005c20d465b802e58ea06ec01701b9167600b859c82e7005c0b94015802e0052060c0170181190600b86b284e3005c138463b802e264a317c0171315188e00b95468c43005c920447b802e11ea229c01708a5186e00b92288c33005c9894615802e1e22309c0172a79181e00b8d488bf3005c61d45f3802e65d22e8c017288d173600b88fe8b4b005c9e54599802e1de22c5c0171f9d15ee00b99248adb005cc9f456b802e55ca169c01705a5152600b96f48a8b005cc174541802e632a299c01731f1149e00b869a8a43005c99f4501802e517a27bc017273d139e00b9422899b005c34644bf802e1a62098c0170261127600b87e08153005c0544179802e05e2226c0171265109600b9374882f005c927440f802e50da200c01727510f8e00b933c874f005c9684357802e244a197c01726690bfe00b930a85c7005c92342cd802e2482014c017005107c603681cf1dce55f46b68331000907b60c0974b0c75076634482cc80730ccc01c415980da007431583d68073005c03682ff021e04540e7803902b2491ca5a81d90de201b40f8801c807300e40acc59727e100e600b82ff039e0d5c052943705c600e403681590a020cbc0368501014a5c6c0f682d507f107b6036801d07d6207c60f912482b3005c1ab80a505fe073c968811505c601b400e83a702b202ac54f81ed06ed0e9e00b82ff039e0d5c0529517007a50dc08a8117021e0b8c01c806d003a600c54f83f701de14141c78cc3196e30846608cbb197e32f405c993086af005c17f81cf25a2045c24183572a2e19021abc2ff02fe045408b82e300da007400291450962218c2138a9f0c1e091a17fc01702aa01d4811901505c601b40e796e3267e060405282d5229d0b8e1bd82ff030107661f883fb00da0b8cb8b92252dc6076412b42ff86f60fec08798c12fbe01b400e88250b2e1bc49f881f1a1f2095cb7183f702b107b600b86110c1a0224a1d810f2e8e07b49a794612dfe5d240ac825702fe49920f6d43b011201b400f944102b100e619981f500da5b8c01c41418fe62a2201cc03900da007487c82ff03ea01b4bf281410faa64bc0f641418de25f941d3864327321aa201cc01703e20fac0e781f500da42b417f8039003a5f7ca2f85db02822a7c93b98d30962451407580812b66109c46e87d483e3005c0e781f500da42b417f8039003a00141ab87d52fbe517c2ed8a9f24ee272c258914501d601d4040933f084e05240f890c532710d5e17f8005039e07d403690ad0072005c036801d2fbe517c2ed8a9f24ee12c48a29913022a0f821a0c7d507de1d4a0f8c60d0c1e092c00c81f0864307b403284f6860f18a41f1428780da0a1a17fc8252a5a1a040fa8333104a100416a42e387d601b400e94eb21f21af43a4927504910a2e16782372bd601943a6421f85160a1a0cdc4410d5105f61ab97e7190d04dec068e5f1ce2139c740408783ea17ca002c37b00da04dc98086bd0d761ae40a083eb1f86029400e85db2c52021c773817d140644947f8819b05c6087c1a08321000a3fca10fc03d1b7a31446d081a5093a2f4a043c06d1f86050405285db2c5204dc98086bd0f32190c1f5848b003a073c01e818302d60bfc0438dbd18a206945e983e11685021e036801d224a3fc40c1816f02da05ac2dc85210682005c0e78ef5060e301c10f80871eca2e641cf8bca85ff492cb8b8501255e42ac015830702720bfc77a917722e242bc7b2841685ff00f42c54139807a55fc09c94de84cf06945e94139846a3c3a09bc017089a14ac133806d003a04e4501814107d644947e180a50bb60decb148ff105c6073c17f93e50f36206c35c86bb081e64e42b6813714fa494420f9246881f353c6d842ff81be1134133806d003a04e4501814107d644947e180a50bb60decb148ff105c610942078541097e36bc6d08da50b920bfa226c26700da007409c8a0302820fac8928fc3014a176c1bd96291fe20b8cbf29851089a133425f98e0899b133465a963d0fa913361f584bfae4e2532226c06d003a099c09c8fc3028202942ed837b2c52280c1f591251fe20b8c21297e5046212fc2268c611b5e0694b93998317c512fec549327196a5fc43ea444d80da3f0c0a09851084a103c365844d284e123e2cb87b2889b046406f806d003a0dec2cc80f309ba206c2264139884a01b40a080a50bb60dec207924b0c9e3b9c280954f0dda060c35d816b09561374036801d0d96037c08c881b02721136226895d01361334b348bdc889b0d9cc2691fd1b85109603680a5089a492c773954f08491136036814104ce0fac00e912510360e761bd803d1b7a38141d1839d18ba4c9c6d544258282206c036837b014a176c207801d007a3b9c280818302c205ac06f8e0318ba2f7c6de8df91c0a173409097d507462d3c4aa96d523d90d3ea8c83b905b605da133c14100da3f0c05286bd27ca206c35e806d0bb60decb9c87cb24ce) (ReplayFast.packedGroup 6 0x12e058812302d64d9c2f5806d00720dec025817f01b6018c0438177153e05643a3864301e6104401f985f256505661bd816b264e4d9c09180390bd601b402580db00c6021c0bb925b153e01940f981ad0ea6145c0ac833107d2436c915819d224a0a2c655415980da2a7c01e87d5076605620d6c06d153e0fbc3a2874904560d020bbc06d039e1a6402286df084a0fac3a64087810e2a7c33a889b06ed021e032926080c701b40e7881f0ad60edc01f8045323206b4079404ba6ce048c0b5806d0306096c032804b0e761adca0687188097048c036837b264e05ac031817726ae496c0e78183069600a418b80b104b65e7403281f305b2012c04185a9007a08a41a080e90e924954c548a2107ae158c1f480870c550d06036875306820fac40f93388453048c036837b264e05ac031817726ae496c0e78183069600a418b80b104b65e7403281f305b2012c04187450a760d441f49125195608a46a78d6286a301b401e914f02b20aa417542d980da1a1c020833101e61d1c117425b824601b41bd932702d6018c0bb935724b6073c0c1834b005216acb6e8a9f008203cc12d860f0c2e1b242a181f30e825c5212dc06d06f64c9c0b5806326ce2a7c0c1825b0c1a192416c434b81a24b8a16cc53b104a48d212dc06d06f64c9c0318a9f09fa150a0bbc67f05b21c1454f40b1839e005c0b595a30bb2048c92d93670bd6060c21684bf0ac615cc09a819704b602c40bb81cf002e17640b58183085a065c92d84bf26ce048c52d95a30ac615cc09a825b016202cc2f58a7d0a2e01b4138827d01d61fc43fa90db099a1d32058c517039e12fc2ec85bb0162121c1a5819500da03ac86d8351003a1014112943f07850d46036975107850d2e2ec837d032b065418c8a9e84b7073c00b85d902d6060c216819701dd0656bf6841082ef29f4059834b0d61048e0b5925b039e17ac28885db272a048c2a084bf01a2120c0598a7d06a25eca091c16b272a073c2e6851126ce17aca7080f3007e109408e85a50a62048c25694572b6612043a787550fe61c64306866b08aa109a091c16b272a073c2e6851101e600fc08e8531084a0e0ca6197c5018653842ed9367086221a43748195011a048c0b483b902ee096c1bf8e57082b00f420a8e0284b7510c23a843102d21ba437181cf0bd6200423d825b0f5218ec215851f0b0a06a418a8be28b0b00f4342852929a216145ef8e0501c236aa2c2ced51d7638bc2c28d988d0b3b247598e2d1b1e16163bf96908a3f00f46e681198232354c6e28dd31b46147c6e4425b9002096c34286d7062a06a46e98dc91aa6371441f8dca862b2f745f28bdb0b0a0c520cac43102d64e5428880f3007e21a40e785cd29c21ba4212819507d61d140b483b9066e4cb412d87d50dae1b8465c419582d64e540e785cd0a2203cc92d90db0dc610c42ed85eb032a05a41dc847b1e4906560e7816b272a1444079803f084a10c42e694e10dd20e0c1bd81948dc306a49cd8ba88daf00f442d8dcc8d0b00f46e88be30352380a1bfc5110dc21a141eb869906fd194e1bd806d03e21b5c1eb42858a02176c0968fc1065a4a849a080750c8e0e9a073c5db0a225f3ca5797c500aa191c073424f91ce10ac329401d850a00720d7c24f035d199e12786668517093c1454321849e0c8227ec24f09f9063e127818e81b7093c06d43b3849e0eca382c24f11290ade12782b683db093c0f6401f849e007a279c24f09e5047e08f801c84e709cc00e4413849e104a2afc55f0039106e20d801c86ff093c1bf4319849e0c6237dd50700391be69f5801c841b083400e45ef8bde0072036c06d003901961278064801f093c007427f849e09fa088c24f02210fce1f9801c8367093c0d941ad849e06b2162c24f0589096e127825a8967093c25946f3849e27da138c27100391bc65bc801c8ddf093c7e146ed923a0072374c24f10dd1a5e34b801c8dcf093c85346e5a9060072370d48700391b7e127985488c7093c23146dd849e44aa36dc24f225d1b6612799608daf093cb9c4629849e18a2366c24f30051b1e12792928d77294400e46b3849e4b3a124c24f04911ac612798a285a70b4c00e46af849e634a356d8c500391aaec2d801c8d4b093c363469f849e539234dd83100391a66127974a8d2b093cb8d4691a4220072346c24f2c951a2e12796668d0f093cabe4685849e5532341c24f29cd0fb612783ec86ef093c1bb4681849e49ea33fc24f24d519e6370801c8ceb093c91241cb83960072339c24f252d09f613e801c84f709ec00e427984f20072120c2410039090e121801c8a87093c95841d3849e074a122c24f048910ce36f801c88631b9c00e4411849e1bca125c24f04950e06374801c839b073400e42818dca007211fc281003905a6127838082cf08fc00e4107a51a50cc00e407388ee15f429485cf06d61eec2f092df253603844b287690ece10c4219868912ae01ccbaa816702d21b3441b810708210d3ea87834e89f3008c8b74285866e03ac110828481f704b49e1832d25424d0407d41af8bb62e4427c847f035e1ae454941af8bb62e4427c8543178606ba338c1550302073c05280050bb6060c2de948f05c501f67fb826f00f9199e2cb8666848f0ccc01c806d0b2e472405280050bb6091c2898667b0060ddc92581df0d3e5f1a123c1cf022e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b44b3681d78246037a0cac1a917c5056e081813d83522f92060c3bd0f06500440b82608177548434580ba813306a456b406586f6040c6e5806383522f72026c3b9002b073c01e8c5d00c6019400a80c1025a01340b481710f0e165c196830b027a1d949418c5b15e24f0c9f893411f824a8462a8081020a0e9ca248098827b018c060812d0f0e00540268169065a0c2c0b88065007a3174c78832d0b2e04b40e7853327864fc49a08fc12542316c62a8081074e0e1404ccc57050a09a4c19404d802a00f4c7880c100c60cb42cb87870132318c096801500ca318401e8c5d039e0d9c29993411f824a8462d8c5530ca04142bc804d28921d9462b94912b0e20aa04ccc6106fa31443de8063018204b4032803d18ba17240e7836715e214cc62d85790132037c1418c5703ae245c48c895711c254ec3ee87650d96165c1968fc1172225349a0806918b219dc8998c5481332bc403180c1025a073c299878f30ee0cb42fc88170132659418640e78f1e17a409681cf30ee165c19685f9102e50fc3819491256e0dcc0ad93f281830054629803d07fa317200ac06518c2018c01e8c5d039e01b41bd8c510182318c3c38327027a31041d080df292e3154c988c570832144407397cf288a00fc00a413d807a0ae431f40c1a92a018a032cc6100c600f462e8813100a314ca4a8c6280c700f462e81951732018c0d48c5280c70b5c0608c4f007a31741b38c610b92018c631806518ae0a2c06f86d1027a3102032c06318c603046308c4f007a31741b386d500ca0dec628406380c60304630803d18ba06545cc8581254e206c628831501be07ec5788c5917224c0c32682b6862b018c145cc61032a00f414542d7832a00f462e82d718c2203c40280df18c6018c145c28b0c7d0656060803d18ba073c0ca880105ae31842e0880f100a037c63182d9b0ee1dec1998a17134e1acc16a860685af00f462e8c53102631820cac195057300e45784195989e00f462e81cf18a663c40ca85012f2e568c62b806318aa05c42e38c630afe13ac6288c651059065662980c1032a098615c80de832b00f462e8c5b0b8a314c6278367032a1d941308c6325363182130c0630a225f846108c53056a03020cacc53039e0984630819518c61e0c2cb881728020d1c2c541958182313c96f87bb12ca255ca77819518ad09860b480c1989e00f462e836700da314c1be8c6118a2172440981a91732030462b819518c6075c48b89572a761d9494196cf04c2037c35d85112a2e205c43186ec84c30acc62041d7807a01b40e781d718b61404c7841d780da314c2ed803d18ba318440981cf2cd21374b6781d70b5e4e2c257939518b2120c08784e907c65f3c06f41d780da314c01e96cf18ba318440985c90862507406f932518a906562ed803d18ba204c2e4836725be4a6c4b2896b0eca1a244ab809b2506613462d86cb0af259a426e85af095a60640c140c180da314c630803d18ba313c0d48b9909160304031891528d2318a031c03d18ba315c2e381cf06ce018c0368c5306fa3184628881303522e64060891712ae54eca80876501be1e0c40b85970f5a1664c59870905ad030601e8c5d00da314c6308813039e157462a80c12f2e545c62d826101bd030601e806d31e1018e62b80c118c21b5403140c198a60aac6204063814a018c5784065900a075c9b64063904a0dec6288ef5188201b411a81cf0f0609fc27980630bb216243ba8319032a185454f86170d6e0fa40604063904a315c620806d32ba018c8b8917b07d20aa4032800f18410a2e01c803d18ba073cbe2851101e6015427b93952e0a209420c94e12c060dfc23f9445100a24446314229834a2f52102cbd5034a314a0e5c2ad0572354a0d6c3bd0fe214b20bac0d102e902ee06c834e802706b42fd801303963a240db85eb0916176c0b5925b030e060c0228ee7172202ec13c825b01a200a438a8531040a103490f918920c2000c4258855251e20ec313860122b6284427a921c840b004c06f925b0bb605ac0c18045036e061c05d827904b60344014853100263b9c5c88715035a17ec0e58e890bd6122c102921f231241845088003243a212c27a928f0c4e456a102c1b70bb605ac0c1818701760df47738b91035a17ec00981cb1d120814114425b82ea18ba102c5db02d6060c92d830114c6030c0688205097e3622114c0f3255e633a102c57909ba142cad5891511de5a7c6f08df7277e358a05dc1b70bb605ac0c18045084a0e0c0c38ee7172217340d685fb0026072c74481690d060ddc424834907724d4c38a80bb1f0e103406f8a63017a06a418a41cb8bb601b40d681cb02d6060c19886830dbe1eba0e5c06d0d02072c34384b0839701b42de86cd030506b60d681b70bb605ac0c192ef008a0fac21241ad80264f74415419d88c21cac25d417582ea60ca009c511002603ba0acc6a30e9d0356324874e8027176c0ac8013258a1aea009c15901aa004c0ce85110d0212b20cec64f03a610c206ac15901a2035428881b70052012435d81778d0e12b20acc17701b2034428886a333721d3c40b81590e3219b43c2819d0b6a06b442484ac835b06dc35d81cb150618ea0cec5110df22124254415981a2035436086bf02b105de21885110c7221a20acc5eb2a1a06dc01480490955021e31984490409018ea15979d153d) (q (ReplayFast.packedGroup 6 0x3c154806305aa2ea2008c01d0042209400883e500d90046036813d002600744128021031a01f41c183e90796018c36d8ab328ee5a7434f81e700225d74a66407d80da1b742318ef52b05018e03686290d661b1cac183e90f5d008600e882500da004c0e781a50042018c16c94cc80c72654412806d0072525400782a917510086228803917c620145f2401d81be0074010880f16a5008600e8013299a008400e80a50bb601b401e8333000a018c3339080804300f41f583ef0042091c031d685025619c2010c01d299a004a00ec0a50bb6037c0368013027a00e400e813900420fbc0028b9100c601b403e81a52e650086036801d307a029401c81cf035a1bbc0f8865304aa0f5c00c8011004202bc241971d0a4229f408e41ad82720074c1e803900da004c1fc908106620c9c51181a52b062f941d48bd0827301b400e983d014a00e42ed80df002604f41f483eb000a2e448408063909212c423a81a517c62f945ed85c92d610076052803900da04f4009818d1036525400e806307d200141f281390dba4084137918680c717a42ed80df184616fc0d781a517c62f445ed86d1073607ec8fc8577058a030200ec03901be004c40794f88027073c00a81ad0026018c02583c5076e0c92009c169035a005404c806d02062f546e8801d01624d9c09180651b96004c6e48dc71002289c9c381751b8a143418b8f25301653b20bac4e502ea0414b6e819994721fda0bac47711da1b2c2aa401d813201b400a810317aa16046e881ad24b605ac09e81cf06ce037c40782830026371c52d93b5097e05d400e8198835b005404c81ad00da06ca0d6c015013206cc00a813d039e018c993880108a21e0c99983b7261e1f043e195530a9a110c5a98b41101e037c30a858b165e56c4359825c801f0cc4007413d813236cc6e081ad101e037c09e801500962d0a09ec13d04cd003e268800e827b026409e8db2835b02646d98063032f069409e8bd280c700540318012827b00e45a140db858e1d942c5409983ae02640c68013102609d204cc13d02060f340e787830b1202649fd88170eea05a430d98430ee60d5c74a874d0ea609f42188783102e1dd40e78e950c46185405893fb0b1214ac0b585eb007a4edc08d819701b656d420e851c813304f408183cd003a02620cbc11b0a5612fc31780610c7502660818098803b4edc08d93870b121e0c2ec816b0bd6073c92d8017085a12fc1de8571032e05a411d81ad04b657d400e81cf04b600f4075840501de077c28d808d25d106b69db81cf002e496c25f842d0ae2065c11d83bd02d24e1c2c487830bb214ac0b585eb007a09f430485d7035a090c07580ef14fa19143e084730a7e3fa428d8527011a07ac320423b8bb214ac2f588f72dae121480d89b8827b040c11d880d027908ee0c680130bb209841e6810302d6073c0d48ad7002e060c11d842c84eb040c0ca4261820606549c28103027a17241be81a9077209820ebc1a7002906ce081809317a906660b585eb0c1229f43628199026a09c206dc1350b4a065c1e180b31d2a16ecb38409383522d12032c57308d248aa031c589121e018c032804b16862d4c0258581264e073c2e48b2f16820e6415c877f0c4a548c1428b0680cb073c052854100ca024c5a140658236107a031d32700da2f4c5f18bcb17a2018c06f83a117ca0edc40d81b329e9018e0258ad68027005402681030182018c0098bd517a62b5c081806d17c6012c06f80a503f60ada009c10302d617ac03281d700da012c05285db272a09d406d82d70026144c00283ef07c90b5e0b585eb076e206c3c190bf261a0d9453385692621075e0328063020603046e58db30b8a075c09193671b8e3724b8c84e108ee245448b88ef12ae08cc6e9938705ae4954061831b085e164c6e242d79b660d9c2b198430eca0c2a119c7bf2f1a354a0ebcdb301be075c6e982331b8e09d46e484cf01860c02119c7bf2ae22454972817b26da37242228da283af037c6d983670466371416b876503ae17140b58367272a0414a6a88fd12b60c2ea9d8dd085af4e1c6d9810302d60b5c06f836703ad0b5e2ed850b272a3e0c98482d7302a0cda16bc5930f06073c3d981690d1e106a119d3871b46354c1cc85c5039e0d9c99284f1122a246445e88ef11c20b5c6e493bf2a4a030c2d185a108ea0d14119862127ae32e216bc3672de615c44b181d79b8e0a0c6e8406580c6075c0318b45168201945a182b980da2d541db881b0a9a53d4597406580c601945a081d7a64e2d12032cb4300c64db44b28b4512ae01b45a991fd01be13f45838625165d018e0d48063020603045ee8ad70b8a040c5e98bd1079a075c5f283010f7e03641c88bdb09c213a403241d782062f2c0eb82b301bd0ade13a8bda83af040c2e2812326ce2f645ed9719122a245c477895717c62f2c5e983672a761d947a984bd17ad018e0818063013103062bc858117b9018e0818063017706a45e940638206018c09a9255018648ac1c196f3270e040c09e81030f7e06a45e58bdb325a133c032c1d717b1013600a804d06fa0194060837b0516374c1de878328ca500440b8b45077a02ea145c37b1ba2368c2e28367168a354cb62896512ae613436a86d103ae371a142c4dd08a5030608180c102b606542e281a904c3040c1b38bd125be2b5c4b28957309a) (ReplayFast.packedGroup 6 0xe9c0bf8115022e5b1c6d593c3024e15cc6ae8089001e31741be89bf01d636f40ef80c30ba202b42b098cd1be2151443a887905fe23d44b68e05082a130a009c011007a005c5ef8597001e31740028dcd002636f41c4804d2d9e05a403e8cc327860cd4a1e89bf0a4635741e08573022e077c13c856122c207cc147407d807a004400298bb1b990136008803d001e00146e696cf002200f400b8bdf0b2e00146e696c732a5008640b80208027004401e80051b9a004c1be404bb0ee654a010d8770f0617a42cb81cf0cca04b4196936b2922039c381853306e60c1200ed5c91b99005e008803d001e3174002976e801f00f4008800f169d0056a26812f11e21f3c194400f802200140078415002200f400b80d91be2030c002800f1002040c5ef99910042048c0588de71bf200546ed851702d21a5c18b801d085253b2010c011007a00140108dcc802f003c01e8011000a373400b8021ab92037a00bc011007a4d9c6f880b11bf2048c6f3801724aa15cc007880102062f7c07780eb0a2e06846ed85ad0331005e0088005082a003e0078011007a00146e6801385563572007c011007a00146e6800f26ce37c40588df90246379c0818bdf0026030c6ae80151bb6145c079808d002d0076008803d1aba00146e68017855e330a00ac57d0b9627e4205831b027e5da429c4013807a00440028dcd1c060df46de800f26ce37c40588df90246379c0818bdf148e290c92a80ef01d604d428b81a11b56376c2d6807311e6381437b9670801f00f400880052c9a3732002c00500da037c008803d021900164128011007a00141988cc300da0aa46ae400587f2004401e806d1c06001400b86d1001e037a002c3e9000a003e00a8011007a004c62e863f1aba004401e837b1b7a059400a8bdf02420e0c007806d1c06078c46188c11bce21dca6d97c4802f003c036837b210206d482f4015807a004401c8b4e801f005c00780130029005e0078015100200f4008806d1c06073c174854f076e1e0c61199190f821f0c993854d261e2884221957b002200f46d598d51b79004e01e801100962d3a007c37b002200f4009803917be04840368e03001e0ba41ce8dbd02ca35740f188c110ee064c06180c526ba37c2009c03d00222d3a007c801292a01b401e8011001e043406f400f802200f40368d5d001e0aa4661401180220dec0088099002600541dc83671ba2368c1be81030b922f54049801707060ef46e98a27003a50bc6e589650162255cc2780de802f004400980150132040c5ea8093039e48bc00b85731b960074a018801009900760088099002600541be8dd10772374c513828a8027004404c803d031a06941bd98f117aa004c00e8597002205c4ad180210f0e0cb47e0812d2d8e11f2010c0991ba2374c3dd8a27002205c4ad18dcb0af214a42e4837d06ce368c96a946b12ca10ac4ab984d0d961b543688dc701be176c9a3935f023100762cb801102e2568c1a3801d0f0e0cb47e0812d2d8e0fd4186401d831a0f22009c09900220dec0d28bd500220df400981cb01bd004e04c8d5330ee0aa465c40118132073c01e813d00260634008801d1ba60e8c0108dcb0bb263c40d28bd5022e4a0c28097972b460f84950943d0ee62eb49a88dd1080e1e743d08cb9144e5b62010c011013204f4009801d1ba600846e3807d01be15e429487bf02ca063401e98f1014a372405398a0814b06945ea85c50af214a46e9818d0bba14146a983c70136368c3bf80a52936029e5138dd0814b1dfc0928965049e259a04dc597065a4a847e096c7021e053203ec5791f16202448a92e527f2354a010c099002237442ed80990022004c0c681cf007a05a410298f10042037c21897c52f9e0fcc9458055074e060a010c013031a00f4008813d0b8a026400e8dd3144e63c410285db0af214a41d187bf0bba1c6c04d80a51056102407d85391b46041409292d50efe51ac9ca896b0c7a10ac2de84b709ba0d746e4401d8022004c0c6813d013200f41b3801d1002205c06f8dd10b9200846e585290af20a0c6e385db034a2f54c78809b014a102429c807d2e5d029604c83670af20a0c6e385db0a521ef42e493031b9213a4b348915122e24244ab847528721f7204dc7bd0b9202641b388f90d1223f4484891712b611d499287dd1b8a1b2c8a2407d8ece1da404c83670af20a0c6e385db0a521ef42e48801145605940e781050a6a4a841f09395287a368c3d3816d02de32e41cd83e326b65f446e29325122a246407288bd12122384c6683450d6a029c1514021813208a42e48099039e0d9c94187652a76257404d93252f2e371200ec783002202640e7801d00422f546e8880f01be01f46e587750bb2045c94187731d2a5b6cb38407d8022007404c8dd1101e037c0b4802117aa04f4009818d039e00f4c78820d2a2e371c6e280b91b92018e384857b2ac100860d28012803b007409e8013013200446a9839f02ca06340e7803d06ce63c40d28bd50b2e37440b485c90f7a545c1068dc51b8e157448a8917117a255c1a180db2a7500763c180110026063409e8099039e00f41b380df31e206945ea859701f60f046e89919184616b42df87c32dba655cad1810f1b96299c2bc8713050617442cf94451b8d0046008801d0042004c09e81a500da09fc4128995046a0e7c8bc83e9076a))) (q (ReplayFast.packedGroup 6 0x41497292a1189e4b7c630417f800a012c0088089079a0cd47e083c9232d02860258011000a02840bf83cd066a07ee1e3919682ff012cc94817f03e3012c0d480e1834e2e62050d92901c2069c66182b5014203840d381f117be380c1b581cf000a06146fc8389009600441e686e52a2e379cba98ddb08160f1c8db40e183e20284070804b000a073c6108b993252061462e8c5b056a1b94a8b818118ae298462a41f1809606a40d1815bb2523172070c011000a2004997802306d61fe2050c04b18a264a4039c1a71b79012e00880050bfa4d9c025807302b6203405087bb01c236dc6dc87e5023f1c0408840e180224d9c039815b01421eec40680050bfa040c1c580e103522f6cc96811081c3040c0a640a184ea01ce008807332523812039c0e10096001408180f726ce17f40e7862d0bd664a46de8a43148e2f7c6fc8de71be20e2c3df84771c0601cc6d58787026a495408880c301421c04ae08ddb12d2164c47a98670ae903860088801265e28ca025c01130f6012c9c28a3280970014081811107724d9c2fe801101c206a402540e1b0f60014081811107724d9c2fe81cf0c5a00447028bdf1bf2379c6f88dab1c061eec294857d0c4a0384cd58cc30856376c2c9899e80972f945ec8bdb2f1e2f42008c011009664a4701404b8022205c0258021307e0444c94800502fe36f41df836b023d012e0f899210022012a0f8c817002200140e781f1103a2f7c14481a318ba18b49fd81111b7a0dac464818109f24bbca7085ad0e2e59c20f8c011032b64a45a7417f97be02ee0d18c5c80230f3400880bb0127040c049411f870e0e5a049c09315ad02eeb668011800a004408180bb032a047c1de9196823f06a405d85ed0022040c00281cf0c5a05fc06285fd028e03049b38bd317b60dacb8c891712ae54ecb7b876503025ee408f40bb8bda00440818005039e18b40bf80c501824d9c9c383cd3082205c9fd81a917ba2f6c05d97190a1a1d3448a941517ad05fe0088103000a17f40a6c1a917b1004600281cf0022069c0d48c57173209cc0c285db0a221424c02814c802317b400281cf034e06a45cc81850022316a05dc0bb02eb16fc2d68123800a061a05dc011003e03140e780bb050210cc1979751000a073c0d381a92da6060407780f31732047c11086fa81770444002869506d202ea062c0050511007e008848b0222001400a88010046004c036971307f65c041988321060e09fc12895bd06da0aa46624013802a200400281cf17aa37443c180131b92069462993fb1b660db40ba8dc50a2e143418b8ae301de498c3554015802a00140369713103e0fec198830704fe4afa00acbd50af200140e78783102e004c6e49719122e1a240c08175020a371416e94d4802317a408881cf0072040c00881f118a600542cb87830042205c00998771b460de46e48cb9074a076c06284e1229a454c83e83c10ada048c3d6970b003d005601c81f10022044400280231ba2200401c810318a6172c29481cf0f9a1e0c01080131b463724062847702fe36ccc4786f7002a545c6e241f18022069c081811130ee0abc6104011871e037c08180390af2122c0888005039e203cab88915122e23bc0ec81f118a63714bb685951b92004427f94c1272507c606f81ef856604465978111179600e46a98103188207bc0d38d5c83df04445e581cf165e00140c28d5b2fea570cc8f992127be037c6ab85031ac635546b08d592d3e24c2088c1111aba07bc9638d5283df04446ae85d303463102088c1110352354a088c00500da07bc62082eb264e040c0b58d610bfa54645e58d570b0207c406f880f2ae2245c4ab91fd1aa20444387836083e307bc62082eb000a13020f7c1a5165e00e45e541e78afe0d320f1c78506e90086c1f802083bb183c0ee41df900a18f20ebd8d9034103eec8480fa810f00cc04341cb852e1dba0dac5d90add06ce3a08c72836312cc03641af953e10120d6c24900d90686a75823e83330bdca5c4081810201d40b9c2e3030d04a62a4840f254a04a4915865b05e206041a3817280b7053c02d418d80da09c20bfc5e310e50466205811882ef16b49ac4169839e05accad94e10c5d059612b869929d50536aac864708261a040bb413d80aa0fda09cd2390bbe1362097c26d20a5035632780d4825b014492f85f4824b05e41b1406f836222444238051089201ba091d2732cc5046626f9200822f1e1c247410d9086213426240fb81f61c9c397921e81f7484c390921481cf44342248f7681b7165c08e40b98b4e15d2058d61b1ff102b6179861c814f13b472f4099822a0e9ccaa85f280fb3d343918f4680c703ac77d404d8f1e0c4200fc97301d20b3a00bcba10352325a009c81700c50046045859709fe10d47cf967308d61e9c5de400f8f065192002c03d002200146e6800f2d9e004401e801717be165c009831327e2013400f81ef009a00f400880051b9a005c5ef8013003e550c9508597062604b49a08787001e0c341878347127a5d1c4a686110d5200841e3404d802200f400b8bdf002600146e6801f2a864a841899345025a165c21f852e803f004401e801717be004c1898597287a045c00f860d0ac1007e008803d002e2f7ca1e804d0112004c18985972d8e4fc40f9801e809b00f400880051b9a073c00b8bdf0b2e004c18993f1287a) (q (ReplayFast.packedGroup 6 0x14940a0819d01bd06c6002824b043d018e002824b043e01b4002806302ab0cc4379409b8c92026a031c00500c605541f8806d02c603ac35783af015606b430782450362082435381d2848b01b4117809a836306c40aa92c701e6209428d800507e201b40b180eb0d5e0eb41d780390f2a1e940c080f72e7a09120d8c00507e2058c0aa80eb00da1abc1aa94b482ab0014036824b04aa2b5c0aa86df036109569548145094e0514136826b1ead06c6031822f00da029600286f280c701b400280630c92086404d406382c6001403680a502c6001403680a102c600141f8824b0362018c0ce874f01bd018e0b1800507e2094403686a503622094031425180da1abc1d683ec849f475c39191de849700140ca806d030252d42ed81710b7216cc2df86d902c90926a15850710c5091e7ca81868487090c395872123e5090e12191f0848b179cb1c41018202093208bc32d022d029e27780a684871c8c8fb4017802e31fa09ad349077e04d4166423f8a6a2d320c1c2e3030506660cc9452847b004406f423b847609bc135800523c508ee82f826d037b001481e41318f761b3c31b40bd800a095a021d63f23f500f62ea803d0bca1a440c385b90b7e07bc0d5803d0baa1a440c385b9037a28642e982e32a3a02f402180eb00c2017c02e85d524ba005401e85e530e6163c96683c701be4e8c2ba87870f2a1e5c1178821232e33846718bab19aa336466597212d31010e01e81bd0baa061c02196e502da184c0eb40bd8a3203cc02a80ee808761ec2ea803d2dca1a44126860f030e05b424b93dd24ba005402192cd0f323b8c08e40438baa1a4424b85e5007a061c2dc85bf03de5b94126861f2e8e2dcc13d8a19037a0b8ca8e85d324ba61cc2c783c701be02f402181310f0e3b6a0fdc3833136098a05ec1fb07ba02f48fb872b23e507ee8dd872b237107be11f848d043d071e0db81bb038d00562ea803d039e005404081fb168900560e781ef002907ee2e981ef324200f41c9817103f507be2ea925901be07bc2ea925901be0cd4191423585620442119c3a7025601ec3ed4229842e58f2106c60f0495038e0718b0305c90816bb0929c83e30dac6da41e7800a52d20efc3cd012506fe2dc805705c5025e0df81df0fc664a404b41dfa58e06fe3f18011037d062600281890a5650ac2dc94b483b702cc01441898b5216e40ed80050311076e0db85b70b6a14ac29885650b52156c022811d03b611bc0fe854483b714c42958045023a159c957808f029e311c247419580da064e008895e82c70014036816502bb00140c0415b8ec6459a0abc7ab2cfe0cda084c2ab055a2db2072c15700410376a8c80dd082d02862ea80a1072502962ed94b5014355640b78244813706ac0e9409180ae0242042c181296a00fc17140218bb605ca00fc64f008a074a00ac59102ba04ac1ca4013aa8a36f2008c011032a374400f8c53002a20040ad8005039e4cbc31685fd020637340118dcb1b8e004c513401f80220654c948dcd002a056c00281cf1ba2289c0108dc7034a2f540c2801f1b950086008819532520054002802302b614442ed97b51b660db434d4015832a00446e88015032a056c00880050042374c40e8dcd010a372c00f97b51b8d0216008819502b600846e9881d1b9a00140e7862d01490086088819502b600443dd80210a3214142888dcd1b920aec6e34021832a056c0088005039e64a46e6802118a602146e58185045102160ca80110f760444c948dcd0042314c1d5800502b60054bda8dc7325a37242f381cf0136368c3c380a10b261a849c880852ce610d403c813126d200a2050c011032a1eecc948dcd0042314c00280152f6a371c2bc8111075664b46e48a2f14561c6c6e296b7004e13aca248385122a24640ef81050ed21d9c07292e511c2155c2a9877d0fd2079c22786f70dfe00bc050890b0c16030c03588390326058c084409b8af214a408883ab0b921eec0ca815b00221dfc0d2946b12c22f5421584eb26be3712010c015022206540ad8011000a0ee49b385fd1b463724a4e8dc6802b06540ad8011002a61ec6e64015802206546d98111002a314c1cf809b1ba6205c0d28bd50b2e0084c3b8da3078232e40ed8f3e8137065400881f11b9615e404d41f1802206546d9801502b600140e780a5830a081204dc195002236cc00a87e3078e314c0ad85290b8a06945ea80a5013637240f88da2802b06540ad8011000a073c31685fd02064d9c6e580c11b8e372400a97191ba608cc48a41f1873617743bf936d2c3e12dc4b5419580da001441283fb066206543799004832b001441283fb066201b40ca9711060e09fc0d04195800a056c414882507f60cc4036862b02ff0aa4088415bb2522d3c0088b4502b62bc40888005264e2d04081954b16aa2b5c5a984510c4a2854583415b80222d1411e8011168a00140d282ef15ad012e05586e880230f34008804b012717b404998f080970654008c15b00960044c94975882b700440f840a182e2135c2d581888097012c0ad4011800a0284bfa804b00220f340bf820d19860ad411a420d834e083211ac59702e2073c12c8691022a043c2d385a90b5a075c0b383e30be60e9c7e080eb30fe06641af420d800a02840b894b5039e0614bfa804b0022318c62e8c5b18ae0834a8b8c54841b20340139449122a) (ReplayFast.packedGroup 6 0x6c437b802d006500ae0028025000200bc8e7803b03621bdc016874f0ea21a3410c8fad0d0240dc3a58aa923890096002802f239e44ec393802505321bdc01681591675009600281b100021a048e2802f239e1c9c01d86f7005a2c543a780d50d1a074c7d6802b088e04b2000c0050002009489d4001800a40dc01791cf00761c9c14c82c111462284447884d017e00045704025800a00c4036802f239e00ec0d886f7005a1c9c019829d2376284c04d80250e9e2db2019cb052cf62cea018c005206e00bc8e7803b03621bdc0169093013e12e4029913b00663eb4393829f05824b2c0184033836e010410b806e805f001404a807b1f5a137401d81b1005a025c01180a7010e2c2c58983d5034e06a48dd8aeb15ae50a40da8a13169a44ec2bc85c52cd2071c48b802f00664bfa043c005007601ec04a80a7010e3eb2053c005005a00945a24097800a01ec7d68095005a025c8cf8145002a2b5a04bc005007606c437b802d012e06acc9481fd049e2c5204bc00500f63eb401d808783621bdc111821523ae093c89d82990bea021c96491c5113e012432a867305810256002803b005a018c2ce91e307f661cc04b8331163101ee00281b10dee00b403d83cd00da1a348eb824f012a424c05384a5263244ea053c00500c651e42ce4095800a06c403d8041036e0154171839300c6167203dc00504ae001401d81b100f640dc056913b0cba029c05b9093315a027c446884d012902de002804104425c2c8f0802d04d25c8c232845f029e471485d8547047d02b600281b1008200ec37b802d1e663cd410b8059094a5bb465885950882117c8eb824f238a18ccaff88cd114e236c84983f7024e334a053c005053200b40128b3480f700140d880410d1a475c32c80a70442085c8cf913b015a424c03d91e105ce249c9648651028646ec8c783530d5d01ee03d81b0815b00140d8874311262334173869f23c1029e37381b0812b00140d880b7000600dc24595d1238900ee00281b1014e3eb404a919f042200ea04ac0050362029c7d68255000a06c404a9093014e3eb405686f7005a183432491d7049e572c89d84a5065a08a2056c1f50dcd029e00281f50362083c1098201233e475c89d86490cd227a49218543000a46ec0fa8237012a1bdc016806d000a02b41029761033e07ec0714095800a07d404a82671f5902560d88005005a07d4020972300aa02542ca8f331e6a095c1fb812719a644ec101803a813700b45a28005004a0f544f491ba80430014010406f82722c42029c053054e2ad2028c0051a7100b6002821f000a029c89d802d0402080c7d6803ba55e475a016c005005a424c02891df053e57f4964889f00de1c9412791e300761a3415e87a7004901be002802d212601448ef95fd2592227c32e829f04720b0c037809b018e09cc7d640c7800a00b4849805123be19741388238813700b434680ea80df001402891df0cba00b4849823901360014016909300a2477c14f90370cba08e434091c5006e01bc3738fac814f029c11e8005206e00b4849805123be0044393824f239e086432482a10882119c7d68543021a6322053c00500a2477c00881f5047a1c9c392824f239e478c15087a708ce467c1078fac80a300140d880512276004412b866f27560784bb14051800a087c01680eb255e00148eb8005005a424c3a1889110b20a5c0298011206e027c0e580c7096a06448dd87150fe661cc2ce403b81d600b60028011014e03a47d68257026e00b464d81b3063a1a2c26593ab0cae475c8dd913b04260f540288295007500b600280a701d23eb481b802d043e00447998f3523be08f4127864909ea44ec0e38145027e467c92190ba838f08040288299111504de00280a704ae087c0748fad002216748f195790492471409b91df0e4a037a09bc00523c606cc31891d722761cc404340a783fe029c00286f50492087a053c00504ea018c8e78011038e037c39991d70f4e009409b80a7172209f20e3c00503fe473c0e380110a1209e48eb873301bd09e6ace80f283ff001413a8063239e08f4393873323be475c9de827918561a9c3d395eb233e009489d81ff19ae13bc66e4279800a4ef48e7823d0e66475c8e28275002209e213ece591ccd09e60028063038e30ac09980d7089a1e9c0128e59071909d600298b70b39026e04d91d684e708840124271800a475c0438849238909b600285fc84cf00141008213227664548eb418f800a063a132c191011d0976002825d2b15098600283fa84bb09941358ffa84b700140d540cf807e033a013c91b004d09663aa84ad14e639a212ac2210c09092e04f80b0848b1cc422d420994224874390921a816300d40584101815e04020e4c11d05a2011c4bd41b1800a087a0d6c3cd002a07220cec23d033a202c4088e0a80e701cc628419d833a00141ee91be833b4b341e88163800a0022066c3cd01262d3a00ec0cd102a0072072c181093e061a067c5890e5103366e8880f1b9902860508fb723d211248f740a181423ed422591ea8143111c1d8406380c60014125859a811f033400380ce80c70cc4031407b80821a7a031c06d02c6018c36e81b080c701ec0b180630362010400283f106aa01b4339860f051a06b203dc06303620104036868d000a023c03d80e50ce62094002806d02c600e405083f10496)))) (q (q (ReplayFast.packedGroup 6 0x2fda14cc0091cf10a4e0048e74851f0024741428d801239f2145c0091cd50a260048cb8850f002466d428580122fca141c00917f90a060048bfe84ff00246d9427d80122d1213cc0091b9509de0048dcc84eb00245ea4273801220aa138c009078d09be00483c284d300246bb4267801235e211bc009190108d60048c7e83e3002463741eb801232120e3c00918a5062600483c8830b00241e041798012374a0abc0091d09051e0fa92db059d04660f59216820714ac0c48862816700a40bc81670165024e045803c80a315e49e8400186de0002010c021259a0f740b1402180120044966801d047a073c6e680930042314c13682370206371c0a38dcb018255c448b868900a2372408c815d020a14e4a6a84090eca00240b5823d1b8e37445378dd3283603dc2f585930f0606143d693610d4e115c0ab41858012371c008823d14e63744a608a6f1ba5046600e803d0a36071c08c4051845205749828105297e00f2010c009259a3734049801d039e06945ea818504ee372c0108dc703e2372475a803d00a251220f8c009259a373404981cf034a2f540c28dcb0af2007411e80211b8e55c448a88ef2eda0442010c009259a37340d28bd5039e024c2ed808104ee008409587db197208d411e415f8b4e048a062c46d0079014e05e82cb005d00f600880df04f209bc02980c502be00f41de93af15bd031613a805382be00f4134871b0342315201ec00903e2014c13c80c517d6099c01e827284cf014c5ad40c584d2014c638815f04f26484cd794291bb603146b58e43018609b42bc8e412ae224544778e1304ce03645ad41f183e209c41348c5484e3057c029871b04f24ebc1de8e470da20dbc000826d12bd07c60f8815f00a609c40c78bea84e309bc13c41f184f2057cc398ddb04d209c2029c15f03e209e413e8053035213ec56f427d80a609d61348af880a709a462a81cf04f2014c137c27330e6057a029c0530ba6376a029c23704da014c13c8c01180a30242bc836b050506863e283bd040a3df43b081a084d309e40d3815f03e361cc6ed415f8012057c13c826903e2376a134c15f16fa057c54e827904fe323c0ae840f04dd07c600a8c0b0346174c647415f84d207c416f815e84d309d46ed827903522f5a0f8c279100e031440599291d39057e0af85d51fde07c413482850502002400a827904fa2fac600836b1dd2099c2818ade850b002400a93dd15ae0a06b20827884d3174c0af41f18012057c00a82791812068c2e98c8c82bf0a0413c81f104ea09e46ed8011034e06a46048269173a037c1c5815f04da3002140cddb04f206a4604827584ea09e213fc1a704f109f6c9480de84f300246e24277822a057213acddb034e077c0e7859702523152139c1a91bb509c60d48b9c84df06a460542699c8a06a45f5426784ce3a4c13485d3191109a60048e5b04ce3a4c00a81a31805099e0048e5b04ce322454881a91806165c0948b7484cf00240d38e5a84c3075c12d802e84bf015c2d9812284af2cac0ae42518012368a0e4cacd01dd014e2cb81288077014c01d8000832b03e40e4406380125982011c5d9041d0076004801d047900260318261258e0024bef8195004606c20bbc60f3219032e0bb820e800b00140654247800a091a072c00501c9062e002818a83df00140f7415b800a056a0b9c00502e502160028084849f00141ff4165800a0592040c005010105de0028176848b001434e4125800a04920f6c00503d908fe00296e48473001420141d9800a07620c2c005030908de002862c8453001450c4223800a104a10fc0052e6108660028508842f001437d4215800a17ba02dc00500b5084600286f0820f0014083420f800a55620ebc00503ad08260028eec840b001453240f7800a03da101c00518550806002988a83ff001435641eb800a60a20f0c0052cb9071e0029752836b0014b6941b3800a11320d5c00524d9068600292dc833f001449a4197800a401a0c3c005218d060600291d282b300148dc4155800a40ba0a7c0052061052e002908c828700148db413f800a472a09cc005238104de00291d0825f00148ec412d800a40e2093c0052129043600290fe8213001487d40e3800a3fd206ac00521e5031e00290f0817f00148c640b7800a4192056c0052171029e0028fa4813f00148e6409b800a40ca04bc00521e902560029084810f001484b407b800a41aa037c0051fa901b60028362807300141ad4031800a4752011c00502aa01b2009c26b04de0002004c00500da00240098023006200140368063200900c601883068013018c002803900da01bc1b6800880df065c6288005007201bc0369327047a1b444078b430bfa496cade819503d64562037c005006100e60378b5300722f8a037c1a5000a01b4037806303565a542ac406f80de0014143406f832a00142fe8c6080a70014029826f2065014e13b812e807709ac8294033848a0822018c0632d2900be00281a0805b413c12f917c805700140c081870b52052a012c005328d0006002802d00024b1c01291bb07aa2d12012c02500024b1cc3983c7000a00042ea9558804b174c000c0050b3a018c002800123be167401283d523761fcc008882a804b00b45a24001800a0094000802d005600bc14f8293053a0424849916b04a246ea017c005005e473c39380250076) (q (ReplayFast.packedGroup 6 0x4072032c017056e30440d1829880b74834224920080af41247aa905108da09f2025c1fb011500c67fe8fd30e863fb2004c01102ba00c400481a100961abc0b2404b801e00c40258009034205ac09185d904da073402b80f70f72616202bc04b036e0574018840f02d6048c2ec826d01b2030c2e18393003a015c12a80f309ba016c060811080af003c025815d02d6048c2ec81b7081e011421280310012068406c80c3270e170c1c9826d01f201943d78939322e04cc28d942b0166037c02b885b05ae1c8c8d540578a360b1402b91fe8167007402dc23d022202cc48a88ef00b6384c0a682b0809700c4004826d0096068410b40c1847a0acc13b404b831e257c35781ae806300c402540b3818217c202dc2a703522f6a02bc0df05421bf41334031845249542b880db09a90026008803102d6048c2ec8393003a057413682730166036438a8057001e077c0d880f10c86536404680e90266134c004920080af02cc06c871502d60e4c139815d02461764136804500ae07f402d87b90596032e019823c80b706dc0ae8045084a02cc02b8a1303fa09b40b58393003a09cc07781230bb2103cb9480d90e2a05d4a2a81e300b60ee4065855f039a0ad202dc16b072605740db8045084a015c139826f0656016a02bc26d02ba05ac1c982730166034492d81b7024617642079729008a169421285a902ea17ac02b812504de03dc3d7806509ea0c3207bc7b9059602f202bc26d02ba05ac1c9801d04e602cc068925b036e03bc09185d9081e5ca402285a5084a50ac06c8715006205d4acd800f01ee09341dc8057130e07cc07c822f006603a412c40f9844a1a9c2a5405784e6015c3d740f784e61ee4120826f0f5e019495140ef92be08ea059c16b024617640ae80f902d605d416781e10e7e0e4c139815d003a08a492d826d01de02cc01f80ea806305ac1c9822900625bcc06c93670ae2136c1398a8901ed03e6022816881ef05ac1c9801d04da003c07581b50442077a06dc0db01d5012e0b5839304da4f14007403182d60e4c00e826d0096003c079808d002209cc099803081df257c840404b82d60e4c077803d0a2e0f7402540f181d6003c92d826d036200bc0ef972b24c62b941dc81f281df05ac1c9826d0882004428d40db82d6048c2ec815d007e03a40b440cf8b12036a05cc59709ce5d14200407f807a01fc0d9403187ba00c2052c2b7046901b60b8806c81433f34223920281230284062408b811605f407f408b854a03c407f4075836e176c12d817280c316247c884be80af515424e404b84e6058a015c46f0079007e0f2804a801f00ac0ae800f007e007c0e7805b00c203dc067801104e617a43c18057037e24fc042819f012203e429b87b280c3004400781cf00c201d4042808b00b600ac00f815d04e61e0c048848f04ae05dc45a81b081235fe4040c1b10c96077a030c05b04c20574007803f003e01840878149027a495415c406182ba00fc07b80cf00c21e0c03cc01104e5016e066802b001e057446c81b119de073c13086bd0c3200fc02d808b00ea0204087814902a20bb41fb91470391016e015800f02ba23640d88cef039e098435e861901ee033c02d85d904be06ca02dc02b001e057446c81b119de098435e81cf00224e3c10c86ea80970b74606402b801e093c0ae803f04c20ad407b8787019e016c015806100f2012c1fb80ab01f24e04b014061812216cc0af404b849e03dc0ae803f039e03bc03c845908ce06cc0ca80b901c900ae130815d07724e1c0ff82ce801f073c0ae800f014a00ac15a815302520332015c261001e03ac0ae83b903fd003e05280610bce03ac0ae800f04c202ac0ff820f005616a42ec82b5271a0bf417d8a71099215d43d48020801f03ac13080ab00c2179c00f815d009600ac0ea82b501ee083c12282f505e61e1c2ec9729271a29c426497630aea007400787a903ee06741444061814a051c015c0eb02ba043c08a826107ee018402581d5041e05c42d3802b03320aec12241d5842e2d7cc2c4147828e03ac0ae81ff04c1051e075815d041e176415f40a581d6007c0ae810504c207fc10785d90bb6012c12080a504f65364008801d2e5642d445a98512462051c01e8cbd1982512466140a582ba007c0d8825b03aa4ba400882de8097029402581b083ff1abc0ff42df81d6183496d882103625fe43d782731f3a0a245d481a9198508363ff827283a709d413b81a5038d03ae07580cc821b0f74086401f872616e400f81710baa17942df81ef02ba096cbfc92e904b600542ea86551286039200fc17102de0574111825b003e074c10680bc85070a14367828285bb0f9c155400588da001401e42d98a2e00f216bc13707b646b2124c6f5049109f6224803c83bf06c4b96802e835b01fc01e40cd84fa03340d68b4f03be09f2066c27d0ba60332000c6d10001013e2c6803c8013002402742598012096200bc009002d07ee00481fa802b002400a42d58012597a032c00900c905f6004817c81ff002407f42d180120f4a167c00906010b360049740858f002477242c580120e32161c0090da5098e00482628583002453542bb801229a215cc00931e10ade0048ea4856b002419b42b18012371a157c00918f50aae0048e668553002473742a780123722151c00918f90a860048e70853f002473f429d8012) (ReplayFast.packedGroup 6 0x3ddc83a9001006e084c24a42118926084210ac40b00c90846007822d00125792107c64d002106662ea814c80c3018411e407380e608f207dc0fb0479012e11e804b033100ce019823c810308f40258080803f012c00f4195847a012c0ca420d80960a0c11e40538096014c11e418b847a012c0c54131826208f20c2c185047901f603e823c8327012c0c94141828208f20bdc17b047905960b2823c8413012c166823c82b7012c0ad823c82b308f40258158840b10ec11e4107847a012c0834203a7c208f2100d9010479051e0a3823c826708f4025813283ff29bc11e4129847a012c09441fd926208f20fdc04b29b1044e0258113047907de4e1823c820708f40258102820308f4025810081f3012c07c823c83e308f402595f683df254c11e41eda64a08f20e8c04b03a1035e06b823c83d31c8c11e41e7855a08f20f2c7310479078e395823c83c31b3c11e4011809600420efc04b0561076e02582ae83ab012c5ec41cd80960aaa0e4c72f047906fe271823c837313b411e41b78e6608f20dac4ef04790336066823c835f19f411e41ad8cf608f20d5c04b051506860258c56833f012c6f3417d856608f2000c04b047a05f4000406da96e01b2013c027063506760258a6c82ef05dc007419b811a003a045c04b050a0694157403b8096022c12e89a90075018638d806080e71c6cc8b4023804601ca0ccc71b1df103b6076807280db01b403940818e3602020cac71b03bd014e38d805283171c6c16541858e3607a20c1c24500e505f638d895e82831c6c0a04171847201ca0b5c339042d059e10a807282cb1c6c66f415f867217fa0adc71b058d056638d82c2820f1c6c083414d841e01ca0a3c71b151104ce38d96e8825f0ce4af841298e364ad2089c71b1169042e169807282071c6cb9541018e3653ca07fc3390c1103e638d90b481ef06ac03940df8672498a06bc71b2755034619c8716819f1f1403940cd8e361c4a064c339049902d60b88072814f0ce4138409f86720612042c4491eb101fe400804da59a0072025c04b03ce05bc2ed820f03da088a025c04d0072080c33c838103ce05b42d985b902ea05742ed820f03de003c0e7825b05c601dc0254075814e0562025c0eb019e012a033c24100e501863318225033501760b38072809f10f406b84d4809b073c00780cd03320212024c4d30ea6037a008c0110dd500e601c81250252006c004804902ca00ba024c039026604a400d8047845a003a021c4a10bb2051a01cc0390c9a128c05a818b029900f6023815c8073006c0d84033813e1ccc393812e8037012402192c5280e013400e8033008626a40db80490caa2604a15801b016a03e4962804f216a56ec76f96c30d7200f402e80f7035a019c16d806d001201cc0c2803880bb0b8c0ed403d81f23b7c35c95bb216a06cc07c80f7035a017401e801d041e048c12380730b6605ac1ec82c10073083401c404f806610cc021942b0caa012405a80f913024b1408181b70366048c0d685b3009603aa026c0432856195402480b50bca03e44c092c5036e08fc0d9815d04924d940d680c901d6017c03040338caa012402180b52856034496280bd009e06dc02486551302010ca15801b016a03e4081807507ee035c07b805d00be501c05e80ab001205f4117815f01be00cc107812301fe17a4080810b009901d602780ea8067037c13980328037006c0898182809f010ca158655009202d496281b700fd010e021815c80671c54019404b8c323e42021c15b01be01d400d8655009226040ca92c502064e3429e8201033e09b40ba82290b660674251804f00ee02f4075801d04223e4402582c1041a010a0cec075258a066603b80cc82b70574024807500360654218819f02b616ba0cac6550092260496281b7047e08cc0ae418f840a01ca0a1c3bb00e504de01b83de814f029c2248142807308240c78038813f027c3918136831f0cfc19e833b22b901860e7852b097e01840d68797045d03fe0c282630e2e090a078c0f101fe00aa0b2d5e501d504ae0958164808f011c072417d807a031411680f9285505de04680cc82a7087c0394039807201ce0a980731b79054e0bb93bd02a664a406f816930e636ec6db8db91b8210ec6e1417782ee4ef40a9992901be05a4c398db71b7237045148dc282ef01cc6de81738baa036a039c073035205cc03940d181a21bd2039c07317a505ce00481a503e105a62ea858f02a217da039c1690012005403981f082d300546de81a704fd059607b857480e7002403941638656165c0449460829300fc03b8028809f054c37a85f7095e12ac0278381008e0522079c52b00c1033607980cc824b0494066415f85b20332046c08d0199024e04980cc82b7144406641538a1e03320a8c503019903a607480cc8107020c066407780ee033206bc0d70199034e06980cc801300240664135837204d209fc5b3037d00b6016813e80a317140284131900604c2080c3590201053622084208293110421341478882108a01ec471007904ce22e803c8253117c01e412589fe00f2046c08d007903fe349803c81f3161c01e40f7887200f2078c437007903be2c9803c81db087c03683bb2441016e02d8fca81b700f492e80cc81b31a9c01e40d1807a1454066408981120332060c0ed019902ce05e83f701d5022e0ad826b04a6))) (q (ReplayFast.packedGroup 6 0x3cc07540058362002c0ae84890f3a1e843d181d12ff2003400280c5036e0724050400da59a02f4065800d099603aa006c6c3009603c4066400b8f3a0132003c64b0021001602d80c48007001c001921302b200140d884890036046453981aa8007003c00380050442089c01780032419001e00480e9039e003c0ae81f5011a02240418077020a0b8c1c9812300861764003800b001a0294205808a801b0144032400b80d20a640e692c3081623b44d68003214200b423c889722f9001e1068209034a056c14740058076415c00281b101f6484c00d81e324024834263864900c100167a181cf00120014852805502ee08a4007817502ba62dc04480830152007c0ce8a7d042a4802002d0570076001488a98b9006a0702002d0570076006c24980412402460409b829110a6229415e81f503ad000e0c981b703ca07a401886350416000c1258007002e001482b90610072413c0e2887f11024b2445087430016404c82380d702ca19bc0a181252eea0212002c017000600c40c98493000a003401c8018801b06dc0c984930062000c00b8081000a18d4105824b20aa180c43f8881259222843a1800b001900660c984930102005c01886350416000c12586bd003200a40e2887f11024b244508743001601cc80440298416413480580710c0500660c984930102005c00380310c6a082c001824b02ca1fcc00c903f209a002c91186028033082c0e288851196087200bc193006218d41058003049607a40f281b7025a026c0de8039029e071443f92c910ae1d0c0cb80d702ca12d43f9815505360992003c193006218d41058003049607a40f281b7002e001c096809b037a00e40a781c510fe2204964885711421d0c0cb818901ae055425a829b011e0e2415e401789260202003c677002e0c4c00387ae802f005c0c980310c6a082c001824b03ca124c3018005000e21fc440902d259222843a1800b2026411c17c815e802f064c01886350416000c12581e520c6001e0c98493000600c41058635036e19dcb2281c310fe221444092c9117622843a18005001600340c490090cde001c007977504360b841ee831f204d003680690410fe60592005c3cf05360af2003c49301a200649a495752c1d00160c9820b0c6a070c43f92c90e86591406181e92022064c10586350386221445d81e90cee03ac007821b07ba40ac18f82e102066382001c031041618d40f481930d7a000c01c800501d2001c84f8fdf024e0f740e280b1110a027446580c906e1001e0028193000600c4105800f010601dc07480390c6a124c0dd800b00ba00a407a801700de052c2d880b1010221fc003808710be003405b80fd13c6025200bc20b0c6a064c44181930439002e0028193000600c410580e90c6a0794019801700163f82019c003000a03a4018820b0c6a064c005806e802f003c041808d011203a40c980390386220445080330d7a06ec0058eeb07ba0af406880ff002202bc0c28141028e054406e8fd70fde007c1cf8a7d0816005a019c1931fb2002e058809d01a100160758677001e064c249822d01be017c11880ab020607cc17c810b0305000e35e86770006081c01881e90326030400585b1110a232c0f286bd036e19dc019800500b63f1c0978011028202441e7837080671af4107400b8d7a06dc33b820f00ad000e018820b0326124c35e81b70376083c0078077011a020c001813d0066026c824800b038900ce07a8031041618d40c98493036e19dc2d880b110fe001c42f800b006604e4040812f0302003405680fd13c602fa005c8851196064c1ee80df06e1000e105863503261b2c7ed909d0b6202c40408885110e0274003800b0146428c970885300520034001906711da03f43b68759211100c6023819b036e124c0188047035e079488a81e92226016486686bd041e442c0c98ffb006e025c1ee8135052a440c039c1410021016635e820f0926442c0c98ffb006e025c02c81652692583c3f982e10436440c87383cf063e22dc463884d06e20f7c0b59070806306b40d786bd008e083c0f48193092603a40078031221a042483a900107ba020409b911b109e2144429888f1172251c46588a50e860af4869829b0436441c876830321c60c7c1b881df0592102c3b64031808e03a40d786bd041e124c0c980e700620354865906f07ba0a5c4a48742806306bc073807b008e003c041807701d206ec018838307aa064420b81db081606cc11a403180f60794249803107ba043406380e3030e01cc25a81ca806301ec02380e90326124c33b818d1fda197c018418d80f607942498193026e213c447874321aa43240c4c0730fe6054403c407b8926064c33b8047001e08ac04180e903ca41dc03d8fd320d20f7401b8135052a41b43f9832b031a062209ac2bd11462284447884d15c257ca073c047001e020c03b808901d21af410781e5092606ec06b816502a204d4073801f081606cc03240e7a21e41bc3f987b72201011e0f48193092619dc0fc82110072039c07595d7008d08460fc84930d7a06dc7b88449041e442a0fcc6bd0cee07e4103c20f018907e60c984930cee00e409282110426035caca81f91eb63dbc7a78f6b006e19841ef41f983ca19dc4fe81f920ee3f4c8348217040e41ba10bc29500e641b20fcc1f91082210c964884d07be00c2109c1e9221a) (q (ReplayFast.packedGroup 5 0x3e1c9c6811d007e003c085823080030034001815d01f2040c0c98171019e001c0c5811301da488402e818f001e08ccc70800105a9001e00680f902ba064c00180cf00ce03b2002c0cf0326001c0998067028601b2001c15d002e003408285ed003a06d4005814d00f2176400181fb053e5124077800501b2003a006c5ed003617b4004800d03a61e0c0a685a90b4e05740778093021e04ac08a80b2801b003400b85c70bda00740f681d9122d003600680090026008c00a81a5053a0a340448001050e05fc00840158012071a006c0170b8e17b400e81ed122e1a24004801302e2003400a801700120534114815d01821764027810501a60e9ca5f8064802b003406080170b8e17b400e81ed122e1a240618027029a05742ec8105297e0aa2006c009001a004e00b85c70bda00740f689170016076414f82d1004a0a02006c017019e17b402585e70b8e00740f689170d1223ac0da80b5001a05640ec801303ce126c134847514f9003600b878302e2012c2f38009029a057405e81b10b521764082804500ba52fc05c80648017002c3f180150035002e0058274800b00ac94c800527e9002e004807f001a05cc006801f02760c2400b800b054607fc11b400b802e07843f18079004213740148003001500a60d282a08017005c3dd85cf03c203bc23b813102f619dc474895509321f5c20487650015008600b87e300f2069415081bf023e484c90a810324c1003600b801f02761f8c0dc800d004201e402580631f96051400091ae8043005c00f802103d60a4c0f788f512d2080c0cc4021802e160c2e787bb0042048415380170bc211dc0f781f711e2154448381610725003600b81b90fc6073c00680790005008600b82a303fe047c11b81fd040a08d200fc1690fc6006e03c8020803306c40ca81030c86638200bc0190012005c0ef401983aa006400a819e8033002400c81de80231e0c2f4815d0b2e073c0ba814d0b52026402e80ed0c3e014a006c39302ba003c0b7816d0291000600680010012004400d81a90175006e0708bde8033069c0d040018002003401080150baa1e9cc3985d302ba066406d836b01ca00f401f958d014e01d200bc1a30341000601087a9001a00140008f8700361764083400d801a09dc00481c70022069413a4011866a003a006c021001a174c0e3400d90020034128987302f2077c2ea80db02d20804153400d802a09d409081df0baa0c4c1958289001a09e406d815d00d61242006d87302f2077c1028169054d002e94c802a800b002c3c987a10f3a1e8c00281930c9607c4024803900fa192c00880f930a262740e781dd0bb2046c094816f027e) (ReplayFast.packedGroup 2 0x102fa0442000c001001605e2000c009000a003c044800502ba043c08a800f0f060cd42cb800102c6027c00c8523000602ca002d87303a5000e32781008003000cc39800104ed000e000800b0332055a000c00d0326000c067878302ba0014000814301ee054c080816701fa124c321864d022e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40098 : (runProg 6 (evenMask 217) (s40098,get4 s40098 0) p40098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h70 h78 h87 h88 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40098 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3264,(R Z6943 u70 70),(R u1 Z3 1)⟩,⟨(R u24 Z995 24),Z4350,Z7822,(R u24 Z995 24)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5021,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2491 49),(R (R Z5643 u26 26) u90 90),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z178,Z3489,Z7099,Z178⟩,⟨(R (R Z1142 u70 70) u88 88),Z4572,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u109 Z1924 109),Z5272,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2650 u60 60),Z5779,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z449 65),Z3713,Z7461,(R u65 Z449 65)⟩,⟨Z1395,(R (R Z4782 u8 8) u126 126),Z1395,Z1395⟩,⟨Z2083,(R Z5424 u87 87),Z2083,Z2083⟩,⟨Z2807,Z6314,Z2807,Z2807⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z4004 u8 8),Z7622,(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z4879 u8 8),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u43 Z2249 43),(R Z5554 u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6798,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3300,(R Z6970 u70 70),(R u65 Z28 65)⟩,⟨Z1029,(R (R Z4416 u87 87) u126 126),Z1029,Z1029⟩,⟨Z1778,(R (R Z5195 u26 26) u90 90),Z1778,Z1778⟩,⟨(R u113 Z2516 113),Z5671,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3546,Z7157,(R u1 Z200 1)⟩,⟨Z1160,Z4624,Z1160,Z1160⟩,⟨Z1980,(R Z5308 u126 126),Z1980,Z1980⟩,⟨(R u124 Z2671 124),(R Z5816 u126 126),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u43 Z519 43),Z3767,Z7493,(R u43 Z519 43)⟩,⟨(R (R Z1436 u26 26) u60 60),(R Z4802 u8 8),(R (R Z1436 u26 26) u60 60),(R (R Z1436 u26 26) u60 60)⟩,⟨Z2099,Z5447,Z2099,Z2099⟩,⟨(R u24 Z2844 24),Z6430,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z776,Z4084,Z7738,Z776⟩,⟨Z1587,Z4931,Z1587,Z1587⟩,⟨(R u45 Z2309 45),(R (R Z5587 u26 26) u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3093 124),Z6844,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,(R Z7010 u70 70),(R u65 Z64 65)⟩,⟨Z1077,(R (R Z4448 u26 26) u90 90),Z1077,Z1077⟩,⟨Z1837,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1837,Z1837⟩,⟨(R u49 Z2532 49),Z5717,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3595,Z7279,(R (R Z273 u8 8) u14 14)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z4708,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2021,(R (R Z5346 u26 26) u90 90),Z2021,Z2021⟩,⟨(R u113 Z2719 113),Z5849,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3826,Z7538,(R u16 Z577 16)⟩,⟨Z1477,(R (R (R Z4826 u8 8) u26 26) u90 90),Z1477,Z1477⟩,⟨Z2202,Z5487,Z2202,Z2202⟩,⟨Z2872,Z6628,Z2872,Z2872⟩⟩,⟨⟨(R Z904 u26 26),Z4208,Z7776,(R Z904 u26 26)⟩,⟨(R Z1619 u87 87),Z4959,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2328 109),(R (R (R Z5606 u26 26) u90 90) u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3143 109),Z6863,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3417,(R Z7035 u70 70),(R u65 Z127 65)⟩,⟨Z1104,Z4498,Z1104,Z1104⟩,⟨Z1878,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1878,Z1878⟩,⟨(R u49 Z2591 49),Z5757,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3654,Z7422,(R Z349 u87 87)⟩,⟨Z1360,(R Z4743 u8 8),Z1360,Z1360⟩,⟨Z2051,(R Z5380 u126 126),Z2051,Z2051⟩,⟨Z2770,Z5996,Z2770,Z2770⟩⟩,⟨⟨Z618,Z3880,Z7589,Z618⟩,⟨Z1516,(R Z4855 u8 8),Z1516,Z1516⟩,⟨(R u107 Z2229 107),(R (R (R (R Z5519 u26 26) u87 87) u90 90) u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2937 113),Z6740,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z958,Z4294,Z7792,Z958⟩,⟨(R u16 Z1641 16),(R (R Z4987 u26 26) u90 90),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5624 u26 26) u90 90),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3184,(R Z6900 u70 70),Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3272,(R Z6951 u70 70),(R u1 Z9 1)⟩,⟨(R u24 Z1001 24),(R Z4364 u126 126),Z7833,(R u24 Z1001 24)⟩,⟨Z1731,(R Z5027 u126 126),Z1731,Z1731⟩,⟨(R u49 Z2499 49),(R (R Z5649 u26 26) u90 90),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z184,Z3496,Z7122,Z184⟩,⟨(R Z1146 u70 70),(R Z4584 u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1939,Z5278,Z1939,Z1939⟩,⟨(R Z2654 u60 60),Z5785,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3721,Z7467,(R (R Z480 u14 14) u26 26)⟩,⟨Z1408,(R Z4788 u8 8),Z1408,Z1408⟩,⟨Z2087,(R (R Z5432 u26 26) u90 90),Z2087,Z2087⟩,⟨Z2821,Z6334,Z2821,Z2821⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4032 u8 8),Z7631,(R u78 (R Z722 u70 70) 78)⟩,⟨Z1575,(R Z4894 u8 8),Z1575,Z1575⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z5566 u87 87),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u107 Z3037 107),Z6805,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3310,(R Z6997 u70 70),(R u65 Z34 65)⟩,⟨(R Z1036 u88 88),(R (R Z4428 u26 26) u90 90),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1782,(R Z5206 u126 126),Z1782,Z1782⟩,⟨(R u113 Z2520 113),(R Z5685 u126 126),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3553,Z7206,(R u65 Z231 65)⟩,⟨(R u24 Z1202 24),Z4648,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1990,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1990,Z1990⟩,⟨Z2677,(R Z5830 u126 126),Z2677,Z2677⟩⟩,⟨⟨(R u107 Z545 107),Z3794,Z7523,(R u107 Z545 107)⟩,⟨Z1447,(R Z4809 u8 8),Z1447,Z1447⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5457,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2852,Z6446,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z796 16),Z4102,Z7751,(R u16 Z796 16)⟩,⟨Z1591,(R (R Z4939 u26 26) u90 90),Z1591,Z1591⟩,⟨(R u109 Z2314 109),(R (R Z5591 u26 26) u90 90),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3097 124),Z6850,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3359,(R Z7016 u70 70),(R u65 Z71 65)⟩,⟨(R Z1091 u87 87),(R (R Z4452 u26 26) u90 90),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1853,(R Z5230 u87 87),Z1853,Z1853⟩,⟨(R u113 Z2552 113),(R Z5730 u126 126),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3601,Z7403,(R Z322 u8 8)⟩,⟨Z1267,Z4720,Z1267,Z1267⟩,⟨Z2029,Z5352,Z2029,Z2029⟩,⟨Z2731,Z5856,Z2731,Z2731⟩⟩,⟨⟨Z593,Z3847,Z7543,Z593⟩,⟨Z1494,(R (R (R Z4830 u8 8) u26 26) u90 90),Z1494,Z1494⟩,⟨Z2206,(R Z5501 u126 126),Z2206,Z2206⟩,⟨Z2880,Z6690,Z2880,Z2880⟩⟩,⟨⟨(R Z908 u26 26),Z4220,Z7780,(R Z908 u26 26)⟩,⟨(R Z1623 u87 87),Z4965,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2332 45),(R (R Z5610 u26 26) u90 90),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3151 109),Z6872,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z141,Z3434,Z7068,Z141⟩,⟨(R u24 Z1108 24),Z4516,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1884,Z5253,Z1884,Z1884⟩,⟨(R u113 Z2605 113),Z5764,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z386,Z3671,Z7448,Z386⟩,⟨Z1371,(R Z4750 u8 8),Z1371,Z1371⟩,⟨Z2057,Z5392,Z2057,Z2057⟩,⟨Z2779,Z6012,Z2779,Z2779⟩⟩,⟨⟨(R u45 Z638 45),Z3884,Z7600,(R u45 Z638 45)⟩,⟨Z1521,(R Z4861 u8 8),Z1521,Z1521⟩,⟨(R u107 Z2234 107),(R Z5532 u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2963,Z6760,Z2963,Z2963⟩⟩,⟨⟨Z971,Z4312,Z7797,Z971⟩,⟨Z1652,(R Z5000 u126 126),Z1652,Z1652⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5628 u26 26) u90 90),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3235,(R Z6914 u70 70),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3279,(R Z6956 u70 70),(R u65 Z20 65)⟩,⟨(R u24 Z1007 24),(R Z4380 u87 87),Z7838,(R u24 Z1007 24)⟩,⟨Z1749,Z5042,Z1749,Z1749⟩,⟨(R u113 Z2508 113),(R Z5661 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z188,Z3505,Z7140,Z188⟩,⟨(R u24 Z1151 24),Z4594,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1955,Z5287,Z1955,Z1955⟩,⟨(R u124 Z2663 124),Z5792,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z489,Z3739,Z7474,Z489⟩,⟨Z1412,(R Z4792 u8 8),Z1412,Z1412⟩,⟨Z2091,(R (R Z5436 u26 26) u90 90),Z2091,Z2091⟩,⟨(R Z2835 u87 87),Z6368,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u16 Z732 16),Z4056,Z7704,(R u16 Z732 16)⟩,⟨Z1579,(R Z4900 u8 8),Z1579,Z1579⟩,⟨(R u107 Z2275 107),(R Z5573 u87 87),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3045 107),Z6812,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3322,(R Z7002 u70 70),(R u1 Z38 1)⟩,⟨(R Z1041 u88 88),(R (R Z4432 u26 26) u90 90),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u43 Z1801 43),Z5210,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2524 49),Z5701,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3578,Z7226,(R u65 Z239 65)⟩,⟨(R u24 Z1208 24),Z4680,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z1994 u70 70),(R (R Z5338 u87 87) u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u49 Z2688 49),(R Z5837 u126 126),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3800,Z7530,(R u107 Z554 107)⟩,⟨(R u124 Z1457 124),(R (R Z4814 u8 8) u87 87),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5474,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u24 Z2858 24),Z6582,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4120,Z7762,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1602,(R Z4950 u126 126),Z1602,Z1602⟩,⟨(R u109 Z2319 109),(R (R Z5597 u26 26) u90 90),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3101 124),Z6854,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3376,(R Z7022 u70 70),(R u1 Z91 1)⟩,⟨(R u24 Z1096 24),(R (R (R Z4464 u26 26) u90 90) u126 126),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1862,(R (R Z5236 u26 26) u90 90),Z1862,Z1862⟩,⟨(R u113 Z2556 113),(R Z5745 u126 126),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z328,Z3632,Z7407,Z328⟩,⟨(R Z1279 u26 26),(R Z4735 u8 8),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2041,Z5363,Z2041,Z2041⟩,⟨Z2749,(R Z5864 u126 126),Z2749,Z2749⟩⟩,⟨⟨Z606,Z3866,Z7552,Z606⟩,⟨Z1501,(R (R (R Z4834 u8 8) u26 26) u90 90),Z1501,Z1501⟩,⟨(R u43 Z2217 43),(R (R (R Z5510 u26 26) u87 87) u90 90),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2890 u88 88),(R Z6722 u70 70),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z931 u90 90),Z4240,Z7784,(R Z931 u90 90)⟩,⟨(R u16 Z1628 16),(R (R Z4979 u26 26) u90 90),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 Z2356 109),(R (R (R Z5615 u26 26) u90 90) u126 126),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3171,Z6878,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3460,Z7076,(R Z166 u8 8)⟩,⟨Z1112,Z4536,Z1112,Z1112⟩,⟨Z1888,Z5259,Z1888,Z1888⟩,⟨(R u113 Z2616 113),Z5769,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3682,Z7453,(R (R Z404 u80 80) u88 88)⟩,⟨Z1387,(R (R (R Z4771 u8 8) u26 26) u90 90),Z1387,Z1387⟩,⟨Z2066,(R Z5410 u126 126),Z2066,Z2066⟩,⟨(R Z2784 u126 126),(R Z6086 u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z3974 u8 8),Z7605,(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z4867 u8 8),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2239 107),(R Z5542 u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2972 u26 26) u60 60),Z6787,(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨Z986,(R (R Z4320 u26 26) u90 90),Z7808,Z986⟩,⟨(R (R Z1672 u80 80) u88 88),Z5012,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨Z2456,(R (R Z5633 u26 26) u90 90),Z2456,Z2456⟩,⟨Z3241,(R Z6935 u70 70),Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3296 124),(R Z6962 u70 70),(R u65 Z24 65)⟩,⟨Z1019,(R Z4402 u87 87),Z7843,Z1019⟩,⟨Z1768,(R Z5052 u126 126),Z1768,Z1768⟩,⟨(R u113 Z2512 113),Z5666,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z192,Z3521,Z7144,Z192⟩,⟨(R u24 Z1155 24),Z4608,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1964,(R Z5301 u126 126),Z1964,Z1964⟩,⟨Z2667,(R Z5809 u126 126),Z2667,Z2667⟩⟩,⟨⟨Z500,Z3760,Z7485,Z500⟩,⟨Z1421,(R Z4798 u8 8),Z1421,Z1421⟩,⟨Z2095,(R (R (R Z5441 u26 26) u90 90) u126 126),Z2095,Z2095⟩,⟨(R Z2839 u87 87),Z6414,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4070 u26 26) u90 90),Z7734,(R Z772 u80 80)⟩,⟨Z1583,(R (R Z4924 u26 26) u90 90),Z1583,Z1583⟩,⟨(R u45 Z2300 45),(R (R Z5579 u87 87) u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3089 124),Z6839,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3326,(R Z7006 u70 70),(R u1 Z43 1)⟩,⟨Z1063,(R (R Z4440 u26 26) u90 90),Z1063,Z1063⟩,⟨(R u107 Z1819 107),Z5215,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),Z5712,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3583,Z7259,(R (R Z269 u8 8) u14 14)⟩,⟨(R u24 Z1216 24),Z4696,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2006,(R (R Z5342 u26 26) u90 90),Z2006,Z2006⟩,⟨(R u113 Z2712 113),Z5843,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z559,Z3814,Z7534,Z559⟩,⟨Z1466,(R (R Z4821 u8 8) u87 87),Z1466,Z1466⟩,⟨Z2177,Z5480,Z2177,Z2177⟩,⟨Z2867,Z6598,Z2867,Z2867⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4200 u87 87),Z7771,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1610,Z4954,Z1610,Z1610⟩,⟨(R u109 Z2324 109),(R (R Z5601 u26 26) u90 90),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3105,Z6858,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3388,(R Z7027 u70 70),(R u65 Z117 65)⟩,⟨Z1100,Z4476,Z1100,Z1100⟩,⟨Z1870,(R (R Z5240 u26 26) u90 90),Z1870,Z1870⟩,⟨(R u49 Z2576 49),Z5753,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z335,Z3639,Z7413,Z335⟩,⟨(R Z1302 u90 90),(R Z4739 u8 8),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2047,Z5375,Z2047,Z2047⟩,⟨Z2757,Z5903,Z2757,Z2757⟩⟩,⟨⟨(R Z614 u80 80),Z3875,Z7563,(R Z614 u80 80)⟩,⟨Z1509,(R Z4849 u8 8),Z1509,Z1509⟩,⟨(R u43 Z2225 43),(R (R (R Z5514 u26 26) u87 87) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u49 Z2902 49),(R Z6730 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z936,(R (R Z4262 u26 26) u90 90),Z7788,Z936⟩,⟨(R u24 Z1636 24),(R (R Z4983 u26 26) u90 90),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z5619 u26 26) u90 90),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3180,(R Z6894 u70 70),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z174,Z3467,Z7086,Z174⟩,⟨Z1126,Z4556,Z1126,Z1126⟩,⟨(R u45 Z1898 45),Z5268,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2634,Z5774,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z434 65),Z3707,Z7457,(R u65 Z434 65)⟩,⟨Z1391,(R Z4775 u8 8),Z1391,Z1391⟩,⟨Z2079,(R Z5417 u126 126),Z2079,Z2079⟩,⟨Z2795,Z6160,Z2795,Z2795⟩⟩,⟨⟨(R u109 Z663 109),(R Z3992 u8 8),Z7611,(R u109 Z663 109)⟩,⟨Z1547,(R Z4872 u8 8),Z1547,Z1547⟩,⟨(R u43 Z2243 43),(R Z5546 u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2999,Z6792,Z2999,Z2999⟩⟩,⟨⟨Z991,Z4336,Z7814,Z991⟩,⟨(R (R Z1676 u80 80) u88 88),Z5016,(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),(R (R Z5638 u26 26) u90 90),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3260,(R Z6939 u70 70),Z3260,Z3260⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3266,(R Z6944 u70 70),(R u1 Z4 1)⟩,⟨(R u24 Z996 24),Z4352,Z7823,(R u24 Z996 24)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5022,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2492 49),(R (R (R Z5645 u26 26) u90 90) u126 126),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z179,Z3491,Z7103,Z179⟩,⟨(R Z1143 u88 88),Z4574,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1925 109),Z5273,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2651,(R Z5781 u126 126),Z2651,Z2651⟩⟩,⟨⟨Z455,Z3715,Z7462,Z455⟩,⟨Z1397,(R Z4783 u8 8),Z1397,Z1397⟩,⟨Z2084,(R Z5426 u87 87),Z2084,Z2084⟩,⟨Z2815,Z6316,Z2815,Z2815⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4008 u8 8),Z7623,(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1572,(R (R Z4881 u8 8) u126 126),Z1572,Z1572⟩,⟨(R u43 Z2251 43),(R (R Z5557 u87 87) u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z6800,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3307 124),(R Z6989 u70 70),(R u65 Z29 65)⟩,⟨Z1030,(R Z4420 u87 87),Z1030,Z1030⟩,⟨Z1779,Z5197,Z1779,Z1779⟩,⟨(R u113 Z2517 113),Z5675,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3547,Z7161,(R u1 Z201 1)⟩,⟨Z1161,Z4632,Z1161,Z1161⟩,⟨Z1981,Z5309,Z1981,Z1981⟩,⟨(R u124 Z2672 124),Z5818,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u43 Z522 43),Z3769,Z7500,(R u43 Z522 43)⟩,⟨(R (R Z1437 u26 26) u60 60),(R Z4804 u8 8),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨Z2100,Z5449,Z2100,Z2100⟩,⟨(R u24 Z2847 24),Z6434,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u16 Z783 16),Z4088,Z7740,(R u16 Z783 16)⟩,⟨Z1588,Z4933,Z1588,Z1588⟩,⟨(R u45 Z2310 45),(R (R Z5588 u26 26) u90 90),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3094 124),Z6847,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3352,(R Z7012 u70 70),(R u65 Z65 65)⟩,⟨Z1078,(R (R Z4449 u26 26) u90 90),Z1078,Z1078⟩,⟨Z1844,(R Z5223 u87 87),Z1844,Z1844⟩,⟨(R u113 Z2549 113),Z5719,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z3596,Z7398,Z300⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z4714 u126 126),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2022,(R (R Z5347 u26 26) u90 90),Z2022,Z2022⟩,⟨(R u113 Z2720 113),(R Z5852 u126 126),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z579,Z3829,Z7539,Z579⟩,⟨Z1489,(R (R (R Z4827 u8 8) u26 26) u90 90),Z1489,Z1489⟩,⟨Z2203,Z5489,Z2203,Z2203⟩,⟨Z2874,Z6672,Z2874,Z2874⟩⟩,⟨⟨(R Z905 u26 26),Z4212,Z7777,(R Z905 u26 26)⟩,⟨(R Z1620 u87 87),Z4961,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨Z2329,(R (R Z5607 u26 26) u90 90),Z2329,Z2329⟩,⟨(R u109 Z3145 109),Z6869,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3418,(R Z7036 u70 70),(R u65 Z128 65)⟩,⟨Z1105,Z4500,Z1105,Z1105⟩,⟨Z1879,(R (R Z5246 u26 26) u90 90),Z1879,Z1879⟩,⟨(R u113 Z2602 113),(R Z5759 u126 126),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3656,Z7441,(R Z350 u87 87)⟩,⟨Z1361,(R Z4746 u8 8),Z1361,Z1361⟩,⟨Z2052,Z5381,Z2052,Z2052⟩,⟨Z2772,Z6006,Z2772,Z2772⟩⟩,⟨⟨(R u45 Z631 45),Z3881,Z7593,(R u45 Z631 45)⟩,⟨Z1517,(R Z4858 u8 8),Z1517,Z1517⟩,⟨(R u107 Z2230 107),(R (R (R Z5520 u26 26) u87 87) u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2942,Z6742,Z2942,Z2942⟩⟩,⟨⟨Z959,Z4296,Z7793,Z959⟩,⟨(R u24 (R u16 Z1642 16) 24),(R (R (R Z4989 u26 26) u90 90) u126 126),(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5625 u26 26) u90 90),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3211,(R Z6902 u70 70),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3273,(R Z6952 u70 70),(R u1 Z12 1)⟩,⟨(R u24 Z1002 24),(R (R (R Z4370 u26 26) u87 87) u90 90),Z7834,(R u24 Z1002 24)⟩,⟨Z1742,Z5028,Z1742,Z1742⟩,⟨(R u49 Z2505 49),(R (R (R Z5652 u26 26) u90 90) u126 126),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z185,Z3498,Z7129,Z185⟩,⟨(R (R Z1147 u70 70) u88 88),Z4586,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1943,Z5280,Z1943,Z1943⟩,⟨(R u124 Z2659 124),(R Z5788 u126 126),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3722,Z7468,(R (R Z484 u14 14) u26 26)⟩,⟨Z1409,(R Z4789 u8 8),Z1409,Z1409⟩,⟨Z2088,(R (R Z5433 u26 26) u90 90),Z2088,Z2088⟩,⟨Z2827,Z6336,Z2827,Z2827⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4036 u8 8),Z7632,(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1576,(R (R Z4896 u8 8) u126 126),Z1576,Z1576⟩,⟨(R u107 Z2272 107),(R Z5567 u87 87),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3041 107),Z6808,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z35,(R Z3314 u126 126),(R Z6998 u70 70),Z35⟩,⟨(R Z1037 u88 88),(R (R Z4429 u26 26) u90 90),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1784,Z5207,Z1784,Z1784⟩,⟨(R u113 Z2521 113),(R Z5691 u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3555,Z7214,(R u65 Z232 65)⟩,⟨(R u24 Z1203 24),Z4656,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z1991 u70 70),(R Z5328 u87 87),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2681,Z5831,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z547 107),Z3795,Z7525,(R u107 Z547 107)⟩,⟨(R u124 Z1448 124),(R (R Z4811 u8 8) u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5460,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u24 Z2853 24),Z6554,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4104,Z7754,(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1592,Z4942,Z1592,Z1592⟩,⟨(R u109 Z2315 109),(R (R Z5593 u26 26) u90 90),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3098 124),Z6851,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3372,(R Z7018 u70 70),(R Z87 u70 70)⟩,⟨Z1093,(R (R Z4454 u26 26) u90 90),Z1093,Z1093⟩,⟨Z1856,(R (R Z5233 u87 87) u126 126),Z1856,Z1856⟩,⟨(R u113 Z2553 113),Z5731,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3602,Z7404,(R Z323 u8 8)⟩,⟨(R Z1275 u26 26),(R Z4730 u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2032,Z5353,Z2032,Z2032⟩,⟨Z2734,(R Z5858 u126 126),Z2734,Z2734⟩⟩,⟨⟨Z594,Z3848,Z7544,Z594⟩,⟨Z1496,(R (R (R Z4831 u8 8) u26 26) u90 90),Z1496,Z1496⟩,⟨(R u43 Z2210 43),Z5502,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2883,Z6697,Z2883,Z2883⟩⟩,⟨⟨Z921,Z4224,Z7781,Z921⟩,⟨(R Z1624 u87 87),(R (R (R Z4966 u26 26) u87 87) u90 90),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 Z2334 45),(R (R Z5611 u26 26) u90 90),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3153 u126 126),Z6873,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z161,Z3436,Z7073,Z161⟩,⟨(R u24 Z1109 24),Z4520,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1885,(R Z5256 u126 126),Z1885,Z1885⟩,⟨(R u113 Z2612 113),(R Z5766 u126 126),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z3672,Z7449,(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1381,(R Z4768 u8 8),Z1381,Z1381⟩,⟨Z2060,Z5398,Z2060,Z2060⟩,⟨(R Z2781 u126 126),(R Z6032 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3885,Z7601,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1523,(R Z4863 u8 8),Z1523,Z1523⟩,⟨(R u107 Z2236 107),(R Z5533 u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z2968 u26 26) u60 60),Z6779,(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R Z983 u87 87),(R Z4314 u87 87),Z7798,(R Z983 u87 87)⟩,⟨Z1655,Z5003,Z1655,Z1655⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z5630 u26 26) u90 90) u126 126),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3236,(R Z6916 u70 70),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3280,(R Z6958 u70 70),(R u65 Z21 65)⟩,⟨(R u24 Z1008 24),(R Z4384 u87 87),Z7839,(R u24 Z1008 24)⟩,⟨Z1754,(R Z5045 u126 126),Z1754,Z1754⟩,⟨(R u113 Z2509 113),Z5662,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z189,Z3506,Z7141,Z189⟩,⟨(R u24 Z1152 24),Z4596,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1956,(R Z5290 u126 126),Z1956,Z1956⟩,⟨Z2664,Z5797,Z2664,Z2664⟩⟩,⟨⟨(R u78 Z492 78),Z3756,Z7476,(R u78 Z492 78)⟩,⟨Z1413,(R Z4794 u8 8),Z1413,Z1413⟩,⟨Z2092,(R (R Z5437 u26 26) u90 90),Z2092,Z2092⟩,⟨(R Z2836 u87 87),Z6372,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z750,Z4062,Z7711,Z750⟩,⟨Z1580,(R (R Z4903 u8 8) u126 126),Z1580,Z1580⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z5575 u87 87) u126 126),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3082 124),Z6814,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3323,(R Z7003 u70 70),(R u1 Z39 1)⟩,⟨Z1042,(R (R Z4434 u26 26) u90 90),Z1042,Z1042⟩,⟨(R u43 Z1802 43),Z5211,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2525 49),(R Z5707 u126 126),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3579,Z7249,(R Z244 u70 70)⟩,⟨(R u24 Z1210 24),(R Z4688 u126 126),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z1995 u70 70),(R Z5339 u87 87),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u49 Z2694 49),Z5838,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3810,Z7531,(R u107 Z556 107)⟩,⟨(R u124 Z1458 124),(R (R Z4815 u8 8) u87 87),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2155,Z5475,Z2155,Z2155⟩,⟨(R u24 Z2859 24),Z6586,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4192,Z7763,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1604,Z4951,Z1604,Z1604⟩,⟨(R u109 Z2321 109),(R (R Z5598 u26 26) u90 90),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3102 124),Z6855,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3378,(R Z7023 u70 70),(R u1 Z100 1)⟩,⟨(R u24 Z1097 24),(R (R Z4466 u26 26) u90 90),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1863,(R (R Z5237 u26 26) u90 90),Z1863,Z1863⟩,⟨(R u113 Z2557 113),Z5746,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z330,Z3633,Z7408,Z330⟩,⟨Z1292,(R Z4736 u8 8),Z1292,Z1292⟩,⟨Z2043,Z5372,Z2043,Z2043⟩,⟨Z2750,Z5865,Z2750,Z2750⟩⟩,⟨⟨Z607,Z3868,Z7556,Z607⟩,⟨Z1503,(R (R (R (R Z4836 u8 8) u26 26) u90 90) u126 126),Z1503,Z1503⟩,⟨(R u43 Z2222 43),(R (R (R Z5511 u26 26) u87 87) u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2891 u88 88),(R Z6724 u70 70),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z932,(R Z4246 u126 126),Z7785,Z932⟩,⟨(R u24 Z1630 24),(R (R Z4980 u26 26) u90 90),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u109 Z2357 109),(R (R Z5616 u26 26) u90 90),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3173,(R Z6886 u70 70),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3462,Z7078,(R Z167 u8 8)⟩,⟨Z1113,Z4540,Z1113,Z1113⟩,⟨Z1889,Z5263,Z1889,Z1889⟩,⟨(R u113 Z2617 113),Z5770,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z3683,Z7454,(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1388,(R Z4772 u8 8),Z1388,Z1388⟩,⟨Z2076,Z5411,Z2076,Z2076⟩,⟨(R Z2785 u126 126),(R Z6100 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u109 Z657 109),(R Z3976 u8 8),Z7608,(R u109 Z657 109)⟩,⟨(R Z1541 u26 26),(R Z4868 u8 8),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u107 Z2240 107),(R Z5543 u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z2975 124),Z6788,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z988 u87 87),Z4322,Z7809,(R Z988 u87 87)⟩,⟨(R Z1673 u88 88),Z5013,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨Z2478,(R (R Z5634 u26 26) u90 90),Z2478,Z2478⟩,⟨Z3246,(R Z6936 u70 70),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3297 124),(R Z6963 u70 70),(R u65 Z25 65)⟩,⟨Z1023,(R Z4404 u87 87),Z7845,Z1023⟩,⟨Z1769,Z5053,Z1769,Z1769⟩,⟨(R u113 Z2513 113),Z5667,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z193,Z3524,Z7149,Z193⟩,⟨(R u24 Z1156 24),(R Z4616 u126 126),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1967,Z5303,Z1967,Z1967⟩,⟨(R u124 Z2668 124),Z5810,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u78 Z503 78),Z3761,Z7486,(R u78 Z503 78)⟩,⟨Z1430,(R (R Z4799 u8 8) u87 87),Z1430,Z1430⟩,⟨Z2096,(R (R Z5442 u26 26) u90 90),Z2096,Z2096⟩,⟨Z2840,Z6418,Z2840,Z2840⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4072 u26 26) u90 90),Z7735,(R Z773 u80 80)⟩,⟨Z1584,Z4925,Z1584,Z1584⟩,⟨(R u45 Z2301 45),(R Z5580 u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3090 124),Z6840,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,(R Z7007 u70 70),(R u1 Z44 1)⟩,⟨Z1065,(R (R Z4442 u26 26) u90 90),Z1065,Z1065⟩,⟨(R u107 Z1827 107),Z5217,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),Z5713,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3585,Z7261,(R Z270 u8 8)⟩,⟨(R u24 Z1219 24),(R Z4702 u126 126),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2017,(R (R Z5343 u26 26) u90 90),Z2017,Z2017⟩,⟨(R u113 Z2713 113),(R Z5845 u126 126),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z565,Z3816,Z7535,Z565⟩,⟨Z1467,(R (R Z4822 u8 8) u87 87),Z1467,Z1467⟩,⟨Z2178,Z5481,Z2178,Z2178⟩,⟨Z2868,Z6600,Z2868,Z2868⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4202 u26 26) u90 90),Z7772,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1611,Z4955,Z1611,Z1611⟩,⟨(R u109 Z2325 109),(R (R Z5602 u26 26) u90 90),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3108 45),Z6859,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3412,(R Z7031 u70 70),(R u65 Z118 65)⟩,⟨Z1101,Z4484,Z1101,Z1101⟩,⟨Z1873,(R (R Z5241 u26 26) u90 90),Z1873,Z1873⟩,⟨(R u49 Z2579 49),Z5754,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z341,Z3641,Z7414,Z341⟩,⟨(R Z1304 u90 90),(R Z4740 u8 8),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2048,Z5376,Z2048,Z2048⟩,⟨Z2758,Z5970,Z2758,Z2758⟩⟩,⟨⟨Z615,Z3876,Z7565,Z615⟩,⟨Z1513,(R Z4850 u8 8),Z1513,Z1513⟩,⟨(R u107 Z2226 107),(R (R (R Z5515 u26 26) u87 87) u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2924 113),Z6733,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z941,(R (R Z4264 u26 26) u90 90),Z7789,Z941⟩,⟨(R u16 Z1637 16),(R (R Z4984 u26 26) u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z5620 u26 26) u90 90),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3181,(R Z6895 u70 70),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z175,Z3470,Z7087,Z175⟩,⟨Z1128,Z4560,Z1128,Z1128⟩,⟨(R u45 Z1904 45),Z5269,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2640,Z5775,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z437 65),Z3708,Z7458,(R u65 Z437 65)⟩,⟨Z1392,(R Z4776 u8 8),Z1392,Z1392⟩,⟨Z2080,(R (R (R Z5418 u26 26) u87 87) u90 90),Z2080,Z2080⟩,⟨Z2796,Z6182,Z2796,Z2796⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z3996 u8 8) u87 87),Z7614,(R u109 Z664 109)⟩,⟨(R u78 Z1548 78),(R (R Z4874 u8 8) u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 Z2244 43),(R Z5547 u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3011 43),Z6793,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z992,Z4338,Z7816,Z992⟩,⟨(R (R Z1677 u80 80) u88 88),Z5017,(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R Z2485 u80 80),(R (R Z5639 u26 26) u90 90),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3261,(R Z6940 u70 70),Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3267,(R Z6945 u70 70),(R u1 Z5 1)⟩,⟨Z999,Z4354,Z7827,Z999⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5023,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2495 49),(R (R Z5646 u26 26) u90 90),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z180,Z3493,Z7119,Z180⟩,⟨(R (R Z1144 u70 70) u88 88),Z4576,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u109 Z1931 109),(R Z5275 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2652 u60 60),Z5782,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z459,Z3716,Z7464,Z459⟩,⟨Z1403,(R (R Z4785 u8 8) u87 87),Z1403,Z1403⟩,⟨Z2085,(R Z5427 u87 87),Z2085,Z2085⟩,⟨Z2818,Z6330,Z2818,Z2818⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4012 u8 8),Z7627,(R (R u78 Z720 78) u80 80)⟩,⟨Z1573,(R Z4884 u8 8),Z1573,Z1573⟩,⟨(R u107 Z2269 107),(R Z5561 u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z6801,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3308 124),(R Z6992 u70 70),(R u65 Z30 65)⟩,⟨Z1031,(R (R Z4422 u26 26) u90 90),Z1031,Z1031⟩,⟨Z1780,Z5198,Z1780,Z1780⟩,⟨(R u113 Z2518 113),(R Z5678 u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3550,Z7162,(R u1 Z206 1)⟩,⟨Z1164,Z4636,Z1164,Z1164⟩,⟨Z1983,(R Z5312 u126 126),Z1983,Z1983⟩,⟨Z2673,Z5819,Z2673,Z2673⟩⟩,⟨⟨(R u43 Z531 43),Z3773,Z7514,(R u43 Z531 43)⟩,⟨Z1445,(R Z4805 u8 8),Z1445,Z1445⟩,⟨Z2101,Z5455,Z2101,Z2101⟩,⟨(R u24 Z2849 24),Z6438,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨(R u16 Z784 16),Z4092,Z7744,(R u16 Z784 16)⟩,⟨Z1589,(R Z4935 u126 126),Z1589,Z1589⟩,⟨(R u45 Z2312 45),(R (R Z5589 u26 26) u90 90),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3095 124),Z6848,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3353,(R Z7013 u70 70),(R u65 Z69 65)⟩,⟨(R Z1089 u87 87),(R (R Z4450 u26 26) u90 90),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1849,(R Z5224 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2550 113),Z5720,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z320,Z3598,Z7401,Z320⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z4716 u126 126),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2025,(R (R (R Z5350 u26 26) u90 90) u126 126),Z2025,Z2025⟩,⟨(R u113 Z2725 113),Z5853,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3830,Z7541,(R u16 Z582 16)⟩,⟨Z1490,(R (R (R Z4828 u8 8) u26 26) u90 90),Z1490,Z1490⟩,⟨Z2204,Z5490,Z2204,Z2204⟩,⟨Z2877,Z6674,Z2877,Z2877⟩⟩,⟨⟨Z906,Z4214,Z7778,Z906⟩,⟨Z1621,Z4962,Z1621,Z1621⟩,⟨(R u45 Z2330 45),(R (R Z5608 u26 26) u90 90),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3147 109),Z6870,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3432,Z7044,(R u65 Z130 65)⟩,⟨(R u24 Z1106 24),(R Z4508 u126 126),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1881,Z5247,Z1881,Z1881⟩,⟨(R u113 Z2603 113),Z5760,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3658,Z7445,(R Z351 u87 87)⟩,⟨Z1362,(R Z4747 u8 8),Z1362,Z1362⟩,⟨Z2054,Z5384,Z2054,Z2054⟩,⟨Z2773,Z6008,Z2773,Z2773⟩⟩,⟨⟨(R u45 Z634 45),Z3882,Z7598,(R u45 Z634 45)⟩,⟨Z1518,(R Z4859 u8 8),Z1518,Z1518⟩,⟨(R u107 Z2232 107),(R Z5522 u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2946,Z6751,Z2946,Z2946⟩⟩,⟨⟨Z960,(R Z4306 u126 126),Z7795,Z960⟩,⟨(R u24 Z1643 24),(R (R Z4990 u26 26) u90 90),(R u24 Z1643 24),(R u24 Z1643 24)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5626 u26 26) u90 90),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3232,(R Z6908 u70 70),Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3274,(R Z6953 u70 70),(R u1 Z18 1)⟩,⟨Z1005,(R (R (R Z4372 u26 26) u87 87) u90 90),Z7836,Z1005⟩,⟨Z1745,Z5031,Z1745,Z1745⟩,⟨(R u113 Z2506 113),Z5653,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z186,Z3500,Z7138,Z186⟩,⟨(R u24 Z1149 24),Z4588,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1944,(R Z5283 u126 126),Z1944,Z1944⟩,⟨Z2661,Z5789,Z2661,Z2661⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3733,Z7471,(R (R Z485 u14 14) u26 26)⟩,⟨Z1410,(R Z4790 u8 8),Z1410,Z1410⟩,⟨Z2089,(R (R Z5434 u26 26) u90 90),Z2089,Z2089⟩,⟨Z2830,Z6348,Z2830,Z2830⟩⟩,⟨⟨Z724,(R (R Z4044 u8 8) u126 126),Z7699,Z724⟩,⟨Z1577,(R Z4897 u8 8),Z1577,Z1577⟩,⟨(R u107 Z2273 107),(R (R Z5570 u87 87) u126 126),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3042 107),Z6809,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3318,(R Z7000 u70 70),(R u1 Z36 1)⟩,⟨(R Z1038 u88 88),(R (R Z4430 u26 26) u90 90),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u43 Z1789 43),(R Z5208 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,Z5693,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3574,Z7217,(R u65 Z233 65)⟩,⟨(R u24 Z1205 24),(R Z4668 u126 126),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z1992 u70 70),(R Z5329 u87 87),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u49 Z2682 49),(R Z5833 u126 126),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3797,Z7526,(R u107 Z548 107)⟩,⟨(R u124 Z1449 124),(R Z4812 u8 8),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5463,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u24 Z2855 24),Z6558,(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z4108,Z7756,(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1599,Z4944,Z1599,Z1599⟩,⟨(R u109 Z2316 109),(R (R Z5594 u26 26) u90 90),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3099 124),Z6852,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨Z88,Z3373,(R Z7020 u70 70),Z88⟩,⟨(R Z1094 u87 87),(R (R Z4456 u26 26) u90 90),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1858,(R Z5234 u87 87),Z1858,Z1858⟩,⟨(R u113 Z2554 113),(R Z5736 u126 126),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z324 u8 8),Z3613,Z7405,(R Z324 u8 8)⟩,⟨(R Z1276 u26 26),(R Z4732 u126 126),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2035,Z5358,Z2035,Z2035⟩,⟨Z2742,Z5859,Z2742,Z2742⟩⟩,⟨⟨Z599,Z3854,Z7545,Z599⟩,⟨Z1497,(R (R (R Z4832 u8 8) u26 26) u90 90),Z1497,Z1497⟩,⟨(R u43 Z2212 43),Z5505,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2888 u88 88),Z6708,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z922,Z4232,Z7782,Z922⟩,⟨Z1625,(R Z4974 u87 87),Z1625,Z1625⟩,⟨(R u45 Z2335 45),(R (R Z5612 u26 26) u90 90),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3162,Z6874,Z3162,Z3162⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3437,Z7074,(R Z162 u8 8)⟩,⟨(R u24 Z1110 24),Z4524,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1886,Z5257,Z1886,Z1886⟩,⟨(R u113 Z2613 113),Z5767,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3675,Z7450,(R (R Z402 u70 70) u88 88)⟩,⟨Z1382,(R Z4769 u8 8),Z1382,Z1382⟩,⟨Z2061,Z5403,Z2061,Z2061⟩,⟨(R Z2782 u126 126),(R Z6050 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3886,Z7602,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1528,(R Z4864 u8 8),Z1528,Z1528⟩,⟨(R u107 Z2237 107),(R Z5537 u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z2970 u26 26) u60 60),Z6784,(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R Z984 u87 87),(R Z4316 u87 87),Z7800,(R Z984 u87 87)⟩,⟨Z1658,Z5007,Z1658,Z1658⟩,⟨Z2435,(R (R Z5631 u26 26) u90 90),Z2435,Z2435⟩,⟨Z3237,(R Z6932 u70 70),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3284,(R Z6960 u70 70),(R u65 Z22 65)⟩,⟨Z1017,(R Z4388 u87 87),Z7841,Z1017⟩,⟨Z1755,Z5047,Z1755,Z1755⟩,⟨(R u113 Z2510 113),Z5664,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z190,Z3517,Z7142,Z190⟩,⟨(R u24 Z1153 24),Z4600,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1959,(R Z5296 u126 126),Z1959,Z1959⟩,⟨(R u124 Z2665 124),Z5798,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u78 Z496 78),Z3758,Z7478,(R u78 Z496 78)⟩,⟨Z1418,(R Z4795 u8 8),Z1418,Z1418⟩,⟨Z2093,(R (R Z5438 u26 26) u90 90),Z2093,Z2093⟩,⟨(R Z2837 u87 87),Z6406,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z764,Z4064,Z7731,Z764⟩,⟨Z1581,Z4922,Z1581,Z1581⟩,⟨(R u107 Z2277 107),(R Z5576 u87 87),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3083 124),Z6815,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3324,(R Z7004 u70 70),(R u1 Z41 1)⟩,⟨Z1044,(R (R Z4436 u26 26) u90 90),Z1044,Z1044⟩,⟨(R u107 Z1815 107),Z5213,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),Z5709,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z257,Z3581,Z7253,Z257⟩,⟨(R u24 Z1212 24),Z4692,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1996,(R (R Z5340 u26 26) u90 90),Z1996,Z1996⟩,⟨(R u49 Z2700 49),Z5839,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3811,Z7532,(R u107 Z557 107)⟩,⟨(R u124 Z1459 124),(R (R Z4816 u8 8) u87 87),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2175,Z5476,Z2175,Z2175⟩,⟨(R u24 Z2860 24),Z6588,(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4194,Z7767,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1605,(R Z4952 u87 87),Z1605,Z1605⟩,⟨(R u109 Z2322 109),(R (R Z5599 u26 26) u90 90),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3103 124),Z6856,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3380,(R Z7025 u70 70),(R u65 Z115 65)⟩,⟨(R u24 Z1098 24),(R (R Z4468 u26 26) u90 90),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1867,(R (R Z5238 u26 26) u90 90),Z1867,Z1867⟩,⟨(R u113 Z2558 113),(R Z5748 u126 126),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z331,Z3635,Z7410,Z331⟩,⟨Z1293,(R (R Z4737 u8 8) u87 87),Z1293,Z1293⟩,⟨Z2044,Z5373,Z2044,Z2044⟩,⟨Z2754,(R Z5868 u126 126),Z2754,Z2754⟩⟩,⟨⟨(R Z612 u80 80),Z3873,Z7558,(R Z612 u80 80)⟩,⟨Z1506,(R (R (R Z4837 u8 8) u26 26) u90 90),Z1506,Z1506⟩,⟨(R u43 Z2223 43),(R (R (R Z5512 u26 26) u87 87) u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2892 u88 88),(R Z6725 u70 70),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4248 u126 126),Z7786,(R Z933 u90 90)⟩,⟨(R u24 (R u16 Z1633 16) 24),(R (R Z4981 u26 26) u90 90),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z5617 u26 26) u90 90),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3176,(R Z6892 u70 70),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z172,Z3464,Z7079,Z172⟩,⟨Z1114,(R Z4548 u126 126),Z1114,Z1114⟩,⟨Z1890,(R Z5266 u126 126),Z1890,Z1890⟩,⟨Z2626,(R Z5772 u126 126),Z2626,Z2626⟩⟩,⟨⟨Z406,Z3684,Z7455,Z406⟩,⟨Z1389,(R Z4773 u8 8),Z1389,Z1389⟩,⟨Z2077,(R Z5413 u126 126),Z2077,Z2077⟩,⟨(R Z2786 u126 126),Z6118,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u109 Z659 109),(R Z3984 u8 8),Z7609,(R u109 Z659 109)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z4869 u8 8),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u107 Z2241 107),(R Z5544 u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z2986 124),Z6789,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z989,Z4324,Z7811,Z989⟩,⟨(R Z1674 u80 80),Z5014,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨Z2482,(R (R (R Z5636 u26 26) u90 90) u126 126),Z2482,Z2482⟩,⟨Z3252,(R Z6937 u70 70),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3298,(R Z6965 u70 70),(R u65 Z26 65)⟩,⟨Z1024,(R Z4408 u87 87),Z7847,Z1024⟩,⟨Z1772,(R Z5056 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2514 113),Z5668,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z194,Z3525,Z7152,Z194⟩,⟨(R u24 Z1157 24),Z4618,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1972,(R Z5305 u126 126),Z1972,Z1972⟩,⟨(R u124 Z2669 124),(R Z5812 u126 126),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z509 u90 90),Z3762,Z7487,(R Z509 u90 90)⟩,⟨(R Z1434 u26 26),(R (R (R Z4800 u8 8) u26 26) u90 90),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2097,Z5443,Z2097,Z2097⟩,⟨Z2841,Z6422,Z2841,Z2841⟩⟩,⟨⟨(R Z774 u80 80),Z4076,Z7736,(R Z774 u80 80)⟩,⟨Z1585,Z4928,Z1585,Z1585⟩,⟨(R u45 Z2306 45),(R (R Z5582 u87 87) u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3091 124),Z6842,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,(R Z7008 u70 70),(R u1 Z45 1)⟩,⟨Z1067,(R (R Z4444 u26 26) u90 90),Z1067,Z1067⟩,⟨(R u107 Z1828 107),Z5218,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),(R Z5715 u126 126),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3589,Z7262,(R (R Z271 u8 8) u14 14)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z4704 u126 126),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2018,(R (R Z5344 u26 26) u90 90),Z2018,Z2018⟩,⟨(R u113 Z2714 113),Z5846,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3817,Z7536,(R u16 Z570 16)⟩,⟨Z1468,(R (R (R Z4824 u8 8) u87 87) u126 126),Z1468,Z1468⟩,⟨Z2196,Z5483,Z2196,Z2196⟩,⟨Z2869,Z6620,Z2869,Z2869⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4204 u26 26) u90 90),Z7773,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1614,Z4957,Z1614,Z1614⟩,⟨(R u109 Z2326 109),(R (R Z5603 u26 26) u90 90),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3115 45),Z6860,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3413,(R Z7032 u70 70),(R u65 Z125 65)⟩,⟨Z1102,Z4492,Z1102,Z1102⟩,⟨Z1875,(R (R Z5242 u26 26) u90 90),Z1875,Z1875⟩,⟨(R u49 Z2588 49),Z5755,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z344,Z3652,Z7415,Z344⟩,⟨(R Z1305 u90 90),(R Z4741 u8 8),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2049,Z5377,Z2049,Z2049⟩,⟨Z2760,Z5972,Z2760,Z2760⟩⟩,⟨⟨(R Z616 u80 80),Z3878,Z7587,(R Z616 u80 80)⟩,⟨Z1514,(R Z4851 u8 8),Z1514,Z1514⟩,⟨(R u107 Z2227 107),(R (R (R Z5516 u26 26) u87 87) u90 90),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2928 113),Z6735,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z953,Z4272,Z7790,Z953⟩,⟨(R u24 (R u16 Z1639 16) 24),(R (R Z4985 u26 26) u90 90),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5621 u26 26) u90 90),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3182,(R Z6897 u70 70),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z176,Z3471,Z7094,Z176⟩,⟨Z1130,Z4568,Z1130,Z1130⟩,⟨Z1913,Z5270,Z1913,Z1913⟩,⟨Z2647,(R Z5777 u126 126),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z440 65),Z3710,Z7459,(R u65 Z440 65)⟩,⟨Z1393,(R Z4779 u8 8),Z1393,Z1393⟩,⟨Z2081,(R Z5419 u87 87),Z2081,Z2081⟩,⟨Z2797,Z6298,Z2797,Z2797⟩⟩,⟨⟨(R u78 Z703 78),(R (R (R Z3998 u8 8) u26 26) u90 90),Z7617,(R u78 Z703 78)⟩,⟨(R u78 Z1553 78),(R Z4875 u8 8),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u43 Z2246 43),(R (R Z5549 u87 87) u126 126),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3016 43),Z6796,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z993,Z4340,Z7819,Z993⟩,⟨Z1678,(R Z5019 u126 126),Z1678,Z1678⟩,⟨(R Z2486 u80 80),(R (R (R Z5641 u26 26) u90 90) u126 126),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3262,(R Z6941 u70 70),Z3262,Z3262⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3268,(R Z6950 u70 70),(R u1 Z8 1)⟩,⟨(R u24 Z1000 24),Z4356,Z7829,(R u24 Z1000 24)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5024,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2496 49),(R (R (R Z5648 u26 26) u90 90) u126 126),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z181,Z3495,Z7120,Z181⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z4582 u126 126),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u109 Z1936 109),Z5276,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2653 u60 60),(R Z5784 u126 126),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z474,Z3719,Z7465,Z474⟩,⟨Z1407,(R (R (R Z4786 u8 8) u26 26) u90 90),Z1407,Z1407⟩,⟨Z2086,(R (R Z5431 u26 26) u90 90),Z2086,Z2086⟩,⟨Z2819,Z6332,Z2819,Z2819⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z4020 u8 8),Z7629,(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1574,(R (R Z4892 u8 8) u126 126),Z1574,Z1574⟩,⟨(R u107 Z2270 107),(R (R Z5564 u87 87) u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z6803,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3309 124),(R Z6993 u70 70),(R u65 Z32 65)⟩,⟨Z1035,(R (R Z4424 u26 26) u90 90),Z1035,Z1035⟩,⟨Z1781,Z5203,Z1781,Z1781⟩,⟨(R u113 Z2519 113),Z5682,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3551,Z7167,(R u1 Z207 1)⟩,⟨Z1167,(R Z4644 u126 126),Z1167,Z1167⟩,⟨Z1986,(R (R Z5314 u26 26) u90 90),Z1986,Z1986⟩,⟨(R u124 Z2674 124),Z5828,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u107 Z542 107),Z3793,Z7522,(R u107 Z542 107)⟩,⟨(R u124 Z1446 124),(R Z4806 u8 8),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2102,Z5456,Z2102,Z2102⟩,⟨(R u24 Z2850 24),Z6442,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u16 Z787 16),Z4096,Z7745,(R u16 Z787 16)⟩,⟨Z1590,Z4936,Z1590,Z1590⟩,⟨(R u109 Z2313 109),(R (R Z5590 u26 26) u90 90),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3096 124),Z6849,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3357,(R Z7015 u70 70),(R u65 Z70 65)⟩,⟨(R Z1090 u87 87),(R (R Z4451 u26 26) u90 90),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1850,(R Z5225 u87 87),Z1850,Z1850⟩,⟨(R u113 Z2551 113),(R Z5723 u126 126),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3599,Z7402,(R Z321 u8 8)⟩,⟨Z1254,Z4718,Z1254,Z1254⟩,⟨Z2026,(R (R Z5351 u26 26) u90 90),Z2026,Z2026⟩,⟨(R u113 Z2726 113),(R Z5855 u126 126),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z589,Z3845,Z7542,Z589⟩,⟨Z1493,(R (R (R Z4829 u8 8) u26 26) u90 90),Z1493,Z1493⟩,⟨Z2205,Z5499,Z2205,Z2205⟩,⟨Z2878,Z6688,Z2878,Z2878⟩⟩,⟨⟨(R Z907 u26 26),Z4216,Z7779,(R Z907 u26 26)⟩,⟨(R Z1622 u87 87),(R Z4964 u126 126),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2331 45),(R (R Z5609 u26 26) u90 90),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3150 109),Z6871,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z139,Z3433,Z7047,Z139⟩,⟨(R u24 Z1107 24),Z4512,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1882,Z5248,Z1882,Z1882⟩,⟨(R u113 Z2604 113),Z5763,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3665,Z7447,(R Z352 u87 87)⟩,⟨Z1365,(R (R Z4749 u8 8) u126 126),Z1365,Z1365⟩,⟨Z2055,Z5385,Z2055,Z2055⟩,⟨Z2776,Z6010,Z2776,Z2776⟩⟩,⟨⟨(R u45 Z637 45),Z3883,Z7599,(R u45 Z637 45)⟩,⟨Z1519,(R Z4860 u8 8),Z1519,Z1519⟩,⟨(R u107 Z2233 107),(R Z5527 u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2952,Z6758,Z2952,Z2952⟩⟩,⟨⟨Z970,(R Z4308 u126 126),Z7796,Z970⟩,⟨(R u24 (R u16 Z1645 16) 24),Z4997,(R u24 (R u16 Z1645 16) 24),(R u24 (R u16 Z1645 16) 24)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5627 u26 26) u90 90),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3234,(R Z6913 u70 70),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3278,(R Z6955 u70 70),(R u65 Z19 65)⟩,⟨(R u24 Z1006 24),(R Z4376 u87 87),Z7837,(R u24 Z1006 24)⟩,⟨Z1746,(R Z5034 u126 126),Z1746,Z1746⟩,⟨(R u113 Z2507 113),Z5658,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z187,Z3501,Z7139,Z187⟩,⟨(R u24 Z1150 24),Z4592,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1950,Z5284,Z1950,Z1950⟩,⟨(R u124 Z2662 124),Z5791,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u78 Z486 78),Z3735,Z7473,(R u78 Z486 78)⟩,⟨Z1411,(R Z4791 u8 8),Z1411,Z1411⟩,⟨Z2090,(R (R Z5435 u26 26) u90 90),Z2090,Z2090⟩,⟨Z2834,Z6350,Z2834,Z2834⟩⟩,⟨⟨(R u16 Z729 16),(R Z4048 u8 8),Z7701,(R u16 Z729 16)⟩,⟨Z1578,(R (R Z4899 u8 8) u126 126),Z1578,Z1578⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z5572 u87 87),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u107 Z3044 107),Z6810,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,(R Z7001 u70 70),(R u1 Z37 1)⟩,⟨(R Z1040 u88 88),(R (R Z4431 u26 26) u90 90),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u43 Z1792 43),(R (R Z5209 u26 26) u90 90),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2523 49),(R Z5700 u126 126),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3575,Z7219,(R u65 Z237 65)⟩,⟨(R u24 Z1206 24),Z4676,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z1993 u70 70),(R Z5335 u87 87),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u49 Z2687 49),Z5834,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3799,Z7528,(R u107 Z551 107)⟩,⟨Z1456,(R (R (R (R Z4813 u8 8) u26 26) u87 87) u90 90),Z1456,Z1456⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5473,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u24 Z2856 24),Z6572,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4116 u126 126),Z7758,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1601,Z4947,Z1601,Z1601⟩,⟨(R u109 Z2317 109),(R (R (R Z5596 u26 26) u90 90) u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3100 124),Z6853,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3375,(R Z7021 u70 70),(R u1 Z89 1)⟩,⟨Z1095,(R (R (R Z4462 u26 26) u90 90) u126 126),Z1095,Z1095⟩,⟨Z1859,(R (R Z5235 u26 26) u90 90),Z1859,Z1859⟩,⟨(R u113 Z2555 113),Z5737,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3620,Z7406,(R Z325 u8 8)⟩,⟨(R Z1278 u26 26),(R Z4734 u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2038,Z5362,Z2038,Z2038⟩,⟨Z2748,(R Z5862 u126 126),Z2748,Z2748⟩⟩,⟨⟨Z605,Z3861,Z7546,Z605⟩,⟨Z1500,(R (R (R Z4833 u8 8) u26 26) u90 90),Z1500,Z1500⟩,⟨(R u43 Z2213 43),(R (R (R Z5509 u26 26) u87 87) u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2889 u88 88),(R Z6716 u70 70),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z930 u90 90),Z4236,Z7783,(R Z930 u90 90)⟩,⟨(R u24 Z1627 24),(R (R Z4977 u87 87) u126 126),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u45 Z2337 45),(R (R Z5613 u26 26) u90 90),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3169,Z6875,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3439,Z7075,(R Z164 u8 8)⟩,⟨(R u24 Z1111 24),Z4532,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1887,Z5258,Z1887,Z1887⟩,⟨(R u113 Z2614 113),Z5768,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3680,Z7452,(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1385,(R (R Z4770 u8 8) u87 87),Z1385,Z1385⟩,⟨Z2063,Z5408,Z2063,Z2063⟩,⟨Z2783,(R Z6052 u70 70),Z2783,Z2783⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3954,Z7604,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1534,(R (R Z4866 u8 8) u126 126),Z1534,Z1534⟩,⟨(R u107 Z2238 107),(R Z5541 u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2971 u26 26),Z6786,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4318 u26 26) u90 90),Z7803,(R Z985 u87 87)⟩,⟨Z1664,(R Z5010 u126 126),Z1664,Z1664⟩,⟨(R u16 Z2455 16),(R (R Z5632 u26 26) u90 90),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3239,(R Z6933 u70 70),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3295 124),(R Z6961 u70 70),(R u65 Z23 65)⟩,⟨Z1018,(R Z4392 u87 87),Z7842,Z1018⟩,⟨Z1756,(R Z5049 u126 126),Z1756,Z1756⟩,⟨(R u113 Z2511 113),Z5665,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z191,Z3519,Z7143,Z191⟩,⟨(R u24 Z1154 24),Z4604,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1962,Z5298,Z1962,Z1962⟩,⟨Z2666,Z5807,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z498 78),Z3759,Z7480,(R u78 Z498 78)⟩,⟨Z1419,(R (R Z4797 u8 8) u126 126),Z1419,Z1419⟩,⟨Z2094,(R (R Z5439 u26 26) u90 90),Z2094,Z2094⟩,⟨(R Z2838 u87 87),Z6410,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z767,(R Z4068 u87 87),Z7733,Z767⟩,⟨Z1582,(R Z4923 u87 87),Z1582,Z1582⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z5577 u87 87),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z3085 124),Z6833,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3325,(R Z7005 u70 70),(R u1 Z42 1)⟩,⟨Z1057,(R (R Z4438 u26 26) u90 90),Z1057,Z1057⟩,⟨(R u107 Z1818 107),Z5214,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2527 49),Z5710,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3582,Z7258,(R (R Z268 u8 8) u14 14)⟩,⟨(R u24 Z1214 24),Z4694,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2003,(R (R Z5341 u26 26) u90 90),Z2003,Z2003⟩,⟨(R u113 Z2708 113),Z5842,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3813,Z7533,(R u107 Z558 107)⟩,⟨(R Z1460 u90 90),(R (R Z4818 u8 8) u87 87),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2176,Z5477,Z2176,Z2176⟩,⟨Z2861,Z6597,Z2861,Z2861⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4196,Z7769,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1608,(R (R Z4953 u26 26) u90 90),Z1608,Z1608⟩,⟨(R u109 Z2323 109),(R (R Z5600 u26 26) u90 90),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3104 124),Z6857,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3382,(R Z7026 u70 70),(R u65 Z116 65)⟩,⟨(R u24 Z1099 24),Z4472,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1869,(R (R Z5239 u26 26) u90 90),Z1869,Z1869⟩,⟨Z2575,Z5749,Z2575,Z2575⟩⟩,⟨⟨Z333,Z3637,Z7412,Z333⟩,⟨(R Z1301 u90 90),(R (R (R Z4738 u8 8) u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2046,Z5374,Z2046,Z2046⟩,⟨Z2756,(R Z5871 u126 126),Z2756,Z2756⟩⟩,⟨⟨(R Z613 u80 80),Z3874,Z7561,(R Z613 u80 80)⟩,⟨Z1507,(R Z4839 u8 8),Z1507,Z1507⟩,⟨(R u43 Z2224 43),(R (R (R Z5513 u26 26) u87 87) u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2893,(R Z6727 u70 70),Z2893,Z2893⟩⟩,⟨⟨(R Z934 u90 90),Z4252,Z7787,(R Z934 u90 90)⟩,⟨(R u24 Z1634 24),(R (R Z4982 u26 26) u90 90),(R u24 Z1634 24),(R u24 Z1634 24)⟩,⟨(R u109 Z2360 109),(R (R Z5618 u26 26) u90 90),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3179,(R Z6893 u70 70),Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z173,Z3465,Z7081,Z173⟩,⟨Z1115,Z4552,Z1115,Z1115⟩,⟨(R u45 Z1892 45),Z5267,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2628,Z5773,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z414 1),Z3686,Z7456,(R u1 Z414 1)⟩,⟨Z1390,(R Z4774 u8 8),Z1390,Z1390⟩,⟨Z2078,Z5414,Z2078,Z2078⟩,⟨Z2787,Z6140,Z2787,Z2787⟩⟩,⟨⟨(R u109 Z660 109),(R Z3986 u8 8),Z7610,(R u109 Z660 109)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z4871 u8 8),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨Z2242,(R Z5545 u87 87),Z2242,Z2242⟩,⟨(R (R Z2997 u90 90) u126 126),Z6790,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u24 Z990 24),Z4334,Z7812,(R u24 Z990 24)⟩,⟨(R (R Z1675 u80 80) u88 88),Z5015,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R Z2483 u80 80),(R (R Z5637 u26 26) u90 90),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3258,(R Z6938 u70 70),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3299,(R Z6967 u70 70),(R u65 Z27 65)⟩,⟨Z1025,(R (R Z4414 u87 87) u126 126),Z7850,Z1025⟩,⟨Z1775,(R Z5194 u87 87),Z1775,Z1775⟩,⟨(R u113 Z2515 113),(R Z5670 u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3545,Z7155,(R u1 Z195 1)⟩,⟨(R u24 Z1158 24),Z4620,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1975,Z5306,Z1975,Z1975⟩,⟨Z2670,Z5813,Z2670,Z2670⟩⟩,⟨⟨Z512,Z3763,Z7492,Z512⟩,⟨(R (R Z1435 u26 26) u60 60),(R Z4801 u8 8),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨Z2098,Z5446,Z2098,Z2098⟩,⟨Z2843,Z6426,Z2843,Z2843⟩⟩,⟨⟨(R Z775 u80 80),Z4080,Z7737,(R Z775 u80 80)⟩,⟨Z1586,Z4929,Z1586,Z1586⟩,⟨(R u45 Z2307 45),(R (R Z5586 u87 87) u126 126),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z3092 124),Z6843,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3339,(R Z7009 u70 70),(R u65 Z63 65)⟩,⟨Z1076,(R (R Z4446 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1833,Z5221,Z1833,Z1833⟩,⟨(R u49 Z2531 49),Z5716,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3591,Z7269,(R Z272 u14 14)⟩,⟨(R u24 Z1223 24),Z4706,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2020,(R (R Z5345 u26 26) u90 90),Z2020,Z2020⟩,⟨(R u113 Z2718 113),(R Z5848 u126 126),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3823,Z7537,(R u16 Z576 16)⟩,⟨Z1471,(R (R Z4825 u8 8) u87 87),Z1471,Z1471⟩,⟨Z2201,Z5484,Z2201,Z2201⟩,⟨Z2871,Z6626,Z2871,Z2871⟩⟩,⟨⟨Z883,Z4206,Z7775,Z883⟩,⟨Z1617,Z4958,Z1617,Z1617⟩,⟨(R u109 Z2327 109),(R (R Z5604 u26 26) u90 90),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3121 45),Z6862,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3415,(R Z7033 u70 70),(R u65 Z126 65)⟩,⟨Z1103,Z4496,Z1103,Z1103⟩,⟨Z1876,(R (R Z5243 u26 26) u90 90),Z1876,Z1876⟩,⟨(R u49 Z2590 49),Z5756,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3653,Z7419,(R Z347 u87 87)⟩,⟨Z1306,(R Z4742 u8 8),Z1306,Z1306⟩,⟨Z2050,Z5378,Z2050,Z2050⟩,⟨Z2764,Z5978,Z2764,Z2764⟩⟩,⟨⟨(R Z617 u80 80),Z3879,Z7588,(R Z617 u80 80)⟩,⟨Z1515,(R Z4854 u8 8),Z1515,Z1515⟩,⟨(R u107 Z2228 107),(R (R (R Z5517 u26 26) u87 87) u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2934 113),Z6739,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z957,Z4284,Z7791,Z957⟩,⟨(R u24 Z1640 24),(R (R Z4986 u26 26) u90 90),(R u24 Z1640 24),(R u24 Z1640 24)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z5623 u26 26) u90 90) u126 126),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3183,(R Z6898 u70 70),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z177,Z3488,Z7098,Z177⟩,⟨Z1139,Z4570,Z1139,Z1139⟩,⟨(R u109 Z1918 109),Z5271,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2649 u60 60),Z5778,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3712,Z7460,(R u65 Z446 65)⟩,⟨Z1394,(R Z4780 u8 8),Z1394,Z1394⟩,⟨Z2082,(R Z5420 u87 87),Z2082,Z2082⟩,⟨Z2802,Z6300,Z2802,Z2802⟩⟩,⟨⟨(R u78 Z716 78),(R (R (R Z4000 u8 8) u26 26) u90 90),Z7619,(R u78 Z716 78)⟩,⟨(R u78 Z1559 78),(R Z4878 u8 8),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2247 43),(R Z5550 u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3018 43),Z6797,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u24 Z994 24),Z4342,Z7820,(R u24 Z994 24)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5020,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z5642 u26 26) u90 90),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3263,(R Z6942 u70 70),Z3263,Z3263⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40098 ok40098)
