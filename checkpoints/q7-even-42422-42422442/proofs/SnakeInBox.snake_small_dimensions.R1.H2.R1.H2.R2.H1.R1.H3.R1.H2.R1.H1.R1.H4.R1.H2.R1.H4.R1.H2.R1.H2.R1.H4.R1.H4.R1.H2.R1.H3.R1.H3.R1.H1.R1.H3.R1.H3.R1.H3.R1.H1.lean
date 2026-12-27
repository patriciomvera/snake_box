import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s34874 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304359002361) (lf 8560226106682844512324) (lf 57349)) (node (lf 417827) (lf 138548129792016) (lf 417827) (lf 417827)) (node (lf 17248559293) (lf 136353133035596) (lf 17248559293) (lf 17248559293)) (node (lf 1990891) (lf 9002812825677532119052) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605869319544422404) (lf 3244331) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130303739076749) (lf 1409052) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560226109437932765320) (lf 1099000914155307022) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 7231970434992514236436) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124972175) (lf 3473751) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702322573477) (lf 9371873817837565493278) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448841) (lf 116011227922488) (lf 5436448841) (lf 5436448841)) (node (lf 66528306045013) (lf 9445804912619148918820) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3691241495) (lf 105564055535656) (lf 3691241495) (lf 3691241495)) (node (lf 12819194011) (lf 17047060606) (lf 12819194011) (lf 12819194011)) (node (lf 8120901705) (lf 7674584199774221926408) (lf 8120901705) (lf 8120901705)) (node (lf 17114833147) (lf 8781496953679609561138) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1335435) (lf 3293443) (lf 9445804950002544263272) (lf 1335435)) (node (lf 1026919682161262724) (lf 10200875032) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111478853765) (lf 1004393985495842824) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 8707800028486463782924) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739467) (lf 3522871) (lf 1006739467) (lf 1006739467)) (node (lf 12953428113) (lf 1116998268757737500) (lf 12953428113) (lf 12953428113)) (node (lf 44535388872717) (lf 122606552809508) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 7010510435711887654948) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361882121) (lf 3285391) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855654) (lf 900818886352863272) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728659) (lf 1044957721713770556) (lf 1728659) (lf 1728659)) (node (lf 136905641074869) (lf 7010609516003201613862) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 84628054252196339615170568) (lf 13087801408) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1423205656265465908) (lf 1144026463994478638) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 1827037) (lf 9002812823478508863496) (lf 1827037) (lf 1827037)) (node (lf 114852675792889672658288700) (lf 1062952873400696888) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10000343173) (lf 3162383) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 7527136356769936703512) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 950340894631034892) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 1044913185855307790) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143932933) (lf 3522881) (lf 42333143932933) (lf 42333143932933)) (node (lf 16308936883) (lf 819741997224230942) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323533) (lf 122606687027238) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017663206) (lf 8560090981101837107236) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3422740499) (lf 3449251) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558581) (lf 13690830888) (lf 35737953558581) (lf 35737953558581)) (node (lf 8117540287063797563540) (lf 1062965523690389572) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130743) (lf 9445777892120896274470) (lf 16712130743) (lf 16712130743))) (node (node (lf 33537051025421) (lf 9150269686876188377104) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738356211759) (lf 113261777895476) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241820749) (lf 7674701293364533772296) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513899808129212) (lf 1153049056546455608) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208302727) (lf 3244321) (lf 11208302727) (lf 11208302727)) (node (lf 10994736874783047434250) (lf 918821190502694940) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99135754527527676485861384) (lf 1071979316256817164) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1117020816129425608) (lf 6936714443421567451156) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918828891648401546) (lf 3457357) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 33538930286629) (lf 10603577374) (lf 33538930286629) (lf 33538930286629)) (node (lf 131405666967751) (lf 950373881993625642) (lf 131405666967751) (lf 131405666967751)) (node (lf 1657395038999380072) (lf 8781496945983028166692) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 83418980840616371454885892) (lf 3506559) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953443865) (lf 918833291573428276) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023641) (lf 1153052361456877678) (lf 2023641) (lf 2023641)) (node (lf 113643749955258445145505848) (lf 8707709972986590625834) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 999903581552427150) (lf 9664004112) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819292319) (lf 7527172407557188288576) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 7674512144379207122956) (lf 843877) (lf 843877)) (node (lf 9445881521099733975230) (lf 8707800054874742849596) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 155659) (lf 141304291885304) (lf 8781695121958818873412) (lf 155659)) (node (lf 1466531) (lf 810731499300290584) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 9371900865823608832078) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1071933684510556172) (lf 1990819) (lf 1990819))) (node (node (lf 110510650499207) (lf 3359023) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026049810471) (lf 113254932529180) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663051) (lf 1004407180440879124) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 9445579723841686962196) (lf 1941613) (lf 1941613))) (node (node (lf 927820697673220230) (lf 3514795) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134702859460757) (lf 139648580960286) (lf 134702859460757) (lf 134702859460757)) (node (lf 114912858316945) (lf 127558314950712) (lf 114912858316945) (lf 114912858316945)) (node (lf 112434528969722038816768052) (lf 801731996895559718) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282175639) (lf 1409187) (lf 12282175639) (lf 12282175639)) (node (lf 855787295240175770) (lf 864791188308672558) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16711885013) (lf 747672308692598792) (lf 16711885013) (lf 16711885013)) (node (lf 17114816755) (lf 8560172053591711318066) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 864785696656195608) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182341) (lf 116007603994632) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241445) (lf 9445804899425009385484) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403029131) (lf 3309881) (lf 10403029131) (lf 10403029131)) (node (lf 1573008) (lf 13690830876) (lf 1573008) (lf 1573008)) (node (lf 100344237589254090412032012) (lf 1004410480049553444) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 9002758795676143108132) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731956877) (lf 3457393) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730988573316399126) (lf 12214255656) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762089264516544363790356) (lf 1071979319478042684) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298276040563618513108) (lf 8707709970787567370278) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 972861642219094152) (lf 13826023502) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11658900736126696718364) (lf 14227767342) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1810587) (lf 936823494652919816) (lf 1810587) (lf 1810587)) (node (lf 141304224768237) (lf 1044939574134423608) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 11074117765) (lf 3195157) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241161) (lf 9150449835259330035736) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 950352989259120652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 8560136005003482988558) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797112474236461066) (lf 3227973) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8929043885775664726162) (lf 10603528222) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117504253868195217548) (lf 1062965521677123622) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712696983758) (lf 9445534696641506197540) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 1117009263874179112) (lf 35737953558569) (lf 35737953558569)) (node (lf 729171) (lf 1044957723055947856) (lf 729171) (lf 729171)) (node (lf 17114783927) (lf 801734195918815274) (lf 17114783927) (lf 17114783927))) (node (node (lf 6241361933) (lf 864770297587531792) (lf 6241361933) (lf 6241361933)) (node (lf 69823350956079) (lf 139650057355316) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241755165) (lf 8707800026287440527368) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634747998) (lf 1153052355081388088) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13355835527) (lf 3260709) (lf 13355835527) (lf 13355835527)) (node (lf 11611234469) (lf 1134993975837704220) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147913) (lf 1004392886386851854) (lf 128106595147913) (lf 128106595147913)) (node (lf 136355080077512) (lf 747678905762365460) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 25840603766799) (lf 3457359) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864357) (lf 100066161770526) (lf 64325255864357) (lf 64325255864357)) (node (lf 113813078204559) (lf 1062972119015325738) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 9002866882067200196644) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283283) (lf 10939924496) (lf 117110136283283) (lf 117110136283283)) (node (lf 94298575369917379513745432) (lf 918839888643194944) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1728663) (lf 7674476113383164837896) (lf 1728663) (lf 1728663)) (node (lf 141303956300009) (lf 8560226092389193351210) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 4362330141) (lf 810727101253926928) (lf 4362330141) (lf 4362330141)) (node (lf 1144019871287656606) (lf 9298077853035035983936) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 942183) (lf 6567779557548658819084) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 8707908141265799938108) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204357) (lf 141304291852480) (lf 9445795923012080205892) (lf 1204357)) (node (lf 10773348921001831055364) (lf 711652306692849688) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 46734412161093) (lf 138552693194836) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 7674692288364302270476) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370117) (lf 3522863) (lf 110511187370117) (lf 110511187370117)) (node (lf 34637770711055) (lf 12080021532) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893214411) (lf 1071972719723921428) (lf 13893214411) (lf 13893214411)) (node (lf 7315693645) (lf 8781695095570539806740) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187857) (lf 3211625) (lf 1187857) (lf 1187857)) (node (lf 1098981675319574676) (lf 1409064) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 114912791199888) (lf 140751649374264) (lf 114912791199888) (lf 114912791199888)) (node (lf 136905641320629) (lf 855775192826708006) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282224791) (lf 1597486) (lf 12282224791) (lf 12282224791)) (node (lf 1126003272882405530) (lf 1144014369366392878) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 16711884953) (lf 8560036922513145774088) (lf 16711884953) (lf 16711884953)) (node (lf 2056427) (lf 9445777898717966041138) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630585349) (lf 3260681) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 10200924184) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 1004407179635572744) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 747675607227482126) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 3277117) (lf 11476787339) (lf 11476787339)) (node (lf 11289650596080848748562) (lf 1144027563506122780) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 114912724082885) (lf 1062972118612672548) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735119) (lf 6936741473815424745508) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940559) (lf 3195253) (lf 14026940559) (lf 14026940559)) (node (lf 135801968418983) (lf 918839882200645672) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771141) (lf 1153044112770859068) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298262528114529304756) (lf 8781505954281794551846) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118757524668552) (lf 16644595832) (lf 118757524668552) (lf 118757524668552)) (node (lf 12685058221) (lf 17046683694) (lf 12685058221) (lf 12685058221)) (node (lf 1728715) (lf 1098953083654176776) (lf 1728715) (lf 1728715)) (node (lf 141304224653533) (lf 1153025966801928248) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221798021) (lf 3375385) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999369) (lf 116558433779736) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 1004406080392364044) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500754985) (lf 9445588727742406836238) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112709673787531) (lf 3408201) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638579221) (lf 918828892587393054) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707854109071898083468) (lf 950357389318963242) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8657952873) (lf 1044925280483213348) (lf 8657952873) (lf 8657952873))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 1135043453861691432) (lf 66524279136297) (lf 66524279136297)) (node (lf 729111) (lf 1071984269629177960) (lf 729111) (lf 729111)) (node (lf 70926621122665) (lf 1044928579018096682) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1302559) (lf 711647909048991760) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 9298023804341949300790) (lf 69823216672799) (lf 69823216672799)) (node (lf 16980353229) (lf 8707908112678497615880) (lf 16980353229) (lf 16980353229)) (node (lf 115457101795695841518534718) (lf 8707718990081450033212) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1122313) (lf 3211559) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 105557411561500) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 122605076414478) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960491) (lf 9002812830075578630164) (lf 7449960491) (lf 7449960491))) (node (node (lf 43433863667727) (lf 3391829) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325524299797) (lf 7822284265248361283614) (lf 64325524299797) (lf 64325524299797)) (node (lf 8781650092566125297806) (lf 1153037514493132842) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662515) (lf 9002947946860493013028) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283269) (lf 13087473688) (lf 117110136283269) (lf 117110136283269)) (node (lf 94300641436780481642561560) (lf 13691617356) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 2023623) (lf 666607515399782408) (lf 2023623) (lf 2023623)) (node (lf 141303956185305) (lf 9445795908718429044778) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1946361873) (lf 6715425569931664982032) (lf 1946361873) (lf 1946361873)) (node (lf 4362592313) (lf 9298113881832055013440) (lf 4362592313) (lf 4362592313)) (node (lf 1925349) (lf 9445471633052583362572) (lf 1925349) (lf 1925349)) (node (lf 8658083961) (lf 8781713131959281877052) (lf 8658083961) (lf 8658083961))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 9445795929609149972560) (lf 1204359)) (node (lf 125906229502117) (lf 819738698689347608) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 139654889193596) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 9445579719443640451084) (lf 7315693637) (lf 7315693637))) (node (node (lf 900803497552822404) (lf 3391797) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11142328850567594852390) (lf 1116992771199516700) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13893197963) (lf 1004396186398179364) (lf 13893197963) (lf 13893197963)) (node (lf 139104127639725) (lf 9445831925420820168724) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1140973577) (lf 3260781) (lf 1140973577) (lf 1140973577)) (node (lf 34638441930803) (lf 376872) (lf 34638441930803) (lf 34638441930803)) (node (lf 679955) (lf 950367286131720252) (lf 679955) (lf 679955)) (node (lf 139104933028053) (lf 1062940778772758566) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1677893641) (lf 13087719478) (lf 1677893641) (lf 1677893641)) (node (lf 68723839311925) (lf 1144019866924613678) (lf 68723839311925) (lf 68723839311925)) (node (lf 680011) (lf 6936741458422261956616) (lf 680011) (lf 680011)) (node (lf 70926889492541) (lf 855787287454646328) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 2483200005) (lf 3195149) (lf 2483200005) (lf 2483200005)) (node (lf 126455045701766) (lf 9150395792063801491480) (lf 126455045701766) (lf 126455045701766)) (node (lf 6912811079) (lf 1062972116733624328) (lf 6912811079) (lf 6912811079)) (node (lf 7449927719) (lf 9445498655749859262478) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 16912449564) (lf 12282405043) (lf 12282405043)) (node (lf 121510062301381) (lf 1153044111160246308) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438094895) (lf 6936777502612443775012) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14026940553) (lf 3252619) (lf 14026940553) (lf 14026940553)) (node (lf 1107989974220161174) (lf 1135012667535654952) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 121510330671253) (lf 1071979319612260414) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800631) (lf 9445669805729839185958) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302683) (lf 17046986878) (lf 1302683) (lf 1302683)) (node (lf 139101174472877) (lf 105565196386356) (lf 139101174472877) (lf 139101174472877)) (node (lf 1663131) (lf 8560136001704948105224) (lf 1663131) (lf 1663131)) (node (lf 139104664395965) (lf 1153035862406725688) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2617319431) (lf 3408159) (lf 2617319431) (lf 2617319431)) (node (lf 1342097980609806346) (lf 86864505847836) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 57729796874249) (lf 1004410478438940684) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 9445795893325266255886) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112711552868493) (lf 3293515) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325524299827) (lf 1144008873956327454) (lf 64325524299827) (lf 64325524299827)) (node (lf 100949364644900102929465358) (lf 1004406082405629994) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315726417) (lf 1153011673150717988) (lf 7315726417) (lf 7315726417))) (node (node (lf 29139004465157) (lf 3383707) (lf 29139004465157) (lf 29139004465157)) (node (lf 66524816023605) (lf 113261241024558) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038938879508502) (lf 1099008066416705644) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 113643749955258445950943320) (lf 1153014971685601322) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 105014031999119) (lf 9150296708473952649232) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114341567) (lf 116560447045686) (lf 17114341567) (lf 17114341567)) (node (lf 778271) (lf 9445804897225986129928) (lf 778271) (lf 778271)) (node (lf 141304358887615) (lf 8560172059089269456956) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 40134926082057) (lf 3424553) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218149) (lf 138546786926620) (lf 15906218149) (lf 15906218149)) (node (lf 119311039013001) (lf 1004417075643023374) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726091) (lf 1044916484390191124) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365067) (lf 3539285) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915996995749) (lf 109961766567966) (lf 103915996995749) (lf 103915996995749)) (node (lf 44535523156041) (lf 1099000916571226162) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007157) (lf 9003056033251550101540) (lf 2007157) (lf 2007157))) (node (node (lf 954862087049461892) (lf 1597468) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16845889725) (lf 1135020367338766414) (lf 16845889725) (lf 16845889725)) (node (lf 1777753) (lf 6567779555349635563528) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933528) (lf 1071954575231483954) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1297053187236364304) (lf 105562780467216) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 8657575993) (lf 112163608428616) (lf 8657575993) (lf 8657575993)) (node (lf 1925351) (lf 9445480640251838119948) (lf 1925351) (lf 1925351)) (node (lf 70926889590849) (lf 9445831947411052724284) (lf 70926889590849) (lf 70926889590849)))))) (node (node (node (node (node (lf 90117) (lf 141304359002305) (lf 8781587035567761784900) (lf 90117)) (node (lf 1351843) (lf 139647641436176) (lf 1351843) (lf 1351843)) (node (lf 140750441922748) (lf 138552156323916) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925315) (lf 9445534683447366664204) (lf 1925315) (lf 1925315))) (node (node (lf 79791760605869320014209030) (lf 3260715) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8707709974640019669132) (lf 100059182383132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262138234951729288) (lf 1153044109683851278) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 8560136008302017871892) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955787) (lf 3490135) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702322573461) (lf 116558836432926) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436448785) (lf 122608297689144) (lf 5436448785) (lf 5436448785)) (node (lf 66528305913909) (lf 9445831934216913190948) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10268893331) (lf 1335336) (lf 10268893331) (lf 10268893331)) (node (lf 16845889707) (lf 1144050656337707128) (lf 16845889707) (lf 16845889707)) (node (lf 5973286937) (lf 8560027915313891016712) (lf 5973286937) (lf 5973286937)) (node (lf 16980599027) (lf 9002857882564526833714) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1597579) (lf 3318163) (lf 9445831971600308535400) (lf 1597579)) (node (lf 8412526040113556504708) (lf 1116976278524985368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 950352988990685192) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 9445669791436188024844) (lf 15906709733) (lf 15906709733))) (node (node (lf 2885787659) (lf 3211577) (lf 2885787659) (lf 2885787659)) (node (lf 1573036) (lf 1144019866924613660) (lf 1573036) (lf 1573036)) (node (lf 59928820162573) (lf 950362886474530852) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 7674593222366639472676) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5435957261) (lf 3375473) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855638) (lf 12080021544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 1062965523153518652) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 7231970444888118886438) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 84122774184073) (lf 13423108168) (lf 84122774184073) (lf 84122774184073)) (node (lf 11658900736126696718364) (lf 954876376337989678) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1810643) (lf 846751500763332616) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672121417788) (lf 1071960072789655608) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074084997) (lf 3293455) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 7600923333064909127704) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 1004384090159480844) (lf 15503843527) (lf 15503843527)) (node (lf 16577847527) (lf 1098956382189060110) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887580933094851559428) (lf 3547567) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12282388627) (lf 864777994169024542) (lf 12282388627) (lf 12282388627)) (node (lf 130306960629957) (lf 1004406082137194534) (lf 130306960629957) (lf 130306960629957)) (node (lf 131407344877774) (lf 8707664933691781955620) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 82814444134824463330082835) (lf 3473785) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772813353) (lf 1135020364117164072) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002018649834406036) (lf 1062972120760156228) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783987) (lf 9445795906519405789222) (lf 17114783987) (lf 17114783987))) (node (node (lf 1946329101) (lf 711647907975233552) (lf 1946329101) (lf 1946329101)) (node (lf 35738356211743) (lf 116560312827956) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389369941) (lf 8560145008904202862600) (lf 8389369941) (lf 8389369941)) (node (lf 9335178535360133824700) (lf 1071986461069115448) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355786375) (lf 3178789) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 927828389891653660) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 1098994316951322636) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355080093924) (lf 8560027921910960783380) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 918828891447050372) (lf 3490125) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538930286613) (lf 1144001175226794014) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912858267791) (lf 1044951123436044330) (lf 114912858267791) (lf 114912858267791)) (node (lf 1657395038999380048) (lf 9002857874867945439268) (lf 1657395038999380048) (lf 1657395038999380048))) (node (node (lf 83418980840616371656237060) (lf 3539327) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524816023593) (lf 12081004596) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777815) (lf 1153055659991761012) (lf 1777815) (lf 1777815)) (node (lf 113643749955257345633878072) (lf 8781496949281563050026) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8191210140077751713934) (lf 1134986279256391696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 109964048269376) (lf 17114325175) (lf 17114325175)) (node (lf 876645) (lf 8559955859918876213260) (lf 876645) (lf 876645)) (node (lf 9445881521099197104318) (lf 8781587031169715273788) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1157564759124410560) (lf 9003056050843736145988) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 864774695634042904) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 136353267253326) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1098955282677432332) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370119) (lf 3440943) (lf 110511187370119) (lf 110511187370119)) (node (lf 34637770743823) (lf 376860) (lf 34637770743823) (lf 34637770743823)) (node (lf 5302231115) (lf 1044951121959649300) (lf 5302231115) (lf 5302231115)) (node (lf 8389501035) (lf 8781505944386189901844) (lf 8389501035) (lf 8389501035))) (node (node (lf 927828394321764490) (lf 3195235) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 134702322458773) (lf 9298275992726942973982) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912858284177) (lf 129756532932664) (lf 114912858284177) (lf 114912858284177)) (node (lf 112434676557187076642734132) (lf 6936777503711955402790) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10671546515) (lf 1597612) (lf 10671546515) (lf 10671546515)) (node (lf 1126004373065187498) (lf 918834384642424878) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 14564368537) (lf 6936723444023752441864) (lf 14564368537) (lf 14564368537)) (node (lf 17114816747) (lf 9002893911361545863218) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1089541) (lf 3178761) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 11543969816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172896167502018) (lf 122604673761288) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 6567779558648170446862) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3178813) (lf 11476770955) (lf 11476770955)) (node (lf 12886311056) (lf 1117004865827602460) (lf 12886311056) (lf 12886311056)) (node (lf 100344827885064449117683724) (lf 1004417077119418404) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413930401964) (lf 9445480653445977653284) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 114908697059469) (lf 3482023) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015642841255) (lf 1116992771199516712) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 1098994320172548156) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298276040563618513076) (lf 8781496947082539794470) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 118757524684948) (lf 14228414548) (lf 118757524684948) (lf 118757524684948)) (node (lf 12953559221) (lf 1144030862041055278) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 1044909887320424456) (lf 1827019) (lf 1827019)) (node (lf 139105067245805) (lf 1062953972912341048) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13221601413) (lf 3227925) (lf 13221601413) (lf 13221601413)) (node (lf 31338833158153) (lf 9298023787849274884120) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 1004396184787566604) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 8707709957593427836942) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797112474035109892) (lf 3260741) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1482805) (lf 1116979577059868702) (lf 1482805) (lf 1482805)) (node (lf 8707800064226900869260) (lf 1062972118746890278) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976937) (lf 846766893926121508) (lf 7449976937) (lf 7449976937))) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 16643981352) (lf 35737953558553) (lf 35737953558553)) (node (lf 778329) (lf 1062965524495695952) (lf 778329) (lf 778329)) (node (lf 16577781943) (lf 9002812842170206535722) (lf 16577781943) (lf 16577781943))) (node (node (lf 6241624093) (lf 9663905808) (lf 6241624093) (lf 6241624093)) (node (lf 69823350956063) (lf 7527136373262611120182) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369885) (lf 8781587002582412951560) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186634616894) (lf 1153055653616320568) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11208417415) (lf 3309861) (lf 11208417415) (lf 11208417415)) (node (lf 12684992683) (lf 1144001175226662940) (lf 12684992683) (lf 12684992683)) (node (lf 119311039013061) (lf 1004393985898496014) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925227) (lf 8707610881700160389140) (lf 1925227) (lf 1925227))) (node (node (lf 43432789811215) (lf 3490127) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325255864341) (lf 9371765731446508404766) (lf 64325255864341) (lf 64325255864341)) (node (lf 131405532684431) (lf 1071972721200316458) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679219) (lf 9445588739837034741796) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516071190661) (lf 9664225296) (lf 99516071190661) (lf 99516071190661)) (node (lf 94300641436780481776877608) (lf 12886310976) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1827015) (lf 639585917635510280) (lf 1827015) (lf 1827015)) (node (lf 141303956283625) (lf 8781587021274110623786) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 2080579601) (lf 819734300642885648) (lf 2080579601) (lf 2080579601)) (node (lf 1581121) (lf 113262583201856) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 6936714439023520940044) (lf 942187) (lf 942187)) (node (lf 70927023841401) (lf 8781695117560772362300) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1335429) (lf 141304157634752) (lf 9445804930211334963268) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 86871619387416) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 139652204838996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 8560136003903971360780) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187435657) (lf 3162419) (lf 110511187435657) (lf 110511187435657)) (node (lf 61027123585063) (lf 864791188308672540) (lf 61027123585063) (lf 61027123585063)) (node (lf 15772262603) (lf 1098994317488193556) (lf 15772262603) (lf 15772262603)) (node (lf 8389501005) (lf 9003056024455457079316) (lf 8389501005) (lf 8389501005))) (node (node (lf 9346855575561) (lf 3342697) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857884217955877012) (lf 100059182383144) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912791167120) (lf 140752454680632) (lf 114912791167120) (lf 114912791167120)) (node (lf 139104664576213) (lf 882796790993584166) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159239) (lf 12080930868) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372394033306) (lf 918839882200645678) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 778333) (lf 8781397851398063046664) (lf 778333) (lf 778333)) (node (lf 2072701) (lf 9003074055346641010738) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298439) (lf 6715425574329711493144) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670172895966150788) (lf 950373879711924232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 6936723447322287325198) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 3309885) (lf 13624270987) (lf 13624270987)) (node (lf 11289920813158069854242) (lf 14227767324) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 130306155323595) (lf 1071979317867429924) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523735087) (lf 9002776810074652622884) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731940489) (lf 3228021) (lf 9731940489) (lf 9731940489)) (node (lf 105015642742935) (lf 927847081589604392) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307415701) (lf 950373883335802942) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298276040562678857908) (lf 9445615762534310641702) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 2080612379) (lf 16912769148) (lf 2080612379) (lf 2080612379)) (node (lf 16980091061) (lf 7084369478396991160372) (lf 16980091061) (lf 16980091061)) (node (lf 2056403) (lf 1152996279987929096) (lf 2056403) (lf 2056403)) (node (lf 141304224653501) (lf 1044942872669356088) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 7231862348606289805445) (lf 3408153) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10920940896786378440740) (lf 136349643374616) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729796874309) (lf 950363984375562252) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032777) (lf 9445615749340171108366) (lf 8121032777) (lf 8121032777))) (node (node (lf 112711552835723) (lf 3424585) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864371) (lf 11544018974) (lf 64325255864371) (lf 64325255864371)) (node (lf 1695823) (lf 116009885696042) (lf 1695823) (lf 1695823)) (node (lf 7449944145) (lf 1062939679261130788) (lf 7449944145) (lf 7449944145))) (node (node (lf 29139004497941) (lf 3441021) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136281) (lf 1144050653250650152) (lf 66524279136281) (lf 66524279136281)) (node (lf 974919) (lf 1153049062921994344) (lf 974919) (lf 974919)) (node (lf 70926621122617) (lf 1062942977796014122) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 4228112399) (lf 6715326490739862650896) (lf 4228112399) (lf 4228112399)) (node (lf 69823216607263) (lf 112162400469046) (lf 69823216607263) (lf 69823216607263)) (node (lf 138553297895628) (lf 8781695088973470040072) (lf 138553297895628) (lf 138553297895628)) (node (lf 141304358985967) (lf 8781505966376422457404) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 40134925950981) (lf 3227943) (lf 40134925950981) (lf 40134925950981)) (node (lf 130303739125901) (lf 109955994943516) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502109321) (lf 950362884998135822) (lf 119310502109321) (lf 119310502109321)) (node (lf 7181262891) (lf 9445534687845413175316) (lf 7181262891) (lf 7181262891))) (node (node (lf 81604190059559036492267526) (lf 3424597) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64324987297813) (lf 105563719991326) (lf 64324987297813) (lf 64324987297813)) (node (lf 8781650092566125265038) (lf 1153044111562899498) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880243) (lf 9445669804630327558180) (lf 16577880243) (lf 16577880243))) (node (node (lf 810731505810817156) (lf 10939072540) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819341491) (lf 1144026467081896012) (lf 12819341491) (lf 12819341491)) (node (lf 1630359) (lf 6936642379230459625480) (lf 1630359) (lf 1630359)) (node (lf 9445854497302812360920) (lf 9445804915917683802154) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 4362313753) (lf 98965710602256) (lf 4362313753) (lf 4362313753)) (node (lf 4362575929) (lf 136352327729216) (lf 4362575929) (lf 4362575929)) (node (lf 1990885) (lf 747674507715854348) (lf 1990885) (lf 1990885)) (node (lf 70927023808577) (lf 9003074060844199149628) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 9445804936808404729936) (lf 1335431)) (node (lf 810742502000967812) (lf 864774695634141208) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125907840344261) (lf 1004379691844468744) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 9445588726642895208460) (lf 7315693605) (lf 7315693605))) (node (node (lf 900803498022609030) (lf 3359031) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11142328842320922066958) (lf 927847081589604380) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8634004080183119200394) (lf 950357388916310052) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307900154029) (lf 6567788577942053109796) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361898505) (lf 3309933) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772796967) (lf 138546786975784) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745107) (lf 950373883201585212) (lf 1745107) (lf 1745107)) (node (lf 139104933028021) (lf 1071947978161717286) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3825410069) (lf 12885426211) (lf 3825410069) (lf 3825410069)) (node (lf 68723839311901) (lf 13422362670) (lf 68723839311901) (lf 68723839311901)) (node (lf 1007699) (lf 7674611221371986198536) (lf 1007699) (lf 1007699)) (node (lf 68727329366077) (lf 882808885621522488) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 7084369463003828371480) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4899528711) (lf 1071979315988381704) (lf 4899528711) (lf 4899528711)) (node (lf 16040927463) (lf 9002812826777043746830) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 3408193) (lf 1155085) (lf 1155085)) (node (lf 100617462112403) (lf 17046683676) (lf 100617462112403) (lf 100617462112403)) (node (lf 130306155323589) (lf 950352991003951142) (lf 130306155323589) (lf 130306155323589)) (node (lf 110621361574202983892762670) (lf 7010564478907416199204) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 936828446616682632) (lf 3375481) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107986125593821334) (lf 1144019866924613672) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134705007206549) (lf 1099000917376532542) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130803) (lf 8707908129171172032550) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269907) (lf 17047249022) (lf 1269907) (lf 1269907)) (node (lf 139100905971885) (lf 9150449850652492824628) (lf 139100905971885) (lf 139100905971885)) (node (lf 2056347) (lf 8707709954294892953608) (lf 2056347) (lf 2056347)) (node (lf 9445872513900345131228) (lf 1062977062656868408) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617368583) (lf 3440927) (lf 2617368583) (lf 2617368583)) (node (lf 1342130966160039970) (lf 819741997224149020) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 99135754527527676485877828) (lf 1044957718492545036) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751456828358694338600) (lf 9445804900524521013262) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112711552835717) (lf 3375437) (lf 112711552835717) (lf 112711552835717)) (node (lf 29140480991253) (lf 819741997224280094) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644900102929432590) (lf 950363986388828202) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8657936465) (lf 7674692301558441803812) (lf 8657936465) (lf 8657936465))) (node (node (lf 46732801187861) (lf 3408255) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638497305) (lf 1409070) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777875) (lf 1153051261139943532) (lf 1777875) (lf 1777875)) (node (lf 113643749955258445950943288) (lf 7010609518202224869418) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 999886538786652302) (lf 79167924535312) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115691372703) (lf 136351656640566) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827023) (lf 6936615359831718608908) (lf 1827023) (lf 1827023)) (node (lf 140204578824383) (lf 8707746011679214305340) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 79790579942186610048679940) (lf 3457321) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12684992653) (lf 11543101468) (lf 12684992653) (lf 12684992653)) (node (lf 128107132035209) (lf 1044957718626762766) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 1098959680723943444) (lf 15906726059) (lf 15906726059))) (node (node (lf 113809185431691) (lf 3359063) (lf 113809185431691) (lf 113809185431691)) (node (lf 103915996995733) (lf 9150485867354883948574) (lf 103915996995733) (lf 103915996995733)) (node (lf 5436465229) (lf 1153044112099770418) (lf 5436465229) (lf 5436465229)) (node (lf 66528306159701) (lf 9445777891021384646692) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 954862087250813060) (lf 10603487262) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12685041819) (lf 14228488276) (lf 12685041819) (lf 12685041819)) (node (lf 5973385289) (lf 738665109437841416) (lf 5973385289) (lf 5973385289)) (node (lf 1153058410315186392) (lf 1098976173398360114) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 303139) (lf 9298023783451228373008) (lf 303139) (lf 303139)) (node (lf 11806492703664705601592) (lf 113263120072776) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990887) (lf 765688906225369100) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 8560226103384309628990) (lf 8658067521) (lf 8658067521)))))) (node (node (node (node (node (lf 90119) (lf 141304358969537) (lf 9445669822222513602628) (lf 90119)) (node (lf 1368227) (lf 83565568294936) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 139651667968076) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 846753699786588172) (lf 1925283) (lf 1925283))) (node (node (lf 79791760605869320014209028) (lf 3309867) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 34637770743847) (lf 105557411610652) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262142083443769480) (lf 950352989795991572) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 8707709960891962720276) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124955783) (lf 3391835) (lf 113810124955783) (lf 113810124955783)) (node (lf 103915996881045) (lf 136350046027806) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436416017) (lf 116012436029496) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 6936741474914936373286) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671562903) (lf 1597480) (lf 10671562903) (lf 10671562903)) (node (lf 12013887643) (lf 1144052855360962684) (lf 12013887643) (lf 12013887643)) (node (lf 8120901657) (lf 8781388844198808289288) (lf 8120901657) (lf 8120901657)) (node (lf 16980599019) (lf 9445579740334361378866) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1335443) (lf 3350935) (lf 9445804952201567518828) (lf 1335443)) (node (lf 1368103) (lf 810742501127651352) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 1004396184519131144) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 9445777877827245113356) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885804043) (lf 3227961) (lf 2885804043) (lf 2885804043)) (node (lf 1409168) (lf 918844280247222300) (lf 1409168) (lf 1409168)) (node (lf 59928551661581) (lf 1004406082002976804) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598604) (lf 8560036937906308562980) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5435957257) (lf 3408241) (lf 5435957257) (lf 5435957257)) (node (lf 93696104703966975552176150) (lf 1116991671687872552) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 1062972120223285308) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 7674692302657953431590) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119307280490633) (lf 13423370312) (lf 119307280490633) (lf 119307280490633)) (node (lf 1423205656265465884) (lf 13825065006) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1810635) (lf 855758700152291336) (lf 1810635) (lf 1810635)) (node (lf 114852675792886373586534460) (lf 1098981670956531768) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13221568645) (lf 3522835) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174537) (lf 7822284261949826400280) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893165191) (lf 1004392886252634124) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 7010609502809062080526) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000833945388945089052676) (lf 3178821) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16308953267) (lf 900806791724859422) (lf 16308953267) (lf 16308953267)) (node (lf 130305886822541) (lf 1004407181648838694) (lf 130305886822541) (lf 130305886822541)) (node (lf 139654017663182) (lf 8781451909986754379812) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 10134659219) (lf 3506553) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 1144027563506122792) (lf 31339772813337) (lf 31339772813337)) (node (lf 9002984002601856041108) (lf 1098994320709419076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880247) (lf 9445804913718660546598) (lf 16577880247) (lf 16577880247))) (node (node (lf 4093878293) (lf 79167521783824) (lf 4093878293) (lf 4093878293)) (node (lf 69823350956087) (lf 136351522422836) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820701) (lf 7674728314962298044424) (lf 6241820701) (lf 6241820701)) (node (lf 9445872510601273245884) (lf 1099008059235991608) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 10134610055) (lf 3195173) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 954849988058529820) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 1099000914021089292) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542600) (lf 9002749779680795328532) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918828891648401540) (lf 3359055) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64325524332597) (lf 98966650126366) (lf 64325524332597) (lf 64325524332597)) (node (lf 131405666967695) (lf 1044957720505810986) (lf 131405666967695) (lf 131405666967695)) (node (lf 1657395038999347280) (lf 9445579732637779984420) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 99516071190675) (lf 3342721) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524816023577) (lf 918834391085056054) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728711) (lf 630578718380752904) (lf 1728711) (lf 1728711)) (node (lf 141303956300021) (lf 9445579735936314867754) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 2080612377) (lf 1143993478645350416) (lf 2080612377) (lf 2080612377)) (node (lf 17114325151) (lf 9150485886046581620800) (lf 17114325151) (lf 17114325151)) (node (lf 827459) (lf 8707529812508821061644) (lf 827459) (lf 827459)) (node (lf 9445881518900173848766) (lf 9002947960054632546364) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1106053) (lf 1157564759124410560) (lf 9445777908613570691140) (lf 1106053)) (node (lf 10773132748219717271556) (lf 10200776728) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1663171) (lf 139651802185806) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1152998479011184652) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432581) (lf 3457327) (lf 84122371432581) (lf 84122371432581)) (node (lf 61027123585067) (lf 139646432821276) (lf 61027123585067) (lf 61027123585067)) (node (lf 7181279307) (lf 1062965520469164052) (lf 7181279307) (lf 7181279307)) (node (lf 7315742797) (lf 9445588731040941719572) (lf 7315742797) (lf 7315742797))) (node (node (lf 927828394321764486) (lf 3260771) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 846776247694688404) (lf 9372062969021915398174) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 114912724066449) (lf 129757338239032) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104933028083) (lf 9002812839971183280166) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159251) (lf 105564055535662) (lf 12282159251) (lf 12282159251)) (node (lf 1126004373065187482) (lf 927841584031383598) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 16711885001) (lf 7010510420318724866056) (lf 16711885001) (lf 16711885001)) (node (lf 2089211) (lf 9002947954557074407474) (lf 2089211) (lf 2089211)))) (node (node (node (lf 872488965) (lf 3211529) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952419553314) (lf 819738698689396760) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7822338331541218279556) (lf 950362884595482632) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 738668407972724750) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624254603) (lf 3195197) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 1135019264605519900) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947084) (lf 1044951123033391140) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413527748780) (lf 6567806592340562624548) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9731956873) (lf 3506545) (lf 9731956873) (lf 9731956873)) (node (lf 105015642841239) (lf 1144014369366392872) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974708232082422267924) (lf 1099000917242314812) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9298276040563618382004) (lf 9445579733737291612198) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 972861642219094152) (lf 14228676692) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559213) (lf 16643981358) (lf 12953559213) (lf 12953559213)) (node (lf 2056415) (lf 1062924286098341896) (lf 2056415) (lf 2056415)) (node (lf 141304224719085) (lf 1071961172301299768) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11074183301) (lf 3277077) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999397) (lf 112160387203096) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 122604942196748) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 8781496933888400261134) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797112474236461060) (lf 3293509) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 33538930286643) (lf 1134993975837786142) (lf 33538930286643) (lf 33538930286643)) (node (lf 8707854109071898132620) (lf 1071979318001647654) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8657952877) (lf 855774093315080228) (lf 8657952877) (lf 8657952877))) (node (node (lf 12013756563) (lf 3375485) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 16912449576) (lf 66524816023607) (lf 66524816023607)) (node (lf 729159) (lf 1153037517043269712) (lf 729159) (lf 729159)) (node (lf 9372063017957968363702) (lf 846770192461004842) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 33537050976269) (lf 1134986279256293392) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638307647519) (lf 105565330604086) (lf 34638307647519) (lf 34638307647519)) (node (lf 14832804045) (lf 9002947931467330224136) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186097745982) (lf 7674701321951836094524) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13356032135) (lf 3326245) (lf 13356032135) (lf 13356032135)) (node (lf 11611234445) (lf 3087335452) (lf 11611234445) (lf 11611234445)) (node (lf 128107132035269) (lf 950352989393338382) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 801722101290909716) (lf 7449976939) (lf 7449976939))) (node (node (lf 43433863553039) (lf 3539279) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538661720085) (lf 7379562407478526738462) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125297862) (lf 1071979318270083114) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 9445615761434799013924) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235077) (lf 13087408144) (lf 117108257235077) (lf 117108257235077)) (node (lf 94300641436780481776877592) (lf 13423181896) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 2023647) (lf 6936615357632695353352) (lf 2023647) (lf 2023647)) (node (lf 141303956283609) (lf 9445669807928862441514) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 4362330137) (lf 9664053264) (lf 4362330137) (lf 4362330137)) (node (lf 35738356260921) (lf 9371873836529263165504) (lf 35738356260921) (lf 35738356260921)) (node (lf 106994141370981130044981282) (lf 8560027917512914272268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658083965) (lf 9003056046445689634876) (lf 8658083965) (lf 8658083965))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 8707908152260916215888) (lf 1597573)) (node (lf 10773348927598900822020) (lf 83565971046424) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115941660810297348) (lf 138555109113976) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 8707709956493916209164) (lf 7047258149) (lf 7047258149))) (node (node (lf 684626317392527492) (lf 3227955) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 61026049777679) (lf 954863182198259740) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 1004393987374891044) (lf 13758980235) (lf 13758980235)) (node (lf 13429788191944845590604) (lf 9445777882225291624468) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1140973581) (lf 3178861) (lf 1140973581) (lf 1140973581)) (node (lf 1098981675319459988) (lf 105557411610664) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 114912656949392) (lf 950363987596787772) (lf 114912656949392) (lf 114912656949392)) (node (lf 139104664576181) (lf 936839987327336486) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6715326495144419672198) (lf 13087703092) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548349) (lf 927847081589604398) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 9445480638052814864392) (lf 761931) (lf 761931)) (node (lf 70926889558125) (lf 9003083062545895768114) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2483134469) (lf 3326217) (lf 2483134469) (lf 2483134469)) (node (lf 100066766635142) (lf 7084360455804573614104) (lf 100066766635142) (lf 100066766635142)) (node (lf 1630279) (lf 1004417075240370184) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 8781397854696597929998) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476885643) (lf 3326269) (lf 11476885643) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 1135023662652096540) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130305886871749) (lf 1098994318561935396) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449731119) (lf 9445498667844487168036) (lf 7449731119) (lf 7449731119))) (node (node (lf 114908697043081) (lf 3277173) (lf 114908697043081) (lf 114908697043081)) (node (lf 855784546461073558) (lf 12885426216) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134704738771093) (lf 1044957721847988286) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523817079) (lf 8560226090190170095654) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671579283) (lf 16913031292) (lf 10671579283) (lf 10671579283)) (node (lf 16980091053) (lf 100067638165556) (lf 16980091053) (lf 16980091053)) (node (lf 1728667) (lf 7231970428395444469768) (lf 1728667) (lf 1728667)) (node (lf 139104664527069) (lf 1044949469739221048) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1105927) (lf 3522841) (lf 1105927) (lf 1105927)) (node (lf 10920940896786378440712) (lf 138548666662936) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535120437257) (lf 1004407179904008204) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032745) (lf 9445669792535699652622) (lf 8121032745) (lf 8121032745))) (node (node (lf 95117487743109) (lf 3457353) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538661834789) (lf 1116987276192055326) (lf 33538661834789) (lf 33538661834789)) (node (lf 61028331806735) (lf 122606955462698) (lf 61028331806735) (lf 61028331806735)) (node (lf 8657952849) (lf 1071946878650089508) (lf 8657952849) (lf 8657952849))) (node (node (lf 46731190542357) (lf 3506557) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542185) (lf 1144052852273938472) (lf 35737953542185) (lf 35737953542185)) (node (lf 581655) (lf 1071986468652433516) (lf 581655) (lf 581655)) (node (lf 66528306077753) (lf 1071950177184972842) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86441664369572064459407374) (lf 7084261372214724771856) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 9298077847537477845046) (lf 12953575607) (lf 12953575607)) (node (lf 778319) (lf 9003056017858387312648) (lf 778319) (lf 778319)) (node (lf 141304358953199) (lf 9445588753031174275132) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 40133852274697) (lf 3260711) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684992677) (lf 327708) (lf 12684992677) (lf 12684992677)) (node (lf 128106595131529) (lf 1004406080526581774) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 846758097833099284) (lf 16040960235) (lf 16040960235))) (node (node (lf 81605370651179753903570950) (lf 3473749) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 93091568025198314593337364) (lf 9298023791147809767454) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8781650092016033906830) (lf 1044957721042681906) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 8707908128071660404772) (lf 16846315699) (lf 16846315699))) (node (node (lf 954846693886673028) (lf 100060054863900) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819341483) (lf 13825835086) (lf 12819341483) (lf 12819341483)) (node (lf 2023575) (lf 7674512142180183867400) (lf 2023575) (lf 2023575)) (node (lf 1153058410315284712) (lf 846774590507515954) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 4362313745) (lf 7084369458605781860368) (lf 4362313745) (lf 4362313745)) (node (lf 70922862567481) (lf 138551351017536) (lf 70922862567481) (lf 70922862567481)) (node (lf 1876163) (lf 6936723446222775697420) (lf 1876163) (lf 1876163)) (node (lf 8658083905) (lf 9445795918614033694780) (lf 8658083905) (lf 8658083905))))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 9445831958406169002064) (lf 1597575)) (node (lf 1026919682631049378) (lf 927825091356852248) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 112713432342661) (lf 1004380791356112904) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 9445615748240659480588) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803498022609028) (lf 3424567) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11142328850567594852366) (lf 954868679756480540) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1679437) (lf 1004400584444756004) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 747687701855387684) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5435957263) (lf 3342701) (lf 5435957263) (lf 5435957263)) (node (lf 34638441930791) (lf 139646432821288) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728707) (lf 1004417078730031164) (lf 1728707) (lf 1728707)) (node (lf 136905641205973) (lf 1098969576328593446) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 31337759285257) (lf 12886237248) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570810909) (lf 13690830894) (lf 68723570810909) (lf 68723570810909)) (node (lf 1007691) (lf 801715504221143048) (lf 1007691) (lf 1007691)) (node (lf 114852675792889672658419804) (lf 936852081955274808) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630814725) (lf 3260685) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 100065759117336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893181639) (lf 1153044109281198088) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 846754799298215950) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143932939) (lf 3440961) (lf 42333143932939) (lf 42333143932939)) (node (lf 133602945179827) (lf 1135043453861691420) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912724033677) (lf 1004396186532397094) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485263) (lf 7231925407792333471780) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 1107989974220062870) (lf 13422362664) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 134704470204565) (lf 1153044112905076798) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114800375) (lf 8781695105466144456742) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269899) (lf 684626310076760080) (lf 1269899) (lf 1269899)) (node (lf 1135012671898681516) (lf 9150485879449511854132) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 9224371956932425629850) (lf 8781496930589865377800) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513900345131196) (lf 1071984262045827128) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9597689991) (lf 3473695) (lf 9597689991) (lf 9597689991)) (node (lf 10994736874783047434250) (lf 864777994168942620) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99135754527523827993837576) (lf 1062965519932293132) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835915977) (lf 6567779561946705330196) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 774698310208405636) (lf 3391821) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987412517) (lf 864777994169073694) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644899552838074382) (lf 1004407181917274154) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8657903697) (lf 8560136017098110894116) (lf 8657903697) (lf 8657903697))) (node (node (lf 83417800140907063963435012) (lf 3441023) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279119913) (lf 138550008840238) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827033) (lf 1153051261945249900) (lf 1827033) (lf 1827033)) (node (lf 113643749955258445950812216) (lf 7674692304856976687146) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 999903581552459926) (lf 864770297587630096) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200686117047) (lf 138550679928886) (lf 140200686117047) (lf 140200686117047)) (node (lf 2089183) (lf 6124985642184786214924) (lf 2089183) (lf 2089183)) (node (lf 140204310388927) (lf 9445615774628938547260) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 79791760533807327459983364) (lf 3162411) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15906349229) (lf 112161729380380) (lf 15906349229) (lf 15906349229)) (node (lf 8560262142083443769540) (lf 1062972117136277518) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846282987) (lf 1153002877057695764) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365063) (lf 3408215) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702859460787) (lf 112160789856286) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436465225) (lf 116011093688376) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867093) (lf 9003074047650059616292) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 10940039198) (lf 1237015) (lf 1237015)) (node (lf 12819259563) (lf 16644407416) (lf 12819259563) (lf 12819259563)) (node (lf 8120901717) (lf 6936714436824497684488) (lf 8120901717) (lf 8120901717)) (node (lf 1153058410180968664) (lf 1153019369732112434) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 319523) (lf 116557896908816) (lf 319523) (lf 319523)) (node (lf 12953575613) (lf 113263388508236) (lf 12953575613) (lf 12953575613)) (node (lf 1892547) (lf 801717703244398604) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 9445795919713545322558) (lf 8658034753) (lf 8658034753)))))) (node (node (node (node (node (lf 155655) (lf 141304224751809) (lf 8707908145663846449220) (lf 155655)) (node (lf 1400995) (lf 94568200765464) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 116562057658446) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1044912086343680012) (lf 1990851) (lf 1990851))) (node (node (lf 84122371432583) (lf 3326251) (lf 84122371432583) (lf 84122371432583)) (node (lf 25841409253391) (lf 112155286683676) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443753096) (lf 950362885400789012) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 9002857866071852417044) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 711647915559436422) (lf 3318163) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702859460773) (lf 138549069316126) (lf 134702859460773) (lf 134702859460773)) (node (lf 114912858317001) (lf 122609505796152) (lf 114912858317001) (lf 114912858317001)) (node (lf 112434676557187077582389300) (lf 9445498668943998795814) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10268893319) (lf 112161730093132) (lf 10268893319) (lf 10268893319)) (node (lf 16845791403) (lf 12080021550) (lf 16845791403) (lf 16845791403)) (node (lf 14564368585) (lf 9445471630853560107016) (lf 14564368585) (lf 14564368585)) (node (lf 2072827) (lf 9002866889763781591090) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597587) (lf 3514795) (lf 9445831973799331790956) (lf 1597587)) (node (lf 30239724216359) (lf 819749700382408728) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840311429) (lf 1004400582565707784) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241477) (lf 9445795892225754628108) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 3277113) (lf 9597722763) (lf 9597722763)) (node (lf 12886311056) (lf 13422362652) (lf 12886311056) (lf 12886311056)) (node (lf 100344827939109294114947140) (lf 1004407181514620964) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930598572) (lf 8781397866791225835556) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 79724190736521) (lf 3441009) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 864791188308672552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 1071972722408276028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664330421) (lf 8560136018197622521894) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84122707067016) (lf 13691805772) (lf 84122707067016) (lf 84122707067016)) (node (lf 1423205656064065564) (lf 1144027563506122798) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 2056413) (lf 882780298319167496) (lf 2056413) (lf 2056413)) (node (lf 141304224768245) (lf 1153024867290284088) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 10000375941) (lf 3178773) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999399) (lf 105563317338136) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503777927) (lf 1004393985764278284) (lf 15503777927) (lf 15503777927)) (node (lf 16040911015) (lf 7674692289463813898254) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797105876965343236) (lf 3195205) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16308920467) (lf 927828389891735582) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898132676) (lf 1044957720237375526) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654017630414) (lf 9002812838871671652388) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10403094675) (lf 3539321) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 14227767336) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002017000365523092) (lf 1044949469739245648) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783975) (lf 9445831935316424818726) (lf 17114783975) (lf 17114783975))) (node (node (lf 4093878285) (lf 79167924437008) (lf 4093878285) (lf 4093878285)) (node (lf 35738356146207) (lf 138550545711156) (lf 35738356146207) (lf 35738356146207)) (node (lf 8389369933) (lf 8560226073697495678984) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 1153051255569743928) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 11208351879) (lf 11208351879)) (node (lf 1053936882281627786) (lf 10603446300) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035271) (lf 1153044109549633548) (lf 128107132035271) (lf 128107132035271)) (node (lf 136355080093896) (lf 9445471637450629873684) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1171471) (lf 3440975) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 7084369466302363254814) (lf 31339638464533) (lf 31339638464533)) (node (lf 131405532717255) (lf 1062965521945559082) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395038865129552) (lf 8560145024297365651492) (lf 1657395038865129552) (lf 1657395038865129552))) (node (node (lf 117108257235091) (lf 9663963152) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524279021593) (lf 12215222326) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023635) (lf 6936606350433440595976) (lf 2023635) (lf 2023635)) (node (lf 136905775554793) (lf 9445615764733333897258) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 2080612369) (lf 11543904272) (lf 2080612369) (lf 2080612369)) (node (lf 140200551833759) (lf 112163071557696) (lf 140200551833759) (lf 140200551833759)) (node (lf 876647) (lf 9445399575458545303564) (lf 876647) (lf 876647)) (node (lf 9408965512754617893054) (lf 9445669817824467091516) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138821) (lf 141304291885248) (lf 8781713136357328388164) (lf 1138821)) (node (lf 10773348927599102173218) (lf 1116976278524887064) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1613893) (lf 136353669906516) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 7231970430594467725324) (lf 7315726437) (lf 7315726437))) (node (node (lf 110510650499205) (lf 3506479) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026049810447) (lf 864790088797028380) (lf 61026049810447) (lf 61026049810447)) (node (lf 99740291179273090748661770) (lf 1062972117538930708) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389501029) (lf 9445669795834234535956) (lf 8389501029) (lf 8389501029))) (node (node (lf 927828394254614662) (lf 3309923) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098981675319574692) (lf 9372080983420424912926) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 114912791199944) (lf 130856849883192) (lf 114912791199944) (lf 114912791199944)) (node (lf 136905641320661) (lf 846767993437749286) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671546503) (lf 1335342) (lf 10671546503) (lf 10671546503)) (node (lf 1126004373065121946) (lf 12214255662) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 14564270233) (lf 7674593206973476683784) (lf 14564270233) (lf 14564270233)) (node (lf 2056435) (lf 9003056040948131495986) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483101701) (lf 3227913) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 918817891967942680) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 1004406080123928584) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 6936714440123032567822) (lf 15906676901) (lf 15906676901))) (node (node (lf 10403045515) (lf 3244349) (lf 10403045515) (lf 10403045515)) (node (lf 63225610018867) (lf 13825064988) (lf 63225610018867) (lf 63225610018867)) (node (lf 100344827939109294114897932) (lf 1044957720103157796) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 765702100364902436) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059465) (lf 3178869) (lf 114908697059465) (lf 114908697059465)) (node (lf 100617327796375) (lf 900825483422728232) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726246480931749908) (lf 1153037515701092412) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9150688575524852891828) (lf 8560145025396877279270) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 118757524684936) (lf 16644333688) (lf 118757524684936) (lf 118757524684936)) (node (lf 16980123837) (lf 16912449582) (lf 16980123837) (lf 16980123837)) (node (lf 1826971) (lf 1071931485487300616) (lf 1826971) (lf 1826971)) (node (lf 141304224719037) (lf 1098982770468175928) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13221666949) (lf 3293461) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 113259898847256) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 950362884863918092) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 9445579720543152078862) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 3342661) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638579237) (lf 1144001175226744862) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854107422429315212) (lf 1153044111294464038) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976913) (lf 936838887815708708) (lf 7449976913) (lf 7449976913))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 17046683688) (lf 31339772715033) (lf 31339772715033)) (node (lf 974937) (lf 1062977070374420584) (lf 974937) (lf 974937)) (node (lf 2039929) (lf 882798990016839722) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663780156267462668) (lf 711647908646338576) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823216672815) (lf 9150449851752004452406) (lf 69823216672815) (lf 69823216672815)) (node (lf 16980353237) (lf 9445669789237164769288) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711701987074490430) (lf 8560145037491505184828) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 7305658333200028598407) (lf 3162407) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906218155) (lf 100059182333980) (lf 15906218155) (lf 15906218155)) (node (lf 114912455598217) (lf 1004396184921784334) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 6936777493816350752788) (lf 7315742763) (lf 7315742763))) (node (node (lf 25840603750411) (lf 3375445) (lf 25840603750411) (lf 25840603750411)) (node (lf 64325524299813) (lf 7600923336363444011038) (lf 64325524299813) (lf 64325524299813)) (node (lf 8191291231262545068174) (lf 1098994318964588586) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 8560226089090658467876) (lf 16846332147) (lf 16846332147))) (node (node (lf 117110136316053) (lf 10939990040) (lf 117110136316053) (lf 117110136316053)) (node (lf 94300641405253634983526424) (lf 927853684967718988) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1826967) (lf 7674485120582419595272) (lf 1826967) (lf 1826967)) (node (lf 136905641238745) (lf 9445777894319919530026) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 4362330129) (lf 1143993478645399568) (lf 4362330129) (lf 4362330129)) (node (lf 4362592317) (lf 116561118134336) (lf 4362592317) (lf 4362592317)) (node (lf 1892581) (lf 9002749775282748817420) (lf 1892581) (lf 1892581)) (node (lf 70927023841345) (lf 9445777904215524180028) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 9445777915210640457808) (lf 1138823)) (node (lf 99517413499013) (lf 810731499300388888) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 139654620758136) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 8781496932788888633356) (lf 7852630117) (lf 7852630117))) (node (node (lf 900799099506311300) (lf 3277107) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 61027123585039) (lf 12214255644) (lf 61027123585039) (lf 61027123585039)) (node (lf 15772278987) (lf 950352990869733412) (lf 15772278987) (lf 15772278987)) (node (lf 139104127639757) (lf 8781713109969049321492) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44531361898509) (lf 3195245) (lf 44531361898509) (lf 44531361898509)) (node (lf 1499191) (lf 113254932529192) (lf 1499191) (lf 1499191)) (node (lf 696403) (lf 1004407183125233724) (lf 696403) (lf 696403)) (node (lf 139104933028069) (lf 1044926379994841126) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1253401) (lf 12215148598) (lf 1253401) (lf 1253401)) (node (lf 35738221977629) (lf 12885426222) (lf 35738221977629) (lf 35738221977629)) (node (lf 1007709) (lf 765686707202113544) (lf 1007709) (lf 1007709)) (node (lf 70926889558077) (lf 9445831941913494585394) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 4630618117) (lf 3178765) (lf 4630618117) (lf 4630618117)) (node (lf 126456052375714) (lf 98966247473176) (lf 126456052375714) (lf 126456052375714)) (node (lf 5302198343) (lf 1044957718224109576) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 6936741461720796839950) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3350935) (lf 13624500363) (lf 13624500363)) (node (lf 11289920812058490978322) (lf 16643981340) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 112713566560397) (lf 1099000915631702052) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324271) (lf 801730897383931940) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14026940557) (lf 3309941) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974220161190) (lf 1116998268757737512) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134705007206597) (lf 1062972120357503038) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147447) (lf 8781587019075087368230) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671579275) (lf 17046683683) (lf 10671579275) (lf 10671579275)) (node (lf 139101174472885) (lf 9150404814656219037748) (lf 139101174472885) (lf 139101174472885)) (node (lf 2056395) (lf 7674692286165279014920) (lf 2056395) (lf 2056395)) (node (lf 139104664527037) (lf 1071971067906097208) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 139648178307096) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 950367282910494732) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047028777) (lf 9445777878926756741134) (lf 7047028777) (lf 7047028777))) (node (node (lf 112709673787525) (lf 3490121) (lf 112709673787525) (lf 112709673787525)) (node (lf 33538661834773) (lf 1135001674701570078) (lf 33538661834773) (lf 33538661834773)) (node (lf 100949364644900102929465414) (lf 950362886877184042) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8657936489) (lf 1098968476816965668) (lf 8657936489) (lf 8657936489))) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542169) (lf 112161729380398) (lf 35737953542169) (lf 35737953542169)) (node (lf 974871) (lf 1099008065611399276) (lf 974871) (lf 974871)) (node (lf 70926621024313) (lf 1098971775351849002) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 105014032031887) (lf 86871082516496) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575583) (lf 113261912113206) (lf 12953575583) (lf 12953575583)) (node (lf 1040479) (lf 9445777875628221857800) (lf 1040479) (lf 1040479)) (node (lf 141304358953151) (lf 7674728343549600366652) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 40134926016521) (lf 3309863) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611185293) (lf 136347495235612) (lf 11611185293) (lf 11611185293)) (node (lf 128107668971721) (lf 1004407180038225934) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846266603) (lf 855765297222058004) (lf 16846266603) (lf 16846266603))) (node (node (lf 81605370723237347941498886) (lf 3490133) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93091568025198314593222676) (lf 9371810767442782191646) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 1098994319501459506) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 8781695104366632828964) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087250813074) (lf 1335324) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819341467) (lf 1117005968829251662) (lf 12819341467) (lf 12819341467)) (node (lf 9076798002143725928598) (lf 6125057697579801018376) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1153058410315284696) (lf 855781789896474674) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 4362280977) (lf 100065222246416) (lf 4362280977) (lf 4362280977)) (node (lf 8657575997) (lf 139650862661696) (lf 8657575997) (lf 8657575997)) (node (lf 1876131) (lf 7010510422517748121612) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 9445804925813288452156) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 9445795942803289505896) (lf 1204363)) (node (lf 1026915284114751620) (lf 954846689523728408) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377215173) (lf 1004392885984198664) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 8560226075896518934540) (lf 7852564517) (lf 7852564517))) (node (node (lf 1138699) (lf 3473719) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594819598) (lf 12885426204) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162629) (lf 116009483042852) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 6936723459416915230756) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1140957193) (lf 3211631) (lf 1140957193) (lf 1140957193)) (node (lf 93694038668630720082395158) (lf 864790088797028392) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990867) (lf 1044951124644003900) (lf 1990867) (lf 1990867)) (node (lf 136905641205941) (lf 1153012772662345766) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3825410057) (lf 12885450816) (lf 3825410057) (lf 3825410057)) (node (lf 1423172670715232284) (lf 1117004865827602478) (lf 1423172670715232284) (lf 1423172670715232284)) (node (lf 104576584825608356753915930) (lf 7674647250169005228040) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852675792889672658419772) (lf 1044938474622779448) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9463472261) (lf 3293453) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174565) (lf 9150404799263056248856) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 1004380791624548364) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 936826793187803150) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143965709) (lf 3473729) (lf 42333143965709) (lf 42333143965709)) (node (lf 12148170899) (lf 86864505929758) (lf 12148170899) (lf 12148170899)) (node (lf 130306960662733) (lf 116009617260582) (lf 130306960662733) (lf 130306960662733)) (node (lf 140203773452495) (lf 7674647265562168016932) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3422724115) (lf 3424633) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 1117002666804314152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406084) (lf 950373883738456132) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130791) (lf 9003056034351061729318) (lf 16712130791) (lf 16712130791))) (node (node (lf 4093878299) (lf 83572547584016) (lf 4093878299) (lf 4093878299)) (node (lf 1564735) (lf 9298077846437966217268) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 9445579717244617195528) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 1099005860212703288) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 10134560903) (lf 10134560903)) (node (lf 1342130965958639626) (lf 900806791724777500) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 99135754527527676485877768) (lf 1062972117002059788) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835899593) (lf 738671706507608084) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918813498284261508) (lf 3440973) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987412501) (lf 927828389891784734) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405666967755) (lf 950367284923760682) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577380159482921549904) (lf 8707709969688055742500) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 83418980840614172431630340) (lf 3473791) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279119897) (lf 139649520484398) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777863) (lf 1153052360651571310) (lf 1777863) (lf 1777863)) (node (lf 113643491687329514818043960) (lf 8560136020396645777450) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 999903581552459918) (lf 927820693310341136) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140200686117023) (lf 139650191573046) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826975) (lf 6936642381429482881036) (lf 1826975) (lf 1826975)) (node (lf 9445881521099734106334) (lf 8560226102284798001212) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 79791760605864921497911300) (lf 3195179) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906218125) (lf 116559775957020) (lf 15906218125) (lf 15906218125)) (node (lf 7969930299079227113608) (lf 1071979316391034894) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 7010609506107596963860) (lf 16040943819) (lf 16040943819))) (node (node (lf 113809185431687) (lf 3424599) (lf 113809185431687) (lf 113809185431687)) (node (lf 99517816152213) (lf 113260301500446) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436465169) (lf 122608163455032) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 9445795905419894161444) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3691192343) (lf 13087522846) (lf 3691192343) (lf 3691192343)) (node (lf 12819259547) (lf 16912842876) (lf 12819259547) (lf 12819259547)) (node (lf 5973385241) (lf 7010501413119470108680) (lf 5973385241) (lf 5973385241)) (node (lf 8523849851) (lf 8560136024794692288562) (lf 8523849851) (lf 8523849851))) (node (node (lf 352291) (lf 136349106503696) (lf 352291) (lf 352291)) (node (lf 17248559295) (lf 116561923440716) (lf 17248559295) (lf 17248559295)) (node (lf 1892515) (lf 8560090967907697573900) (lf 1892515) (lf 1892515)) (node (lf 14167680482238421467200) (lf 9445804926912800079934) (lf 14167680482238421467200) (lf 14167680482238421467200)))))))
set_option maxRecDepth 524288 in
private def p34874 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc046cf831b07aa289a004c91502c2058a003cd8f122a35d40b08da904060ad46cf8007063a37041b98db70012371c3148b6f043e371402485251ad2073483283ff0545151e43e88368013058415a8d9f1b520c746e083731b6e245400487971b9e0ffc0b1cda9015a069c1f98a28801336a415a8d9f063a37041b98da90eaa184448a8d75048e18dc004865b0896121c38589371046213c49a881f11961be46db81631092151c6e248498812014431a842e8a8f24546ba844b090e05846d487550df230cc2078b7b0a8e15142e78589038a2af20b1c9151aea12740b18dc5080a00ec20b41639b6e36a418e8dc1122a35d4619840900a218d421885cd0a8616244248dc9098a35a401981cd015a058a424c6d70d96373c6e585eb87fe1f6440844878a4614946e2836b8812014431a8430801305846d487550c220ad46cf89151aea080c488881910722124456891712621c2c38385230a4a17ac6e2840900a218d42198223093a0be400486951b9100266db849d098a35a40e683a31b6e07340198da907d60d2c0ae8009018a044415340079b1e24546ba81611b522dbc6e284050c3a00ec29290731b8e1d5454a870b0f26001c4378817118a105c24e86930d563722003cda9048e07f4243800706d5057e056815e86d735d46d482a307d60dac05688a902be208c4274a95848e24c440c88a306d60fac15146ad922a35d46b481cd0c5e3714292861d0df2058461987930f2e373c54a86ad1b3612740519076a0e724546ba816116de3714292861d056a367c37c8203186618a410f821d00920be46b48db7039a419453e8a9520e6366c3c980a30d5a127483b4a7d9ad235d40e68a7d1b8941ce0b08b6f1b8a24546ba85250c520ad46cf8203043a0be410f80491ad236dc0e690650c3a1be40fe8c33152a366c0519077093a1aa42fc866b0cea198c6e5874f05121c2c12e892f10fb252443e4a958cf61a9c3d882b90a8e2a52832cdb70c3a36a46e790650f2e1d4c3858933103a22bc1d44a7d9b92132c2528a7c856b07f448a8d7502c236a409f86eb06360ad44498817118a24bc5b78dc5080a187401d85250e1210543a787550896199c6e3491582c2080c02689151b9218bc10f4915809a05846d48203122a0b2c18282ff061636dc6cf8dcd0f3608043758617043e17bc3148dc70eaa1c1c497881710de224c8398d8f056641e618b8236a0e70804123831b090e001c15a50718472005c1334915809a0584268c2030435132e26885a509950586101827904ea09dc1348dc91b6e35a46cd9073122a371431a8221122a371431a82791b9209d46db82771ad209a46cd9073014619bc16590711aea05846cf83011b9a185c6e6879b1aea00cc0e680a30cde30cc83c907b8d2a032c48dc91b107f241c41f5079839a102424e842f0866161c2a185cf1571058601981cd0812028c0ff813f04be21f440b8837108e032c0b0849d0a4610ca838c2cb0cde07fc17f830b1b52367c6e686170f361bac12f887d1102205c40e88ab125e22541d08707069a0aca48ac2771ad209a46cd80a304f2372433781ff04ea36dc30c84a5006e41c412f887d102e20dc48a80cb0d2a07343cd8d750616373283bc037080a0bfc1808d751b9a073429280cb082e41d641d88c992722322838c2771ad209e46e484a50c3209d46db82691b3641cc051866f03fe080c11086331b9a1e6c34a9071122941ce051866f03fe00ac028804d1b8a35d425281cd019620dc838c81710fa097a837c04d1aea01246b4802b001e101410185f10c1a18bc3198dc91b9a12942928417118a205c43e82671b3635be0ff866f0146097a5b7c20300a218d410f4b65814a35bc0518d690252027c5abc27715a3012406e498796ae0a246cd86811b962d5c4c38d8f052637041be8d9f16de2b445b24b6f863636a25b4c93910cd2b461ea83e116d22b440f48a7c930f1a043428b5716de17e44c38b7380ce08e25b7cdcb186a35bc278829716de370435c80f116e60f94568506d9ade372c058868104cd1aae35585f10d5904360ff805b050e08ba085c10b002e0432835c6f106021cba834c363069a0d9450c506786a20d9c51d50659b6e373c1fa8da89cc7419473182f11db9419617782f31d05418e02c8637045d418605b85bca0bf1bc43128728a0bb15742ad80af15f702cc2de4ac5927e250445e46698cd22b1432a8afa9597250c46ac92b11a919a632b86531595199e33485ef0ccd40ee2ed903aa0b702ac13680dca0b311c42318576a0af1a043614c5398a631542bb50558fba0e2a341c68304cd414e1c890518f221e3c305504f836e00a2243c63704611206243855f09014136204853d0c6210ca825c7d71021412633f867d0b79411e2c781aca08b163c0d7504392a223c2475c49909e9209e41388eaa0830f845c7503f82de06b281ec5db087a124428384eea07710f427946c78f1a1f8a362c7870f850e2e36385f90d8906c62c881ae834f06c42b181a687130e2c2dd8388a073087c0078266a06f189433050358d2e1a7430550338d321a7c305503183720772817c58506a61d72816c6d30d9e3fa22c9cbf3160a07b4529454b8a2e152c2c9852a976f40b45db8bcf068a2eea816ca49147e0d0451c4bb786ae0d2c5db40ad9aea066c6d440a9815202b42de502b82920b22814c1fb0421) (ReplayFast.packedGroup 6 0x43ae314821ca1cf177c87350e98ada15d4873c3d7206143962e78542913b250444e50e38e7e1cec30550978f0e1efa4abd09712ad24ce49c89328f131e2c3c4860aa1c3147c3c486f6a1bf17743c683e50fcd437608084eea1b7146c2e68542a1b3146c2a150d7883214fa86ac50909221322869c6230d4d027628d853e8137026c006809ca1a318ec867c6230cc94336388871f0c15432e15c838ca19316440d550c78d661f32862c5df07b606440ee50c38b22427a860c1b701f2076a450c8c3114142fe4ac8956a1270e6c84950bd8e82064485dc2b9067142e62eb8739078a1f2a85bc1b90bbe40c41c6818b03220b2285ac5d70e720f443e550b38e720f1485350b1887a1212857c951129d42b623090ab91e223464a888d0a147164485150a987c2064481850a78bae1dfc3f790930f96253c4a8895a90a723c44a88852a14b1e3439e85dd100a0f643f050a3830a06aa850c63b0fbd427e0c481aaa13b146c38e909ba092182a84cc70d0e2e182a42fc90910bd215e4a88856a12f256445c509583121d2419c50938fde42463bf87a0a11f0614818508d8e42422e2c48776842300f410850898b9a10642a0486f80fe21bc4a4882aa10f192c3248576a10b1a0436050838f1a42063a487e084770814325823aa0ff2154431507d8c6214f439950798c46198a83bc6250cc541ce31186a881bb04a406e4293863a18e4149506d8c8241b2465c6470d81039631587be81c3038400780e490cf232c43350718b1a15da837c591035941b6033823ca0cb15d40d648178c46205a826c5910e7a1de26e7c2090656190411b4dcd8f360e826e5c67505050976338828f014a09726e4c64116e521fe02d828703f621fc11785e10bce083c6b48d9e90ff07ec43788711292252c431887f041e178c6cf4dc580ca15da458c9211161370631d86c09b3f0294143825c9b370ffc154429383f608fc149822c9b1f02c41334d75809e05e225bc5bd015212dc0714d6990fa218a466c907119930ce40e886296cb071c0614b61887e121255ec2431b1d2a56220802894fb028c0654415880a149420a4a7b8a7205e2514c5870aed289e3128664944b013c29e8178847701b411d477d809e41323bac7750ac21df24c3c6750d4d24de0de81bb005120e64a58838926b256449d49319102121c086492f87ba1b0248ec6010d81205640a800a923306ec1c649178c76225248ac1fd06360aca488c62f0d4d232e49c88ae915b07640834433881213142194417880a187429284169157161c2a14893898612d42de48559292224a414c82910a91f162db84cc8f7b1ef42d387c4873f071c1cf48a9881210ca451c06d0aed22563ec86c0909f246440fc81f109d21ce31d8664909f22c40e383a8908f18ec33148259196248449a4823904a247240ec94910dd206610180510c6a0882384c617080a00dc25284170e0a1a52356c63b0ed6198a243c81d10e50e8e205806909d6191422443198cee19e42de42f98c1600a4119860b00521d2c0c9833c856b1bc4395415f8f5e1dac3954007800e0b2c0af416190e202b64a5887e800f0584003821b1b3602b46e082030632087c00682390c8e372c33882350656367c0248d6901460c5c17c89151aea0ad444a881d1102097a056c00705f202b40af4319800e17bc1018237062e24546ba86331b9a05840038b6f0c5212042438da91b8e1d5430682f902be02b46e0832b0745086e101821b043e17bc2f8907085f3057c0b0820303fe08046cd8d9f0436087c2f782b9046d086e006800f047217e4133415f82c22dbc6e28203043a41bc10d40ad922a35d40b08b6f1b8a208c6e685250c3a36a4101815f0092087c314862f1b8e37243aa8319015a36dc17c83a39b3e1bac15a87091126252449740ad9aea149430e8da907da1e6c38589311032228c056836c863317bc003820320f1057e48a8161000e2dbc6d4820302be0c5c18c8d9f05f236dc53e862f043e003411a415f9ad224546ba8161000e2dbc6e288231b9a149430e8da902be0be46db83ed14fa073431786ad074622bc40e89330e161d3c3aa8dc7102f1904331415f9aea3734292803b1b3e04fc15a8893102e211c0af4823922a35d40b08da9040618cc10f821d00920c041838d691b3e36dc0e6813f06320fb41588893102e22ac1cf40098cf6099a003c1610406001c6e68633001236dc183821c856b04fc158400982c2363c00482b51b3624546ba88231ad207344274897903e225a427c2031b8229ec149829120d9208e0b080071b9a18cc308c2030c210ad60b08da9001237041f68d8f000e373431981fd122a35d41018285056a35a4308c049043d0ad60e680a3073e09640b1c87d115500260038dcd1b1e07f448a8d7502c236a40048dc902c636dc15a8d9b0c2200ac02480511ad2371426581cd014618642528b6120ee032c6cf8837027e0c6c40b8893056118460038dcd0012372415a8d9b0cde18cc6c781fd122a35d40b08da90406088c1808d9f027e0c6c1588895103a22045b2825e856b001c6e680090c66363c0b08203043e3724101800f009201441338d691b8a132c34084a5130e372a0b1cdc90c6605841018307044601240288d691b8a132c2528b608013001c6e68161001236dc18387b707fa0ef2004c0071b9a363c48a81611b52002405681a7144a)) (q (ReplayFast.packedGroup 6 0x172c84948c383fa367a159c36320cd0ac61249062845707f4115420184020aca12cc201056108be0fe822e845b07f411641ff83fe096212fc1ff04bd096e0ff825a84c307fc1304413880a104a296c5170a59083e0fd820e842b07ec10a452b8a2e14aa293c5170a4d14be28b852e8f97175c3e541d58bb207523e6c5d70f991f262eb87c88fa3175c3e844dd8baa137226dc5d509b5135e2ea84d689b3175426c421383f6084a106c1fb0419050e4618142908b242442248d79212235a005c9390015212e49c884a905f24e441748a59272229247ec94b11f9231e4a588c690cb252c43248e19256238243dc92b10f523664a088d890f3250443c4903928224fa2cfc9510b3d23764a888dc9133254444c488992b2222245bc8b712c9240645b8912919f22dc467448f920e123a421c907108520ce4838832914f2484453484d9242213240ac949102921064a488408bdb24342f648ff921e17b247ec90b0bd9167e482859e8ab324042ac48d991fe1562422c9030ab1206e47e8558891f23642474143908a050a005c81b001546ee31b823183fa08c20afc62502bd435e2c385cd21ad46e60c281dc8f9f175c3e7502f8e6e40ba8a1c5cf228542862ee90a0a2f316448bc51818b1e460220bc03b082d41b6102906c84bb07fc12e4d8f840e363a5b9c20516e541ae319906a8d07081c34146c78bba1b1a475c5db11d5088e10182228443080c110442b881210aa218c40908611bde28f86f6829f14840a7421d8406087210fc203043d08f6102823c8473081411c4237840a08da11ac2050469150628d85408a8b146c2a2449b881a126a216c409085910be204842e89df176c277444988161122133c20704cd13c62ed84f089db176c27644f38bb613ca27ac5db09e91f9e2ee87e68fbf17743ef47e38bba1f8a6c0c0071b010b2610482c8a057082481551b7831206c20f0c5df03c1076e2ef81da83bb177c0ee47e18bba1f823f2c5dd0fc9448e1f09122a2831e048a050fd87ba43f2870c74321c137261028dc8843709a410d51b5830606a20f1c5df03c546ce21f8576a36310f42858484a35f124426641df8bbe077a8d6d1030eb946ae01f8094a353143423f51a78c4a1ca48d2c5fb0cc5450e28d8723228542863a390a0a34715d40d551698bb610f42bb50c185d60bcc7654955835606bc0b3910891ef177c86048f388d215da471c093030a411246fc6e511a745a446945298af6145c2e586930822238c29488f711e624244a0895511be1e8c0e384ae91c7172c0e281c30f4612bc4aa890911c5455e8ab8954a343193c37c877491a3234446e519f8c5219928cec1890359466e1138f2ca33342ac22d51978b0a1bf48899195a2161d7a8c9c0f901fa00a2889c5850b96444a8c8c48108fe189431f86628f431cd43f5877f0b960e7437f894f0f41463e0b7911a958b2b141fd50eb840643aa8c6c95707f5462e3c287830c15462628484c6a30f16a42dd87c2a30b250446951838c16426439d8772a303061404981a8a2ff07a4569517d8e8245ee38d8776a2f31d043bd51778e361dd28bac5210aed43762ef843d0a1643728b9c35122e31cdc3b045438b16150a840c5df07ce420206bc0d7005145be28b85288a7f14fc86b841f0d514036208900ca2db10dc22f488d9256223414f516b8dce24fc8b4c941124d43962c490e4a2cf1dec31f8576a2cb20048b1c73d0eed4586208845aa2b70c3c8ad83109043002c4838820a12b0f8c84a45438e4e150a8afc1bd092a16f2841c5dd210545761288d86a2b7013410f51598ae606a28a4d1491285455e48488f6a2ab374c6c282431b2523964ac88e4a2a71e1c1d9871b0f7d45463c383b3219545362eb8735229900261038008a29f0f3c89a514d8d661b943e790bf1245439628d90e48aa315442a78326a297145c2be815b0e06171429550d78a36435a844c51b211145263728929925624a28a3c5630aea1dda8a2c6550ec1425615c9094a287107c29f51418bba200439e87e09157146c2e787271155423e1f285dd211d439638c90e4a27f177c84750318bbe40c289ec1f3145544ee79484a31be9150e28d85cf0a8544de0c285df03b606bc0d580f9226d44e62e887c0a26f059488448919186224289ac227064d44ce14f913192be44be495888ca25b095c1c8512b8a36150a4a7c75d066f0cdc4a75129a15e22ea893d10b0eb9444e28b8155222544960b881690051448e2ef81910372078a890c5cf0f85447e24885bca23b059c01448f18b8623c219bc95112790cd619a8575066d23c63bf87350a2e15f437e88f0a1fb1d2487e511b831244662c581aaa1fb177440190fca22f169c2d4838ca22b145c889c6fd0a55420e1f19082a2231394085510f87c642ea886c093208923c629588f111ee2544484893d12b625543ac87c90d961e72885d043127944260468087005142a62ef90a8a20f145c2088526a20b1dfc85a489b92b2226a49ac9351135440e85f893a91f7256447d8558a2031d0c3a3860a9183230c46050ff92be23a649588e8a1fb1e043f050fb8e4e173c3df42b78afa172c28b86fd0f420714295414186420c9c0a082b6a1f3061487350f78bbe0f94818454382de150a87ac5810ca61d82863c5d707a6431a879c51f0b7943c63208664a1df02a401450ed8e821dda84bc3af212d) (q (ReplayFast.packedGroup 6 0x3646989823f04963642989cdab04823c5a988c5cf0ba222a275dcebb03a638aa6ffc62d0c621ef2590c6531641378e6ff902b1bc54c3e2e8869d0f814c360208098a61713bc3615309825204dc2775307801e007c0ba5305801a00640ba53038036007488052eb8c5e4bac10f53018c5e087a97fc9e114ea07c4510421d8c66087297ed27b0cc54bee40192f9875e100a97bca97254f4a9c51e52f583ce2b92979c01f02f14bc697892f31d8e0bac72e52f385d20b9c73852f19ef639b41798eb6a5df18bc10e52ed808e05e2975c013002a4402910c64724414ba602780288fc71f8c3f287470f114b9e082810300514b9602680510a814b8e2fe86030d854b862f886c2a5bf08f43a386470fcd4b762cc84d6a5b7167426b52d5813a4b5486c52d9a0661f0296bd0d9013a052496ac04f02e54b4e2d385a9071d4b462b9818f09de4b3e24c8028a59b16e40f150898b0e4222965c047009615028c9d2b523254b268c587c08ab323a42ac5193a326413e95a81e103be063c82752c7814e0422962c5b7098d4b0e1eb81b907194b060dc81dea57f0f3c5c352bd8ac615cc24152bb8a1a120295cc44501fe13ba95bc6010e5d4ad60da818b03b93a2e36483cf0d723a2a959c2d90645495e92b8412a13b06d484e52b18316439a19bc75d066e1e92957c5d10d461f02956c1b50b794aae2728510a553122c26c52a783e227da952c7f114ad4a8e3f88a02a38f07c44fe4c09831e471a294c5010a512eae60486b5175521164228760a32f1cdc8cb51958afa4654295527581e249d40ea524d8b821044926478b8f161f9a950cb691075474637f86fd178506560a28194928f17ec3974223809a18cc11148fb8ca62432428ca57161207ac501444d8a2e113447788f9208623ec414893d034211443af454b809e22a2296c5c10916466436b91d0889f1f3c8818760889b145c2a5852d089e0684428882911f6251c226444f889e115c47d893b0ebd4a7e2be858514a14a7623b84670aed4a6e31f863d0aed4a6628090aca52f462c93dc62524f54a56107886790ce0ea2949c10103b54a463f88bc8a51f1c0c2e09126a51b35743cd8d62a51710448b75157a2ae4242944c6ff235b1dfc8d687caa50f07ac5824683871a1a0c1c4427384e60022942c2650c152286450896282f721f4130417782f600440bb52838dfa1d72940c57b23a149fe35987cea4fb1acc372527b8c461ef28f1c3db075606e489182b90712478c1c6527989ca144a93bc3ab24ed244633d8910a4ef1d0493382b90ef20c44187804d0c52087a93ad1ef09b549ce0558266a35701848d55271881a16f2901c6ff24051136226875ea4df18ec3c4526d8c761894305526b8f121f7a934c7f11701499e2b1856107aa42ea8a8c1b922a14996402916291ff23fc4668412a4c71d2435f925ca4c30ae492fc78d071949761ee87890fc1496e3fb8b7ea4b3085492bc8cf10d9495635f86bd0c15494e316842e91b306dc08181da8b37194c2c087350bae122c21b86b109ae239c47488d912be166c3e45251889215da927c15b1d11493629391cf095d48ee293910b0eb123668c288d908be05f491d49458eb221164228944a4970604882873911b22572924c625206e491e2fd872aa48b18c42155243892a133a920c6ef0e5548fe0c38096a47b1e343f3523b80e206ba91cc43d09d948de0c481aea46b23dc48944ad8b3a12b2919c903230a419a918c093034d48be39d86f6a0cb1584832522d809610b2915c5b9099948a63188430a44f10dc81c522581fe00a2911c4310c5a1332910c0670479487e32c9172a43b47e43e1521b8f0e0ecc3e1521990021e0490bc73d0fbd485616286f6a2b3157c8ac52138e72470a908c6351151417e186905f0629483e2ba81aea41b06140d7520b887a1442904c47f081e45ba903c40f0df20272902c3e703b9480e1af875ca40316dc3e150ad88221704856916ea24f449c29551ff809610ba8fec5d702fe1ce442289610f9147ee26b90ff0f9147e62db84cea3ef1d241f387e6a3eb01c424151f387ca47c63c687e0a3df23a442e51eda31616f28f5c6b30f9947a6022803f0995479e249860a857b1d1415e86f6a3cb16743e451e38f22363a8f0c77f0e6a1f221c3c3870b79206e28b8485090210d4207881b2086149a8efc01f02e542ae2fd8728857711848558526831b063415d51dd8d02099a8b8c35322e1476e21e84eea3b3462c3df51d7892a13228eac0450859474e24985bc9257064c49551d1882245bc25391cf91c223d28ccc5c1082246648b751cd904e24b28e5c45b11a2129a8e4c14703b5471e0c58028a38b1cd48e1c77f0f9547060dc81daa37f1a4c37142bb8576053a8dec631085d453e8858526a29b124427647338d6a136a396c7330be61cb2860c615205142760c5814e9043208447f50938c4e10ba833c7590aa6116a831c7810fbd40e624584d69b3f0ae419a4965809e10ba4acc49109dd255635983cf0f9d25463bf90c692971d043bc406380ba018c2774949808201142a0494180c615da49fc0fb0051108e211809c927318ac31687730ae211f2495c18d0051236e25384d711ca236a490c70f2139244e2c589548a7f146c29f490f8cea1aa2486c7f12299242e150903892131ce48a748f18fe223c2483c2f1218108463108210920b) (ReplayFast.packedGroup 6 0x2e5a4e1c3f901d6345c4e1887e971b345c1378d370f32312c69e49c38f26176c2ee838b1a720a541478cc519ba086c1378ca71a6e1e6c3cc8d3b1a7a2024681876b049a34d2075c5db0bba03ac14b828b071633b413689c29713177c5c483c907a60f3c4e38ae6971317742ef8b8915ee0f044e38aea9713176c2ee83c701e22fb2075c3f90b5e16b42ee85df071e271c13680eb15be2b8c5c883c317312b7e4f58add078a2b6a4f5c3cb07a22e22075c5db054227bc56f83d1171a03ac4f54adf8bb617741c582a113de177c56f86b11385432e6ac8cc496871fbc5d849c78b5e16b486543f9938e2d0c632826904de312c1fc4c37986e09441258cae986f30dc1268c1ea51b010404b43f998ca21fc13785df0bba0fa415c856f0ada0cec946824d04964da41fc87ed17ed2d0e4e38c6504de312c56649c787fe2d0c9b0887f07aa271a946d28d19712c6e58d8c2ea6d3354c58b8c3ca68f018411c49c78542271c623d36919724d1c68949c784de09fc9b98c47188a326465289c719654dce67f8d0f19aa271c6264c47849a08fc1258d59199a330c6238cbd138f071c08a828f138d4da69469347159b2b3467f5347849a08fc1258d59158d4a3665287991961356611b82350c82018461b4d2d80c208d25a1c27904d216bc2d6879506020e4258dcc390f3230f258bc0610f2f190411c47958f2e34b469887951a492b3668687991a251e5e94687990f2e3562563ccc3199e1e6466549e58bb6177c58d8b4301e22b324efc5db0bba2c5c9bc8b1c939f2d343f58b4a90ff4da41d8887f0bb6177c150810b139e277c9b98c7493bf2b1c9a349cf8bb617741c585df021627944ed89cf13be2c5c0788c7ea6f3176c2ee8b170d6a2d1258bc6b30d622c5a9bbc1c71a512cb6089805700f52b065608acf079a2cb2560c3d3079e2b029bac5db0bbe0a840854ac78bb6177c07680e9158d0a36146828b18fd4dce0e38a74a6e3112c287536f9866323a9b4d36916694db60fa89d6a6d707bc0f489caa6d3177c9ac8ac8a6cf4a84061420190c6215410053558ade15749aa53658b5e16b42b685dd0ade177c1c6833b07d14d8e11c801d0c154d7e119833aa6b307a453a535180b22e9a9a6c0612693191c11c52958bb6177c096810a90ff0ec443f4d43851602941304c5f8fea1fec60c4c5980b208c2629c5dd0fe631463fc8c18989716b42ee85a1101e204438d87c29627044406f487fa6b23144165856b0ada17742b785df0aba2c4c62c8863103a21fc137826d18be314c6258c4726ae31843668c6707fe0fa4195830f101e1c6c4084c4b84da176c2ee8c4b187e323c1c58c60991f016c14a8ba6989709b42ed85dd0bbe02c4085810f054201541f4838b062e318431c823090ff0b2c9ac8c5910c621f458985db0bbe21fc62a8cdd26c234e412e935b18ed21fe165935918b2218c43e85db0bba15bc2ef855d18ca0fac15083ff0216312c1c58d6118fe31846768d2904fe21fc9a68d55199a4d4430d8799040a06bc0d5816526924a52625cc4b04ba320c61f827f0d9a31f2625cc4b19e609fc3668ce898cb17742ef934b07d12c4e2d785ad077e0e3415c85dd1626319464783d31659323e63285df158131962ee85df079e0f345674b138bba177c55fcb13157e0f4458e4c5983f60844106820f005e00e430a861f0c364d7c647827f18b2306c621936318c9323e61c8c8f1ab2350c9b1c53d26454d862ed85dd07154d7e6a7827f18b54d6e094810aa6b33144622935926b54d760cf807aa6b74d7413d934b26b54d7664c85db0bba177c150810b071631a4659828f268e276a5d3c639045d27be2ed85dd0bbe2b8c5d380eb13dd4d6e2d785ad0bba177c1f483b1071d275634d860a939327540f289c8a6b331441368c44a6af176c2ee86810c8e1b229a5c5af0b5a4d2a98cc72126314d2e15c8390a68f176c2ef8abf01d62c5a628d34f268e16b42b785a10aba31441ca81ab06164d2c6258c6504e2317c3e1879b169931462b7855d18a206aa9a3c56f0aba4d1c628935583564d3e9a6934f14e931461828c5126974d2c53a535395924d4651081eb13c14d2e9a5934d269f0794510534d8bbe2b229a5c2030ade177c2ae81af02ca2b249a4c1e7130a27840679108a68f095c1ca85af0b5a15bc2ae839105fe06ac13b8c43189a07149a2c19b14094d0e3238b72a68300d410649c39a5231842ef81d3022a071c1f789c30542297299fc5db0bbe02c4033810e8aaf16443bd432185c60b9c771431f8642155c18f533d8346065299dc037082641d40625339805e40a299bc06d00ce13ba99ac67b04de363a999c6750c8e13943615331806a40a2997c46f109139b69978e6d05da3ada997c2d705aa397a996c80722f51f2639a87f10f910cce2ba87df0fc2191c199823ca6571bc4164432d82960cb41644bf989f613f45fc53298cea1a92993c4ed09ea04bc28a530d80be068c98653258b12173c38c809ca38b1fac8e251ed8ba247b2991c4750c4e011421853198b2205bc86d93190a8949362bd924ca643051c0578028a63f019c96f52338b02194c919531d8b1602340b681a8a6371bac48a53198e8206243bc81ad262f01143138475085d4c5633d862f04e21aa259ec6550ca62cf2989c227079e3c42752c65506a2089c78b4d839b223b4475282451b05)))) (q (q (ReplayFast.packedGroup 6 0x341ea821f12162c445c68c4713862e1435c8b7884e703ac15282731a1a341c2d080eb0b5a16ac2b7855d0f2a279433d837d04ce0c34187800f19b218ac0d7910d02de1aa409c8431099127962ed85dd071616b42d087c112162c445c689c319021b3466549c396ba1fb45af490b9972333c689823f16211e562d080eb0b5a15b42b7855d12161f044e181ab035e0bfc1858c5b06761ddc3ca8bdd158e320c6678d131aa6091c4f24ac7975e2b1c1138ccb0dae331a563c5dd139e2d524e1c5a10b5a1f044e1934f159a2b1c3ca82450c66310c58d490b840e18bc33d890a9a1b0ffc683c37d26c909ce1be8cf504e60ffc9b24cf58bb6177c9ad427381d60df42b6855d04e61dec63d830d1986331609982a4998715bc2ae81af1986307c9a742738b4202ac13985ad0f8203ac13386030c0217c4103837d0ad615bc2ae915b0e524b2c10f8cc5061a04cc037912499b318ac33d826719b21a9a674c19f140d336600f90fb02e933161be830d1987011c82d4cc1815609ca658c209040e0e42657c6870c1532ae0f4897e856307f41584ca985720fa2653c133235532962fc82669943255c3e74c1f983e04cc6608ca1048230aa64acca5192a32bc11f8cc6992b091c1268c94994b33046848243194131f6024930098f718a43084c1f8266307c610c24b047e3082637c1e9161131ae0f98a1298d303ac2ef917f1501319e320823698c300d412c4c5b8c52310a629c839018d310e021821e986f30dc6218ca0988b21ac419807a988730ac1278d08987701fc61cc83310d5309e2fc86a8971317744074b43838e071462149c39572177c58381e514a922ce23d887290ff11ec04b428d806a028412cd367042908660f28a468403018411e413d8cde0982075c3b10ada15bc10c828d138631941be833b26ae03ac687826f1a1a1b346258d1281d708644e18c6504d204f410c89c318ca0a342b7856d06fa0cec9ab820704ca03ac43f830f196609bc658820104b219043658cae84b308e49b180610c4a30da100c5dd0e2a1c4440688b3197104f6146856f0ada08644e18c6506fa0cec103826504c60c5c43f82cb04160934125830d061e09bc136813d186e30e46138c1b0c82189430d803526c608543748200827b018402082390bfa19040148d4f18b633d409e861b006a096483f82149387271c146c21901d621fc16585af0b5a17742ef83e9138627bc1c7826f04da2d0c1f7828d07422e244578b69187632846868c4d0c3600d410a4c3b987631a494a933f183f307c1228c94987708fc126824b1ab231ac94a8c20968733fc652823f049a092c6ac8cc293df340c653823f049a092c86549c38b5e16b4134838e91672fd46298c149107191c11b421981d621fc16585db0bba4dd410c8c7505420e2c694888313de3362441c5db0bba0e2c6948cff04d209bc1368ca5110608fc661484f8752030c14bc83f1165086614b820526ea03ac43f82cb0bb616bc2d585dd05420e2c4278b431386343c659821704ee086405c8d5104a230ec0308235047202542fe802902ca06324e1c297059621fc075884f188a318210cc641047200742ed85dd071608142d685ab043209e43318687219a270c9b14c61a6ea0a5c5a182cb10fe03ac42782a118c209e46338c7d0d9631ea633c2cb10fe03ac9ba82970542213c5a18c6104f233141478ce50d9633a2630c5db193227bc40f4b43859621fc075884f0bb617741c582a10416207c61a8b430bb633544f7c28f13dd3116320934b046d30d661a8d0e909f176c2ee838b054209a4137826d109e343c6598c35849a092c6a88b171875213e1f588831962311461a884f0cda1b2c65786410d2a1b3c3068619195619942368ca8986b176c24e84a30a2232aa441c5db11063434626866d0c3600d410a886d10461a5424e84a30a22341a441c5db049a092c44180610472190462d8d4f006a19b430d821510da208c34a849d094614446a448838bb6306c61c80350cda186c10a886d10461a5424e84a30a2230d240fcc7118d209341258c7b162e307214bd37510fe176c2ee82a107160a5c40f8269171a33146388c6718d5207e165887f0bb617741c58297054203ac6308cc518e231bc338881f18d608fc61f827718d1207e1f580a304c2207c4414cc58bb627ba630c3eb18fe33346768b8d04ee09e46308d550cde230c44188b126ee0ea214bc297197a31fc666828719d932f665e8295051231ba65ecc6b051e32f214bc26904de2e346408c6b19960a5c66283ff0d9a333a640c29518e2319e11f8c68971b3334687823f196505ee338828902f52b7e0338234938716b42b683f985821bda146c5dd0bbe2e644e38ade81d703ac43f85db0bba177c1c583f913860a840858c7518fe0a34641879918fa09e41378c6918de0a246358c7116870934125934b1ab10a363c985dd07fe202463b8c71051a31bc134826f18d231f4126879b18f61dac64049c38bb617741c58793101e0aa44e18c831ac234c40948c67038e1acc2ed85dd15631ad455849c38fda17743fd8bf687f31e4c2ee83f9101e0aa44e185dd1685270e6418d310252319c0e38a8a87f30a842ed85dd0716177c0858c7f07f21ac45d843f98bb62e92075c5db07f203ac4e193611a722e3415089ef93de2e463588ba4971b0fe407585af0b5a2e341c74b439686) (ReplayFast.packedGroup 6 0x45c68b88a3706ba2882905c631240b012c454455d8aba16f28dfc5f30c021a928dad043222946ae07d9224a347098c1c751998c6608828bec735251145c61af8367164545ae3158728a2b7089c5105155888a13d28a8c7810f81453e2ed843d1451345e32c85c10822345a8a1c3d90d8d44a61ec8402a21f0f648f850ff8906482c24050fb8c5a152a865c43d093142e60308096a15b13c427a843d0a29429e315878ba6521e2c3524fc58bba1e34830838e9f0317c495b453f8b0e14fa7bcd02b265617cc30086a90f853bde4a481a89a6b1c0c69a4ed387f644a43cf4e358d6a4aa23e5c00d001e041a2cbd16b0ec112b64918925217e23743e58597095923f637f86930f3d1a46348868d11f9374e205851d0aed373e06780d5005136462c581672369345e2be8d169ab34dac5334d55857e053a6a8c55b0ad206a20a7c183029d353e2ad8569035535262b091a29a7b061c0374d3b8412081419d475b890a11fc31388a8810b4aa48e686e48107020c00080848a9f1d6c2a787629a731cd469bc6b10f9e43fc9544d358b8215f432984111a2f453c3b14d0f830e022c0d44d0d8e6a0f2c8534d078a16476a681c7490e860b2267fc5c1251533d60fb89ca99e7284c0f789be99db08149b14ce98af64a62672c57b215933762bd91989273188c49c4b598cf62d6210cc1e9043127ae1e989ea8d5b18943564cd985a64c6a4aac73912a933560c581da86430bac190495187c6498228cc7ed12a1123e2c29170828714640a14407880e123a640c5dd190131e61db8c7895af18c456b4ad58efe2b52667c63b20f10cce0358332999b017c99e4ccb80861342663c1912409330e1f09150842307ec10846f38de618042fd86c30dea1f9a111c30b044532f62c3914299671ac496d87cc99571cd43e54c9989e613c422292ce9453146c5144c958e92443a4a7c735129e424246dc48b11b532260dc85df0f0e17442de4c83830a06bc47b91089903147420585910e7a15da63fcfa11c0a12947cd4c79900e31de38d87bc98eb31d463b82e505de3b4a63bcfa11fe60ba476f4c759f8a3bf41708ff298e317f42fa866298cb256c8579090984b45546128251049e3b5262ac59124c931360d1857698974bc473d82cf1cc9311e36084f4987f16ec3e04c35875e30c61ea8402984b374c79e82411ded307e6c88ed0983b3074150898a983b25e40f3896c983707c44b64381870216f25c6c7870f812e162ee851d08162d763a48b5c97070f5c2014b798b1215025bbc5910a3a102c3a08b5d831215da5acc26f0d5126563058b59136226544d087f513761cf42ee89a10a3a102c5ae85910aee061458d4b5d92e207cc4bc4b1b995625e24cac60b16ba26545bb83ab16b226c43f48023003a100c85289bb0fda26d438d8b790eea0a843608dcf130a19944c8858d0d6645f4996899921d2089c4bf8107163638d25bcc71b0f7a1aa42e8915296ef182c5ac89b116ba26543f490a5075626ec3f689b50e36456c38d830f04f21ef25aec60b16b226c400a82cb04422d725afcb5f16ee3b5416a8fa296ef0b3c1668ee096bb1fa485289bb0fda26d41d7840313760b2c013801d07aa2644360823d13320b243598b5d16bf3b147bc82e11f012d764dd89910d821acc5ae82cd05aa3b525aecfa306363caa5acc7fd13421fc44dd87f7136a2d0e1ec92fa9637103420580e701e213d44d4449981f612642774677a6521a9433b87de95b3140c8df4ad78a7a10c256ac7ef21711e9631d867d0c151e7e3cf85970f492b362ed85df15a62dd40788b5a958f02c48ee4a078b0a1cdc0bf917106a624ec44d832493df2b4c51589e583ca2a02219c04b0c5a10ca139c475099103ae2d785ad04e603ac3cac3bf071d03ae3ca80eb13de27945038cc519ea320c638856f0aba30740d7819f158e176c2ee85df10a228c452786b926c231fa563ccf50bb6177409b8c7907161b5463f4a0781d615bc2ae8acd140e30fc6269295158e306a566c56f0aba31d467f9295185e2b1e0d7819f1455281e07581c7150127be2b7855d1a2e340c63b929519ea30c462a81af038e33a24f2c27307fe31924e3c3ff071d242e5d887f117591e561398c6901d62dac3ca83ff16b6039c2ed856d0bba15749b0890b051e32f466a8cf3138e1dec672875716ee1ae45c149c78c82270c11c8b11193201841258c24921733b41438ccd1216270c6598c351621270e3208629043e003411c490b9a1e35842ed856d0bbe15746a8877b0eae2ddc0788ad48f2b09cc66e80eb26c21e541478d388f2b4d8469c85db0bba2d643588b5e84e709cc075856f0aba1e544e181ab1216345c6818c891686066c503490b938e03ac48549c784e6271a4e1c273138e09cc07589c31622242c4f749c38b5e16b417f838c921717742ef8b6716b60f341e78ad88f2b09cc07585af0b5a02ac13389c7071a17e43ca82ff008e416c099823719851e5607580ab04ce17e413989c70f2a08dc9aa8c7b183e0a923cac0eb0156099c2fc85f1046e4d543088c9484e709cc3ca83ff189509ce13980eb0cf6099c00b823507aa0a8a3cac273043631a407585ad0b421f043ca8b6b16220f54623479584e6086c99f80eb0bb6177c5888b5d15ae2de4078881e84e703ac2ed85ad0bba177c2d08d0d1a0e09cc05893351b1e043c3e085f10d02)) (q (ReplayFast.packedGroup 6 0x1d662be86fd0b861d645f186530f3d1d662be86fd0b86024c2c78758856f4a0c3a788132786253c2ec881b056e2ee240dc15b11e24aea15bd283129e4f0c4a982b712b64f6a15bd043215e42545fb877f056d1d6640d864f0eb2069c49e815123691e7e3ac923b127a103c82190af279644540e2879e929f4a0c4a98bef0a921d3c920894f0e9e204c941866727a62cf47e0494fa786172c3a785492482204c941918f17c616045dc8b350dfe0e741ae894f2577420c5fb52418a1a42240b6816f21ae4aec9208625270d49062c585cd0a36422420c80932482059c23f856b152a02a424a938891fb419c49e90af11f91e861ae87a08a934f1c9418549148e4f0c5f38bef0b961bf42be86bb17c6024c2c793e1179a1cdc0d38151222a23bc82188e5127a2e5c3ac938d0c9e46c45f553e18dfa1aec9efcbe327bb062488653dba12a2fdc8e283d3172d254e9e392830432282a2a4d2830a924f0c5f38bb9073a1bfc47e89531206419c59a53d9a71a2e5a9ebcd910051152694193c30432463c9e98b35179a1cdc2a49373a7ae24ea2a4d3c3043205bc9418be7231e4f4c59a8bcd1aaa1954349899d1342162c2e581b30e9e204c2ec921f22e6153c5f185490df2024c68790d90a8a41948ac85a7083e1084014937317ee1dfc882895b0b3e122c5f5850b09314dce33b9373203d4f5e44d8b97226b06041e69134a7ab18b4315809ca7a72f341a88b34a7a313f49e7c437239b03c435a91cca79b011c0ba53cb8d12132c9e4c0d916d54f1e0f293c2a78b16141a9873710894f0e9418a9e92b314244ac53c1830207528bec35d22f94e7640c84ce8e6710dc39953898a1a10642644dc580d237129aac80908054a2e280928a8d1b195468b9355086e4e3c37d868ca60301740145283a712171e9e0939d12b6410c0f681e90b8e2834941816f26014a0e9ce895d113a240c39a8a7506c64a0c54b818112122a2a941d18f213e2acc2bc9282a6ab16049aa53c1a7664f040f48a9715761cdc1a683c303024f0c0f493c7155206041e1834d0e6e171c0b7908914ea2a9c90f93c512754f1e0c083c3069a1cdc0f493c727872acc2be86fd0eba24ec44d93c314e94f1e0c083c3069a1cdc0f481d11ab2171c1f5874f02de29d43c693c3113e226c494893b243e2a9c049906510261f7c34986550d5e1b829e2c89b27870c9c1138a8aa43f160490f53c18b8e4ecc0f4909515754efe01782129aab06ec6aa5223a44613229dec16b034d4eee2848498a60305449808ab2a773124428484cca76f185410a53ad8ae606ba972c62104294b2e1e383c31505489e0338106923f104448f8d0c929310844a492cb25ca014a686c4f9244d171e68685c6a603170c9804d0d9a1a4e228bec6590a9d34369d983591a1a1bfc0f493ad273a45f44ae89030a9e193c9b585810afa2acc5548aa72577106404992baa75b07a49d68abaa2fb0d641e5917ca75b171c0f48ab9275a0e6437f835903d22a5c1e18ac520ce4d629dac4b10b794eb60f4874f0f8e4eb29d9c1ed03d22832920c5b70b4e435c20c92410c56131a8e6c6e5239a136a9d8c5dd0e92062491e84e189c215da686cd0d0b8f07a454844a78b8e1e8c2ce84a69a1b4e242e386ff073234349d881e915754ec69c4874f03d24e8c54b83c307321bfc1ac86931da54e8e1f593a287470e8c2bb47638ca6160448187630aa643d235dc5010d754ebe0f68a0ca75b0fac55d93a39026420a9c4c1e9157128ce1a6835906ca28ca833c35d273d2cbe32a8653165d247e9c493a28d771704208865320cd1a461cc88fc8d1b1a34348891f0d754e8e2be85c10a4d3f167e285bca3a34e8c8e88bc6a7571d2c8d953a986c60d3459453a78e920f8c91e50678b02419a9d2c43d0a161d6a9d1c2cb23a21c0c60853a18e4a1c54305523b8afa48ea8b0c50122c1419e29388f52086235449e9066a73f19542a74fc58f1a3f141c7849b8d0a126a9cec3cb23894e6e8c2845aa7333f5c2528e10891f194c2474a9588162a525d9c35f06a62eca945c5c10ca64a2c66e90430aa624f487a538ba3164e2a903c83910591d8e48191850ec6481c22d53978e921f7a3aec737069a1d72330c6230cc14e561e583c317bd21be158805910dd32a61c88ca9071d4e4e3a387e6a7231c8c34f87c2a077142c81d538f8ca61404372538d89f603c471a51ef89f603c40ea91ef1c694e2e3e087bf0e2640ca9c4c8e911e94e1e304872aa70b01248cc52478bde491a736cfa505da3b5a303ce6d1d963dd416d8e748beb17d4303872aa70708f4221864709e94a662f792989ba717f4303874d1ba5311e2fe840b0c06103462353818bee17fc331537f86a22ed2893c57d224d4df60539378a6f72f7c1e68bb0a6f30174083521180a24842806c65320194dde6ff842aa5fb428497e5375844e281a227c6b30caa113a9b9d0a10cc54da62f885f90cc54d960268220a6c711ec333535b814e041a9abc74b0e8a40ca9aac5010b2d4d3e376872b0bde1d329a5c235046e01ac84345959f52074c7204441888228a2257c3d307a22e3a17cc20905860be2255c4ab0b2a12ba99ec80322a12c8632a8b20a12711b4849531b82920e32980c57d22294b3e13792d2a56f18b433c86a4a53317e435252958f36407a944c5f10c021caa930c05d0129489631982770c21) (q (ReplayFast.packedGroup 6 0x6d466a444d8b061132296c4fd0a59492e0c592d08baf175c92542bb8af60aea92ec74924b942de3ac90b6a6e716249b9538f8de21cc29b9c8070e3243b29acc38f067a191c842488d911a2172981c65d087e11f2941c6330e6149c600a860aa46319743bd42f98f3a0b943d142c5858a0be290fc5210a3e0b22904c44309dd48061a78908a2ab12448aa4b33962a03c459951cd900e454a86dc58921b546463a0830f0eea1ddc31485630b1a43c419d4bb3976628d41a38a3aa197142c865511f87a6471288ac4950171442e28e9270a1e70d8c9cf50ef8c8a1b0a84fc2c3029d40362848dc7892213c265ec6a30f8524fe26584cd0a7a4802489c5db223d23c62128540908b3f9c3cd90188f6715c4037468d8922141c91c42b78c164144879418d8e920f743f240a98e9e0adc478935901521a34225818d108a01c44d0899d17722cd432c835d279224fc0d18a9f197a174448984950cce3f0470381c71f3e1ecc09c84cc927f2cd41ae8659153e24fc65ecbef15971c0c8a5910b0a9d24fe59a8659133a268422585d10e9e162c86d85410df21c4c391840f127e10d421b8beb0a12453492a88110cce487a49fc5810a9e2b2c22e484591e206345dc893f17de1c0c59a884520cd24fe9ac81a702da23c4054899d1342364484f8cbd17d61424248813b257224fa65ec8f10d1a194c65e485b9b8e3bbc1208f34831b06344788bcd166a1a3439b858111e24dca0c6c2b726b202a42a1868d08961744478900d133a04cc09c808d244610342dc849510b644240d2818ca01b4d6415b868d015223c4329900d09ee14245f5868d086e23c432991cca01b069c0b585430896174484f900d2445427e06c82a2a01b12445f58cbd89fa4f3c5cb4845927a410c8a58a9e8d1b02a49d8850d26b2163c049868d11e2176491b9283179a2fbc0c085c5197a054459a857d0a2e1cdc32a8844997b48c49ac484586a22e14422893d086a410c904485ba46e427c046808702ca00a424a80d124451a369ac80a90e9e162c9d880930a1a435c20c9190815323c40548be68b3748dc84f807102a233a2054c0a90b3623c43468bb917de1aee38186ba8ec715a40c390ee8b3723c45f380a90b360adc4789359197a162c2e78a9f179a06cc28083470ec6216c4938b970e6e160432987611276226c0c083cd03aa0c9c14a938e8b3723c45f382b726b202a4478900d08961d3c33381890b16173c28d89a1133a2cd45fb88110cb214042cd8d5317d644543c387bf0f822dac389935720664a3e2218576a22b0ed45b5500d856e173c9ac81890b1602a4225931d11e232f428d85dd0e922cd42bb835d0a021d8c47393d917d611262228448997b150c5dc40a991e202a45fb868d17721d3c0e88cbd179a0d1c1e89114997b4d6447893de8883013c23f40a98d1a23c45f38be317722a7c8068bcd0e6e0d1c0548bef0afa056c94740a991e20adc9ac8be7153e40345e681b30126173c6c88cbd167a02a40c085dd172e0f348f78beb01fe341c0c38441092e4c0a054c5cf0a3606044ce89a10f021774054850b27a547368e68b96a45b11b409d500da7ba4d62346d3cb11e22f9c9ac82b70a862fbc54f868d0ca61d3c408844b0cce4034216922d02d6487e71281c31d291a364789359056e150c5f793cb17ce4f6c59a86530e6e060428b899f13361f1c2c085d9243e0d4449d8943108a226c4948439226a1a329edd09517994f2e47893b127962cd29e9cbeb172e0f348f753cb91e24d64049858f246e2f3439b82b70a862fbc2be937386a24dcc5c253c7a3de2e5a9e1c18302ca06a29d8c8f117c54e260aa852aa70f004c0128172a6b3086494152bb89224ae2945c62d11514a0e4788a9e963f2c7c50d835d14692c7e1af8367163d49060a4920f809a05e28dad0a10cc240dc3dd517da14240da56bc04f15ad3de60a48f789a6b157c2774d178ac2483a50ac5210b79253e2a091bd21b123c69ac81e911e2253c32c858106c62aec39a83cb0ec224ec85f87cf12a71acc54548f183d223c415b8363129e19642c091b512a60d8c5488d1708961d3c33387810cb20f8c3a487e70d5e490450a8aa905460ed406c86a30f861be48be894312521e7c27b84fd099a12445574a1587c6112c24e85011a6a3fec50a8ab2a4830f1c54551b591e2253c1b1909525960adc32c91b492a72a5c39b8952a36b150c559844b0e9e199c7d48fc10fb20a8c5458fbd0d6a2abc8da8aa92477174406c86a3277146d62c0850125163ed40a88139034d345e2e785d115662aa43818d16a31f0d641b18365142d44561f488111f6102a60148937015216f4059813a9aab05946aa494f83d223c44a782b7222a2a449ee8a97069a0f0c39b8a751516089c89a889f113621ec45c893b07f6419c32a82ef04a544569ee8a970a862acc2be9359069a1cdc5459135113624ec5c2c65522e52cf62c7816d129111260c4874907c6287491e85dd0f0e146c2e7858b170a15dc49b86450892139c2de4a1d8412081419f4a158b16146c1f193b10a1d254e8b9893b113644d4545494f83d22a9a478c1ed11e12516389921491e30864506481b942a03c450e479f8caa1b923acc209040e0e222a4c72722410ade9418bf5250617642a4894f0a2e1bf42be895327860adc5e681810e6e1d64284850d17d62f8c21b86531289) (ReplayFast.packedGroup 6 0x12c25b54bf8b1602728ffc44b097a47fa06ec0a701b952f62ee8810a977011492954b996de1512a5bc7fd015152d60f88a36a967331c2dd91f6a96330242bb54458e920cf2476c59d2889224644888eca95f22742a851ad8dfa1cd48d642bd8f060af2a56c5d10d4650eaa55c5cf0a36439438c93250f76013c4499252a95316348b154a78e7a47c21c3c385070d4e262e29388a94b1cf48f954a38e42436aa50c01701bd527e2e785bca7cb40cc9f2549d8b2244daa4dc73f0e7640caa4cc389071e06ec9955497a5361992a4ac58d22d1524e0c190c8a43b1744351921ca9231634242548f89ca0e2a9b2c63326c952362bb8469035d0cd610482050669522e3f68b4ca797184c9e5548983721e341f2838e800b00140019487823e4d725b2c11f16c9179e40e887d021a179c46154858ad6157c2b98565253611a43324f6b9ebe3c9c1438e489e6f3dac1438f369d475214751824910b55216105824f10b54e4e11b88832725520e1f291408d4b188c35254819fee3d941448f2c8e071c0c89345c78f26171a37ad21f20561bd42de547f8d6a0a7a0b2c18302ca4322a3ec51121ae144a7c9c2cf1f2551ee0c4833d035e06aca3cc061251951de0c281daa8eb02cc084547388ae4cea5aec5dd16b951c60c38940a8df028408a82598c3609629dfc61f277d43be2bb904921dd1d8e0c1876296031acc35a8b00a17b0f8485e546d8c7a4a6c82c84310b12199a838c6650cc61d04838502da8da40b47ef86cb1fc151b67f18feb0db23fc2a35c12903b551a62c485cf287d51761eb8ae128ba2d6aa33cfa71dca08fc79651c9830a06bc641812d23915176150945ca8cb07c44f6545da8ba27b294ac1b703b5408e94a90228ea751943ab87531fd951967fc87551fdd518e12582451d3d518631d867513294bf6792823f1db549663f68bae9cf700f492c84129cdb1e0497e49079cf6241c736545f85de3ada16cc2d91ef53dd67ba82d305d23ae27bacecb05ba3dd2a2ec1e71515516e1ea902a8123069c8618d492192155c9f781830c4a4cac9f686068117022c04891a3805224dc8d1545987ba1d248f854578bba0f743a485770b661f8215dc41105755156305866320a21c44160922e999709d466554538c364cc2a28c7410671513e1d58402a89b201c8bb544ba18646dc0208178a89317bc32087310ef144d61a19134a4eb10dc93a5403a80607828cdd34b233510061fe84011f6147ae3bf91eaa88f42042dd8cc6a88b154c26e53d9a3a6182a990d32127b142ee3a090baa88701b411c544187320d041fd543f8f7e1dd43bb863d231550f60c3808b208950ee3c383b50f8150e638f94378c461dd247fc0d301b600a2202c40511fd24c649888c2a86b1cf43f24caf8fb20e2a30ec51d0a3e16c42d98cae882b187420a543397ee1fb45fa54318c4e10c26a1c66f1a8550be24f845508252096236842a8e1713145ac44158a4a1054412870aa81b4a7433352058c4e48129b7d40d0ffa1fc45fb536d8cde097a7c1c23b047a01ac2bb4ee3a6de084a738d1c107d1171e3fc85c69ab335649b58a9f03ce27e26accd5926da2bca6accd5914b90bc600b800f012d0b5e16b8f83285e0bbc16a8e7085af50c416b8ee305be3ae216bc2d705e23b1aa18ce5d1cc20b64732542f9f0639bc16e8e869f070bcc17682db1f0550b600b800f012950ae099803f20b550a630f82f30072084aa03c031280e01faa13c0a504ba03dc4218884a84b18541095423847e084aa10c5bb03c5507e1ef92faa3af071c1fd4b3d830e03f40ed4a958126163c2e684192112143459e847f02ce2a5406891d6a47f06ac91f81a69a6f13ec69b541d937e07d4523541b93e607d45dc4e739ce60b9c16d8f7c9ce739f41678e7282bb04fc0ae50ffa82a43fc28a4cf399e6291aa0ccdbf08ae3f72a0bc303205550562c68514a82718943b3872aa823125c27a540f8032007c084540d97e61fd460b540583025012a05c00d003205e46874d3989f634e2a04d29920f1136635884d8a80f30e410848fd8fee0e7437f88fca80b06cc8f75321a6420772a01c591264306bc0d5805d00824c82a00c04327ff18a411053fd844e2c8a9fdc5210a3605e277bc58b02da3bda9b2c30b26c94fe602b802d022601fa9fbc6130562231e20988c710e14fd60078108a63f0f940dc8fc58f1a17747e252df83721e3486f8ac7071d44ae96f931f031e078a7d2c58b225525262c389489ef73e947638f8305c23dea7d2d3f51dc60b3c7d253f5859a0b5476b5271840649c411044d991ca42fc26c53f387b6100a9f8c227053d4fbe2c88776a7db010c11053eb8066073406153e98142031a72fce5f05be3b5a9f3d08724a128ce1f58a33176d4f961dd8c769d333a647e582e71e054f8e0a38172a7c3146c28f8730a7bf0f2493f53db830a47028f2c73706a244d226dc7490fcd136626d84d90aa647929ecc18503c13cc61e782271e614f4e3c687dea79f00b430784a52797115c2094e7b9cea39ec1778e5ea7930a948868664a763173c38c9096a26f44dc0da8c828d0b1a1413352d186721d2c95bd347035d064e0c983389a7706243a08d3a8e3b197c32e878888471c742c484229c6b13ec71a4cf583e633d249cc58d1271427e0dd909ea42b1d1490a44b5896a4ada67fc57b19fd343e2c78d0e99ab))))) (q (q (q (ReplayFast.packedGroup 6 0xc8417082e51cc9178e2f1825ea88b12948cb41618ce20a249a8816104c10e061c18380a85f00b4a13c12100fd5076408880f0ed61f0aa09c14902e94fde67a8a4713f207c454f4cf599ea5074506525f8372497a9efd2552431219e4338214882b029c09584e500ce042201dc03b08294ec6147942684b300d412c53af806a51ba9c4c03127ed14b621b852ca32f00f48cb4b2d805a2cb29bec18928894b4e1f594b6a5231864a1749118fea4f7a138c27112214a0612594e0a4c719d48695257824e4df290ac57f271147863f591e0a4071bb4a094c7d900e4ec23a2c78f0e89311e62381a098f709dc63d4281850231f224dc0b709351a1605b868488471734211493f8b9e24fa042c4fb010914b62bd852ca3eb498c0c6518f8b0a480a3cfc7fd0f3d1a463fb86909a731fc469c50f38b824a024a2c7fd21e51d163a28944963f463c58f51eb8e7e19042ab51ad8f1e4852462c66f014623148d2c87d04bd465e31092570421444e88992a128a5444e01a84a3022e031a745c37b2091374e76882491d3931ae9488bc4983b28040f88ab8983727cc4dad4b5152123c62e688f09353177c2de856903b92696103800f004602c482749998c364ce24c2c19b06d108664c28219275e2a7a4c2ca6718d62bca414c5f323491b261eb810125811a0e3fd83c923d517d62528fdc8af3164490641a18af2068460e89a08af306840f48978889b02a46ac41a18af225c44bc86830af225c44bc897f0342442c4d68155002a009c0ba89a90c0617f41eb941f137642a44cc8e8b132106864bc857912e225fc36489a90baa26d42fa89ad02aa1bf488988f9105207cc4d085850812102c85490e71332158c0be873706a6465c22681a10c9e47d44d245f592f215e44b885f50d0707cc4d045f58d9215e44b8897912fe1d3c2fa8c1a8af31a0c4bf90f9030a177c364874f1352103428e89a113761cd43f990a9227e26646e98991077e0d342bc858b0b1e53c435c89ad134a257c8d688e9136a34344c24683a11e25fa2fac1b921ce158c1eb84090c06008c88585f5075653ec34192d30a811a0e1d5830305421a0aa7dc3ab0812180c011809d25a74b4c15082668beb102400a802702e617d42a2510b8b9e442aa78c6b907921f3a859d0b321bd4b8e8f990b38aea43da72fc39b21652c6e35887f50f9d269e2e18b1a8d93269c4d086c91cbd2c6e1cc94f0934f1b2458d49859912269a364c9b11352180c2fe801d25c626840dc83d7214a43144dd899913221b2411e86b91e622612971c9a925c61f1c30185fd003a42a44cc89910d9208f435c94fb13094b8e4dd92e3136153ee1a482271e3553e607393daa08f024c8234cb3878a32ca8b6c65722d92de62e68b78a5c71cf497190dea9ef1fc45a754f583ea27f2a10c58f16b94f160bf93c4a5e30f9c84081912841397e60e897e9897312c97882d305ba397aa2fcf7b29e6517c7ba54f39ef60b947ba54f18e0a42caa77c34907f54f9e0c28c80a2171e1c8854ed78e423b5a885c5df0372442a76bc58b27cd312e9788c4b05a20b6c76b54ed87ba100aa75c5b30b5a15daa74c5a10b464a6a61fc5a9187d2fb63c394e897332fb435a8b9898a3314460b5297a52e1f02a74d1170f8131466288bf6a9cf173c04e54e58e821d2440844d18632434a182c04d060a1342a70c2e9277d020e0928459010553361348c42a7eb05e400693f4a23305bc88c52dfa5be39d40cf8d72a5bf066c0cc8da2a1d32d6c4c490f916220c5c11383d7299a538478883d7079e2e0495a8317258204040dc90e921be1e3496f8ac707260eac37982c8a5bf43a496f54e1869e28aaa6fc10121ba16e40ef4ded9bda071c76e54c582020e2aa28c5d112254be61eb92f8a5b71c643df51b58f0246d23e4c43709fa1ac496d87c8857b1c5415e53e782de1512161d44b058651429e4c04f21254ab60b794a2986730cc99c52698ac21f7a451c8a327cd496e29092ac93cb1d042bb4091a98a279492d87e929be49a42c880910e3631e49969177228e50e439f93c881232d8ca6f94c513ca496c93494e116ce2e043f483af08062d6c3598b1129960d0c04894e516be220ca6b54e5a8b6505c39d93eea9c7537456954e1a98a1fa461a94dfa4b62e043fa8b6a9e133c7474e82dd1e1153760f389e6a9a3170ca6854178de2505aa6dc5a70d0d536687c8ad2a9af089c1a193131d3a3c241fe82d51e1d0c1e0c492b6843b0c1c10e40ed844e0f3c35c80ed053d531e91b8236a40305fc90049e593ca53165bf925b0fda2e024f2c9e5298a2daa9c3c5cf0a364c9438c90e50eea422c2048627009e4e1c2b6873f0e764f8c305918b298d27961d787e9080628ac1eb89e4a7e70edc9f954c9825a279aa61c6db1f414ba6049910d287a069c0c192e8a7370d0c588475191ce1d449cd53cb80624f2a92dd25b16fe2d0c5b594c314562a04847917ea987496c5bf8b432985496e3c994c924b5535639e858d0e3a1deaa68c57b0a5553263c994c929a1534ea318d8aa9a342945b554358a1a1332937c73d286a49bc3f054cf846e220c3a39062a99b08dc56f82350bfa00348274ce580f2055467254cba5de08743de485390a606824f2c9e515a553263fd8b7ea4b7496c5be5269a4d22df2a61d4c316d5531e18c87baa98b28aca61c1f31501530625e9092896f) (ReplayFast.packedGroup 6 0x16d42d98794810302041d5808302be011c13d851b0a4205d415385690ab604cc0d7415f8106000465d85b50ad232146a7819b194e308c125815f03f651ac10c41fb800232ec0418d4f190a066c6538c230496057c13d82a682bf16d42b483fd03ba4d4c2d8856502524c24636881b1421020e040802b0ad2156c624803502be308c12581fb19c650944358833041e32140d6819d18922cb46368c850386047c04182251379083e6718c230ace15a42ad830919de1de43aa820f18da06bc08f819f01062704112c13119c107ee0af8c230496312401a80810056000465d8dc918da015c05081fb041f067c59641fb83f620ac416886504264efc2f28cef102a0bf41848cd1027e32120afc001197601840af80011976020403082050b6a16c428e8521041e0c240208029044a372405c422599de159c2ad8ce30ef21d545a5420f989232146a781c32689047622b8b3e81030204642819b0102353c0008cbb023a308c030802b142e057e126879719c504760408c85005615a42ad8071049606740d68a168103146c0bb85690ab614840bc8041035d00ae16582e105ce0ba41678cd7190a33bc668802b19c6093408e8c490a4228941168cdf0102308a08ec04727f502060408ce70056338c22b944481031edca37402b8a3e18940af93e119e20ed40484001800200ac17082cf19ae0dcc668402b847e146c015886b10660204310861b0c3e185466f8ce719de338c21993231892308c01a8059023e01fc03d844b033a2b5c6424081805621ac41988691162229c000823f0416147c29085690ab6083c66f803d044a312411583170636334410482c906e6335c08e80a7184601640d783f3033e02041b884570e9e338c28d852107421e4c9e6905e823b089462482fb02660474181c23f13c1047617d823f0056083c66f803d18da3b8c675800104560c6c668851f062e14841b98cd70592082443488a70b6a159c2b4855b0222076c1f9811d19c20c0c671831d19e21dec3ab928706e10c761ff87d91ce10c0e28e85670ab618ec23d8d9b26c619943bb85f121990bee015820f19be00f4636805b10d620cc6118119047e4d72115c225189200ac1078cdf007a21ac4198001047e08ac66b82fb184601641fe827b054e044409b807f08aa338217dc3fd04f604cc155422b844a31240158869114e08fc28d852107e60bec1b48c85032e4f32112c0010056218c42a820f19be00f41128869109a08ac45883f3073d0bee1f98984845b146c2908041060605e2115ccd7045633bc1b98cd1045a32140cd81c302b908b6020830927f508ae66b837319b23342112c02b041e337c01e886b106608fc17d8c22841f21b4480886b106608fc105851b0a42083c6248035045a089418e8c2300b2047c622807b0456321218ec51f0a364c8c6718637063a3384118844b0cb61b7436c874f0eaa33c46738cef0f5a45aa118c5b10a36168c118431d99ae16cc28d85a308de10b491484bb19de339c14187c30f362dfa112c86b1066083c624822d0002146c112831d18464c8c23791d519c610c425d85ef0be2339c36b8cf10d962254675431d806a08fc17dc059290d08b6022804f1846321402c811f188908961078c49006a08fc6708225008a013c6118c8500b20484622422599c23124436890110d620cc2d8851b0b4608946718637045a112c118d223085908b632d86dd0db21b4c3aa8cf119ce33ac67787af0c5609f44c342258a364c8ca188c2308960164a13420f90da24044358833047e146c025822519c2083c67193232862308c225802f00b2067c04042258096146ca6084bd19c6482c216863719de112c3aa865a841f146c21986d919cd00ae11f820f047e146c1184001847e089428d85670ad20cf4116800110e2219401582318c42186c66f8ce708664d04624402b800221d4453887110ca159c2b48225067a08b466d831d047e146c2909423005600e464283f106d208ae0cb81748003159c2b48225067a08b466d831d047e146c115885510c600048dd823119c61784a11803d005e337c9918c22800308fc28d800100b2508ca128c230c420a4e671932319bd08b616582cf243e3342115d30119ae336c1498ceb063a159c2b48225067a08fc2da85b30b62168c115822d18b20a446118c6d025a26a492b911107e23124670812313e20eac4fa422ba602335c2f4822b122a3342115c63719c6178466d829319d60c742b38569044a0cf411f851f0a42082416482fb05fa0eac1d983b1190a33bc931942919ce21ac466841704560a4463682a7022204b46228c22882f146c02d805918da308c99180a719be31242528416a60316d42d98395071d029e01f851d0a42029c980455d8ab61572622c241005e0b9c0ce8c45284552de2e684cca96b13546478877108603da7c9c2e91f25149e2bd85269a7f129469f546f8c564f82883c361164940462f785f10d8140162518d408fd71d3c3f54c51803a008c08347eb98a2388c3f58bf49ef70c841b98c4a9eeb15ec8834e1d8ae21f742764907920e387480284a3202113a62ed856509d216f2732c5b109d9388e7118c509c4f3ee47f382e52039388e3f987ef1829241e48390190942389a483c49f094a388a190c9071cca0c8473082e91d0d0b6616c8f751ef5517e0c4833a85b30b64a2f4dcb8d8242146e54e65920e)) (q (ReplayFast.packedGroup 6 0x17a45094795a1d22d9a383c1e50bd3079c4df45e583e2275a2e3c0d90999151e76c82d11d910a9e1538d8a8a3b062c96a443382b6054c5224417801e477a20ac93523c90fd60f589ca82af055c54e439f873e43b21f8c6270c4a02721d4c1e915c90e7e312877a86e307a458243698b8e299a153c2a71e4d0ce688481a8863b0fac10c430990320272182c04d27fd0bf6143828f1e550bee0f48b06854f093c74f4293a31a484a115c177249d04fe09f8d3f1a95088e3138824843b32346ab85251a81084e2d8851b0b4648441b5846d0999082e28f851d24d907f61d88b6a833735a409e413f8942401208ec61f0429029e2a380c6801715a42ad81ae8003000464b80a704f2339c13a8cd704ee31240058c230b66168c669811d19de1f0c3cd813f023e278c15083f3167104fe0008c97014e09d466b827919ce0474677879b19a60b940058c2304ee312401682030b62159c2b4855b048a094465d8ce31b9219043148c6d0c3a044c05090f10cc61ddc6338239001a088409f8cdb06720fb417f884f039a321209fcd9b0fb2341c1c5411d99a6002c6118001192e029c13b8c49005a09d466b85690ab64d9464281ad05c607340ce8a09140a0c04122825119a232ec671815d1b922134636883d0226082a053c00b1846000464b85690ab604741118c85043a489466b8c49039a334c0d6819d014e281208ec00b19de04fc0008c97009a33bc61185650ace156c5b7821f19be334c3148ce30ef2120c3aa8251023904fe669800b190a15a42ad81ad0016308c0ce8001192e146c5b78cdf0a4a287c053c24504a232ec4e18ce28017002c02e8001192e010c09680951a9e000464b80430016017409680970406029c6248cd30b66168c9b28cef027e09d413c8cd70f86339c172879b07e6071c9fd86170752273417f88af024633444998ce10dd611ec0cd8706827f000464b800b26ca33bc10180a71892334c2d885670b46156c6218c5b16de0c143178ce30ef2337c2678cd719ce1d5425281c71555002e6698001192e16cc2b385a30ab6002c9b28cef027e310c62d83050bde18bc671877919ae1f0c67387550f362d441239347197504fe0008c9700164d946778cd30086080c2da85b30b62147428d85210b4609dc13a82790172335c3e18ce700520b943cd8061042632ec6738c4919a6000464b85b10ace15a42d18cdf099e12945df82ff0676334418d8bd4801731b46698001192e010c10185b50b62147428d85210ace15a4642822b04ee09d413c8c490172335c67380a100660734014805500c232ec0fe829323320c0419d8cd1063604fc53789750016091c41d8ce301964c8c2528cde8527339c66b85b30a36168c67787c30f3629e455a82470a4a0a4a115cc8519a6000464b80430a36159c2ad8c4318b62dbc3198ce319be33bc3bc85250eaa2d241238cbb1a9e0202109d21106d611bc266420f808a4a2a105c0a127d5057e225809a810704c493c40018002334a040c51d0a42081403080290b6a16c46538095025a02e2015c7eb1c462fca002c4572711000601580011976081428f851d010633ac323934d184600bc125820b07d6001433a860b0c1a188c315821319c633bc4348755114e067c1b8400584160fac0008cbb010633ac9a68c23049600bc015820d10d2229c002815f18cd001604080011976020c675934d184600bc125820b19ae00ac106886b107e20cc00288691162339c1f5820f19c608ac66f82a71b9a33ba002ccd7189200145b242a78a36156c905804b097a42c4914422b800232ec0418ceb269a308c017802b0496083443588cd19ce115c9e792911892338420a8c6d00ae0464a03420b8102335c1f980011976020c675934d1846191c102851f0a3a15942b3855b041619d430586230c5618b46718cef0ef2337c241875508ae2f92105c5650b62083c105808116d60a0c98482a8841f000465d808319d64d34611824b0c8e020466b85b30b46083c67883f5044a339c3e08799167215942b4855b1106515c1c542258cea1b0a107c08319d602042da85b307161f641c7415f862e057a0cdc75519c5020e0008cbb0336020c6e48ce303f61b4c67040838336020c357808119ae000465d85b10aca31b427a822519c619049a38c230496083a112c5650b621abc27a8c6d0336020c0408cd7049a083e1f98b328337066c04085b50b66271a0cdc0830d5e000465d85b10aca15a42ad819b1b922c5c63684f5184606bc125819f1035066e0cd8cf081071abc0008cbb0b62159410784f51b92338c1128001197615942d886af041e13d46e48ce3049a13b404181310b6a16cc2b38adf05520ffc86287e7159d083e04182fb1846092c1158083054e1abc2d985670fce0ffc041808119ae0fcc10742fb81060a9c357808119ae000465d85b30ace4d1c696864119c6093411587e723ee0ffc1f98ac2854f1abc0008cbb0b66159c2ad8cf10fbe0a9c9a3864119c61dec126875716a50a9e35785b30ace1f7c611824b04572d1435a8b1c844b1b44678420f9732083ca448adc841f1ad4a448aee82bf067c1b4408381061abc2d8856502be13d427681fb82620aa20afc0830d661ac40408cd707e62e52041c6af000232ec2d885650106336c1ff8cf102be13d46e4819b8da2338a0afc08319b60f5c0418cdb0f8e2c04a2e40838102) (q (ReplayFast.packedGroup 6 0x258c09488c123ae38a26cfc2270aa22e1269ccd3921522c0a69cc1e919a5336e3c0881299a70cdc5f74c7987ca4b02608c5d50e6e0d4c32984fd21ea10dc49d93c511ca4b72603c33717de07cc5284337866e2aca5bdc58f01264e925bbc591100e31e499682a122ee24cca1c8f7d1a2d0cde5bd833696572ddc59544ad895a2b625d5c08d27792e8e00694a0968f2eac35886b3174518162ff86050d850cde5598a51066e1fa45a392f919b52d1e6cf8c10866f0cdc528469da15a144219bc33719b61a745ff91c71686304c1eb92f9100e4b0485486c91752303c0738bd9180e0f3c69c433794a230445a38177220e334c34e8bff07ae17245e18bd91752054c1ce83450d260cdc607916b214a39fc1e78c12968f441c5288c1117b22ea473990a518260f3c39c91c312ba22749008b469ce72ea4528910717b205fc60883ab19a60f5c0dc869d0ba6303c1a981f1258207744fe856902022d1c603931f182624244508e72a20f42a46694e878b6e16e41c64dc18b4a331e2db87be8d3b331c3f48d9f182252b404843b7876e174438d8c790d3a50fa6cfcd9f181e42943f68c129b3f1fdc6088b430fe2304a663cab3198e2dee87c8b0303ce27f41508b7a98470f546114cc794a22acc66390a907ae2f6488381771786054c8b58dc1214a367c6098c11073a39fc1e78ba89b8342a474385d11b8145ae1d68b7a866f4a7c39b91d1066d441e66390a917b229448838c0f214a304c39c8ba9079e49fc4ae889d24022d545bd5107998e439c2b490a917b20f5c0dc8a510e9e0d4c4e69107182620242e887871226301c3588ba907163eb61e78faca20f0eac8548bd914a2270c1568ba9168e42c632a93749d0f30445598bc3073a3a1a855c50524f93a1e6078ab314a205dc39691d11786054c74348fb8a0a23ea663ca5119b62aca50ec3e7030a1d2450e8cc703c2420608081a0a0bf177c69d8b77293906b62c88779035a2c5c19e4cc787ce464c663808d0b7646dc4099080a00b169c2db84c89efb024c3324f758ba20ee4351933c9e0701c48db4ee381e21cca74cc3dd10092d4e1da8b5289bb1f442aa859d09b9352e6a583b301d62dda747c4f503410b0e0c490bb058530d64038c349ce71ae48f04e278fd2420c9b74e238e7a1f9a06bc0d101ad37362b481e09b830ebc3c383d703720e3c1c692b103be4cac99a87c29b3f0ebc1eb87870ba2201c84b870d216d35a613f82a49aaf389c7f38fb905c20b8c77993651d1d2c760498b1c9a971d042c881890f0e0ae41d9871b06760c4418787790c8205ac3149455043e1a6413287c30b5232a22ccc2431b110be63bf873903020f4485a895b12ba42bc44e879d0f460be495944e9a3f616648fe44338b0601e48b6406980d215942de84e928e90b5e104820305ad055e2198157141535066df8ee5049e3fba3f7cabb0fde2ae269fd0990f7933ce1218f2c99e33d341438e3c97772eec51c4a1b9b62092478e4a1994360d5c1a08a1894372c9c1a28a1a97772c7c1ab8355144528e658f8a39220e2eea3eec5a907211d363ee86ed0e9929e653c8f7d1d920ba47cb4a7994f23b6416e8fca81c7003400b80e299df1e1c1c840b98b4a16a405c4ceb8816103427681a099cf1e544f74ce39516299c0788aae92330afc48c4ce1875e2e3266fc5c11ee9336e0f28b028f07173c3c187130f7d33669bb805299af146ca4f4cd3960607945284025802600940bc4c4d834a4fec6264cd1803200340bc4cbda1c61dda65dc501082212aa655c6751b81066e051819b28a5151e73985471ccd329e00792f299370b4c64d4c97808205ca179ce9905e60ba41758e6685e739f41798ed8990b16448764c6d8bde42aa632cb551621312685283d90cc6211c3a3923c900b2014a534be58c824d1c5f24c4587ba4df2613d2692695308e93381891b3e0ae49684be5831246dc822866697ab367c9d382b90c8e064a084c05d021604240db91b928592d561508b55158123aea7b8b4a8207040c4754b5587ae2d525dfd36528021dd248ec5fb12392d561508b5515812d963bf8c6519552d56150913f25fd2d4e3c38b518ba232f25a4c5b90b5209dc9ce4193846e08e43a4819295832b0456449cf939e2d4c3fb8b54968b1cf43f04b3f969653dc97d87f716992b0653a81e713c12afe5608abe967317342c4809c9667143435184ca96570614a0191b8963b163c8d84b018a161b0a567d40f27e92aae2489188953b1e341c948a391460cea53cc2cf05a63c0a4e3ccf3138e29e40f58af294f333cc0fb89c6948b05dca09830e947f099c34281bd0b79287e2ba8561027206ba50bca6f06c62a624fac98720d227d2508ca5303e62ada4fac361069228fa4f8c35507f5278e2b3904921c527361eb944e939316448bd49c799e627240f689d693870f9492f49c1860246624dec619006e104a4d4c0b10211261e4c38a1b20d2288a4c3c987164e0d4c59b4987869641a4595498584f22dba4bac615049e40a249ac67105120982499c5ef184d2456051824102c11bde38686f6915f1a8c10748ad8ba21332437c02d10dd225609492c690eb2e5c3fe8bac90ab1624218484f972e1fec5d7484d8b9a244a41ec5890aed20962e691ae9037019445648158c52198a3f5c5d109911ede2c6847e8f5f1f042e880de8f331bfc1af82f48bd3) (ReplayFast.packedGroup 6 0x8a40fa89ff06e228444f58bdb078a1ce44ab8b1b175a228c6054b1ba9de2d2a4f5c229055e305a447c9050679209e1e483cb15c11ae61e489ea85ef0bdc5948355176913761e483c5171d0bd65da8bc1170e2c6c39c86b905ea223c445912f104e22744af84dd064d2c6e5e08b870d720bd414f49979fbe3b6c1218f2492af04049ed48c187f6228e4ab94f084530abc46089970452228c63785910a460fac0f48d5915ca0e5c56d8ae90e820624a2590c3221a14840a48ac915f20cec1aa865717ca34244824adb87921fd458d48a3845245ea0dac1850bbe164464188a3036a4a4a114c99711822b6c11490a907921fd41f588ed03ea506c4fb8397163725541a0918c91db1acc1e487f527b6039c0808c69072e34045948bd713e222e447290bf163623b43e64d0187921fd44aa82f7231931a63598bb505ea44cc4aa422995b623044cb8229055e2f248548397030a0fac5ef81f52382280c080838b181a2d3c56f86b5044e1ee47954adb9182265c1578bb10fea06145c3839715b61ce41e2834103ea47044f6810115d72e948c68b1a95b7410489f4a2d878e0f0457549eb87d60f144f58ada932f23042c88229055e07d40f481651ce228b4634859107d6265c1f48ae915c20f2456483491a024d2c9894a2d83ea05942c881e91ce206143fa87870766330c0dc913f238232c41df80e7145a1acc6a589f712aa257c897829f044e27826a5d081293928b64c8949d13d906b63a081890359265e69d8d4a91830fac460821892c7241419d48c191820abc0f990a914ae28c451b8a3d145a265c3fa8955072e4632460c229055e07cc52b81f314621acc1e487f5198628f44aa895d12be227489788c107e628841138909053e05f407391c091831fd40f98a31147a25544b188c10792477a82ac0d9243939c650189b91376320c58443bb82d60eea67ac187010e06ba37bc7870e760b0437b43bb8776085c18a4ca18ba243524d3c9d50996133420d91e692db50f401449058aee421ca21422984520abc650896d134e0fac4078c850df233d4482894d217e1a0c0fa89ec99eb07d4501496d99420abc114896d134f07d4500496d8b22317c1f5880f0b8a0e6c0fa8d59227e280c4fb896d12d2269c0c28e7113da397c6aa90c9035e1be40b5805d27de1dd446c89a920aa41b44f383b12901269e4f989a713ed32861f5822919e92b5665083fa914706142c8874120be430ca2588e30a4205244514a278c4e19924dbc777144e1dea114c2af03d247ec11490a90312430c88681510b8a0fac4078c5f160e2c2457c8c85073615ec37c9156845347ec0f483eb101e317c11482fb18322f749ed8baf02022b7c5a686b30716089c7a242298b2208a44db93db025a48324dbc39b15d22b541e28963118253bc5644229873617145ef89b7161226e44dd949d176208a45e451fb87d647ec8548218945b0f241e28a2ca3f707cc62f8a3d14ae295456a83c50736258c46091dfa9de28828ebc93703120ae46aa833b00524d1c131864b29d60e428abd1570a55474631190f0a06b07d44ff44c78ba240d421384c6a3770eec95744618cae11824eac6a113a90abe15791bb06e1471ea678f2ca377423c8dd4ee389fa3b8a89bd1f3226e1d1c82b51bb855e28428d8c12d25814626133800f043d39fe3a483e70fc9336e73f90de8fcb1f9466d87e6a2b7418c34c9100a26f0f94363509ba3e639fe1f2857503c134461f281b9072528763d78282939307a44be4997946e0d0451e468b94420d2451e44058bf639fa18ec789242d0bde1a4834116450abe157831d07d6423c6ac42af863a0bdc20282ae8aa33c9c36b8f28875316a40ed42af83d2423c15785510a461e344be897f242e164439e87770ef61c3438b90a127be51847be9057035e069c0c1817925da013404883b505050abe84782af0d160e5c1d4468ba94e1e340f490830b222b944be897f15d20d0434547b9876a0a8a345d2170e7a17743bb877b1f4e3444386871721421ee41bb909a880b0bdc18e873d1392265c202455183d239ca202c73d210627242ee915b0b2207a48c442f7863a1fa44008a1d055d08a60ad822885eb4ff45da42afa15a1cf42e2908f03d20bec5728ae112f6056c1148ae903120f8c9d391b7269a0cf2114c70507820d041fd8ed3117222ec349868f0d16226c44c904305ea0bdc29594d10a5e0abc01e85510452101250ec801063a265c8ad91b10639268e09c84ca932f16441f593e7143a44dc47185f70bfe08144c789971306268c3328349044e195c78b51b183d2425484785910bba46268bf8ae915c20ec45648349044e33f49a58f0ea2f707a4570515b87360bea18ec31d22570fac9fb500d8b1a1dca73fc6010d8539de080900c863b0c740f99107147a28c41e083e50f1a06e4895948314aa0e6c73b815b146e456c89e4e7783e60f940dc81df020240c42b19107147a28c41e0948314aa0e6c73b8e7f227939de2918177146e0d0473b4e7f8e7a437c1f283b11386522473f9057282e18ec3bc515b8762456c790516d820225628b5c6570dc910ce27e8432a20f0f9c0c89030a15b0e5c1cd8bc69ce71fec5834d398ff62f72603c6930dc1236646c810500512d1e6078cd329ea334c3fe8d3917b22ea40f48b0307820d3439b8c07066e4f6c84781011022304c1c58b471222)))) (q (q (ReplayFast.packedGroup 6 0x162c3a485dd0a3624145ae85cf0caa0f8c9d3833f0c8a0fc498e82fb0d86415c7458f5f1f9e0a1479343b383d208a43fe81cb15d22b8456483c104520d341fd88b9117a226c4818d9e85eb0ecc17a84dd212a288226ec1e9039608a45838ae115d21fe41e0834d07f622e445e889b1206367c56443b383ea0bd41d981b527450ece0e58a21045234440f48ae513ae2c1c5708ae90ff21cdc3818b0307821bfc3fc897d07f61d7445d8581215e2be454a869115f90bd663781cb923e288485482f503ea08a43f98185037235540e58991131e27b447b8957167a2e94014816b23021f245cd41cb84524ea41f582a303964f6c56f8957034206e459e818511ee0bd46aa87c7036a0fac1d88bdf09ba150c3c38cb1102200a4884816b23020eca26ec39b12ae06840dc8b3d04521fcc3e381b507d620345ee89b3169a373c11381c71bf1072e11481f513ee0d3417a896b12ce137416587350fe606144f091c101ce2b541cd81cb038a28042a189fd0afa449c37d87011222089c39a895d12be240c44e912f22e6050414f8651112e1adc2f64ad5869a2b5217ad0a905e92f7e1148ad58e6a1fcc65942f583ea06141f582a32382039c56a83b50452344426e81b517be0e5c4f9895705e92f7e1f58d110fe61f1c4088fa695ab08a456a8b8f170e2ebc37f8d0895ab42b411481b50f8e0fac4068d1109ba1cd43f981851f623e9c1ba8f5923822b7c78f828915a9247e510891f045206d41f5908f12ae42a45d88c0d17be0d343fe881107161ad47e449aba63a4f5a48fc1f513550ece1d994ad1b9e085c66c43f187e2198a3a8c91f0ea23432688c359069a2ed2510d13d045244ac51092d3142528868548d11045241a451e83c50e6a1fcc518891112ba240c44e8d9f1441344611483eb14ae34441da8219215242cc87b9069147a0f944e194890d5e05f439b8a3125820ab412b83c101ce0c8c14e889fa25e227a688ca57036a0fac4098d01a5c608623e4c4fd0ca61f22562c363231a47123aec34d158a1d72381c5c502b61c0a659c911079246323e4c6b10dca248c47290bf0f913266942838e98bf33ac64c474d8c861d325ddc3eb17752cce06c8b3293eb0fac4fa439f8e820e7a609c0a12225303e09892aa97b3317ca1949c9939225da5ebc78d1a2125d60178974937b12944de43f98f1e0fe25e1c04b298106d63a781b4975304c4888408b8eb2022a575c7f519652b8e2c7948c94a317eca244a118bde51b24f8c71928d126ee20492e88ec715bc3b149b980e23a8a4d7ce830386384a478c1bd092a0ada22ec6530b021172476c185223105c60b888f086e3059c84f422983ea06d44ff81b506e226bc11481b511da303a4d8c5db0e964a3a271c4e30aed0ce60c288f7067126be0da8a1091db26c44d7853f830a48d2224c40b081a3a3a17dc51b0b162d743a4818922d2112217bcfa31e9a0a3c71e41b5845207a40fa81f30a7e06d417b81e911da2b246618ae5072e39c458487f515c2209c4f888b9217e1a0c17d874522fd23b60f48cc305ee2b941cb8ae911da2c2456d8ae091db0bdc0f48ac919862c6c7398b070bba2b945748341072e146c2c88ae126960f0411389f11172226c18f82ad1e220fac6a58f1f0df21dac3ec8ed31e2e1b2c78d42f7a15226e466189bb19860bdc89f895727b6137407382f5072e23b452887392081294626e89570fea23b457549bb83ea27dc4f9839715b627b24dcc18503ea423c4dd89b9246a280a4d6c101207526ae8478a02836b2c0c4d689ab13fa06d4a4e8bd917860e5c8478c1315b62ea229fc1f307d6086452890a903e628f45718a5717ae14fc51b4bd783e60e5c56d8a308a7f07cc5718a570fea0fac10c85df12de25c439081b90a7e28c452a880f17ae1a0c35987750e7e1cec4af864f190624a46038a4c95c707cc51e85890a360fac10c85df06962884518934b044e0f041f28f10945b3ebc76682dd1eed1d162c485cf0e321d043bc83f11a764c9420490e50e8a0ed45a986c512ca197481946b98d7228b45714cc38b221c840b792ad1dae069c6a48cc28d171c84680434b86961a2a738c5890a36062439e85dd1cbf0f8c4474d4b9e1e3c2413a82a29a03451c6804d37887a1eda684c5cb1cbd3406390816f1dae4ab483793170ee9330e98b87789907146c21185cd20a24f62634c73f21c641448e94c0b8c8a15da601c9130f224144871928e8a8b10842a24bd7901e423229fd10b07661c840dc851b0bbe1e1c60185cf264a224c36241b5935a26ac0da8a5086331c642e7851b0bbe06e43c38bd70f7e1eec1da83190a7d300e3c381b9076632c42ef85cf0372146c8729325009e1c642c486f72436494c18c93d521c6182c600c65d0ef12f4e3fd8c0296832e745e9822716812ca627781a086970d2c1b08b28883f107c2a24bd78bbe06e43c394aa978f1fec5e34b1b8b121c648b248c18e824232451c50d26050abe18c86a6845308a41b88229055e0fac9b7822911462f141578c1716360f241cb81f5142242a44ff8bdb12ae1ce41a088c118152c6e1148bac914708a481a822911460dc24f5c26504c6182c014874b26bd228e4f58229175a0f24451839b182a1e1c5be82af07d6330c5ed873903e6294c9ed895701ce302c408936f237634dc60048a384520dc485488a3055e08a41f5936e9147) (ReplayFast.packedGroup 6 0xb7c11482eb170228ac17a81890e820f5419e859116b60b0c63e8b7f06460bec37c8be50ef10c8e4a690bf0a310bd611482df05d62d8c5c0822b16ce0c8c5bf82f516b50c8e1d7880727363e9a17ac739220a257444e913516210bae11482df04560bd419182eb07aa0a841d6874103120cf40f391b713da4d341e986b31fa50bd616f822b05ea0b7c11583230542079c23389f684530b7c115844d170228ac5be8b63045253749ee8b6d0b022c443d0865916fe0ebc28e8b1084532df45b18b6707a20d1c1148b7f075e0eca274c1e713fd12be0f389f685eb079c17a444d85be08ac1d68323089a0f5415081e713fe27cc4f68b5507a60d747cc444d8646079c17a844d17b62eb417c8b4a88cf07444f682f91581113622682a113ed113625783ad068e0ece7cc83ff1f4d0e6e0f38a028647079c23342eb85be08ac150870685bf08ac0a08b6b148e0bac1cd859105be05040e883b506461d040c48d592896430c886852102922cd45f1833b12c6195c5f28d20864705045dc8bf7179a2cd40a0832287370b7c0a08bf717721d145e68b3506472e5c17cc73912aa228489a42eb828208ac1a28bf285bf05045fa880f02822fdc5dc834517e60b7c5e68c850df20bec4a690bf0efe431c5cb42df8b9605044d0899d036607440c083d10e72441417c8d5912b625744b0868910ae42bc44e885f05f6075437c870501ce2fbc16f81cf01761a4c5f38a950b9a436c5f1816705d613dc2848beb0d6249d45cb42eb899a04ec24a910885bf0b7c1758322868b0744226433f937611fa115c22b073617b419f8ae516c62f2485483b9176a0d141d981971f4e4e1c1a98bc4868b2ed44038bc506a60ee41eb92bf1f310cfe11585ed067e42a4115839b0bda13a45c08b67068a0ebc1eb8b671f320f3c5ad43b3832e0eca2f6c141177205045b5839b04562bcc0a086910bda065c0bb8153076a39d22f6c1410bda1a461ad8b348bdb173c0cb878703720ed47d388110b121c6496b8b530d8a0e4498a82d889cf1acc3588b94873708ac1cd84e70bd919468288c988bdb2d8c15081971835139e115839b09ce0cfe19f8ad28af3257444e8908867f07c419f44e789ce13a40f889e721522d9c1a283d70d922d6c1c586b31f5913a627381f121520f5c1d682a113ee0d147cc83cf13d9139e5c081f108cf0a8450143b3866e05dc0aa8e88873708ac0a08af302822fd45fb842302822e5c1e7921312ba22749008b3484ab13f42c187390d6210dc274422b84aa0e6c11583b329b2201c2c883b91a5e34c4273897d15ca25fc2bc81890e824dcc8bc8c85073e15dc8b38b030e1a462c0ad9033255e3a247fa8afd0efa3f74208849f15f2119c7f3457995ca201c1dc8fa715d20d0c56444e79a6234bc2c890a3066a15e45aa934b177e519a1d9c39b04aa08ac2c8814116d62bcc0c283b3179a1d042ef814117ee1e1c0dc83b507c22e5c19e93590d66349c48243b3830a05045fb8b97079e1acc4aa895f225e470407393f1166908ae0a08a47146e28ac40383b918fa08aa1cdc25507360ecc87c8ad315ca2c24582873509ce2c0c381835d1591139e58484e715ca162c0c483b9160a25fc3c383d506e206bc0458b550cd21476333835d1f3d139e5748ae1160a0f3c4aa895d1206227456484dd86a2367a1d9c39b04aa05045b583b315e5113e283838a876705045f98bf70e6a2ee41d98bef03e6108e8548bcc876742a40dc85df0f0e335c2e7858b0a3605045cb83b5030a2fdc5e683cf10221acc3df8fd51fee0e2c3a684e70aed0e6e12a8a131456295c52987350282291c51b839b066e45c4381439b87ae1e1c1dc81b9071a173c87390c52562158c99592d684ab050412a8b6b29b228aa1cbc35d0e050bee2e5909084ab0bec12a433587b60cd42ef8b2a85f70bec1cb83d521f22b945838b0915c20e6c58286b305860f541d681890e820cf42c8851b246e4adc9a68d29210d0e6e2e590f915c21bfc848894d217e1acc8f04397828242a457942fba152284a17ac2a113e5095612a83ad05ea43e45728b0716122b8457485cb0efe0f3c909895b12be42bc49490910f461be438283370d262bf417d833f8542275a17dd0d715f21acc28286e50cae2b2217ac97114ae28f452a8a3712de284c51887390b961dfc2ef83d703720f3c8e18d1512b642bc84887a30df21bfc3828a53066e162435986931fa629341c590110b9a1474601425582822fd45cb8bb9133a2bcc5238bcd13422fdc2e5877f079e177c909895b037242bc84887a30df21bfc3828bf317de164428d880f0d262f9c2e6842318d21dda114c6ff045108ae11583368453172c5b241f3868e1c0a0a0c1f3028107a639b817f03d107d6495914e83d30f0419141cb8e6e0d343b0414183d2072c0a0882715c22b240fa8b0704520d8c51087350fe609545728543160615f4227425583960504570822906c61cd43f98397196507d611487f307362b120dac73524fe440c5c2414183d206d41cb839b039628845848b0715ca150c84a8b03159208a42be83970ffa2ba45c2894310f624f4821893b113619541a687370b8a25ec57083c1044e071418f825504a614ac8b786eb0062187c10a907f028106d60f483b305ea07d40e58b0913ae28840c48c9503962b84564822906c628840da8ae50ffa19545658b030312)) (q (ReplayFast.packedGroup 6 0x467c2fa891e90e31a342f280148d1b0b7c00a80751e5a19c470c863b1fea1a347728629233e231c7b28871123f36fc56288f188ea132a438c2df093a01640168871107629f2463c2690d024622438c44b119220bc4de942f1fba11b47f3468d85be005403a8f2d0ce2386431d8ff5093a00d4a29886b107e1f2406680cb1eca028482b8e4f09ca20947f384cb02424c8c6df46719fea31ec2f28c7b1dca06847b2863b0ce2393c2f38863133208446df8fdd08ea289a338c12904e33194154426180b208be092935c83431a0431c4075802a18ec16f8d2f1a624d346e48dbf110608e4036806b20e217c431490110d861d242489337207a2414a0685090b22179403a4015802a3fbc11781a112d609e416f849d05022dbc70c8fdd283212dc309933b015b04441524015845e06844b58dbf1fee31ec70c84b7002a3d9433882711e5a520405688710bea4d42056c0ad04c109c60d0822f04f218bc10f804d1d1225ac6df8c7b1c3200b425b82df093a37248788e4f0896015c08a8fa7018a06744c7883a802b068411782790c5e087c00a8c7b1c3243ac4b58dbf05be127499a868d04e2393c79685d122a60454333844b1f4e091455848279fde0b7c24e8dbf1a82044c5588459283212ec7f348178c4200f4120805908aa231c5d3468d902e190410286230cf6434c6768c67213246b20d0cee503423fbc54a891f162106867728a9503423d945889467045e188c7fb82df093a37248788e4f089609744408885119220fc3e48e19098a3f7401e8621082506867728a9503422c5ca338b1083430b7c1178ee5152a19ec86985d1040e188c6988dbf162209044138f2d0d1a19040d088f100112a561178ff705be127413f826f1c323d9425b86710f9220ec41b8b6910fa098412e94811c9e372454a4acb929a3cb24d4c131054908be7fb8ff5045e26424a6c2471f4d1fce1c08fd48f9300d453e463984da49ca117cff51fee0b7c24e822f18f618a470c86391b7e5004a668f6501462c5c7968935110a20fc06580c9006600dc0888e891fba4d9499184750b9a3e9404d463998f638647fb82df093a00b43f9821b04d23cb42fa8b10845f3fd47fb82df093a3b941178dbf0c72386401a87c90fe73d9405180cb106e21f412e813d1c9e3724a4047c99dca0b7c7fb8ff5045e36fc31c8e19006a127458b866d1c9e0284065883b16d2519ca29466d825a0174058937913521a349468097013647a485193628c7319b4a158f650f923cb431c87f31c9e519c49847f380ba04d43d147c995821e8e3678fe6845f3b9430d822f1c321f243d18f2c8f9300bc16f849d04824ce4435883f12991e8e772802f1b921fca117c61b1fee1e8c7b287c91e5a520402c82410c7230cc11747c99b92393c3e4825c8f4709b43d18b10922301744884ac588f6225a560c06102692ac601680a127f2481c0624a959fde185448f933080771e4c8cf90eb102a087c5b7844b05961d3c38d804d1fba3fe401d8e88951300bc9b3897494e704dc13f80e0944327f47f74a1388da21224fec2511f4d1fce72787f310762da43d1945292df31ec4b749c58d9e3fda4c8c6cb1fdd263e417807c90ff11ec3ae4135807e04d443f497b8db23f9a4b8cee50f4636fa4b7c6d91fdd25ae31782791885259e1348ac692c7048c7f3494d823e0332488c12f012d225e31d919e8d6f114c35b475d8272145235bc4a10c264cea307c60f094a51ca2fac2451f4d12de05180a10eba3d9216fc2df0bea04dc7f3813302522aa46978d310a0213ec5538aaf1a0e16942db85b9092e1adc13f9073096e120235bcff50f82147216fc2df1c322aa42fa81391fce12847ee93171fde258c44b8ff50c5a253453a80930da619547fb8ab726520c6463e821885bf258c2fa82df0a1604c47278aaf15161adc07892e314cd0b7e5548e191fce128c7fa84a11fba18b44b184fb155e244448782de922336fc13c891114e9258e70c8aa90bea258c4b384a309423fd4a5d8fdc92cf04e47f34963951636fc5538d2f1a6229d432b80791fde283433391b70b22466c54b494d912e12847fa820f1fb9225e25184a51fce11bc7ee45f59552272c54085031fce145453a85f508de11ec7ee8fef112e09e4772891f849a3e9a44bca750caa2adc5548ff50a3a129436587bd0e3638647fb9385269a33cc77245f594ea2aa42818fe71b7e17d413f82791c323b946a081130482393c6e48f2c8beb36fc53a8aa91fea1474a1d85cf0bea225c70c827712231e8c77248979fea02ec252828324223f722fac26904da350470c846d0be921ee48a8f2c904f36fc7728d410482188c8788f2c80eb2714502807514e51fe6a338b548f9322045b487c88fe7028408980c28f9326643d1c24b1f4d1e865e68b97044e2cd23aed3351c9d1d3627290568e072f9c5f7841117c51bee9ca8bf707a22f32375c2411621196632c86b10d662a22364cbf917f614045fe46b787163fdc348c6910d662e42348cc0d0d6a2ec232ccab1151917b69a68f2c8bd311345fa45e59f4e3b94a33824b269a36fa1d9c3b316fd147655c86931551119e3498c04889b1a4c5f343b38d262dc217dc2fb0bd10c8e0b993e326350bee0f285e485eb280487c81e7160d0bae3c383d72562439c85b85630e264b5216fc6a90cf248e2115c14925d908a611581e50456) (q (ReplayFast.packedGroup 6 0x1b346944d218ae218fc4db4d119fd21b347f54d099ed61b5c7b082871c9531ae1228db8984f3e8436b8f9e8da31b4436b8ff0939f06346134477939e2b54198c6410f2e319c23b907700d6241419882d9061e31aa679ccc119e3191c9a1888304720f743a4806d0fc216dc33e930a99db2b545aa4cd9981a1b6c76f8f29198b08fc7d04c0da5fa3e725fccbf90db63032660c63b07161b04808867f23b621ca659c5150cba43fa5fccbf91b6d2ebe4ff87f714012eb65d687f7175d329632284ee9933258c5aa4c9598362d523edc7db17e61fec60a47db8ffa1f6a643cf251eba0a247f149b3933a1fec4d94c6f850e3d82619c2e91fc9306e60d94d31e1d306e60d824128c63b2a60dcd7d047e368a606cedf1e5209046dd4c059e563b841208dbc9807300c7f086d71fbd300e36d86dd1fd12ff65fe8fe30d9a3f825fec6d50db63fc2558c491266d263e6cc898f1b79258e4b18ab11f3e08fc76e4bfb9d9609047874bf99db609047924bdf8bde08e25e9cdb71ace045c6b64b9197a63f6422c8db496572e445954bdd9fb23c8c1238f9a97a7114c22a8db8977f33c47874ba79c92090c7174b9b9bd6090c7094b959fbe3b6c1278db697232e4471982851c6d2e46148828b1e092d9659e8eb905a2398259ec2cf05ce39ba595ce451e420a1c7ad4ab19562258a56acad51dba35f41288eca95ab2b54125824d1b712c0e58f8bbb06b6292256acf9f049e368a565cfeb1ebe0a3c7244ab1848e090c7654967822a047c6b64931846e08d42f7800d043d1fce4b38ab10fe63ca224fc49f1fc224c470a4ab192ce041c124897b9fd2129470942a792f60a9a54ac235046e005c652497b92f6090c1248d7c94fb438c3bd4a279b3236f41478d6c931f0a246c5497b9dba36e41208f26907b146c41e49679fb236d41248f2292c73c9c74f824d1e1d24c62508fda923f0a0c048449fa732128c24f8e0e919f372432093471c9636ec02b84d502364ec217ec2fd1e563c141478e3285fb233c17e82891c99233e7b182951c6d22565e98be690e31c6c8cc48358c764212413c849104a0daa3f9c4a51be91fbe31d86430ef51f6e3fb8bf48e9b18a4423426184c231fa35bc5df29611a3660481e28ce3005c133461392560cea2f6c8190ba21ef43e0938523f103362e892c88193012402884ce8007032400180cc89a350d456b44c58ace16cc3ef44bf805a01fa209c55f0ac2193493542df8fde2a7a130c1d7033a041a0ebce851bbe129474041259cda4dba083cd671b7612946da4075812e026c2c89470807734ac68c8525190d00c622b9196802b112c21740098222041a002c015000a19d4004896b04f218bc6df86a700763fbc0188249043e3cb4006934880630054002800904f218bc33a86a700763fbc4b58dbf05be12741408e19096e00b40188f2d00b201d425d8fe702421164062920700fd01d616f849d002a0014004827912d636fc31786750d4e00ec7f782811c3212dc7ee94190c26047c99d403b8c7600ea004c0150bca3b94002801505be127403a8dbf024a3f9c0048f6503ae386401a87c910762da481482110c2a3f747f7847521a1075e13f8cc48013001400a82df1a5e34c41379335198200240568e4f1c32027c2e884c3022e498c7ee86b71fdd0496002801505be12746978d310976130425f8fdd1c3202b47b287c925420842056c67504de28fc3c3878d20221a9a03acee5000a0b7c24e8071005e01d479680ad1fce075c7b281251c321f2441d882f04c23e9a092c059005e12742628fdd0c42115420988cf106a049403f41d7800a005416f8d2f1a62081c1379335198200243428e4f1c32008c05a88270c4618ec8f69262815b01c4772800505be127425d84c11fba386431080ad1eca1f249509338815b001416f84c11c3212fc00a86751a5e34c41379335001228fc72780b50f0e1344413407580e20054002867505be191c11286c1092201d499b9083047901d600280150c8e089416f84c12666141c70c8e4f23a2209a002c01500ea3fbc00280ad000a01d451040058bda00547fa80751fde00146df934d1e5a18dc4bd934d1e5a04e40868e4f03ae3d94307c66f1261075e13482a4821b04e42728ba9291e0aa41ef8108800b3fd403a8fef12f601d47f786711e5a18dc16f80151fea001470c802d093a34bc69881d71c9e0284089860f018a3f7441d84b10972121c158810d05221fcc7b241d7802a0b7c7fa80751fde001470c802d0bda12746978d311752523c4b38f6514fa20ec24388c905624f2c1428fdd1faa12c425c81d70fb616f2338c2df002a3fd403a8fef000a38642f6849d2686220c10d8e4f1eca0294089860f15623f74225881906d623043298b4a8bdb01d47f780151dca19c46a082430bd919c616f80151fea01d47f780051c3200d424e945310d620fc3e480cb019a3d940508e4f12c62ea43a6948f0c8647ca002c00513fa02b66df934d159500163388ee504ee00146628dbe800b19c47728277009212740188f2d12f606847b2849d097a3f74002828701ba393a018c0710c8e08e45b780551fba50649e58031119e20d4056807e8ce319c46df934d1e5a090c9a68f2d0c6e06847b2866f1262393c02e889509ca25ea338c49d12ea21ac46693cb1fba1b6425e8fe680eb005416f863b00ea3cb4338868d10e2) (ReplayFast.packedGroup 6 0x1e003810d0272055c1508cd918b6300a0ecc49f10fd04f643887bc821b00fc08690a502ad0436003803f02ae04f402182a504d207645d6822d18061b440868d08845b4d8c3a68bfc83b3080c3de8e6d1eea18cc8cc8c030da2144438a86bf0d7a265209ecd9f12c5001e01f8157000e4294083c3d9167d001e083803f02ae006c11681d905a21b6c36684670e9a35b49b280910542529c1ef81a725be26fc08f89671752001a083c157026a306c0ab80af96aa0a9203acc95054900fe083803f182a1d3c5a780af02ae0fac1968139089e010c03a8269093e1dd43688c270aa24d948cc89c10e4204341238e8305963dfc19b8f6b1c923fa47af831b1516029409e8155110222941b6449f80862b1423d8513012e24448aa40759886316c03a444f815e006c01f8b4f020e0cb409c8c15123e258c478847b05e2164428984911a42113c52584910cda13d2227d1dd135213d2196cc1b03b21b3423382d1089e225a168c1d90dae309c6358550820f00fc60a8b4f015e006c08382d1265e21fc3ae847917ba1dec3a08c270aa2091c4bd8b4085a302bc01f8b4f020e055c0ec809105421454168832c88cf3cac7d182451b790cb660a8261183a4d9460b914720890b463f6846684c3069c6a541d99e5236ec0ebc2451f41041e60d887f12c500fe057801b0f7a076424f803f255e17b451a872706d6141c236838b0da100fe0ec849f04d2055c15087bd0c6602bc00d803f27da21fc38d86d1184e15445aa8c0f048e34243018e12807f055c24f8b55015e055c24f82a10a22176c28a843d03b21ef43d1826926ca18cc00d822d007e1c3438d8719282a43fc65983370ece49c43c284970f821a1c2d18c0f0aee041c5958a8b173a02fc0eb815b13d1041e116832d034e21440d3945d177e2aa4083826103ae091450482d11e15180e4f68a8b017e2e7c3f88ba0807f08b43018c0f0e9a34242a887f3007e2a1a301c1a70c06214696f81c303ae2932301c9cb1516047c4c7449f83b21ef4a6583010e3618cc61f8cef118e462424f86d0845b37d470282451acd076604894ad02ae024405782a10a2a325423d8c9882d313d428940af803607645a788c117fa300c44b822d015e132c23a8169048a530c7ce4169800e1b6c6dd40af8122055c0ec82a111822ff4601863b0d82180c660838b0406305405788192422014498b868b0e42305c8a38168845b3ca436d8f2482d34b7c60e81690fda236442840af8122055c0ec82a1118209a45fe8c030c761b041c58897087a33049b09011040630543db804327da498434585d300ba180c0b28029015e278c82493ef1a9e08b48294a4b8c76372a460ccd9169d1e8e40c872724211a165cd8df4893f17e440a41d98f7a055c00d81d916aa3364319936517fa1a1438d881927da127c0d392df0bda2932342c847180507663de801b03b22dbc31993650996127c62181a725be29320ecc01b123e2ff4342838b210a2b1c652415780361e8c0ab8bd90fb61cf446082a914962dbc1348ad10ef6213c58c863504061024028873d15a21dec93782130bba1bac3e28bfd214221cc82c847517f204ec0ec821897f3080c82989c127dd2c662868131112e0bf2568c5890b1a0daa3e2c5a70f89292e15488c102ae1f6c5ec87a30036132c51a850d0262485c1518269112e34244274a358b4e47e2460c15717b21f6c39e8b4d0f46006c46082a9027204c451a87f9112a05043f980910c5209a442782fd10e616348b1810726ca069c63f8261048a292c3498f28946b284c90888490b0e1dea460c1570fb62d343d1801b112a127c40c92111182213c69c822722763c920abc7a300361ef4319936515a21c6c38c85ed1032088402181a717f2050458c81d704c2055c51a4bf9955209845064b19a5be2902568c7a31c8a300c1548131054621d41348d0892df069c10c48b38c76415a3fcca9f0ff62ae23d1c2a91c9a306c09c8cd88dd716a4915420b825a306a055c18503c501d63198774807f26bc1248d67038635ca00dc01b034200fc7fa8ff700ea04dc3d1407584da0a9201fc01b034200fc09b8bfc807f006c13680751a22038401f8b4f0ba2338201fc01b20b600fc055826d15a2306a03ac01b04da0a8a00dc01b026e04cc03a8ff51e5a3f9c6df820b05421bac4b78ee484173cb47b281291c9e0a1c0028141026636fc1058ee504ee2daa105c241162901d600d8075026b0a840484075803604cc09b82a304ee2fe4726401b803601d415282770ff101d600282ab04ee519c6fc401b8552398400d8b8324ad006e73082a5055222cc2ee803f04ee32645aa8d9f19b21cf423d8135013601d4289801b1b6a315435e820a916709dc7378b2b1166258c58c48b391662ff423d8db5026939be64c88b305fa5172459d01111663302730c2a504ee32541544e4d9bf229d2722d36f1cda1f6a71bd45d0805383e5cb8141151537e60a08b349bd701ac8384ddf9b6a11b494e85a30b62133c34e4db58a26455428a42f188f60bc25a7d48b169d34e669c8bcc969b2cd43fd8b4c9b3f33649b18c1a9b33420c4414d8b8ef6163404d4d7da69a06346964d6da4ca1dd42c6889691e3258c60d809b08f623c26a5d2df182d342668485509a2306848a14c1794aa1fb452b4c159a22305c3f68c149a231fc43fb8c188da31b446884d299a4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49aa259c007003609e4152431ba4b22ec2178c2fd1c6d09ce36e86d51fd5039634e82730b4a16dc07242738d5219e434e40af8c5650da00dc31b026a0c6c057801b026a0c6a02ec62320f2242c2fc8e6d0d4d006e4b184b3183609cc18d80070806006c36a8c0c8037006c23d82f100ba026c946881b219112ce7958ee1047e3e8a139c96309660c6c003866720f217e42f28c1521a650248508c950b4e16dc9b182728bcb12cc7368c1b26c6242c643844f0daa048c70b450794ae07c455d44c194061fb450044b39ad2001a23bc4c114e5113e95189fe86370c6c15482bd026204b4643844f1c99119e34f915a889f1b546024331a132476218dc2fd057b21d4427921902d32e5c3fa8bb082432e9c719401b8c46521443f847b096605a2003c007057a086c00382bd01c6006c7728ff51fee0cc40908991000e0af400d8ff51a6234bc6e48b1718ce393c6df82710be200c431c82a106363862198c01b1fee001c00281411fea048458a86cb0d663fbc59d908318cd03ce0f280f2857b0af400d8ff51a6234bc00383311fee4d346df82131fde0db4632801b13f90db66978d3104263fbc9a68dbf000a050415182771c32070c74493651f4e1dd41288753166d0cc66988d2f0d96084c7f742bd857a3194090c01b1dca048400342bd803600140a08b35003600140a08b6b05060af42f28ff6857b006c7fa80070d961b3c7f78fe7158225c2109c629033b09c463341219f4e092c1268dbf162e3fba066c12117a5006e003801b01c6001c00d80cd1a4634940ce821305422a5401886d104e319043cb806d1bd5084e0668d231a4a001c36886410f2e319c036806b210641c493d8bd8833b03346918d25000e006c10d82a5055209b436886411b922c5c3cb8c6700da01ac0c6907117fa49ec3128ddf1b6a11dc2b090ec827b42a46ac40cd800e006c06680e38c8e366484240cd8da2033400382050c82372458b879718ce1124006806d00d6420c07182a11c8a2f643a087bd24f64a5c22787190ede43c42d085a3253a1d6a071c0070036319c3cb908300d63724066826d04361b346948bfd1a4e377c6da874106610336003801b152a30c415140318bde17c433882388037001c018891f0036038c2838467269a4d0c4418dbb04260a8415e80070c8e08e4035801d001a220c7f48d231a4a08143de813d26ca18cc8cc93a126de3a140668fa10d7a1d243ab8251033a24146018a230b1e143a109c00708ce0aa400d934d1b76141c0718fe9184e09445aa40e38036348c69280070062247c3208815233e163407188830f2e1d04035890482eb09447d0401b800e00c448f84670c8e4d0c441823900da01ac283827126c2006c0ba82a104260af63ed8bd922f20db2109c50702ea0a84018891f000e119c3239343110608e4036806b04e24d8400d801d001a08143de813d0c6646649b7918b019a0af492a92f10f82300c2d1850f284208620bac031123e001c23386472686220c11c806d00d609c49b0801b0032003410986d71c2639240898baf0e8245e441e8175137e3e7c0ce8e828427001c018891f08ce191c9a18883047201b4035827126c2006c9a687bd26ca00fc4e586d7135d006e8cf86030896084c6398c4f1a3226f40508113005a129400d4271800e00c448f84670c8e08e4035806d11064d346178c2d04e2180e31490708a0f001c018891f08ce191c11c800d1106087c15194ed2021119e23386d0893f01c401f44678062247c00380e3840a1904314861d0f2e319c006806d00d64ffc0759070806300c409b8bfd000e04dc09980e30542119c60140e39806141c151403181c6024413b8edf000e127c323934d047236ec1548ba30a0e12743088fe9097a093c0188fda893f127c36845ed849a3e8224fc0e31fe23d8404882771a46349400382050c8237242248e4b051e1e5c4678c67001a005c036806b174645547f0849f20e2144c32f8bac8aa31d24a67444f8ba24a5a071c0070bda1544323844f026e0a8411c861101c5113e00386030aa2113c2f68091000e4d3467646118c8e08e46788ab10715180e13b8b570c22005c5ef45ed889e0aa409b8c028aa3113c36844bfa2f247ac11e444f800e113c25f85079b92220c3cb8cf3026e2e8ca2c9011071640f443944bf889e31ec0038dc90c820814224809105421e5c633800d002e01ac0c6849f182a1b346948bfd0e82349c94e8db4893f49ec8c58a1c889f001c3209347000e3724722844f17fa04dc1544467800e3724722844f91060aa409b8cc1236e0db697882188637514c4358833107e00bc609831b1fcd0cb62ba87b28637028408993f9018e112c24e851485a31e0495742718dae36e2116c44b0a2904860908e110226391a090c1210236376a0abce47050e3d7202fc05f128104360219198803741d40634007800e006c0ab810c83b3314c4164157800a050458882a11669046602c84be821b09c400dc01b000e38647968ff5000a04342fa8dbf0232055c09c8fe703861b3c7448ff726ca04e40968775112e52a466041578bea36fc7d382471fde076470c8fe7280200140e181231d124d9417f8f8523220c6c4fb410d800e3cb47fa85f51b7e046408693630e9a27147f34119800e519a086c94d1fdd041e0e18e88807f259c6ed81191acd001e01f8157214a001c01f810702ad) (ReplayFast.packedGroup 6 0x1c9a888771066210c01f80f708aa029425b8fdd1eca1c2c70c40b3803617d403dc01b000e001423b8e19005a044c25b829500b24d4443b8833108603cc03d4075800e188c8688095207a243c150827900e9025631d8224807f006c003942f00fe386401782811dc9006e01f8157025a0aa400d803f02ae04b49a3864b1a5a4d3404a80b307b6042427685b9218902ce0859227016613b204ac01b007e055c09680cd1afa305400382a50d4623ac0338d2d012a4d1c4b58dc90a22145423c8169136102560c881890f9602520b4cd1f1946093467e415782ae05a400d803f1b924d0c154813104e639320abc15702d2006c01f8dc926862b7c0c682bc82af05a401f801b1b924d0c0ab82af003600fc5b986490c964d0c56f8169000e372403391790ef61dd456a87ab0f6a417497f813121520a84087914d126505a600d803f000e180c09acb730bf218bc13c86a704f24bbc4988b730c5e087c007828116de019c152893319424fcc0874125972205a2072c675119500fe09282a9007e006c6188d2c819b4d1c32480610f2e12fc6c5403f824a001c066803f01ca112406681250036001c15482a504fe09bc13c8271242e04d467642718636130424f8a2681cb0334092800701ca00fe01f8bae81cb006c3238239003a220c0038675024a081411282a90d8202bc8fa40cd819a049400d800701ca00fe6b4803e81cb19c422790fd299d033606681250551033609280071ad2001c092801b01ca09c41528279019a2b544f04271800e006c09280e5040a0a94351869f0d3243fca0a840914f9039610286410c461e5c6338665001a0074036925d26e616341388cab0d2e1a64072875a857b2b545a742af95aa23aa139c2731729082e84c8dc0826b081432086230e3a1992092c1250036001c09a82af05460af40ab826f04f2082c3ed8b4d242e112410282f729aa02bc12690f115950abe26285dd054206344e78157046e169c2dd85ef055d04d609284490036001c09a936f17b2393405782a3057a09bc13c869905ee09c4565824d0417082c7704271840a1904332858d05e1082e717828f1d61055e2a89062824b006c3238007044a08e409081250a122ac2092c00700360a8c13c934d0cea04945a686a515a90496003801b054609e43238239003a220c9b0934d040a1a7c819851f04e22b5472641218c8e19d43608883044a0a8487e8cf10a121aaa04dc647125e220a00dc01b0c220aa200dc01b0c22026c5a68007054609bc13c82a7027204b43a6401b8c22026c5a68007003619d431d86a521a2498c13c8225041640f204dc6110552001c30886030136049472682a7025a04e44cb82a304de1aa204dc611000e0a8c13c8121025a1c540968131000e184404d82a30d3e1a8c3c0801b0cea18ec86884eb0d8616340ab8013274a4c4496d41578812006c00390d10b1a18ec04d86752132458a090c0070c220a8c13c826f0e8e0cc4090874d130504861988747000e184404d82a30d3e1a8c13c826f003619d434e86450d7e048425981570e9b1aa44cb44b38b1a12cc23e8719115d048600d809b000e19d430882a30d3e1a7435f86a304f209bc153812102af29d4364814102ae2c5234ec2fd0d86460c84c869c86631d1c17e80070c220a8c34f801b0cea18ec86886c31a0e1694198840d881a25da3a3c0070c220a8c13c813900361b5438ac2a71c991b5633a863b16024342368c1410ff11aa636e8f6b1c1d1a766e08d348d0b0f9410c467193f21ff44ff466d948e0d4c5e6463997e618760a08ab68c2344a404d415782ae3c92275c6750c76434436184eb0f6d12ce39e900c85e3426465e41699fbe36dc22b8fd6824319d42c689392922191425987730e1a265204dc0070cda048404d812d026a39341518279054d026e00d80070cea048436086430716110ca47866d0c720aa415281690aae026c1538b548137026c930858d008a11f2090c007003619d409082f105420e2c360844312b224ca178c007003619d431c866d024205a464c82a482d318bc13c861d0d4d04863368639000e2f6430881211c9a0a9c09c8997054609bc36e8f6b02d1048672682ab05e209fc13c81208cdb001c655801a8c73001c00d88eb182a4dbc66786750c720a841c586c1088624cc284849109de4c240968ca116de0a9a31cd36f199e0a9413c8c988243048408a8684881b05044ce440b83b6271a17ec40b081a2ca202ec67b00b9006e003801b04de0242178c9f90fea280a130c14117d508c623a80450cca08c49868a1080bb1e1c51f401b8036001c4b5805d000e006c17e82f1000e006c3178279043e013413042f180ba006c00382f10c2345dc13c92ee89671cec4ca42f1800e006c140861100ba09e45b784b3054a04c417844b384f243ac38d84b31266467c2c687b70ae24cb230ed17725dd1846003801b0c0709e415145e582821fd455d44b38ba2331c3f542fd84f218bc2ee84c52432485c2d385bb055d0176003801b0c5e080c13c896b096601740988ceb05fa087c977800d001e01345d586030fc60f7c08785e50cf212443544603a5be104e9528a5285fb12cc02e813100364dbc3ed90630e8e0af440a8273190d0176003801b096625ac13c862f0406112417e828116de2eb402e890b20c6104c2b892eb090604ec34b94110a1d17962768e1d0886)) (q (ReplayFast.packedGroup 6 0x161455b48a595721fb455d48a387be0bea3fccabb15722a5c54587f9141922860f88a5290ff294c0f88ab690f7296c1138a5890eb13bc2788443210921c657481b515c121be54b8a8b079e141a428d0a905f521361d69097259e1ef240dc9ed13ae27dc17c89f2902f33440d44815a20247c23fad0f90fea0e745918b87176a1fb43fc47f38fe61ff600d82288ff348041e788a124251c1e3838a748af306042bc91048feb29541ce8a368fe730641ce8bc88fd70f4c1e88a828e0f1c1c55b47e3873a08a21d5c3ab156d1f2e4f9839d14011c1e5338a8b15721c1c55d889d12ba447a011c023002e003c00f874c8f6b089c19247b3952e283432a8a068e0f2a5c53391e515150bee17d83f58e0e0fd450644af895e2a5a20ac41517090bee17d8a668ee72adc3f88aba8eb72adc3fb8ab88eaf2c143f88b088217042c3fb87f1161d1d4e28d858b0e3a0a841b88189075a202491b85f50e8216b4045947a8ea33144623474796422c9432b8bbc8beb1d042fa431182de162c39083150e8e0c420fac667189217bc0fa474d8eb2468a0facc4920ee07d23a3c2ff29711c762ee8189188a1d2448244eb8832435c275850d0e1e269a38ac351044e533c78f470ba7de526c3de439f8b22201c1ea8741031245e41cf833d0c821e5ca0586648d5305ac35481a68dab07f448c46a98086010418a46698cd2199c7e083ff1f511a9e81e8b7a85670f5415943b78b220eda086d365021a069a309c65506a23f021dbc3b716ed0cfe21e90cb067d009e00f8011004e0524309869d889208e2230c07708c10f6e1ed89548d2f05bc3908ed7255a212418a4677830a32042c883e71a760db2338c20904060c3a336c76911e5192e0f094c51ffd19260e38e288c231cfc8d946038a3621322fac273067917062858d3689f3071c6fb42bb8b820aea0b4c4f902d1170e834866c8b3f15ec8b042fd85fa492a2a8c141259503961b080e481e728cc079454982224fda2a2c2e1167914460fe822889d716344514109866e0422263c1fd0a9113160fe8950862707f4189431183fa0c4218ac1fd06290c3e0fe830e861b07f418643bd83fa0ef225fc1fd199503ae0fe80ea896f081c4f544b38ace31a224fc5ef098d0ede40383b688f307f465444778082313222acbe518cd112639f8a5080d315ac034441f84f22d220abc14102ad06d61e781b488230a8487443dba2624fc200dc7e900350f2e248850927724ae406b43b18a0e280a1d5c4e916090db60c2932086d325e40a089a086632f3418dc141152d0bde2578ae8857b29ac0a08af68567062485d42b195e6050453342afa8ca28c2155c36722890a96104820717ad0a061f18bd484e7146c2c4890483fb07f40a083b1150107f61d581fc84e3145c2e1859e843f0da454f420b8b0e15120fac587083d07ce39b81f2831b17bc4a34169882215ec21b875082af285c1a4834d14ed04d61218d9482431d04a2f411b95ea0504534410b96161fb4586410995e20504532410795da050452f40f781ae132a079cbb3176d03960cb82b3069e2f3a071cb3701522b0a06ec65711be10ca066cdab1f7a381c7a88ed1122a3c5a059c6b51821026e2738b9880f7432c0fa407591ba42bc253405d924e1b9a01fc2b3130d00c61e58a58800f116461d8974800b006c0028ff7000e3fbc018801d0da607ec7f340058036001c7f78031003a36fc002814126863cb41248b34800f006c0188dc91e5a00746df80050282001c15182791dca090459a4031803a0a8c00d8dbf00623f9c02e8fef08b2393c03a8057000e09e47728d4112ea30e401f405d803601747fb8dbf003a0a8c00d800704fe02cc70c405d803600c46df8e4f00ea00740028141054627e431d800721a2333c33a862305fa006c7278005028234c4697826f1eca33040ce86c30e7a3cb4683903d0cee0a1c4c6820a8063006c6df8e4f1a6234bc003809b1fde01747fb807b1e5a00c47b2828f0036001400e814116d6007400d80050282001c13c8d411629017600d809b1fde0074002814100ba3cb41b68d411669026e00d8dbf1c9e01d404d8ff7000e11dc70c801d054602ce0038623003634c4697826f04f23d940ce887b1dc9026e00e801b000a050400386d50556277413c897080eb006c066800680bb006c727801d000a050400384771c3212dc05982871eca09bc5b5401d80ea006c003801d1b9204d46a08c64803b006c6df80071c9e033400d80071a5e34c403a80311eca007400d8dbf144201d400d8d311a5e001c311819c806319ec137803116b21a9c2e8805c803b006c727801d1fee0a3c58882a113b5007603a82050036001c33a864701c60394090809b0d8608e44418f65054a3f5400e8279051647d44ed86231a81033608d81131fce11dc70c407580363cb403a80cd1fdd01ee12480590036323c03d88771fce20cc08d8459007d033600d8dbf04923192059c01b1b7e044c1248059000e0ac443788770896506442184bb01ee134c2874075803636fc7968005000e188c03a93351eca02cc7fb948101e63f9c066801b000e04a4140827f01ba0384772804b093a205c7ee40f38036001c99a8f650c46001423b80cd9c3224547728279043e013408340b3800e188c6248caa80eb001c311801b1e5a36fc72780751fee02cc7f385f509aa046c14a80590036) (q (ReplayFast.packedGroup 6 0x36021d2c5cf03123bda1cfc35506b229da1c4ca8515460f4c52e43098e32321217ad47906750b8e06c85cd09d50a862e694be804b0a8401242d780f2117a155c5010cae3392138c721167103b60d993c081171dfc90987cd0d662e3a012c0ed004a022c3f483b917050436303854505c60b3472e402581da0aac01283b901161fa438d867107fe1d4438582fa804b0bec15583ff0ea2022c3f480ed077231f41cf827105ae009417a945d011603b41dc801b03ce07141c48ae5021a2ba217ac337140627cc4f689f702b6043615580ed0e1a022c3f48b55021a089c1a181eb29ae40ac73442d781da0aac1ff875118fa0e7c138808b0772006c3c983eb074a22d445b808b14ce272c1df82ab0e9e03b43c983eb16aa2a4425787ff12a62a2c39c83b085ab367416a8d7a8557022c15583ff089e0b5c87c81f108250b5e045844f03ce1d5a155c08b01da2d0c3b9429d8b9e4e2a14dc5b30b5a4a6c8c540258e16264c01282d684e316443c3880707721d6442694990e2e099413790e305e233845f6877b29d2060c99541f5a3164b62074c58b0611022e04580ed01d20ee44038b8281d30bec07683b90116201c2018b5501d230d4a2e81eb21f225fc4be8ae90e16089c38d810d1e5a3c7c75582e115c907ae8f58236836b1614155408b811606d40f5887e8117022c85480ed077206d404581eb03ea2d5439a865505ea16141b3876112762224a0f878707ae4b040dc80e7071e07c412b8a8b12a621bc14e41f583d603b4045941f0a0e06d20f5d0f9011703a458282fb01d203b41dc81eb15c2299c13887c70ea21cd43c38c2307aa008c5728b55072e0d7432a83372236162c0b3816d246e022c85c93790cce07d433441eb84e203a457487350f8e2b8414d927f12ba240c44e81ea84e303a40768b0507722c2487e880316aa39b43098ae88117022c91b41eb89ba2d520dac0e9036a275c85490f913ee26fc5aa89ff04e227b20daca0301d203b4a0f90fd100627645aa89d30e2a2742074c1eb01da0ffc0da83f50772201c201945d16aa30d4074825f03ce2a5a1fac1e7157507ae07681b512d20ffc0e8880714061d445aa8c3507ea206c38d91cd0dee51348a394e927c906d627480ed16aa06d41ff81e70caa07445458abb07a624340f588fb09ee13fc2818a0d154e2abc55488cb0d46124445641b5836a03b41dc83ff0f0e2d544e589ed14061acc1e987350caa1f3c0f2895b12ba257c4df9043120624a461186e113e61a248a59067066e1be489041b587fe06d40f384af15162aec074825f16a906d61ff8b5513da13a42578351036a280a1ffcb4301d90fd62c883f487b71a4c28183cf0d661ce425643b181d244d444f93f0875b3c7c6ca824b1d550eae50d8fbe87370eac5e2834317b50e36828893700520e34163865087130e6c584433597f6368a194c58d0c210bde39f858d24610bd651882af14790b0e11f8d8682173bec7e0824b1bad03b608580ed10a10abe1a881b5844e25541e781b5295e2572138c5850369042e07692ff01da4bdc08580ed075a09c40be429b85360f3c1e88ae085374dec584427185f60abc1eb92c10806039c3f483b104bf0f3c35983da82fb22943fc410b821603b4451880482170eb4085825f07ae4d52085c10b075a03b41ec878d08061fa412f94892582439c96190b304ae039c0be82ad0d5e4a9c13882af044e0a6c445889d11421cdc1a887b484e327fc4f690b1137d097e07682fa82170eb4076810b1012100c1eb870682171e3417d92c3055a2a2c54b875b156e089c3d940ed81da2d52077ce35112251fa076c3ad021603b474c83350ea20f542018753058503b607682f50fd503b61d6810b0fd603b485284c103ce43e43f68b0881db042c3f587cb19860cdc85290f905ee03bc5848ae113ae255435983cf01d903be2e585d9036606041cd877f0e7244141e8895b12ba257c4b081e7215e09c444e912f1252217c4f681d50d66089c07880ef05320ca412b8673055a097c1c4888507fe101c3498c0723421e72076c22712be44bc49480ed053e2b6457f80e715fa40f457c865721551f2e85287f30ffa1fd41ce92f50f951fae3f58ab8919f164408687750eee500468b466d8cda525a3f5c10b21f2429455d89cb14ce1fac54580e90d6614644af912f27e212ba438cae30ccd14461ca851087570d749bf410b875a21c428d858b02160f5438e935483eb39041488f1682172d5487c83ab160a43e40fa83ab10e2162c28d810a86130434184410b8216202457483511a264d2c78f822715c10eae5aa84e903ea0eac60a81e711e50eae0fa90f90e0d07d643890f9075a0f643c688cf27261d645aa81f5075643e446f8ae91d4a2b8246fc3d911d6237a0fac1f518e2199c0b3816d12d9237e1ec88de90e30eb443883d50806202461193a7188a23c69a6934919a2069a438d0f911e22c1447890f916aa242c08583370afa21c4584490b866e0f643c69393160e1bf45748ae10caa0d441138f17234e3c72478c4e921f223c2479ca0313ee27b450083510af123c61d68b5511e2305419b87070afa2024201945d03ce280c0da89f691e30f643c6939311be23ae0f389f711b227b246fc4af151623661a88227079a3c42467c3ad07b21e3401148cba87a4d6c81e48c18abe4eb2274c4e9156d1fe63fc8a74915f) (ReplayFast.packedGroup 6 0x9400e40e187ee006a048c2830039022e76682ef1f5d00760488a8103e60d44045822901c20e5c54081f301c22b4c081801d16ce07948db8a2a803b040c19b8a8102822dac0f982b3131202441a88511011608a400e8b7f01c22b4c0d98b810efe172c20794e307a242d44f7895b12c216440d38d1710ae410c857885f02a2073c8b7909101da02ec2bd86f901ce2db4916877882072a040f982b3131202441a88511011608a40708ad308124c8c02281e5145616440818cf5012605945888b6f16da48a421891d501ae195c4a585ef1f3e37b4100823f1e4d040e54080e129c50076403944d076e4c8c00e40e181220d44540808b07b208a2045ca8103e605045b582f916c6022c390927716ce0f4c87481f3150205045b583d30bbe0acc4c4809106a2144404583b716fe06e45c082f916c61c8493b8b670b1210244f380e10ef21cec39f8c8316e202fc1ed8b5a81c307cc540814116d60acc4c4809106a2144404583b70206038435583b4820707cc17c8b6301161c84540814116d60acc4c4809106a214441db8b7f07aa1da41fc83d30bbe06e493b8b6717021dfc1888a2b0b12146c20481710832320c5b6863b0c7e095435b810316e90ed64f381f3150205045b582b3131202441a8851101160edc5bf8b71076602fc2818e2108da0ed21eaca8102822dac1e982f9139a2d8a1e9c2f916c607cc1cb808a876f10244038dff13e1022e1a88b8105f22d8c1e98b67150205045b583d521f22b4c1e883370b8a2624159840f081207cc04881e7038a279c1db8bab16fe2d6c045895b12c2410c42f916f01da15ec07380f116da1a9c5ba43d587a62d9c540814116d628ac20889ee85f30d445c08a8103e605045b582cb05f10ace0f98a8102822dac85282b286a32a040a08b6b214a07ca159c1f3150205045b58b8105660be61a88c3503e62a040a08b6b100e2d8c5b392f901222b4c58882f916b50ace0f98a8102822dac4c4898b07ba2b4c4f781e702ca16444f38cf5175600a41ea82b316cd0f56540814116d60f545c0898903e6262c0f389e7076e2dfc3bf8bab066e145c04883d1220a258442f80ed01ce2d6c0788b750d4e2db42bd85290bae2dc421a93ba87bb2a041ecc14116d643e4540814116d6478c540814116d628ac0f8879513cd0f560f98a8102822dac2c4932506a20c443908a2b013a16a44f781f1218a339c4f34397862227ba1a8cb7f088e2a02175c65727a107ce540809106a20e5c5bf841506a21e3454082eb02822dac0488b7d16c6079451583d5066e07cc5b383dd188a23c426d43d585d60e5c540835103ca28ac0a08b6b0a36162c1ea871d16cd0f565bf8b63073a05045b58b6316fa0f641a38b5b079a3e645ad83cd16c62df41a3809108010e5e540814116d62d0c5be809117020e5c5b3841316210e5e5be8b810e6a0d445b1809115020f5419b839716210f56540814116d60d445b183d516fa0bac2e783df145606242c580e9035e2c441ae865507e216540f394c887bf2a040f282eb85d62b4c8548b6685d72df41758b7f15020d442278b630e6e2b4c0a08b6b07be0e7404890f9258242cc5158ac702a6463c5eb893d055a22643cc444f96fe111e04884158fc62d8a175c351150205045b5809116fa2d8c56981f3283e0cdc28885cf21f20baa1a8cb7d07a62d9c1a88a2b150205045b58415082307c420889e6882b27bc1a8c3d316ce2a040a08b6b06a22dfc5a18b8116220244209c2af16b50d46209833701d62a040a08b6b21f2162c28d83d316220d44569841507b22c445ad934b11b110560a08b6b21f22b4c0488b810af22d6a209ca8102822dac04890f915a615f4588841516b50f4e540814116d6478c56981e5184628aa1dac6930a2a1aac7104337866e050453f4337866e2daa1d2c37109f60984557437197ce0504554433b8a123562195cbb906ba2cd2184c749031217742c5851b1cbd0a8e2e79390846726040a0897282cf081c94240e986120a8c1d281670a36162c0c493ab0b5a0dc4184823307a616bc2fe85fb0bde150c2e7833b0656389ca5e8d1326c2358407482a91972024c61089de84671d2c2fe8189067a08cc15183b50e990c2628d858b0312059c9d585af0b5a1d2c2f783a50a86009411083d5075e0e3c19e933f06110f4e0b3874b0b161c6460042f59bae09047a0416785ea059c15443b98da61b3c77a8f3b0482374219dc3b5096e33ba17ac1670e9617ec1d281890b16150c1dc833b246e0bd491f43b982ce162c3a5947a8677516c91f41678312162c28d874b0bf6150c2e780e902ce009491b911b025a0ee419d945b06790ee6843830996222b3440f4167a236101c2e7858b0a36059c1dc830917190ee63a58b5d0c8a418a184c3090d460a8a184c16706124dbc33384070b16146c0c489b10a86143c36490171aae1d1a0b3c167080e173c3a585ef074a06242c5851b0546104c1e980d9127e04e48db94bd0aee19141dc43d3874a17bc20984070a86173c074874b0bfe17f40c4858b0a3610bca5f93250f4e52f41e985770506111c6e744138b9e1eb4351842f297d101e1d787b88807034424a88ac87ff32e46a9824f18790fd619e837306750f5e58a814114d90f4e2c5851b031226c424d874b0bfe17f49d585770b7a253c22380b522390ee6a1d93a710210ec64dc885b157a)))) (q (q (ReplayFast.packedGroup 6 0xade0b882b6858b05c416244db82e24d5a260c1711b9d12de0b8892a895f05c43d244ad82e224da24dc171232511560b8904e889f05c492a444782e2462a1fbc17121990eae0b89098873705c4892437f82e2248219dc17122010cd60b88788866705c4828426782e240ca0cfc1710c1500a60b88028832b067c7d0411b85861154085c10b023609341278db28237457476c41078b22345c0d381af27de060c51240f78266268a071c17101ed02763ec901081170274203808a813b0ef4045c2cb05b20c8481580cd009e0094045818502ee158ca73809d0b9a46fa045c08b0039026e2b985632351022e06683210206356404d8025009e010416582d9205617ec2f985750ae6158c0458813237e1de4332850d0f6d022e0668321001a040c6ac856305960b6481585fb047a026c02780410be615d42b99055020e20043bc83e9123a19943db850b02620eac04580e3157e074c15e86b909ce0cc47988adc820f0334190800d032a040c6ac82cb05b240ac2fd823d02da026c3f48025009e010483c839a81c738b472182ef1c79026e04d85750ac61ddc0818321019a010400682cb020e038c22380f3030a099a071c107013615d42b1877702060c84066804105960b64815878f23e60ccc1618d59000a2d2c07183450732046a083c09b0aea158c3bb8103004a0c84066804f0082003416582d920561e3c2fd87830f7e05dc2e881851ab2099c19982c3020e41e495e426785960c8416c902b0bf60fa411e849a813715d42b187770206009419080cd00820b2c16c902b0f1e17ec00d936f06660fdc83c8e4d06fe011e1a1835d179d009616582d9064203340238091070a15bc25686f506fa003481586010676026c0ca8267004a0cd422744478aea158c3bb802b088e3e9a227c321019a01042ba85630596203c5ec8777000a03cc223ced905de3f2a19ac5cf02ed099e0488d8f03bd026e16582d90642033402380912056003c30081850136099c6ac409b864203340238091001e0b2c16c902b0c02026c133c02504cd026e0c2833b05960c8416c902b0bf603340068047047a02441be80410aea026c223880f089d026e1908185019a0cec16582d9008e40ac2fd800d047a013c02085750ae6158c3de88110ef20b64165809106fa0c8481585fb0be6247433287b70a160eac0458abf066a026c1f78388813705040e3809b1c11022e0458f98875710440a0833106862cd219dc17105960b6419080cd008e02441c2856f095a1bd481585fb001a08f41be804f0082003c3c786010be615d41a888150fce1fa41d580250676173c2e8880102ee06146ac866307374af4083839b06fd041e5a580e30282041a19dc17105960c8406680470122003c16c902b0f1e15d41be87e707561bcc01283510c0217cc40a83850ade12b437a804f102612bc0b681850ba60cec26544af8ac615d43bc82cb064203340238091001e0b64815878f06fa1f9c1d586f3004a12b400685fb0be6065415490dd0cc912b619080cd009e158c2d2809d059605dc0c280470122007401286c505b240ac2fd800d047a0df4020878f0be615d42b984470936203c40987e70de61de426f839710e5126e0b8832105960b6481586010be60d4440a844f800a0b0c55f808a819b0b2c19082d9029203340b943aba3ba02421bfc3ab183d0b861708c331db50b8617082e51de10d6e5e8869317950a8650c834306aa0d6c51d40cd86420b2c16c902b029203341bf856302f2539c15091be86ff061c0c2837e888f1fa49f787db221e30521d9c3b30a3a00940a085e886ff05c41a8832105b205241bf81031ab2373c00e437f82e20c8416c8351029200a4048826384c60072191c44b0cc903360b882cb06a20c8416c8149030e00a4815878f0646033453d81710ade15a42de8763016e0242066c17106420b2c1a882d90292061c014902b0f1e0c8c2b78569112643ec29c85bd0ec602dc1c791bf0642068c0c3818505960b64815878f0bf61e0c3f4837f088e20043ec823d20f2113c0a08157019a29d41d5c33507560bbc74e82491af5113e6ac80e317e60d7432a80cc86ff00947bc432382e20d441bf8937030e0c8a223c2cb06a20c8416c814920561e3c2e7856329ce013c032844710221e0a032c1710ade15a4032893715f600a2223c17106420b2c16c902b0ac615d43bc8ccd29ce013c2e786c50f1e15bc2b4835125ae1d8c0c3893711263564849813a8117022c17282e11dd111065f184fd17d510565ec880f0a8d0ef608183bc88272c7c5dd8b3687bf0f7c6894411882229c41a18a9288230d541a08a6e88131b1c39e88128803100464d8cb488030b3c1748cf687e3344c65c82cf19f50f7e65c82e91ac50f762c8877887b74ad485482c917ad0f661ec8e0b05ba37f21ecc2cf05d238021eac3d51eae0b3c7a543d585d20b747a443bd84fa0ef21e9cbe302822a9a1e8c27716dd0eb695a837321390b0e1d683d1048a0b0a1e8cdb304823b621dbc53b0ba50ed675f8ef105a63b3a194c171065242621cbc04108810da61e4918d0d050d46081840c821b04345b2433796a60072188c1710cea190c8c5860b0dda1efa084c5ef25c1041e054810702121aec53042f98b4e4b12159c44501fe34f2141cd931e36092c753425583e608060818bb883e7050454841cf855a33ba0b8c3690207) (ReplayFast.packedGroup 6 0x4d1c40791ea8b7f4caca0b949287270ccc0b383928a4f11dc0d843ad875a4caa28ec2f303b90266225809889c337a41698dee89b30cec9e9444190c64cc2204c5df0cd1100e16782e91f1d0f0e53c81dc8753040c6ac43a7a6ce40a21d0c50117c50e7e2ed84e082db05b402943698a0627e219fcac903f22cd219cc4410282100a18dcafd03f22f9a188c1f901522fca129c141073d07e60a08311156e07e41f5825321061fa41a24311a76607e416f825383f2050455d831107d6383c0ee814114ea0d541ca836904a50c463f490830bc90b7e3a08591031207f42ee83e3274e0cf432385f5268e205c9a441ad83121d0419e8591129617d40d68cd10f2d07e60fc831a84a7101c55c41f983f207741a083c302820fac1ca8abb080e0b7c55c918d220907e60a0835127664dac0fc8ab704a60c4416d8aae862305041e18407062229d43578ab907d60e543fd94ef1172222470780f127e10c46129814127664dac0fc8ab7080e2ae41f5878d078607741a892170fd2383ca2088b911120b6c55780f114ea0b76113947e85b7024c2c8829f8a160cfa129c14127664dac0fc8ab7080e2ae41f5878d03ba0d041e18395154e0a7c3f4831103c60ddc7079441117222ec45e889b11ca410c43c8ee3155e29d432b822704a60c7c16d82dd29a23b4c55986030a390c463f481410d5e29d40a08aa707d607741ca94ef0cae22ec45f90431252301c37286e106e213dc2018689092203642e38825099616fc559840f0e0a149a14fc73d0aae1e3490b873d0c7616444db41f9a5a64daa0f1c409247907760fe8254831f040c1eb418b805e08320bec3a702820e82071c91b0d29034613a804901a21014071817d0fb201243c086730092270c18090b682fb012407187810ba2080c3e0930f062247ca071c279009205f41f280e282fb01240be909a81c703f4101849b256a014409880e282fb01243ec80d1080a080c0be804d00a2085c02187d510262de4941818b0ac6026c44b87788317107c0ee417d8fb2126a068c0490a120404248916d257215cc0be87d30fb2078c2d480d082fb040484d40d1836e1bb2024c04901a21424080849122da4ae42b9844310ea1b0437b867d07521bb2068c38b0093040c024817d02822fdc0c580d117b214447fb80d90c91062e35786b11cee2faa0bec17d0d5e39dc32c417d9576040c54f84d90092040c0688bd90222080c24e81b902fa15cc0c7818b22da035c1c583391c5105f65ec8a8b0d060f244af912f02fa2a2c08881d1032e076c0738101053e0e2c55781f9025204b409888611c52376480d882f005a016427e807c82fb2a7c54583c917b2192c1f0817c89b3040c06886f515710ce613c8269000640947b980dd906e19bc05191a481a30124068827501b903460fe80d081bb19c406c80dd0d7504ae677838f07c24caa06ec8191469034633880d90d761ef42db85d10f561c9c267943506d50126081820301a200440268811067204ac4078051009232843f484d9028211045238bf717c62fac35880dd16690ce62c8833889b313640958aa70cae29d226cc7e9101e03440288049194204ac26c8403101e32843f486590dc91366201892311ca42fc54f8abb155e2a9c21b84d915d6039c891833088072abc27e8aa68257203c06880510d6d034640780d1102214342e882030bbe19c406c85c708061f142d8849309d60ca413a867281a31c1c10185d1102219c406c80d1146a09d48cc87c281a317440fe871b0f86461c17c8a3502560344385c4eb03b51c1e1b5880f0e0e19c406c87c5098e2062383c51b0962322237bc0d1036e445237ac14117e91bb62ef925b040600a406b805109911b2637983da83eb1cec39f844704ce1f0a00ec1f500390a8e151801c8b8f171c00e429d853a00720b3c16700390b8e171801c871b0e3400e45d98bb20072011c023003916be2d7801c8b5b16b400e42d185a200722c2c58500391b1e3a2801c8af315e400e456f8ade00721ddc3bb0039119e233801c8d774abc00e441f883e007235cd23b00391ade599801c8d57372c00e46a7a43a0072351d4ad00391a86a1d801c89b7136c00e44c189820072133c26700391a6e34d801c8d331a6400e427984f2007210bc217003909f613e801c84eb09d400e427784ee007213dc27b003909fe13f801c81b7036c00e426984d20072137c26f003909b6136801c84cb099400e426b84d60072069c0d300391a7e350801c8d1b1a7c00e40cf819e007206ac0d5003919ce5a8801c8ce31a8c00e41f5a2f2321417b86250e1a07d2334c191275519460fa801c81b3036400e464380363e9a308c7e917b252943ed460ba52a00a2300c5430ef117fe7d087551fd10f561ea8ead1d660b4c75745fd848a4d422f4c01b1fe90a6e340819e82e305c414d429d82e20a720fac17103e9059e0b8816685c705c4171438d82e20e322ecc17111fd175e0b892e68b9705c440a45af82e21d322d6c1710e150db60b8836c879705c41e5407b82e201ea178c17105e116560b8868c863b05c418e458582e219422bec17113550ce60b883388a7f05c429f449f82e2127a2bcc17123ad15be0b889d4896705c4259446782e2119a06bc17101ad15160b88d3e8a8705c4871452982e249ba28bc1712355141e0b893a089d705c460444e982e227c2273c1712391)) (q (ReplayFast.packedGroup 6 0x1514a748e908653168c38b87190e1a09940b3832929d2491438190088633168c38c8e97282e1df4072900f04ca0ca438142ab97b24dbc3f485ad02821fa49b78bd900160ac418c8bef081a2f649b787e90556163417b86990d1a150c3bb42f7880e1ef2155c141148e17641b88be305563932178c7e90eed0aee2d285b71b8209f43dd400b80162f640a0936f0fd22fbc38c85cf0f0e007620387be80172f640a0936f0a4617140f285d906e22fdc52386070df21c6c5dc815b003a2fac0058be30e06140467f88ef11ea42fc47082bb0df60cc439c84070036071c25584a90d9a167215dc14117c61be43f491790c9e3c0c15d400b8bb605045dc815b087a0bc40c487412186525423b800a85e305042e285230df60cc433e81e710b227e482180930a5e103c2e0401d82822f649b786070e362ee40ad81e5148e17641b881b309a614b45f1801d0df60cc40c093c6803b4dbc5ec87170fd210342c882f705e21c3416f801d04ce059c1c5840a8cfb07440768d5901ce024c2858b7b0b82012c09d460782820794523936f17b21fa42d6c40d080e16b22eccbd90fd21a8a2cec59d0fa116ce35d86711469149665d88d10b3d05a60b486cd239501b6036806b13ca4d2a200c4010a4915e652184fb148113462db85a709a228d220ac41503b910062008f2f0482370a200c24f080114962928ee683df07bc56445259d4209246bf440b8b4a536a1e8c2ff034d011e1ac8047166e0d1c59343579df63aac1248d8684a3091c1288d76843b1014398410d821a181a030c5910e8206248378d3b05720d5c090804300c215e209fc13f02c705044e5413f820627e201dc16302f9000600081030a3648442d885a3130a0f44a1a82a88003102c00082ff03fa16d42d9826907210006000840b00760c042d985b503fa44b201dc2770cfa25ac20581fd0bb216cc28d85a30f86040c10e81410d2a1b0401d8bf117d214942d985a303fa1f0c0a080bf027e04e44fd403b8a361adc3cd803b17fd1b0662e8d23039a323210ec40b0bb207f408185b30b461f0c28d821d17fe2ad435b86c118b91ade35b84a51a8a1e6c68c46b7989e1e6c631421d8896087435b85250b66168c20581fd0f86176401d821d08961adc3cd8aad02061b0609f813905511ade6a28c63137a2314000c26900011496620852518ad1ac608193f68d2b324c63181cd1a55102e28d8521241e102c33ec5b50206156c2b2847f0ad2354410c81fb03b5102e2da85650ad2156c021940108fa040c09c8d4f24c2102a2ecc5b10b46176413c84ce8bb3080c29085d9287a040c2da85b30b6215a42d193f70432143447b81db01fa1bb2336ceb7193a0372334c37d061d19662fc85ef0cb1110e27784f108861b0232cc58908c1192e81889a509d5158e7d082471e510fae2b485650a420faa037c55f0ac601ba324ca15005118260f98a8e8c0314842eb45fd896e45d401445c799fe473c65d458590020b422b6c801243245943f786bd07550f2630483c8896705045cb446186a218021edc3e507b50e260188388876b1414230435986b20ed2157c7f1055d127e27e8732802717cc0094487807a4b9214dc20705350ace04382b284130824378819e88271d642c244038ada12ca009c013093d03962d387dc807f00fc4fa80e5130d10061218d8c81cb039452443eb80de00a21e4c3f707f10af61b18361141d00c60a082bd00622a3215ec3eb078e0f2415e4115822a28e21eec67109950f662568390876b05041a08a98853718ec14d435785720c32181c1890e821644447428b8e820f720dbc359068e2f32091c14106b20d5c507411585962c0c20940dda9e6037413d83d881bb06dca79827d1d86037476081150d963b1208ac1b701ba3b0418183d5014653cc13e8ec318961b6436b83b51d92045424e84a5181e3af4715936d110222144178843024614543ae850f12ca04446bc84d3013a015c75d80f48247112c2378d7904a24fe208ad4f3036e09f418183d501ba3b0476186d9076a048c0518c4b0596144408a41239d8600b401b8d791d7a04e49a6846f1d36144c123863709ca183c71541158146045206ed4f304fa0c0c1ea81b71d863b1c625840105960a2c09184031d8a03742e34403814619bc30b81030d9a100c7648881110e121c46488230d2a1c243c98ebd1026189c236877121e23a6c14485fd1af24c3433645c78146171c75e8037022b031c0888649022a38aa324c4e528fa2b3a2e3c62708da21ca091c1b729e609f4761828b06060f5405180bb18960ed409180dd018e00b401b8d791d7a08c6313823081bb06dca79827d1d860c0c06e83d48a23192441b428b98961274252828a8807097449a8e2b1b923a6a181c26b29e50a2e2518ebd27920ed20dbd4f305d20b3c2e3819b04d63d2a0cdc3d929e609f47c98103059e0ba462583510336368414581b7025a0aa20dbce3b036e04e47c68c130d9e08fc7ca934d1e1906de08180411ab233549fb81a303b606dc014806106063c32145c1110551066e08f80a304fa3e4c125899910d620fc0cd8035059e0ba406180c7093a12942518f8b1f1a013c84984030dae1b2c7cb8f95181e38ec1458f870fb21442324c87d26d9171e13d94f289c3138417482cf19f1138665b82d319390f661ec84e085bf16440c487410206101c16f83f5246e) (q (ReplayFast.packedGroup 6 0x19940fe83510a520f8c0f593d30b2209ec04d8011020e08740b981a6820f10840b6409b80ce0b7c39e855706be18941c9878d21423df433283510a520ddc9e985dd06be07f41a88067208a069c083814501360edc1bf817885bf09ec203806705be07ac1c9835f0b2207f4467827d02060d4403380bf082a139c19f82c3012604e456b84cb07450e4e08182a886bf040c1c9827506be019c1e1435f86be019c2c8916317b10e4e03381fd190a16441c9902b0e761dda1d1c90706e10e4e1af806706e60d6c13a851c86eb18446ac40a7806e028c6b784a5014d0d7e0338591190a4fbc3ba873b1a9207f4815830503ba29e48b183af017d0d6e5ec87e9294d0d665e38bb8868f0afc01443418e261c8c0cf431f85fe4902033c10300cd0c462ed84e281bb090479f406781ba019c10c42519b06093412840dd880e019c407881307ca4b0439e90df27ee040420281fd04d60f6a033c1fd072a1fa403380dd058f061487b822885271f541d140dd880e203c20380670fd23564158831105be050406e8beb05261abc0fcc141179a0ac425987a101e20f340fc429382822f3415881e3077e12cc3d080f10d6a07e644680ec81bb019c06e87e91ab20ac41888407067e05040fe82df179a16445fa85dd04fa2c745f184b30f42195c1e681f905264d2c11a8d2d0a3633446a842939e763cf422686cf0a123cd20fcc7d911063cba033c067153e07e45334067880e06141638e0f080e2ae454f81dd072a1fa4033833106820f0489f83e505262aea033c591030a101c0fe874122460fd4033869d07c206142ef85f4858f43dc40642b782b62d1a155c1dd072a2a7c707833115b62aea129c1fd06a208649f184170e15082e2598a58839f356489f93f6835b164c32a81ce82cf07741298b34827b101c015c167020603740ee81fd035a00ac1058a7902920dcc09e8cd102ee05e4020913f056a1e5c161413d81ba040c0d6802b03ba082c53c816703fa04f4414902a827b040c0d6802b04160aac2ba813d215208648868666856b040c19f413d820604f2155c51b01ba07741ef8103215208640c48870841707f49239076835b059c08180dd03fa0d440ee85dd0f1a420c85081ad0fb629e4312907d0e5a4a2490192490e5614ec29a85cb09b247cc2028377229e10f415b8ccd09be11fa0d6c1fd02920dcc68187e082cf040c06e81dd02ce0bcc0cdc4070fb5059e312810301ba07740fe8407056a1f6c2a34147848236ba06fc14725d90376203810301ba204a034c06903b5037608183750ed21dac13a810303ba17740cd80df21be4e9c633831f1e12059c06e82cf1d51066e08187d9033607f41358bd705524b0408086c883371f6415588730c76040c3b8876b04ea06b4400826b04f61f641de81fd0f1a0d441549393033643841638405219605cc10c8d0f012600a42e0820b083a0ac40fc834707661e84735434783ba2a7c0ad8bee82e7432c21e850b06a20e5c0b982b30051066e3c687d9272620041de835103ba067c1a3867f07260f542d4833f286a066c5168f09050a383a0d6c1fd0bba06b410c434783fa0b24815814b208e0862091c12315420d7c505433da43e17741a8844f059200640a5925081bf101c06f4329a56a086218cc35915420d1c54942d3806e1864252907a8557040c155840710250aae31486230c4a189c15582d30652040c203880f080e078c0fe878d04d609ec2f981dd27260aa4084913f067a060c1648318867b0aa489f81fd0f1a4e4c203826b04f60774864902b06330cfc54e83d50b522aac0cd8f09145a0a1418c8b968337059c0cd835506860d6c77e4329855607f416981030c4a101c5c481ac85a7040c16983e306e90b4e169810307ca0dd2169c33d065207f4314862505a633441b981030bde077411e831f1e110cf619481fd0c5218941698cd103ba0dcc081816706790dd6203880e867b077431483730c4a138406e82cf0bde08f418f8ea886530aac08186270c4a18a42f781dd0a36162ca5f94e70b42203c409873d07ca0dd41f1837304f60f547c1831f1e12059c0cd8ea8863f0cfc3d08319828207e443d42d39ef60772155c1fd0532040c2f9826b080e0f6c4074299820608620e7c59301522b220b8c00b0451059e17482d30cd9037e1b981e2816b02d483040bf8bca2a7c005c14117b24dbc155871b17721c645f7815b0b8a1c5c386800b056210345fb87e9017e09f4338869904ce150c0dc8b970d66037c0c28e4d02ce0f848f5833c82cf2e5c38b840d0a861c6c5dc871917de1be419883cf0f420d0c0b388ef0a5e1c0c32e855682cf222444d8299063e095c0e740df82822fdc1558bd900160ac49b78b970e322fbc37c8a47242a23bc44d80de817f05045ec936f05561c645f786f917ee002c15880bf148e4854477889b172e037e85483312402393205fcbd926de0aac38b870d00160ac420687e90b22061405f917902e2101c61f87c107c253a420940bf80160ac40c2936f0b2205045ec82ab0e362ee438c8bef02b61c5c38685df081a2fdc3f48407187e1e1c35186a1172e0dc42d186b306320e2c4ab813f06d202fc0b38cef282e4cac06f801f00221b5c3d78de482cf1a040b385431815037e15694172656007c00880df1bc637843b3839e86331fa435085a50d461e1c61f83190dae0ca46778687282e) (ReplayFast.packedGroup 6 0x566269804902a700ac070802b1fe200bc0238e4b04363d84147818e809300ac08c8e85009a04241c580331e52191c11082ff0092064a062c02b018a038208dc05b052a52d2062c02b0272031409e411980560464062811b027204f69a6902c823700bc0158dbb02a2001c70a81c30332069c50241198056038679480338056040c01780471c960f5c1348c6e805f00ac0238e4b000e38540508111005e36ec1348f610206038474280330386030c41b887d04ba3fc49a68f29050e383a070c02b020609a47b0802f1b7604e47f080071c2a011c7258d2501c25004062823105fe3ca47ed80f71f420a1c2508b9306c20d241b18a2f171604845cf40e1805600bc6dd81391fc23fa43698ff1269a158a017c02b005e3fa406281d71e51031601586291a4634940ce402f805605d2003c27700563b7c0998dbb1f4200bc09b8fe1008e392c02b824b045e20b443292811fe6040c08880e10466033c003821103163fa47ed82cb018a1dac4dd811481a3074c0248fd080b3189410440498fb217a2023c02b0bd200ac0248edf02623f840968dbb0222011c7f4824f000e016479493432059011e01580491dbe04b46dd81291c2a00b40988fe10222372479480590482040c062844b023220ac416881d10ca083481485e10c3e31647f983170ed6011c7d040c58056199c3b58fa11fe608bc61c928080fb00ac816404984d200ac0948e151ec2028c04881311fc204b46dd8d231a4a012422584591fd2084c44b8f291fe2075c0b04049805604a470a8f61014602440968dbb005a04c47f081111a46349408d80491fb6120425082131e52031402c81d900f90126015812d1b7604a404880c500a204c41018fe10206012490880d10532364428b83a481a303f408080f909d615f450681410af103160158194809300ac0988129023638547b080a3012204b46dd802d0222127406880c5107620bc09e8049053104f60158dbb032e50f42c7807d00b23ca491b823481a300ac20c812902621f1437580911c2a070c742831f0721012601585e90206014410181311a46349402480d101f213ac24d902d0fae416208dc02b01223f8408d8fdb104e047e0818338823700ac70a8fe1081e12842658aa50282040c5f041078056112c22b842f1fb5038601585e881bb00ac07040bb9baa037477c4055a9060862015c103005601540cd409b84a2360c04d85991af5026e1278dd280d336b46d384a51ac9019e6f98f13094a3c6202ac09b02060c1c3428170805702ec0818067020e040c0ee802b00aa04f2015c02b0176040c034835103ba05040a982b70a7e291a02ac02b02a20152015c0bb0206019c0158107a94a05c2015c10702b2047c081802b00ce09d408d816682b3041c08181dd027b048c08fc069022200ac13580671b663d6413d82751c1a04f476c80a315123f02083c0bb020609ac03381dd03fa0e540a082290f1a511c0838bf3036e39f408f83bf0fc21d0c8158bd6823f077408180bb00ce07f41ca8229288e05040838bf3036e0f947d841078176019c0fe8395294a08a205dc10302e609d409e81030056019c085833e814f13ac8e04069827e040c6ac93f7013609ec03381dd058e42a418c8e0d0056019c08f8db280ab069c015c27b097e01540338e0d020607740fe8df105ce0b3c6f38e0302920dec1b98407060e325c01591b91c4a093415a405580aa0ea425f81dd00ce02ec08180550a8e0fc405381fd06a24fdc04d81a503460db420392e3037242a41bc872d269e14ec0348476817701541d480a703fa42a408340a78206015425f806703ba0bcc53c86b1034a0d446ac837306d901560338111014e05640b6827d027204b480c8e590176409426a93b100aa016c3cb8f42817709f403380a7097e02ec6ad8d5d020605b40ee863b035a41dc3b7809b0ece26dc7e382ab054106b60338eff03ba409c1748fc682db056405384bf00ce09f409c8eff203e04b480c86151cb21b4c812934d1e86090c2f3844082b309ac03380a704fa3dc2053c4bf04d6019c0968139014e3ad471c8f6d18261b3c7b9934d1e0e08fc7ac40a7814e011425f8067027204b40818159093a128c98b8ef3202e353472a816d1e7234b49a385ef0e9610bc4548587012610243bd81ac82db090c0b64159814614440538045097e02ec0338139025a040c08881dd0006031c0a0803502b232e4733823104a63bec04d8093165e2fca053c26b01761a2409c812d00ce0444483835f006e029c9f480c7014638e2053c26b00ce044441d88c9137a112c0538f6d08a61b3c7b78f730cce21cc66086250e7a07ac8f8435f80ce12fc1358f671dda394c337803527d220dc43e825d1186404c9a68f32858f07f41ca8549058e35621adc35b0fb50c6e01a83a6860f019ca538170855709f4081806708ea11ec23484cb120e15dc0c8831a82e305cc854817102820aaa0b8c39503fa05c454f4007805e001a16fd2a10429085e1648263042e00a210ec3f9033d07ae10e827501360ff40f584070c2208620f5c06703d6077210ec3fd00ce077413a8373033629e20f5c37314f105e6a4a85b11a0d05ce04d821882db18dc307409b80ce164404d874122f206241fa8641060d026e1af81fd0b7e026a083d4170759026e08187b900ce07f4467806705be1cf42ab835f0c4a0e4c3c690a11efa))))) (q (q (q (ReplayFast.packedGroup 6 0x2fbc3f48359042603945f38055153e17245f98be30ca60e844ce8395003605a42aa8553087610e415d81cd0382030405e90f3091a050c233900e8287040c5f98be30b0245bc47c8653133e266c4ce801b0fd21af435f81430df240dc2839195200e2ee4166868d04123e220a1c2f70cc2099c80586e921c21c0441082ad02850aee0818be317ce07142e341c7820603745f787e906b2039454f8be707422f8c1ca87810d5e1b343ef8571038e49342e386f902a2055415d8a47264e41920e3c10301ba2a7c0e3801a82d333740e6852481cb040c06e8be700aa2a7c2e48bf317c6194c2c083a117d6122c21b80e517de1c0c0b440e5820603745f18beb086e1754287805517e6194c2c08be7074226741ac83950fd2146c2e7833f236a351c233908304a21abc5e68af31a1a1cdc0c0855880ab0d641ca87e900aa0d8438d87810eea02bc850866480ab040c1ac839500aa0d641ca92190fd216441c887ef2432101408490830e7a089482b833d01ca0cfa1cac103017d0076223801c87230d442b68358871f071c6ee42f182062f643ed873d05e10d660818bd906b60e341ac8684871b040c368437b87ee4fba1acc103112a040c5ec87e9210634e43ed873d27a6213c1ad83e50b220efc4d9837706f60d648b1871f0e22113c579940517d50dfe0818bf486f7040c1bb801b06f30e745fa437782062a7a1b9d05701210dbe08187e91a010db60818358824b1dd43bd873f07ed00ae015812486cf00ac3214361805631da153c02b054d0d7e01585b280c300ac030433f8056454219cc02b0b09039601580e4864300ac1ec4319805644e20fac02b03e90c5e01586a6860f00ac33942e980562b52066c02b01990096015802485c300ac17042a380560a8a14ec02b05390b9e015865085b300ac60d42d180560e32167c02b190d008e0158022858f00ac2d740058056001215ec02b05a10ade0158fc4856b00ac8c342ab80563a1a154c02b238d0a860158cee852b00ac3c1429180561512143c02b148909f601586aa84f700ac16c42778056270a13ac02b283909ae0158f6a84a700ac274425180564c7a125c02b0d89090e015893e846700ac422422f80561d6210dc02b19610436015810c842700ac9bb4211805639b2106c02b16bd07f6015927a83d700ac88b41dd8056398a0ecc02b1a3d075e0158f26839f00ac79041c980561f0a0dbc02b0f8106b60158d26834b00ac7f141a380563fda048c02b0121066e0158d1c833300ac68d419580563f320c9c02b1a29063e015838e831700ac7ef417580563fb20b9c02b1f3d05c60158f2482db00ac708416780563b6a0b0c02b1e1d05660158f9c82a700ac1c8413d80563d72095c02b1b45046e0158fe6823300ac7f741078b1a19745b040f78922482207ac02b29110386015832081a303445508367141503460a082bc818f3edc7de86d91f85031661283b90761027601586710122036408181cf005619c4351809101b2366a03fc02b0f0e06e4095405b8d9e36b202bc47526464c5ca518666809300ac4b1404787ca1652019c02b04ca01644e1402f8206202a016c035218100662258512800f040c00382a88017112c56b40078056002c6dd80471c96015c017802d1fd2001c70a80191dbe00d40508111027613dc08189751512218c43581c9108220fc41980c700fe2cb41eb845108ae079407a86b511b5006e015801a801700ac09c8fe1005e001c00c8091008e392c70a80a1022200cc794811b1fe2002c84280490bd1002e01580070032024408880471c963854050802f02723f840198f2902363fc40168fe90c6e016c76f800b0716012436e8ff4809300ac01780471c961f647e88291031d002e32285fb0bde1854103803501420444269844f09de124408190c10636218c4368141001621044808b3101ea1404054865a806700ac09c802d027900be015802d1fd200642f68ede805b00ac00c8edf006636ec016824b1f4100b6015802d0bde00bc7948237008e001c00c9123006636ec3138fdb0c1a385476f8e4b01420444108831b10d620cc56481e5165900be01580331b7600b43128ff300323b7c017886525023e82017c02b008e392c0038e1500323b7c0198dbb048220b401740338056006476f80471c96001c70a80a1022204e458b8fe11e5201240198ff0809300ac0238e4b162e3ca409c8fe1005a189c07b8fdb000e385402482911fa202742f4404989422e72019ccc5023500b60158d251a46067479480191dbe3314015802d1b7604e47f08d251a4606747948007003202440238e4b1c2a0284088811b1fe220d442390a51c9900b601580471c963494691819d1e52006476f80071c2a09040168ff1191e21dc419802f832a2cb2016c02b00323b7c6928d23033a3ca412080071c2a011c7258873089617a49fc86ad105a3fcc63a8865277d00660158d231a4a006410980e0803300ac0a9804902b2001c70a80c51b7600b40238e4b00ae0464742804d005e080c0888fe901a200cc794934911064d941108019062e3fcc1658fa10bfe059c7ed816100fe112c083882709720f2a0b0c0a102c1059e01680570142115c9fc8161905620b441888411072229c07a80c303ca0dba068c02b02a605640238e4b018a36ec02b802f000e385405081110c6a40447ed845727f220ac42080d101e9) (ReplayFast.packedGroup 6 0x40c09f80e11369040e1318102856b1ac41a88089005204b41d1412786a201ec022839305f6033c09382b5237a02241d242b586a2011415a42fb87be01ec1c981110b9e03cc98b812d049605ce076877d0e32039408a86551cf23eec0b98e071c823b4430d81c383860bb4146420f885e47543c382a281e70f7c02280f311521c941879413062903ce03d8787098d01ee10794bb00f603ac232846f262e0d4407984db1452064414c40f38b0e1a3434c83e101ca0d4445586b1011203b401f839b0caa432c1c78fb480f752ec23780450d1a4c44107869907be0d441f487ad0efa1c641a0801b00f603cc1b38ed91cfa0bb412a407b80360d442c3851b09b6102417d807b022a0d9c7dc8ed91cfa0bb41f143e98b0e4b5c13d825487c72f0427d80be87c31c6423043df84f221249088587008a18d498893170f460bdc0e487850f02118415e43db8f521f121ecc275057a197422343d7a8ee064a099c34d0d6a04ca1eac203040e02721e9c13f0a0602fa1e7c1bf0a0202fa196c8c1053101be037832d0ef10f2e15c82a48787006c05e43bd83a20a621bfcab902820dfa1dcc57f10a645ba179c01b05e50ede0ed8298876307441d7c11107510b462c781be853f067c199829e843b0fdc2a1821c845f08bc16843ad8c7e18ec27942b194b6050415843a782ca164467a8028874b13041d1ccd505310ad615a870b05310e860dc8298873f0b04002439585b203b21c8c483037d0e3e05f84fb071b07340a08aae87131e040e4437b9c460b021bcc18506e907be0f783088057120401581be86eb3354305411d85de04721b8c27909950dbe21e81be83e70e640f9436189ee140405542dd86c2085a162c26504c60b12099c2dd0282298a081c1330121034608180d086db040c5ec432982060ca2105c1030415048e081812286d7040c304403f820600fa08ac10302290da608184b283c7040c0f1436182060da21adc10308210d660818388869b040c707421f8206087a079c10301e50d1608187a0867f040c381433d82061f920fdc10303f509d608182748663040ca72432b820652f2054c10301510c7608184788623040c5c4430b8206412a184c10316690bc6081899c85bb040c57742cd8206204a164c10315250b06081880e857b040c40842bb82062bca158c10315cd0a9608183e8853f0b0419042338466407214ec53d0e610a562c68854852708149a584b71209099e28d800106d5098608182b08433040c5fb421782062f9a0fcc10309661ad40fc4213812606fa0f4c481037d03a6081830901d2204414e41a5834a0fcc7db4163872e2522072c1030c7102ce24880aba47206fa041c1030661004e1f2913f0206006c0098083028242a454b834d037e1cdc87a893b113609dc1568a0d1c1e0d940f44013820602ac152816313f20dfc081948317e6423c52381bf0036194c05986af01ca04040099123017e2f341d09149091d039608181bf01661abc00d8bf3211e291c0e68c11084502ce081801b17e6423c5238e7f19b62f3408080e5016607320b1c3e5227e058a0e6c10304c22a6a0b1c1630327040c523416383e20dda055c0ab0326020c3a781628327040c84781bf148e039463c80e702022fac24f88e7230a10cc59a41638f26040c07a88132136040489b411f813603b2055c1b907ca46e4358408387ca4b0408190a907ca187439e923d045e09dc07a878d010607340a0810101fa48843799057023e18ec05583990c121b54076821703f646c41d840ab87ca1cf491e80f50202415c31d82770de6488407e822f256a085c076812d054d020e30e80830cee44aa041d12b0c3a02ac0b181850b221cf42ee81bf07ca529463c923d052614140c983ed010634120c9c0831a6502ae0a089cb0c3a05040df8a9707ca141454583c103ee28340c285910e7a064c0ca8513073e0c4471185bb015507360a08ab70282520c55c401382060f940dc878d28a2124463c85670a42147c3f285d7089e139400941c7866a0c740a18b4483831a2404841bf82060f4a0b4c103102600120a1c73d0fb21af435f837a81db040c72640e582062e5a06ec1030a9103060c48183059102fe0818370817b040c1a24055820625ba00dc1030fd2006c3ed8055057a4dba00dc103003602fc5ec82f10b220dba00dc05501821a7c08187e9017e2f6439e80bd27a6213c3088d39071a0ddc1ad83bf1366006c1588bf5073a0db4388844f17d603c4076885d225e0b745a640bd820602fc05e8bd88183030408180bf06e9030602a80d90182040c05f8b4d071a0ddc5ec873d00361fa4427908327a634e44418227038a0e3a060c103017e0e341bb801b01820de41b640c1820602fc5ec87e900aa03642688611242e1cf4388871f0616024414d8557043102fe0818055067202fa02ac0dd00a902f63f4908280ab040c05f87e925c6040c00d8a9f037e2f9c4ce805515e608646ac858f012648dc5e68181172e0f348f7829f17d5015608180dd06b20e543f4899d01ca015414a85cf067e119c35f826680ab040c07280dd00aa2fcc5f186530b022f9c1d08359072a1e043f4821317de1c0c0e380bd0d120bdc37c8cdf11ea410c46a893d08b6154c3af80c10a2a45f480040c1820626745f9878101821af435f85070655030608187df272e400c50f85c2817b040c0e380dd0e06)) (q (ReplayFast.packedGroup 6 0x73e23e81be839b11fc0df41c7884206fa0e2c46d037d06d623781be836710640df419f883a06fa0c9c50d037d060628581be82f311c40df408f811e06fa0b1c465037d056e23181be82ab106c0df41478cba06fa0a1c65f037d050623a81be826b11ac0df410788e606fa044c089037d03a62c381be817b10fc0df40a98b1a06fa030c351033d01065b48486804f0d5c17a824f0269004e3c382a30d8e03a2000c14702820aec0aa80270282000410c81790036004c0548e7101c9009e0a383a90282334c009800104321d2417881790312041c00d80a901ca16442b690c3236e33d4886815100e2010407681bf0cae33a410b8509004e05941d3851718be12642b28060804f430c2c88027289501862ed8143060500060a0801302f206240a380930002018498c8cd30af606fc88683a880c30004009817901261d043e38189020e176c00d8141040208a41ce837f0d8e334c2bd81bf087a149c8614001802605e404987410f8e0624083801b028e0504030820104520e741bf86c70d66000447a892907521ae405e400182820804669815b0b8a006c114839d06fe14ac8b786f903020bbc19b833f292a000464f4061828205e404980132632334c2e287c702c60dfc1608519190a256c37c90430a5605440304163828e0ea4049801302f21c6c145864f0776050498c8cd30b22041c35c8b7b02c6085a0c0c01b02820804172822882f3051c14c4107820e0e320b1c59b037d05861669446820f041c0aac3a9028f42a40094107802642a4083412780360e2c16081a2820f050415d801b00260a640c4910d01da0bac0df40f18fb20b0206bc28301ae36141228ed481af08fc0a3406d80da08e2049c3c301c9004e041809301ae03940788013020e0e4c0aa88e3024d05560a086f903ea435c66941278282064c0728013003640bc49e9043242a334c84490d7282e09da083c09301e205040838127211e064a083c107124e240c491889b012603c400980d701ca006c041816102aa537c1df84dd01d9055635789271206248c47280bf01ca006c1c6838f02a9058608389271206248c4728093017e03c400980d701ca006c04189ad071a0e3c35a8155a07215345c280ec820f024c07880130282041c35786b5039a26b41c941078282006c08382dd02aa1b92083c107127623940a08093017e03c400980d70bbe058c1c6838f255240e4073843502f206040c98161030a163c2da8577061607820c0c38f020e24ec4728093017e0e3481c85552552039c44d80f10106035c072873706a606041938325077e0ab46e681eb03720ada0c0c141068905e607380f12136024a0b1c013020240eca6f85eb2135041e04980f10026020c06b80e50e6e006c08383d3071e040468385b902c206d4076416182820f5a083c10702ab035c072865501d9041e00d86e481e3020c0a0821901ae039415780ec81af024c00d80830282035c10c895512ba2274184920104be53e40c940d78726024c84780830126035c009814106a2064c0bf80f116360c241a782e3071a1ad400d80bf071e0ecc371892304ee226c47282ad2072154c3da40f18126020c06b801301e2143404981410326334c0aa838d0d6a004c2c685df020e220c11a934b260a3242083c09302820d1439e948321be0ecc2e981092652332412840f1812605040c98cd302aa1714041817f01ae0e3435a801301e20c241a2834f02c2058c633810682c71634a48847d00e2103c1dc416182820d140c98cd302aa08ec083ce69282609da078c0d70026023c0068013020e08f400881410326334c0aa8309068a0d3c73493cd009a0a0c112837281af004c2c6873d02820d44080850b087a437481d81790b4a0c241a28883030a0bf40b18193072e334c1a781551cd1024e06b808304c20f340c081b301e2006c0a082f1042e47bc1c683450786039404988012432533c15486bd0d7e0a441d5868d04f23d1c755821d05de0952049c08304c206cc0a083c301ca06041e680d7042e47bc1c681e7027e03c40b081c50402050417882990b1a432c2858093163a041c633865f27860acc0e380290ed61aa20e2c08304c206040d983cd01ae050410b91ef071a05840f3813f06fe0c2417881e511fa064c16d80e482c3035c1d9837f02820d14184826101e2177400d8083037e0f3c32b86e71246249444d88dd208642bc8f2829901ca16440b0851b0d2e4d2c100839d000e075c94c90ce82c306fc0a082170036334c19f8cff038a129a06bc08304c20f3407883c301ca0ea414c814106120d140fc838d0a124aec11a814105e20ce41bf80d704020e741a1816081af142495d816501ae073c0a1914d1b8e04b446041cf89f2073a0fac6f90dfa0dfc0f8c5d10ce20e220eac5910ad903c613082a50036020c0a081b303020f340f881f512aa258442f83a903aa039c078838d092240f428492b909e206fc07b93832022199418483450cae3cba0fac141043107c60a0821900362554359895f11d224a405f829907524e341c680bd803602f4072814105e20b6c0df83cf22d603b2093c1f1027d040e90888490b0e014431a9311040609e408182530e322c6c0fa83d90ef1040e13c80510c6a4c443d182f703921e0415e40f38656335a03dc07b01e6024c1c940f3808a083a03dc04507be01ec0798127115210b43188177056a) (q (ReplayFast.packedGroup 6 0x31ec4638d651b2e128c33780e3000507266d48db1015a36b436d8db302561e6c0e48d65094600d400192a1023907260948cc10fa607241bf40ad985604ac61480ad1b2e09fc13c8d651af6028c01a861f05de0474100886b0a0620fc089420d803636ca104cd6b1b2e09746d74201840231820fdc20105190766100831a81a3080406841ab84020b4a0c6c20119c50626100835a830708041ac415d840222ba0a6c20112a50526100821e822708043e4410f8402219a079c20104b1037e10093ae81a708040ae40c38402030a065c2010195000e1008002819b080455940c98402283204ec201059102661008aba803f0dec16640138402034c265881906d6007c070801f0026032439f80ed00fe034c26588190bf617bc1a893e10e6214c42e68425036613342d584950526026c02f8099292600a200fc0d3099617ec2f7807f053a034c265804f019217bc14a80130bf21182009c20101920dac06984cb103217bc1a881470026007c027800b052a079c9fd85cd099a16ac94d84b70199004e100863f01921cfc1b580d3099620642fd85ef00fe027426685ab092a03843988425107a004c086409d8bf617bc03f85cd0139032603f82cd0191034e09f80d881930804076837f06d6491c07287f70dfe0d747e5409d8e62038200fc4cb003e1254a5b8d7480ff04fc008c011055a01fc15e820100220a0c33881f9058a18c437c82ad0fd2103c24985d101b246bc03f80e506d6034c03880ed10320d749cf809d0192250c0c688d50366117406dc4370719014e2d585b11b8a043c13b84eb00a5034e1a88011050619c40fc82c50c62124c19d82ad092a16ac2d885d101b246bc03f80ed10320274064818d036614c421281d70526026a064c20920ae06aa063cda9022638fa03fc20106d6004419c85d10ce20d44063807f041e0f748d78ca719a2206402780290292053203fc5d10ce2092c10080c701b64fec03f836b0672174438c87a7270a08ac06f8913029901fe008867106a207d417b87850f8a0be438c87170756036c976800b02ee0a542a1818300fd031e100836b0022006c338835121ca031c0fa82f70f0a1f1417c8717270a0eac06980db052a150c2a3801303ce01fa063c20101da0dac00883390ba219c406483db235e09d41c5837706aa1a4406340c9802219c410e938510320be41834011819209a409f820103120dac07980110ba219c40c980d90476002c267835f055632bc0d583390d2208320d5c20106d6039415e8277041a0f0c099418984020dac008810c829b1a441c5820c828b0514014412385a2162c0f340f384020dac008827b04d2032604e8011083e0a82060c1f1057a0bda03fc0bd29d50046008813f0325014e2dc85ab0b620df4877923c80270d440a584b72655004619b85d10ce200442dc8385013a03248cc40118f0e0cdc0fa80130962014c19b800b096218c437881e70e5e0044028804526560274129829906fa32240fd8dcc80a71c64079401383ea053419b84f70ba20d4402987190a82180c195941719ae004c091405383ea053419b86f10ba219c402981770292505c115831f01820cc4267809d0b6216ac248837d21de1f9ca2582bc80a70cdc2e8867103121c5c02985b1243e133c06d8229270a0272029c3370e2e514400c8053003209a409c81a70442004403f829880a719c42e880d924860d4409c813100a6069c0538298831308041b581f5029a0cdc15e80e51f020634835865300b202740c482e30aea0c2c68181ab0651062664581d905da32b20a6c3370de213dc2e8855b03121a8c3d382e50e5e162c175814d0aba5144091c48904020dac09180e50df2006c329854f127623941c6843709ae1ad41a642eb84020cdc0c486f105ca1cbc1b5858b0246039435186f9003613dc99582bd0ca64e9c2a786af22910b9619b86a30f4e06242b0855b0bde17c4319809d070a0b8ea2882bd0d860df419e421d84da02720c4c76d0d4505d60ee81751d260bb477c40258312009210dc21b04390b7627784f1086a1abc22f88d30dbd0b6e320832285ab061c04381b082d70594014816b011a069a162c5a50b6e072215bc4ff07190ad605e81be856712ec00a42af8c760c8a000c34d00020dda113c34d044e020a156c1f90b6e07d2118c3230c7e18ec8a640578462015a04cc05f013108fe1b781810399073e0a3823e80f7073c03d81be8553067c01442a38e9217742fe429189220442141c0d907b9097e1b7818109e5094e2c8919c83f303640fc40f981f200a2127c63103cd091610982d12419090e1b781ce847f02f40e7423d81520dbc0df411186de13ba04bc111012d08b6088822c8033044400c415f8222057a09fc111072504ee09d813e8327064c09f4181830204fa047c08f027d0226044813e8427084c09f40d981b204fa11dc509027d04c6098813e826f04dc09f4129825204fa097c12f027d04e609c813e81fb03f409f40ff81fe04fa080c101027d03e607c813e819f033c09f40d581aa04fa043c087027d0236046813e81f703ec09f412d825a04fa114c37d0589022e16a812a808f06e40234033806603d2012c08b00490866103864a842f1cec1e4420f8ce2090a100c00106d107e633888ac83eb19c418c40978896025a0f5c44b0855079e225843083cb112c21641d78896199a0dfc485037d) (ReplayFast.packedGroup 6 0x1a603f873080cb0c8c031c2390135005e017800f00ba005c03440219c4a395c74a901f1df60bb406f4017801e0174017822d097a02440588021001e005c03780dc80b70b3415e805b03e1002e017804f00ba018c005806b097a0192037c379075d01ae031800b009e0174017822d00d3033c032c2630121018e02784b90a720792005c063045a013c03180150bee17bc0f285332126002c02e824b005e146c9b885db0262029c01fc37f027203b401f865700da02ec153879b05323cec8db822680c7002c027805d04960dfc01784bd09620244103826500c604e4098806506220b34160878d00d212b4324406984960b0439e878d040e013c03483eb00de0e041c3862703c648bc14d406980d606c4139828680cb03b432b800b009e006c00290230c4e075c0f385432115018e04882070032176c1d78219014e18041c0405f86220ffa02ec62d0565016e318824f002a1c9c03f40598ca648cc02e405187320002023c775209a0b02017c819005e4844081804706fe0164345805101c901660179211008e016466180e480b3040c3a782cc80a323b40a44047853200bc08180470c6a0144908801504ce0dfc05f869301da006c07480eb04f209a485e80f526960b041138f42808f00bc908863500a20054081826701da034407480eb059a006c14c90a92696089c78f403f80360b3401f816880771de40ad8576805f04fc017403989724ed2017c047005e03ac028863504ce080c01c8193097212c401d81e70b7a06e4256829900a218d40918187207d00e606c80390275011e01c802f008e016406c827904d21bac1e8815280b3355431a80510246080c0c984b903ce019481f4047805e03ac1338047097212c41d085bc808f036402c802f00a2080c023805b04d2063c19082bf01f20f2a02dc0fd04d20c72023c039005e016c07e8269008e054a02dc02f007201441018269064203d4023c2ff00a900e6096802f01d600ec02d803901b200bc07580510c6a099c10182131aaa021c0f382c70052017c2e680b7070100e6075802f0072036401d805b00a218d41018047299a017e1909115068d011e0288203002e011c14c403b80a2099c10184b9096204bc8af805e807300bc075805104ce080c01d85cd22be00e4258812f00bf16f405384ad010e0a6201cc05b00a200bc01c405b81b2016613c86ea807b08ec489849100c612b201dc02f00a218d410181e7011212b401cc0d9040604b4134831d222a029a017c02f0076064c01c403b805e06cc3c787870f1a18d400d82c1007a00ec0838ad1073e1ca402d403d8f0e1e3416080590c6a080c199802f017a06cc3c785b7095e051c27691a700360dfc13c82b7046500ee3c3878d0582006c10183330f2200ec01e80ed01ca195408c805b84f200fa02cc02f036618d410183330f0e1e343c884bb026a07140da801b073e0b0401d803d007f03b41bf80e50caa408a01ec5bb0b4e080c201877a8077080c0928c6c805f00bc31a805103ce080c19987870f1a00ec31e81d70e420b04845403b8f0e1e341b680ed0cae00ec1018333058203b424e82cb1bae3e4403b807300f2036471280031076212c0698e9526ca05bc7e0865901a100ee3c3878d0b4e0c0417f82b91f4a436c01f82c103ae3f02017c63500a2079c076820306661e1c3c680eb04ce0db432b803b02be025c956858b03ae0394017805f0c263f043a58157013900ee09c803981b209e43e24037834e0372019c83b106e2da443e85e30429002609f80371aca00cc6cb812b04d209bc6bd8dad006a186c01c883b16d20854045838506fa36940048da90262077c6b581d307de0aea004c0331b2e09bc6d682690d9e1b646d780091b5500e601b8d650066365c1348d7b006a09bc6d680c3000602846b584a3026236a201bc03304da365a019c033007636ac01b803b1b5600f46d6803304ae04ac6d886170f3601646bd809101c600e41778129021e0dfc66083ef05ee1f646d24059825636c43cd863b0cde31ec3148d650646028c0d58da700a20714056931106fd00ee01e8dad0cde095c09586d91b5204c409b8d6b1aca0244052805926ca36c43cd81ab1b4e2064165803b26d9016601e8dad0db236a40988d6b014a04dc6b286d71b6600cc0958d7101da4fac32b8837030221f46578d431b4900f6019812b0cea09fc13c8d651af6028c01a80c310762da408e8db10c5600dc6d590c1276e026c323820e806f1ab410640339b5e00dc6d486cf0da636b46d58279006500de6d78257026204dc6b582091aca0294442883f0186000c01a8037093a35ec6d38279142636b43658daa806700e412b8c2b185200cc6b280910146188c061819d106e05ec6c440399af600f401c80351b4e35c46b28bc301b236a4902877d0a7202b46d7803384fe016a004cd7b025636b430d863b185630a40d090850d02415c6b2803500b20854434886b116220fc46680691ad613940588da90db6128c0be8db300061e6c3ea85051b6226f40198da7001205e46e240698342359401a8dad0c360854435883f01ce02840798117018e032c24e8069045a071202ccd7b02560bbc04580591b61038e31d81c901c60244311813f06460602107cd7b02560bbc04580610de236c20e4c63b044a0244071c13f026d02b609f8db11b5202b46d6861702561e6c0e48d7b0c52)))) (q (q (ReplayFast.packedGroup 6 0x4b402284ef0abe15cc2b8802f0dd620940ed824f02921de4072402f80a6124402280d9005e04b407b8dc704fa13bc2b2862d09860d4419a803c80a700bc028c4910042014406c813b02020cb48a6405181da4d2404d404989fa0e3201bc34d071a4f441304005800a04b41098291006e0e2c024909b05310126302808f042604b46578455053100de002801b011e084c04480d9003203b4029804907ba132c802803706fe1a2434d869f04de01440008e23077e01641a8829f04aa0d5476986f91672015a02cc39904aa0d4414f405181b201241ee837f000a006c09682910032127434880391e02068c809862100a239ea024c0530152001400d812d0522023c109808901b200640a081550366058c024869100723c0471481a31cb60ab48108615000207ec1cc837e80930064000833900b21a6c13780490e7a17741028d2d268e020422482a30aee4c1c197830c80930ce41bf873d01da19341a8805700920fdc0f9405986720dfc39e87c50dd6024403e805b0c9a004c1408d2c80a700140968291011e084c06c801901da039432a8053028205540b1810700b2177402e82cd03f200441ea8671058a16c424a84930676141c149864c80bb03b4068801b1f81016600d8691057a4082029c01b01b20f741bf82cd0532336c3488f011c52049c72d9013000218841cc81fa803300bc1b8400581da006c00c81e9005e042c00c81e9005e03b401c85dd000a19c416680a90e7a06fc2b98565120a026a002c039000200640f48155005e001407680d90f8a1bac062809100fa014c1bf82cd01520ad402d405381b200442628adf027500e616082bd03f20044338871b0589006600280b301b201640178155033e00643e28091004e00e4160931104e900e600280b301b20164017815501da067c00c8091004e1bac3e281790bba000401c837f059a01740a380d700b606b40ce403981b200bc048820703f24c4424a84930072014c09d405d81da0dfc166814700b6001c16c86cf0332067202dc39904aa099410d4027803603b4013869104ca016a00cc01b016603b434d801900b61a44013cd611abe0674013405ba7a60cec39e9380803319c41bf869b01da0c441668019033a051c02e4059803602cc07683dd0996401402c827900be18f43208147059a016a02fc2790d360dfc0769079015207342b985710ad6241402ec00106a20b641cc856f042e095202dc7df0d22009e7808f4504823762002c00101da036400d8005009607a4017813b2686009c15383ef195e1002025c109080a18ec14d82250096132a002c001052212441b780ff020203ec0fc837f000a0b3416087d9015208f40a3823f0c4e067c1174005800a0e6414c89c904aa016c6aa82a880b70b4410981cc80b3168c2d884c880af0a1c00a404b805e024201cc5430c7a198a01bc0a9039d008622280ff09dd006628f814700c1005e313805702824c5c0098322801b154415883c10415002e00b800b001a06d409a920d01b9005e1d7800d801a002c0da81c5005e047a006c0ed0016006c0e281b5026a00bc00680170a36042c61b934b129648dc15e91070531005e006800b032606d409a802f002a013c2a582870bde531a006c00b032606d4318877d002e22a400681a7046a42a414c40178016064c3be80ed003607140da8135005e146c0e38537002e006494c810b186e01b416640198a3603b400d810b186e04dc16682c101221d943c680b50525005e07690e50e4e069c072811504aa19541748e7905da3b4200ac0e1006d002e00c80e5001600bc32980170042005484986310095008600b805d003203943298581001613dc017840f097a12e402d802100720ed407640398002039400d918511aa249c4a186a10dca072c1bf8083029205840a6809880430394329801b027204c400281d70041005e00c80e5001600bc2078017097600e437c80ed0002194c2c084f7128a250c46a83b508b608ec06d403981820b341798036802f00640728653001613dc017822d002e04c40eb8039009705d401b403983ae039400d840f0df218c402c81eb076601140258727034e05ca00bc26f0032039400b800b003613dc017840f0072012c048868900b2194c37c81d703ba00de18a82548033005c0178019006e00e602e8091026e12f458940378016006401b802f00960114048862d097608b49b881eb0262162487290d9265212d42d484f50ae645641db4037805e18c48ff8091097601740f5800d008a4394076929900c9006600b800b005e00640068045006e00e425c84b1084e1094076813f0476018c12a80e100fe006c03486ef27c200fc9c7840500be151c1c0801e80c7081c0b58298807f1e5c3b582c280730064022800d005e03b401c822303d617bc0314039845a00bc0058019009604c41379371006e0114103801b21ca10a41bf8039007e060c160839f1ffa3a347758e1b1ca21a3c0e1403f8b12146c2ed81e3089e1afc3878323007d00e61be806a806f006401b8131215206e42ef8045001a002c01791c103be15a41be838301da08d403580390446026a035c10d04aa1c8418940378032011400580368033081c00b800b00d600a403780a701fa041400c406f840e005c005806b00520a640c3859103520ebc043406b837601ac037814b21920a62037c14f053101ae10c837d2139) (q (ReplayFast.packedGroup 6 0xec40eb850101da074409680fb1b92272414c8013236e09540c482271e29001e00283b101da0dfc2ed836f0126006c0548051028e003c09680fb01fe2dcc094823f009a004400382c30ed61da41a880150076013c0a24011800a0dfc026827d06a215b2007c00506fe0dbc054805104be044466085a510020d4400e400d875a0c8a003c5651cc9001600080210ff61a4c3c9803d000a001c006800f0c9e188c02280270cd619ec33c80110046046c373813d02b21dac13c825b124a0b840b388810082015a011c02109f60d845d2401180421a4c00280070f26003c02286790cf6188c013800d002206640cd819d059d003e0008021001a1e4c3498005000e00dc3fd8023001e046c137802500564d1c09e82cf02e203c41428194804b00840008005001a003c0c58693000e09e40b3861504de04f413f816d01461e4c3fd811b058200f4017840f0c5a015c03188bb077e0fec12681ef03b1003e0108001001a1a4c00280070ff600f401787930a06140427d80a9004a015457f81ed001e293a012c02100021fec01e8501015213ec281800d000a00bc015824304260122011c001004200343498005000e1fec01e87930046140427d80a900ca2e92011c021001a1a4c002800702b2062c137827f04f204f40b6816701460934016886310fa07fa008c3610095003609f80210f261a4c0028007001a009c01b827902720e7c9d382370729003e10988c100bd003600080210d26001400387fb007a00bc3c9862b0c46011c14c4005804200043c9800d006e00d4160839904aa0a0409f878d06221fec01e802f04fe09bc13c8237000a0a644e4834d0026330c007809f004606f4012803901e200cc02c8f4f1d5e00446fd4059851e0a2465f8afb1c61003600080350732095409f83f300420004017879305820a0400683110ff600f43498d0b1f560a644e4834d01e216440098fc32696098c78c82891ea5012652781ed15fd00d601a802100021fec01e873d00c24f4a01ac02100021fec01e813f006a00bc14c4035804200043c98399005e1fec34983f307de095402c8fb105aa00dc1e582a504720482017c02100021fec3c9813f007a00d403082c101e200bc024810118f1018601080010ff61a4c3c98059015e009a01ac0010f261fec01a90b301320b040a68fc8806b00041f980352966020c1a480ec806b00043c987fb01320b040a681a28067000409f83f3073209bc13f82791eaa382476a8035014600cc0614049804200043fd8693000e01641f983ef1f560f9465786911f8500be01080010f261fec01e873d00c601240178623008e1de400a80c9015216240a880cd00c203b2032c05504850186010807900c100be317802e80c71cf48a0802e80c3195c674405f837e002c1c8405d8cae0b5a02dc1970531007e27b801f009604049668110807b00043c982cd0d26039402c80ed007a19541b18fc080b33f1c1f9800680af1a4c03a403f853200fc22790de803f1404010401d803e050c0a3801c80ab18b425a80270155014e1aa82548007000c9b84051800601ea026c0030205012e001838e8093000c853404580061a9201fc00304a100f600194088073000c945403780064a62017c0030f15009e0019328804b000c2e94021800602fa00fc1fd0e1a051c173401785fa005c0ed80198b72008200bc2fd06e900463108200800704fc001400587e60002001c003047613dc00280110ce2174406c800b146a06dc18b86f90e36039415e813101da00044a2894312521e7c1e18c79026500160028003003608ec0c9801707161a4416090210cae03b200bc003026231e40018193047603b432b801b006d004e16a816a800b000c11d8193000a0254311813904f203b416d834d071a1ad406b40058006002c06c864f0476064c27b8a3503ae00140fa837f0026042415740138036485c34886e5124642fc000834d0d060262002c0030326075c09c80050016036451a876b060e0054160826901ea0152002c0030016036451a8005009a080c001800b032609a40eb830504e20bfc0098320800b000c00d81930272075c0768005002e18943b583230c820b0a00bc2550006064c0eb813900162ce40bb8591004a06ba002c0d901da000c0c981d7047602444598139000a002c51a801b04e2004c3cb803f00360b0c187837d003d004e16a9304800b000c00580d903260c5c008871b03ad000e002802f0092000c338837f00021fec00986230c9e1a24017800501b21b9c49188e5009609bc1918641069a0e3435a8f37093d004e000802f000a0124001800501b219c41bf849d01da006413786571dde3da470f818b006a044c05183990065000e017800501b2127400980ed0cae005c3c980110596012470f818b00060a5c0be4017800a00bc00980d9000203b432b8019093a0dfc02490151c3e062c777868f00060e6401a82de8027036426586270f8a00141918019002602440758017000a036400c82af03ae00bc01380390ed619a4711402f805e001406c803d0996189c118403d805e00143118230805f0364017801900a100be06c8491005e13242d4812d09de15cc0ed829901b2124401784c90b5204b4277857303b6371c9a684cb03f20dfc0108005011a03b4000826f0cae02e41a8834d029200a413580e502ca07ca017c49103f20dfc00280d900a6) (ReplayFast.packedGroup 4 0x235c48187610aa6017400b800d07190076000800500120394009801b01da084432a8fc08033000c14c4009800a000c8a083e50531000e0cb800181920024130813f030a470484781010032012c1c586910006000200cc13f048900360c0800680130d3400e80c901da00340e8813f003606341c680230d6a006412382490cae084c004401d800a04fc003818109ee002c1de802907860394992834d001a006c04c80cd029a03b432b916b124624b485f88d70f9e154c00e4029800a0f0c072835103a9009e39b859680030694000402180ce0082002c00506fd00961a58000804703bc010401d8b3e008200cc0850041005e81c8020802b1294010401386ca0002008c3c50001003e0fb8000801b0f1c0004007827e001c006810104c10036010800f001a04ec03880ed000e006c064826106a2005c021808f0a02195c2c180110ae6064427984ef1a5a089c2dc84971e6a3ce448b81de8023008428085db03c2076c2d485b50b720b741c081c0801f003409d8007011a021c130835106f10036003826101aa033c66a8351005200643854007804203b400385010cae003407681d101260014000837f0036405c400829900623fec152828b1f6a1c6c029400d800a001c1bf81d7001e00342f886230c4a07f416288010885003e0108001000e))) (q (ReplayFast.packedGroup 2 0x3b4003801d01ca004c6338227197e3c54005813700421ec4346833b007d00560008007001205740728019001a0052003c4f7000e012a00ac00101da1954009801b1f6a002c09b8fb31c0e020c00a8026801b0014000800901ca03b432a801302ba1e0400d83e7032247dc00f86af0dca248c496892711ca) (q (ReplayFast.packedGroup 1 0x2640418025029a05fc39c8011069a1f3c4ae889d121203b2003d0a900310016000800f00020014006805a800b000400280030012005441493692702) (ReplayFast.packedGroup 0 0x6000400380050036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34874 : (runProg 6 (evenMask 217) (s34874,get4 s34874 0) p34874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h48 h56 h78 h84 h87 h88 h92 h93 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34874 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3291,Z7818,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4896 u48 48) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1666 88),(R (R Z5829 u48 48) u112 112),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u113 Z2515 113),Z6990,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z165,Z3521,Z165,Z165⟩,⟨Z1140,(R (R (R (R Z5097 u22 22) u48 48) u78 78) u112 112),Z1140,Z1140⟩,⟨Z1886,Z6164,Z1886,Z1886⟩,⟨(R u113 Z2720 113),Z7258,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z335,Z3721,Z335,Z335⟩,⟨Z1342,Z5297,Z1342,Z1342⟩,⟨(R u56 Z2061 56),(R Z6538 u92 92),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2960,Z7487,Z2960,Z2960⟩⟩,⟨⟨(R u43 Z531 43),(R Z4274 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1506 93),(R (R (R Z5502 u22 22) u48 48) u112 112),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u43 Z2250 43),Z6787,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3134 109),Z7702,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3325,Z7847,(R u65 Z29 65)⟩,⟨(R Z933 u84 84),(R (R (R Z4947 u48 48) u84 84) u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1772,Z5976,Z1772,Z1772⟩,⟨(R u49 Z2532 49),Z7023,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3579,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1241 88),(R Z5154 u78 78),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1956,(R Z6312 u92 92),Z1956,Z1956⟩,⟨Z2779,Z7403,Z2779,Z2779⟩⟩,⟨⟨Z366,Z3823,Z366,Z366⟩,⟨Z1382,(R Z5343 u84 84),Z1382,Z1382⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6584,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2988,Z7531,Z2988,Z2988⟩⟩,⟨⟨Z589,(R (R Z4572 u48 48) u112 112),Z589,Z589⟩,⟨(R (R Z1541 u22 22) u29 29),(R Z5565 u87 87),(R (R Z1541 u22 22) u29 29),(R (R Z1541 u22 22) u29 29)⟩,⟨(R u109 Z2313 109),Z6837,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3181,(R Z7737 u92 92),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3382,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z992,Z5013,Z992,Z992⟩,⟨(R u107 Z1819 107),Z6034,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),(R Z7132 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z265,Z3619,Z265,Z265⟩,⟨(R u93 Z1287 93),(R Z5196 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1985,(R Z6364 u92 92),Z1985,Z1985⟩,⟨(R (R Z2835 u87 87) u120 120),Z7439,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z420 1),Z3861,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1414,(R (R (R Z5392 u48 48) u84 84) u112 112),Z1414,Z1414⟩,⟨Z2203,Z6638,Z2203,Z2203⟩,⟨(R u107 Z3035 107),Z7560,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z679,Z4748,Z679,Z679⟩,⟨Z1577,(R (R Z5633 u48 48) u112 112),Z1577,Z1577⟩,⟨(R u45 Z2334 45),Z6857,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3208,(R Z7762 u92 92),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3471,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1068 u29 29),(R Z5065 u78 78),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1863,Z6092,Z1863,Z1863⟩,⟨(R Z2675 u120 120),Z7193,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z297 u78 78),Z3675,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1318,(R (R (R Z5230 u48 48) u87 87) u112 112),Z1318,Z1318⟩,⟨Z2028,Z6426,Z2028,Z2028⟩,⟨(R u56 (R Z2862 u24 24) 56),Z7458,(R u56 (R Z2862 u24 24) 56),(R u56 (R Z2862 u24 24) 56)⟩⟩,⟨⟨Z484,Z3885,Z484,Z484⟩,⟨Z1430,(R Z5435 u22 22),Z1430,Z1430⟩,⟨(R u107 Z2229 107),Z6708,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3077,Z7601,Z3077,Z3077⟩⟩,⟨⟨(R Z775 u80 80),(R (R (R Z4794 u48 48) u84 84) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 Z1610 93),Z5753,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2490 49),Z6911,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3260,Z7783,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3311 u112 112) u120 120),Z7824,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4908 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5842,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6998 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z174,Z3536,Z174,Z174⟩,⟨Z1161,(R (R Z5108 u78 78) u87 87),Z1161,Z1161⟩,⟨Z1890,Z6204,Z1890,Z1890⟩,⟨Z2734,Z7264,Z2734,Z2734⟩⟩,⟨⟨(R Z349 u87 87),Z3763,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1352,(R (R Z5306 u48 48) u112 112),Z1352,Z1352⟩,⟨Z2079,(R Z6552 u92 92),Z2079,Z2079⟩,⟨Z2970,(R Z7512 u92 92),Z2970,Z2970⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4350 u22 22) u48 48) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1513 93),(R Z5522 u87 87),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u107 Z2271 107),(R Z6796 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u109 Z3143 109),Z7713,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3339,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z954,(R Z4956 u22 22),Z954,Z954⟩,⟨Z1777,(R Z5990 u92 92),Z1777,Z1777⟩,⟨(R u113 Z2552 113),Z7035,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3586,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u88 (R (R Z1252 u84 84) u87 87) 88) u120 120),(R (R (R Z5167 u48 48) u78 78) u112 112),(R (R u88 (R (R Z1252 u84 84) u87 87) 88) u120 120),(R (R u88 (R (R Z1252 u84 84) u87 87) 88) u120 120)⟩,⟨Z1965,Z6324,Z1965,Z1965⟩,⟨(R Z2783 u120 120),Z7409,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u88 Z382 88),Z3829,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1386,(R (R (R Z5358 u48 48) u84 84) u112 112),Z1386,Z1386⟩,⟨Z2177,Z6592,Z2177,Z2177⟩,⟨Z2993,Z7535,Z2993,Z2993⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4656 u48 48) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1545 u22 22),(R (R (R Z5572 u48 48) u87 87) u112 112),(R Z1545 u22 22),(R Z1545 u22 22)⟩,⟨(R u109 Z2317 109),(R Z6842 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3186,(R Z7743 u92 92),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3413,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z999,Z5018,Z999,Z999⟩,⟨Z1833,Z6050,Z1833,Z1833⟩,⟨(R u113 Z2616 113),Z7140,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3635,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1304,(R (R (R Z5203 u48 48) u84 84) u112 112),Z1304,Z1304⟩,⟨Z1991,Z6386,Z1991,Z1991⟩,⟨(R Z2839 u87 87),Z7443,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1418,(R Z5405 u84 84),Z1418,Z1418⟩,⟨(R u43 Z2210 43),Z6656,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u107 Z3044 107),(R Z7578 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u16 Z686 16),(R Z4758 u78 78),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1581,(R (R Z5646 u48 48) u112 112),Z1581,Z1581⟩,⟨(R u45 Z2338 45),Z6870,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3232,(R Z7767 u92 92),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3493,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1122 88),(R Z5071 u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1873,Z6112,Z1873,Z1873⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z7205 u92 92),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨Z308,Z3684,Z308,Z308⟩,⟨Z1322,(R (R Z5253 u48 48) u112 112),Z1322,Z1322⟩,⟨Z2035,Z6436,Z2035,Z2035⟩,⟨Z2893,Z7466,Z2893,Z2893⟩⟩,⟨⟨Z495,(R (R Z4030 u48 48) u112 112),Z495,Z495⟩,⟨Z1434,(R Z5465 u22 22),Z1434,Z1434⟩,⟨(R u107 Z2234 107),Z6725,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3083,Z7618,Z3083,Z3083⟩⟩,⟨⟨(R u16 Z780 16),(R Z4813 u87 87),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1623 u87 87),Z5766,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2496 49),Z6935,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3264,Z7787,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3315 u112 112) u120 120),Z7829,(R u65 Z21 65)⟩,⟨(R Z906 u22 22),(R Z4921 u84 84),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1742,(R (R Z5855 u48 48) u112 112),Z1742,Z1742⟩,⟨(R u49 Z2524 49),Z7003,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z182,Z3543,Z182,Z182⟩,⟨Z1165,(R (R (R Z5122 u48 48) u78 78) u112 112),Z1165,Z1165⟩,⟨(R u109 Z1918 109),Z6222,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2746 56),Z7284,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z353,Z3794,Z353,Z353⟩,⟨(R Z1356 u92 92),(R (R (R (R Z5322 u22 22) u48 48) u84 84) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R Z2099 u112 112) u120 120),(R Z6566 u92 92),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z2976,(R Z7523 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4404 u48 48) u87 87) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1517 93),(R Z5531 u87 87),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u107 Z2278 107),Z6801,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7726,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3355,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z960,(R (R (R Z4974 u48 48) u87 87) u112 112),Z960,Z960⟩,⟨Z1781,Z6000,Z1781,Z1781⟩,⟨(R u113 Z2556 113),(R Z7085 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3602,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1275 u29 29),(R Z5177 u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z1970,Z6336,Z1970,Z1970⟩,⟨(R u56 Z2795 56),Z7414,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u88 Z389 88),Z3843,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1401,(R Z5374 u84 84),Z1401,Z1401⟩,⟨Z2195,Z6600,Z2195,Z2195⟩,⟨Z2997,Z7543,Z2997,Z2997⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4700 u48 48) u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1550 93),(R (R (R Z5580 u48 48) u87 87) u112 112),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u109 Z2322 109),(R Z6846 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3198,(R Z7747 u92 92),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3432,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1009,(R (R Z5042 u48 48) u112 112),Z1009,Z1009⟩,⟨Z1847,Z6068,Z1847,Z1847⟩,⟨Z2637,Z7151,Z2637,Z2637⟩⟩,⟨⟨Z277,Z3653,Z277,Z277⟩,⟨Z1310,(R Z5214 u22 22),Z1310,Z1310⟩,⟨Z1995,Z6406,Z1995,Z1995⟩,⟨(R u56 Z2845 56),(R Z7448 u92 92),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨Z1422,(R Z5415 u84 84),Z1422,Z1422⟩,⟨(R u43 Z2214 43),Z6680,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3063,(R Z7592 u92 92),Z3063,Z3063⟩⟩,⟨⟨Z724,(R Z4770 u87 87),Z724,Z724⟩,⟨Z1591,Z5670,Z1591,Z1591⟩,⟨(R u109 Z2363 109),Z6874,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3237,Z7772,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z141,Z3500,Z141,Z141⟩,⟨Z1128,(R (R Z5078 u78 78) u84 84),Z1128,Z1128⟩,⟨Z1877,(R Z6132 u92 92),Z1877,Z1877⟩,⟨(R u49 Z2694 49),Z7246,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z320,Z3708,Z320,Z320⟩,⟨Z1326,Z5271,Z1326,Z1326⟩,⟨Z2046,Z6446,Z2046,Z2046⟩,⟨(R u113 Z2928 113),Z7477,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z505,(R (R Z4104 u48 48) u112 112),Z505,Z505⟩,⟨Z1439,(R (R (R Z5483 u22 22) u48 48) u112 112),Z1439,Z1439⟩,⟨(R u107 Z2238 107),(R Z6754 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3095,Z7629,Z3095,Z3095⟩⟩,⟨⟨(R u16 Z788 16),Z4826,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u16 Z1631 16),Z5777,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2507 113),Z6945,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u56 Z3269 56),Z7791,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,Z7839,(R u65 Z25 65)⟩,⟨Z927,(R Z4940 u84 84),Z927,Z927⟩,⟨Z1768,(R (R Z5868 u48 48) u112 112),Z1768,Z1768⟩,⟨(R u49 Z2528 49),Z7008,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3564,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1170 u24 24),(R Z5135 u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z1931 109),Z6300,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2769,Z7292,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z358 16),Z3814,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1361,(R (R (R (R Z5335 u48 48) u84 84) u87 87) u112 112),Z1361,Z1361⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6574,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2984,(R Z7527 u92 92),Z2984,Z2984⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4496 u48 48) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1532,(R Z5550 u87 87),Z1532,Z1532⟩,⟨(R u45 Z2306 45),Z6809,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3173,(R Z7733 u92 92),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3373,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z985 u84 84) u87 87),Z4988,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u43 Z1792 43),Z6016,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2588 49),Z7106,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z3614,Z244,Z244⟩,⟨(R u93 Z1281 93),(R (R (R Z5185 u48 48) u78 78) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1980,Z6348,Z1980,Z1980⟩,⟨Z2807,Z7435,Z2807,Z2807⟩⟩,⟨⟨(R u88 Z398 88),Z3854,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R Z1409 u92 92),(R Z5380 u84 84),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2199,Z6620,Z2199,Z2199⟩,⟨(R u43 Z3018 43),Z7556,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4706 u48 48) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1560,(R (R Z5612 u48 48) u112 112),Z1560,Z1560⟩,⟨(R u109 Z2326 109),Z6851,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3203,(R Z7758 u92 92),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3462,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1063 u22 22) u29 29),(R (R Z5059 u78 78) u87 87),(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z1856,Z6076,Z1856,Z1856⟩,⟨Z2648,Z7169,Z2648,Z2648⟩⟩,⟨⟨Z289,Z3668,Z289,Z289⟩,⟨Z1314,(R Z5221 u22 22),Z1314,Z1314⟩,⟨Z2020,Z6416,Z2020,Z2020⟩,⟨(R u56 Z2852 56),(R Z7452 u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z476,Z3881,Z476,Z476⟩,⟨Z1426,(R (R Z5424 u22 22) u87 87),Z1426,Z1426⟩,⟨(R u43 Z2225 43),Z6696,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3073,(R Z7596 u92 92),Z3073,Z3073⟩⟩,⟨⟨Z767,Z4781,Z767,Z767⟩,⟨(R u93 Z1602 93),(R (R Z5693 u48 48) u112 112),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6882,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3246,Z7777,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z161,Z3510,Z161,Z161⟩,⟨(R u88 Z1134 88),(R (R Z5086 u78 78) u84 84),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1881,Z6148,Z1881,Z1881⟩,⟨(R u113 Z2713 113),(R Z7252 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z328,Z3715,Z328,Z328⟩,⟨Z1338,(R (R Z5280 u48 48) u112 112),Z1338,Z1338⟩,⟨Z2050,Z6528,Z2050,Z2050⟩,⟨Z2946,Z7481,Z2946,Z2946⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4172 u48 48) u78 78) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1496 93),(R Z5492 u22 22),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2242,Z6782,Z2242,Z2242⟩,⟨(R Z3102 u92 92),(R Z7694 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R u16 Z799 16) u48 48),(R (R Z4863 u48 48) u112 112),(R (R u16 Z799 16) u48 48),(R (R u16 Z799 16) u48 48)⟩,⟨(R u16 Z1644 16),(R (R Z5791 u48 48) u112 112),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2511 113),Z6958,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3277,Z7796,Z3277,Z3277⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3294,Z7820,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4897 u48 48) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R Z5830 u48 48) u112 112),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2516 113),Z6991,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z166,Z3522,Z166,Z166⟩,⟨Z1146,(R (R Z5103 u78 78) u87 87),Z1146,Z1146⟩,⟨Z1887,Z6168,Z1887,Z1887⟩,⟨(R u113 Z2725 113),Z7260,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z341,Z3722,Z341,Z341⟩,⟨Z1343,(R (R Z5298 u48 48) u112 112),Z1343,Z1343⟩,⟨(R u56 Z2065 56),(R Z6540 u92 92),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2962,Z7488,Z2962,Z2962⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4294 u48 48) u84 84) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1507 93),(R Z5507 u22 22),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u43 Z2251 43),Z6788,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3137 109),Z7703,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3326,Z7848,(R u65 Z30 65)⟩,⟨Z934,(R Z4949 u84 84),Z934,Z934⟩,⟨Z1774,Z5978,Z1774,Z1774⟩,⟨(R u113 Z2549 113),Z7026,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3582,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u88 (R (R Z1249 u84 84) u87 87) 88) u120 120),(R Z5156 u78 78),(R (R u88 (R (R Z1249 u84 84) u87 87) 88) u120 120),(R (R u88 (R (R Z1249 u84 84) u87 87) 88) u120 120)⟩,⟨Z1959,Z6314,Z1959,Z1959⟩,⟨Z2780,Z7405,Z2780,Z2780⟩⟩,⟨⟨(R u16 Z368 16),Z3826,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1383,(R (R (R Z5347 u48 48) u84 84) u112 112),Z1383,Z1383⟩,⟨Z2155,Z6586,Z2155,Z2155⟩,⟨Z2989,Z7532,Z2989,Z2989⟩⟩,⟨⟨Z593,(R (R Z4602 u48 48) u112 112),Z593,Z593⟩,⟨(R Z1542 u29 29),(R Z5566 u87 87),(R Z1542 u29 29),(R Z1542 u29 29)⟩,⟨(R u109 Z2314 109),(R Z6839 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3182,(R Z7738 u92 92),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3388,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z993,Z5014,Z993,Z993⟩,⟨(R u107 Z1827 107),Z6036,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2612 113),(R Z7135 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3620,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u93 Z1292 93),(R Z5198 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1986,Z6368,Z1986,Z1986⟩,⟨(R (R Z2836 u87 87) u120 120),Z7440,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z429,Z3862,Z429,Z429⟩,⟨Z1415,(R Z5401 u84 84),Z1415,Z1415⟩,⟨Z2204,Z6640,Z2204,Z2204⟩,⟨(R u107 Z3037 107),Z7563,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4751 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1578,(R (R Z5638 u48 48) u112 112),Z1578,Z1578⟩,⟨(R u45 Z2335 45),Z6858,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3209,(R Z7763 u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3488,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),(R Z5066 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1866,Z6094,Z1866,Z1866⟩,⟨(R (R Z2676 u84 84) u120 120),Z7197,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R Z298 u78 78),Z3677,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1319,(R Z5234 u87 87),Z1319,Z1319⟩,⟨Z2029,Z6430,Z2029,Z2029⟩,⟨(R u56 (R Z2864 u24 24) 56),Z7459,(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩⟩,⟨⟨Z485,Z3886,Z485,Z485⟩,⟨Z1431,(R (R (R Z5438 u22 22) u48 48) u112 112),Z1431,Z1431⟩,⟨(R u107 Z2230 107),Z6712,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3078,Z7602,Z3078,Z3078⟩⟩,⟨⟨Z776,(R Z4797 u84 84),Z776,Z776⟩,⟨(R u93 Z1611 93),(R (R Z5756 u48 48) u112 112),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2491 49),Z6912,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3261,Z7784,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3312 u120 120),Z7825,(R u1 Z18 1)⟩,⟨Z883,(R Z4911 u78 78),Z883,Z883⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5844 u48 48) u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6999 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z176,Z3539,Z176,Z176⟩,⟨Z1162,(R (R (R (R Z5110 u48 48) u78 78) u87 87) u112 112),Z1162,Z1162⟩,⟨(R u45 Z1892 45),Z6214,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2736 56),Z7269,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z350 u87 87),Z3767,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1353,Z5310,Z1353,Z1353⟩,⟨Z2082,(R Z6554 u92 92),Z2082,Z2082⟩,⟨Z2972,Z7513,Z2972,Z2972⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4352 u22 22) u48 48) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1514 93),(R Z5524 u87 87),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u107 Z2272 107),Z6797,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3145 109),Z7716,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z35,Z3351,Z35,Z35⟩,⟨Z957,(R (R (R Z4961 u22 22) u48 48) u112 112),Z957,Z957⟩,⟨Z1778,(R Z5992 u92 92),Z1778,Z1778⟩,⟨(R u113 Z2553 113),Z7071,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3598,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u88 (R Z1253 u84 84) 88) u120 120),(R Z5169 u78 78),(R (R u88 (R Z1253 u84 84) 88) u120 120),(R (R u88 (R Z1253 u84 84) 88) u120 120)⟩,⟨Z1966,Z6328,Z1966,Z1966⟩,⟨(R Z2784 u120 120),Z7410,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z383,Z3830,Z383,Z383⟩,⟨Z1397,(R Z5360 u84 84),Z1397,Z1397⟩,⟨Z2178,Z6594,Z2178,Z2178⟩,⟨Z2994,Z7536,Z2994,Z2994⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4674 u48 48) u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1546 93),(R Z5576 u87 87),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u109 Z2319 109),(R Z6843 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3189,(R Z7744 u92 92),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3415,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1003,Z5019,Z1003,Z1003⟩,⟨Z1837,Z6052,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z7141,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3637,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1307,(R Z5205 u84 84),Z1307,Z1307⟩,⟨Z1992,Z6388,Z1992,Z1992⟩,⟨(R u56 Z2841 56),(R Z7444 u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3868,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1419,(R (R (R Z5409 u48 48) u84 84) u112 112),Z1419,Z1419⟩,⟨(R u43 Z2211 43),Z6658,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u107 Z3045 107),Z7586,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z687 16),(R (R (R Z4763 u48 48) u78 78) u112 112),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1582,Z5664,Z1582,Z1582⟩,⟨(R u45 Z2339 45),Z6871,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3234,(R Z7768 u92 92),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3495,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1123 88),(R Z5072 u78 78),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1874,Z6116,Z1874,Z1874⟩,⟨Z2681,Z7211,Z2681,Z2681⟩⟩,⟨⟨Z309,Z3686,Z309,Z309⟩,⟨Z1323,Z5257,Z1323,Z1323⟩,⟨Z2041,Z6438,Z2041,Z2041⟩,⟨(R u49 Z2902 49),Z7467,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z499,(R (R Z4031 u48 48) u112 112),Z499,Z499⟩,⟨Z1435,(R (R (R Z5468 u22 22) u48 48) u112 112),Z1435,Z1435⟩,⟨(R u107 Z2235 107),(R Z6738 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3089,Z7620,Z3089,Z3089⟩⟩,⟨⟨(R u16 Z782 16),(R Z4814 u87 87),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1625,(R (R Z5769 u48 48) u112 112),Z1625,Z1625⟩,⟨(R u49 Z2499 49),Z6937,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3265,Z7788,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3316 u112 112) u120 120),Z7831,(R u65 Z22 65)⟩,⟨Z907,(R (R Z4932 u48 48) u112 112),Z907,Z907⟩,⟨Z1754,(R (R Z5856 u48 48) u112 112),Z1754,Z1754⟩,⟨(R u49 Z2525 49),Z7004,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z185,Z3553,Z185,Z185⟩,⟨Z1166,(R Z5128 u78 78),Z1166,Z1166⟩,⟨(R u109 Z1924 109),Z6226,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2748 56),Z7285,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z354,Z3800,Z354,Z354⟩,⟨Z1358,(R (R Z5328 u84 84) u87 87),Z1358,Z1358⟩,⟨(R (R Z2100 u112 112) u120 120),(R Z6568 u92 92),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z2978,(R Z7524 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4450 u48 48) u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1518 93),(R Z5543 u87 87),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2297 45),Z6803,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3158,Z7728,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,Z4979,Z982,Z982⟩,⟨Z1782,Z6006,Z1782,Z1782⟩,⟨(R u113 Z2557 113),Z7086,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3603,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1276 u29 29),(R (R (R Z5178 u48 48) u78 78) u112 112),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z1972,Z6340,Z1972,Z1972⟩,⟨(R u56 Z2796 56),Z7421,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u88 Z391 88),Z3845,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1403,(R Z5375 u84 84),Z1403,Z1403⟩,⟨Z2196,Z6606,Z2196,Z2196⟩,⟨Z2998,Z7551,Z2998,Z2998⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4702 u48 48) u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1552 93),Z5588,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u109 Z2323 109),(R Z6847 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3199,(R Z7749 u92 92),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z87,Z3433,Z87,Z87⟩,⟨(R Z1011 u24 24),(R (R Z5048 u48 48) u112 112),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1849,Z6070,Z1849,Z1849⟩,⟨(R u56 Z2645 56),Z7157,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z283,Z3654,Z283,Z283⟩,⟨Z1311,(R (R (R Z5217 u22 22) u48 48) u112 112),Z1311,Z1311⟩,⟨Z1996,(R Z6410 u92 92),Z1996,Z1996⟩,⟨(R u56 Z2846 56),(R Z7449 u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z471,Z3876,Z471,Z471⟩,⟨Z1423,(R Z5416 u84 84),Z1423,Z1423⟩,⟨(R u43 Z2222 43),Z6688,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3065,(R Z7593 u92 92),Z3065,Z3065⟩⟩,⟨⟨(R u16 Z732 16),Z4772,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1592,(R (R Z5682 u48 48) u112 112),Z1592,Z1592⟩,⟨(R (R Z2381 u78 78) u112 112),Z6875,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3239,Z7773,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z157,Z3501,Z157,Z157⟩,⟨Z1131,(R (R Z5079 u78 78) u84 84),Z1131,Z1131⟩,⟨Z1878,Z6134,Z1878,Z1878⟩,⟨(R u49 Z2700 49),Z7247,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z321,Z3710,Z321,Z321⟩,⟨Z1327,(R (R Z5272 u48 48) u112 112),Z1327,Z1327⟩,⟨Z2047,Z6448,Z2047,Z2047⟩,⟨(R u113 Z2934 113),Z7478,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4126 u78 78) u84 84),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1493 93),(R Z5487 u22 22),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2239 107),Z6755,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3099,Z7631,Z3099,Z3099⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4833 u48 48) u112 112),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u16 Z1637 16),(R (R Z5780 u48 48) u112 112),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2508 113),(R Z6949 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3271,Z7792,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,Z7841,(R u65 Z26 65)⟩,⟨(R Z930 u84 84),(R Z4942 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1769,Z5956,Z1769,Z1769⟩,⟨(R u49 Z2529 49),Z7015,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3572,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1171 u24 24),(R Z5150 u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1939,Z6306,Z1939,Z1939⟩,⟨Z2770,Z7400,Z2770,Z2770⟩⟩,⟨⟨Z360,Z3816,Z360,Z360⟩,⟨Z1362,(R (R Z5338 u84 84) u87 87),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6578,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2985,(R Z7528 u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4569 u48 48) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1535,(R (R (R Z5554 u48 48) u87 87) u112 112),Z1535,Z1535⟩,⟨(R u45 Z2307 45),Z6812,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3176,(R Z7734 u92 92),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z986 u84 84),Z4992,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u43 Z1793 43),Z6020,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2602 113),Z7126,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z247,Z3615,Z247,Z247⟩,⟨Z1283,(R (R (R Z5186 u48 48) u78 78) u112 112),Z1283,Z1283⟩,⟨Z1981,Z6350,Z1981,Z1981⟩,⟨Z2813,Z7436,Z2813,Z2813⟩⟩,⟨⟨(R Z401 u80 80),Z3858,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1410 u92 92),(R Z5381 u84 84),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2200,Z6624,Z2200,Z2200⟩,⟨(R u107 Z3028 107),Z7557,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4708 u48 48) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1563,Z5614,Z1563,Z1563⟩,⟨(R u109 Z2327 109),Z6852,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3205,(R Z7759 u92 92),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1064 u22 22) u29 29),(R Z5061 u78 78),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨Z1858,Z6084,Z1858,Z1858⟩,⟨Z2652,Z7171,Z2652,Z2652⟩⟩,⟨⟨Z292,Z3671,Z292,Z292⟩,⟨Z1315,(R Z5223 u87 87),Z1315,Z1315⟩,⟨Z2021,Z6418,Z2021,Z2021⟩,⟨(R u56 Z2854 56),Z7455,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z478,Z3882,Z478,Z478⟩,⟨Z1427,(R (R (R (R Z5426 u22 22) u48 48) u87 87) u112 112),Z1427,Z1427⟩,⟨(R u107 Z2226 107),Z6698,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3074,Z7597,Z3074,Z3074⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4785 u84 84) u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1604,(R (R Z5699 u48 48) u112 112),Z1604,Z1604⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6892,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3252,Z7778,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z162,Z3512,Z162,Z162⟩,⟨(R u88 Z1135 88),(R (R (R Z5088 u22 22) u78 78) u87 87),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1882,Z6152,Z1882,Z1882⟩,⟨(R u113 Z2714 113),(R Z7255 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z330,Z3716,Z330,Z330⟩,⟨Z1339,Z5282,Z1339,Z1339⟩,⟨(R u56 Z2052 56),Z6532,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2949,Z7482,Z2949,Z2949⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4233 u48 48) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1498 93),(R (R (R Z5494 u22 22) u48 48) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u43 Z2244 43),(R Z6783 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3103 u92 92),(R Z7695 u92 92),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4866,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1647 u24 24),(R (R Z5797 u48 48) u112 112),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u113 Z2512 113),(R Z6961 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u56 Z3279 56),Z7803,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3297,Z7822,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4905 u78 78) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5831 u48 48) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6992 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z167,Z3524,Z167,Z167⟩,⟨Z1159,(R (R Z5105 u78 78) u87 87),Z1159,Z1159⟩,⟨Z1888,Z6182,Z1888,Z1888⟩,⟨(R u113 Z2726 113),Z7261,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z344,Z3735,Z344,Z344⟩,⟨Z1350,(R (R Z5304 u48 48) u112 112),Z1350,Z1350⟩,⟨(R u56 Z2068 56),(R Z6546 u92 92),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2965,Z7492,Z2965,Z2965⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4296 u48 48) u84 84) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1509 93),(R Z5508 u22 22),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u43 Z2252 43),Z6790,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3139 109),Z7704,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3328,Z7850,(R u65 Z31 65)⟩,⟨Z936,(R Z4953 u22 22),Z936,Z936⟩,⟨Z1775,Z5980,Z1775,Z1775⟩,⟨(R u113 Z2550 113),Z7030,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3583,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u88 (R (R Z1250 u84 84) u87 87) 88) u120 120),(R Z5157 u78 78),(R (R u88 (R (R Z1250 u84 84) u87 87) 88) u120 120),(R (R u88 (R (R Z1250 u84 84) u87 87) 88) u120 120)⟩,⟨Z1962,Z6316,Z1962,Z1962⟩,⟨(R Z2781 u120 120),Z7406,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u16 Z371 16),Z3827,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1384,(R Z5349 u84 84),Z1384,Z1384⟩,⟨Z2175,Z6588,Z2175,Z2175⟩,⟨Z2990,Z7533,Z2990,Z2990⟩⟩,⟨⟨Z606,(R (R Z4604 u48 48) u112 112),Z606,Z606⟩,⟨(R (R Z1543 u22 22) u29 29),(R (R (R Z5567 u48 48) u87 87) u112 112),(R (R Z1543 u22 22) u29 29),(R (R Z1543 u22 22) u29 29)⟩,⟨(R u109 Z2315 109),(R Z6840 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3184,(R Z7739 u92 92),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3410,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z997,Z5015,Z997,Z997⟩,⟨(R u107 Z1828 107),Z6044,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2613 113),Z7137,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z269,Z3632,Z269,Z269⟩,⟨(R u93 Z1293 93),(R Z5199 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1988,Z6372,Z1988,Z1988⟩,⟨(R (R Z2837 u87 87) u120 120),Z7441,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3863,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1416,(R Z5402 u84 84),Z1416,Z1416⟩,⟨Z2205,Z6646,Z2205,Z2205⟩,⟨(R u107 Z3041 107),Z7565,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4752 u78 78) u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1579,(R (R Z5644 u48 48) u112 112),Z1579,Z1579⟩,⟨(R u45 Z2336 45),Z6863,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3210,(R Z7764 u92 92),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3489,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),(R Z5067 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1867,Z6096,Z1867,Z1867⟩,⟨(R (R Z2677 u84 84) u120 120),Z7200,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z299 u78 78),Z3680,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1320,(R (R Z5242 u48 48) u112 112),Z1320,Z1320⟩,⟨Z2032,Z6432,Z2032,Z2032⟩,⟨(R u56 (R Z2865 u24 24) 56),Z7460,(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩⟩,⟨⟨Z488,Z3892,Z488,Z488⟩,⟨Z1432,(R Z5446 u22 22),Z1432,Z1432⟩,⟨(R u107 Z2232 107),(R Z6721 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3079,Z7604,Z3079,Z3079⟩⟩,⟨⟨(R u16 Z778 16),(R Z4798 u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1614 93),Z5758,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2493 49),Z6913,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3262,Z7785,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3313 u112 112),Z7826,(R u65 Z19 65)⟩,⟨(R Z904 u22 22),(R (R (R Z4916 u48 48) u78 78) u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5846 u48 48) u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,(R Z7000 u92 92),Z2522,Z2522⟩⟩,⟨⟨Z178,Z3540,Z178,Z178⟩,⟨Z1163,(R (R Z5114 u78 78) u87 87),Z1163,Z1163⟩,⟨(R u45 Z1898 45),Z6218,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u56 Z2737 56),Z7271,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z351 u87 87),Z3771,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1354 u92 92),Z5311,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2088,(R Z6556 u92 92),Z2088,Z2088⟩,⟨Z2973,Z7520,Z2973,Z2973⟩⟩,⟨⟨(R u107 Z554 107),(R Z4382 u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1515 93),(R Z5525 u87 87),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u107 Z2276 107),Z6798,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7721,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3352,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R Z4967 u87 87),Z958,Z958⟩,⟨Z1779,Z5994,Z1779,Z1779⟩,⟨(R u113 Z2554 113),(R Z7072 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3599,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,(R Z5170 u78 78),Z1254,Z1254⟩,⟨Z1967,Z6330,Z1967,Z1967⟩,⟨(R Z2786 u120 120),Z7412,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u88 Z385 88),Z3831,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1398,(R Z5362 u84 84),Z1398,Z1398⟩,⟨Z2179,Z6596,Z2179,Z2179⟩,⟨Z2995,Z7538,Z2995,Z2995⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4676 u48 48) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1547 93),(R (R (R Z5578 u48 48) u87 87) u112 112),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2320 109),(R Z6844 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3195,(R Z7745 u92 92),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3417,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1004,(R (R Z5031 u48 48) u112 112),Z1004,Z1004⟩,⟨Z1840,(R Z6064 u92 92),Z1840,Z1840⟩,⟨Z2626,Z7142,Z2626,Z2626⟩⟩,⟨⟨(R Z273 u22 22),Z3639,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1308,(R Z5206 u84 84),Z1308,Z1308⟩,⟨Z1993,Z6392,Z1993,Z1993⟩,⟨(R u56 Z2842 56),(R Z7445 u92 92),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u65 Z449 65),Z3873,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1420,(R (R (R Z5410 u48 48) u84 84) u112 112),Z1420,Z1420⟩,⟨(R u43 Z2212 43),Z6670,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3047,(R Z7588 u92 92),Z3047,Z3047⟩⟩,⟨⟨Z688,(R Z4766 u78 78),Z688,Z688⟩,⟨Z1589,(R (R Z5667 u48 48) u112 112),Z1589,Z1589⟩,⟨(R u109 Z2360 109),Z6872,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3235,Z7770,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3496,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1124 88),(R (R (R Z5074 u78 78) u84 84) u87 87),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1875,Z6118,Z1875,Z1875⟩,⟨(R u49 Z2682 49),(R Z7238 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z310,Z3688,Z310,Z310⟩,⟨Z1324,Z5268,Z1324,Z1324⟩,⟨Z2043,Z6440,Z2043,Z2043⟩,⟨(R u113 Z2921 113),Z7473,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z500,(R (R Z4032 u48 48) u112 112),Z500,Z500⟩,⟨Z1436,(R (R (R Z5476 u22 22) u48 48) u112 112),Z1436,Z1436⟩,⟨(R u107 Z2236 107),Z6739,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3090,Z7622,Z3090,Z3090⟩⟩,⟨⟨(R u16 Z783 16),(R (R (R Z4821 u48 48) u87 87) u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1626,Z5773,Z1626,Z1626⟩,⟨(R u49 Z2505 49),Z6941,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u56 Z3266 56),Z7789,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,Z7833,(R u65 Z23 65)⟩,⟨(R Z908 u22 22),(R (R Z4938 u84 84) u87 87),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1755,(R (R Z5866 u48 48) u112 112),Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z7005,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3557,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1167,(R Z5132 u78 78),Z1167,Z1167⟩,⟨(R u109 Z1925 109),Z6296,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2759 u22 22),Z7286,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u16 Z355 16),Z3810,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1359 u92 92),(R (R Z5330 u84 84) u87 87),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R Z2101 u112 112) u120 120),Z6570,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z2979,(R Z7525 u92 92),Z2979,Z2979⟩⟩,⟨⟨Z559,(R (R Z4452 u48 48) u112 112),Z559,Z559⟩,⟨Z1519,(R Z5544 u87 87),Z1519,Z1519⟩,⟨(R u45 Z2299 45),Z6805,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3169,Z7730,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3359,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z983 u84 84) u87 87),Z4981,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1784,Z6008,Z1784,Z1784⟩,⟨(R u113 Z2558 113),Z7092,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3604,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1278,(R Z5181 u78 78),Z1278,Z1278⟩,⟨Z1975,Z6342,Z1975,Z1975⟩,⟨(R u56 Z2797 56),Z7422,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z392,Z3847,Z392,Z392⟩,⟨(R Z1407 u92 92),(R (R (R Z5377 u48 48) u84 84) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2197,Z6612,Z2197,Z2197⟩,⟨(R u43 Z3005 43),Z7552,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4704 u48 48) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1554 93),(R (R Z5593 u48 48) u112 112),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2324 109),Z6849,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3201,(R Z7754 u92 92),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z88,Z3439,Z88,Z88⟩,⟨(R Z1014 u24 24),(R (R Z5049 u48 48) u112 112),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1850,Z6072,Z1850,Z1850⟩,⟨(R u56 Z2646 56),Z7162,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z285,Z3656,Z285,Z285⟩,⟨Z1312,(R Z5219 u22 22),Z1312,Z1312⟩,⟨Z2006,(R Z6412 u92 92),Z2006,Z2006⟩,⟨(R u56 Z2848 56),(R Z7450 u92 92),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z472,Z3878,Z472,Z472⟩,⟨Z1424,(R Z5417 u84 84),Z1424,Z1424⟩,⟨(R u43 Z2223 43),Z6692,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3067,(R Z7594 u92 92),Z3067,Z3067⟩⟩,⟨⟨Z750,Z4774,Z750,Z750⟩,⟨(R u93 Z1599 93),Z5685,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6876,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3242,Z7775,Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z159,Z3503,Z159,Z159⟩,⟨(R u88 Z1132 88),(R (R (R (R Z5083 u48 48) u78 78) u84 84) u112 112),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1879,Z6136,Z1879,Z1879⟩,⟨(R u113 Z2708 113),(R Z7248 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z322,Z3712,Z322,Z322⟩,⟨Z1330,Z5275,Z1330,Z1330⟩,⟨Z2048,Z6516,Z2048,Z2048⟩,⟨(R u113 Z2937 113),Z7479,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4143 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1494 93),(R (R (R Z5489 u22 22) u48 48) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2240 107),Z6758,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3100 u92 92),(R Z7688 u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u16 Z791 16),Z4839,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1638,(R (R Z5781 u48 48) u112 112),Z1638,Z1638⟩,⟨(R u113 Z2509 113),Z6950,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u56 Z3273 56),Z7793,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3322,Z7842,(R u65 Z27 65)⟩,⟨(R Z931 u84 84),(R Z4945 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1770,Z5960,Z1770,Z1770⟩,⟨(R u49 Z2530 49),Z7021,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3575,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1172 u24 24),(R Z5151 u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,Z6308,Z1943,Z1943⟩,⟨Z2777,(R Z7401 u92 92),Z2777,Z2777⟩⟩,⟨⟨(R u16 Z362 16),Z3817,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1365,(R (R Z5339 u84 84) u87 87),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6580,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2986,(R Z7529 u92 92),Z2986,Z2986⟩⟩,⟨⟨Z579,(R (R Z4570 u48 48) u112 112),Z579,Z579⟩,⟨Z1538,(R (R (R Z5561 u48 48) u87 87) u112 112),Z1538,Z1538⟩,⟨(R u45 Z2309 45),(R Z6829 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3179,(R Z7735 u92 92),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3376,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z988 u87 87),(R (R Z4997 u48 48) u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1815 107),Z6028,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),(R Z7128 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z256,Z3616,Z256,Z256⟩,⟨Z1284,(R Z5190 u78 78),Z1284,Z1284⟩,⟨Z1982,Z6352,Z1982,Z1982⟩,⟨Z2827,Z7437,Z2827,Z2827⟩⟩,⟨⟨Z406,Z3859,Z406,Z406⟩,⟨(R Z1411 u92 92),(R (R (R Z5385 u48 48) u84 84) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2201,Z6628,Z2201,Z2201⟩,⟨(R u107 Z3031 107),Z7558,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4733 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1571 u78 78),Z5622,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2328 109),Z6853,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3206,(R Z7760 u92 92),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3464,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1065 u22 22),(R Z5063 u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1861,Z6086,Z1861,Z1861⟩,⟨Z2662,Z7191,Z2662,Z2662⟩⟩,⟨⟨(R Z294 u78 78),Z3672,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1316,(R Z5225 u87 87),Z1316,Z1316⟩,⟨Z2022,Z6420,Z2022,Z2022⟩,⟨(R u56 Z2857 56),Z7456,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z480,Z3883,Z480,Z480⟩,⟨Z1428,(R (R Z5429 u22 22) u87 87),Z1428,Z1428⟩,⟨(R u107 Z2227 107),Z6700,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3075,Z7599,Z3075,Z3075⟩⟩,⟨⟨(R Z773 u80 80),(R Z4789 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1605,(R (R Z5700 u48 48) u112 112),Z1605,Z1605⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6903,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3255,Z7781,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z163,Z3517,Z163,Z163⟩,⟨(R u88 Z1136 88),(R (R Z5094 u22 22) u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1884,Z6156,Z1884,Z1884⟩,⟨(R u113 Z2718 113),(R Z7256 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z331,Z3718,Z331,Z331⟩,⟨Z1340,(R (R Z5287 u48 48) u112 112),Z1340,Z1340⟩,⟨(R u56 Z2055 56),(R Z6534 u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2958,Z7484,Z2958,Z2958⟩⟩,⟨⟨Z512,(R (R Z4234 u48 48) u112 112),Z512,Z512⟩,⟨(R u93 Z1503 93),(R (R (R Z5500 u22 22) u48 48) u112 112),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u43 Z2245 43),Z6784,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3104 u92 92),(R Z7696 u92 92),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4889 u48 48) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 Z1653 88),(R (R Z5818 u48 48) u112 112),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2513 113),(R Z6982 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u56 Z3282 56),Z7814,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3303,Z7823,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4906 u22 22) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5838 u48 48) u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6996 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z172,Z3525,Z172,Z172⟩,⟨Z1160,(R (R Z5107 u78 78) u87 87),Z1160,Z1160⟩,⟨Z1889,Z6198,Z1889,Z1889⟩,⟨Z2731,Z7263,Z2731,Z2731⟩⟩,⟨⟨(R Z347 u87 87),Z3756,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1351,(R (R Z5305 u48 48) u112 112),Z1351,Z1351⟩,⟨Z2076,(R Z6548 u92 92),Z2076,Z2076⟩,⟨Z2968,Z7500,Z2968,Z2968⟩⟩,⟨⟨(R u107 Z547 107),(R Z4338 u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1510 93),(R (R (R Z5516 u48 48) u87 87) u112 112),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u107 Z2270 107),Z6792,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7710,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3337,Z7851,(R u65 Z32 65)⟩,⟨Z941,(R Z4954 u22 22),Z941,Z941⟩,⟨Z1776,Z5988,Z1776,Z1776⟩,⟨(R u113 Z2551 113),Z7033,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3585,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u88 (R Z1251 u87 87) 88) u120 120),(R (R (R Z5160 u48 48) u78 78) u112 112),(R (R u88 (R Z1251 u87 87) 88) u120 120),(R (R u88 (R Z1251 u87 87) 88) u120 120)⟩,⟨Z1964,Z6320,Z1964,Z1964⟩,⟨(R Z2782 u120 120),Z7408,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z380,Z3828,Z380,Z380⟩,⟨Z1385,(R Z5353 u84 84),Z1385,Z1385⟩,⟨Z2176,Z6590,Z2176,Z2176⟩,⟨Z2991,Z7534,Z2991,Z2991⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4632 u48 48) u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1544 u22 22) u29 29),(R Z5571 u87 87),(R (R Z1544 u22 22) u29 29),(R (R Z1544 u22 22) u29 29)⟩,⟨(R u109 Z2316 109),(R Z6841 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3185,(R Z7740 u92 92),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3412,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z998,(R (R Z5016 u48 48) u112 112),Z998,Z998⟩,⟨(R u107 Z1830 107),Z6048,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2614 113),Z7139,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3633,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u93 Z1299 93),(R Z5201 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1990,Z6384,Z1990,Z1990⟩,⟨(R (R Z2838 u87 87) u120 120),Z7442,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3864,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1417,(R (R (R Z5403 u48 48) u84 84) u112 112),Z1417,Z1417⟩,⟨Z2206,Z6653,Z2206,Z2206⟩,⟨(R u107 Z3042 107),Z7566,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4754 u78 78) u87 87),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1580,(R (R Z5645 u48 48) u112 112),Z1580,Z1580⟩,⟨(R u45 Z2337 45),Z6869,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,(R Z7765 u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1091 u87 87),(R (R (R Z5068 u48 48) u78 78) u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1869,Z6100,Z1869,Z1869⟩,⟨(R (R Z2679 u84 84) u120 120),Z7201,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨Z300,Z3683,Z300,Z300⟩,⟨Z1321,Z5248,Z1321,Z1321⟩,⟨Z2034,Z6434,Z2034,Z2034⟩,⟨(R u56 (R Z2866 u24 24) 56),Z7463,(R u56 (R Z2866 u24 24) 56),(R u56 (R Z2866 u24 24) 56)⟩⟩,⟨⟨Z489,(R (R Z4029 u48 48) u112 112),Z489,Z489⟩,⟨Z1433,(R (R (R Z5449 u22 22) u48 48) u112 112),Z1433,Z1433⟩,⟨(R u107 Z2233 107),Z6722,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3080,Z7617,Z3080,Z3080⟩⟩,⟨⟨(R u16 Z779 16),(R (R (R Z4808 u22 22) u48 48) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1617,(R (R Z5763 u48 48) u112 112),Z1617,Z1617⟩,⟨(R u49 Z2495 49),Z6916,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3263,Z7786,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3314 u112 112) u120 120),Z7827,(R u65 Z20 65)⟩,⟨(R Z905 u22 22),(R Z4918 u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1731,(R (R Z5854 u48 48) u112 112),Z1731,Z1731⟩,⟨(R u49 Z2523 49),Z7002,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z180,Z3542,Z180,Z180⟩,⟨Z1164,(R Z5117 u78 78),Z1164,Z1164⟩,⟨Z1913,Z6220,Z1913,Z1913⟩,⟨(R u56 Z2745 56),Z7282,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z352 u87 87),Z3773,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1355 u92 92),Z5312,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z6560 u92 92),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2975,(R Z7522 u92 92),Z2975,Z2975⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4402 u48 48) u87 87) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1516 93),(R (R (R Z5527 u48 48) u87 87) u112 112),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u107 Z2277 107),Z6800,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7725,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3353,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z959,(R Z4971 u87 87),Z959,Z959⟩,⟨Z1780,Z5996,Z1780,Z1780⟩,⟨(R u113 Z2555 113),Z7073,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3601,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1258,(R (R (R Z5173 u48 48) u78 78) u112 112),Z1258,Z1258⟩,⟨Z1969,Z6332,Z1969,Z1969⟩,⟨Z2787,(R Z7413 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z386,Z3842,Z386,Z386⟩,⟨Z1400,(R Z5373 u84 84),Z1400,Z1400⟩,⟨Z2180,Z6598,Z2180,Z2180⟩,⟨Z2996,Z7541,Z2996,Z2996⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4698 u48 48) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1549 93),(R (R (R Z5579 u48 48) u87 87) u112 112),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2321 109),(R Z6845 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3197,(R Z7746 u92 92),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3418,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,(R (R Z5037 u48 48) u112 112),Z1005,Z1005⟩,⟨Z1841,Z6066,Z1841,Z1841⟩,⟨Z2628,Z7144,Z2628,Z2628⟩⟩,⟨⟨Z276,Z3641,Z276,Z276⟩,⟨Z1309,(R Z5207 u84 84),Z1309,Z1309⟩,⟨Z1994,Z6400,Z1994,Z1994⟩,⟨(R u56 Z2843 56),(R Z7447 u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z455,Z3874,Z455,Z455⟩,⟨Z1421,(R (R (R Z5411 u48 48) u84 84) u112 112),Z1421,Z1421⟩,⟨(R u43 Z2213 43),Z6676,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3052,(R Z7590 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z696,(R Z4768 u84 84),Z696,Z696⟩,⟨Z1590,Z5669,Z1590,Z1590⟩,⟨(R u109 Z2361 109),Z6873,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3236,Z7771,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z139,Z3498,Z139,Z139⟩,⟨(R u88 Z1125 88),(R (R Z5076 u78 78) u84 84),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1876,Z6120,Z1876,Z1876⟩,⟨(R u49 Z2688 49),Z7239,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z314,Z3707,Z314,Z314⟩,⟨Z1325,Z5270,Z1325,Z1325⟩,⟨Z2044,Z6442,Z2044,Z2044⟩,⟨(R u113 Z2924 113),Z7474,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z501,(R (R Z4102 u48 48) u112 112),Z501,Z501⟩,⟨Z1437,(R Z5481 u22 22),Z1437,Z1437⟩,⟨(R u107 Z2237 107),Z6742,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3092,Z7626,Z3092,Z3092⟩⟩,⟨⟨(R u16 Z785 16),(R Z4825 u87 87),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u16 Z1628 16),(R (R Z5774 u48 48) u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2506 113),Z6944,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3268,Z7790,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,Z7836,(R u65 Z24 65)⟩,⟨Z926,(R Z4939 u84 84),Z926,Z926⟩,⟨Z1756,(R (R Z5867 u48 48) u112 112),Z1756,Z1756⟩,⟨(R u49 Z2527 49),Z7006,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3559,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1168,(R (R (R Z5133 u48 48) u78 78) u112 112),Z1168,Z1168⟩,⟨(R u109 Z1930 109),Z6298,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2768,Z7287,Z2768,Z2768⟩⟩,⟨⟨Z357,Z3811,Z357,Z357⟩,⟨Z1360,(R (R Z5333 u84 84) u87 87),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6572,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2983,(R Z7526 u92 92),Z2983,Z2983⟩⟩,⟨⟨Z565,(R (R Z4494 u48 48) u112 112),Z565,Z565⟩,⟨Z1531,(R (R (R Z5546 u48 48) u87 87) u112 112),Z1531,Z1531⟩,⟨(R u45 Z2300 45),(R Z6808 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3171,Z7732,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3372,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z4986 u48 48) u112 112),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u43 Z1789 43),Z6012,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),Z7098,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3613,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1279 u29 29),(R (R (R Z5184 u48 48) u78 78) u112 112),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z1976,Z6344,Z1976,Z1976⟩,⟨Z2802,(R Z7434 u92 92),Z2802,Z2802⟩⟩,⟨⟨(R u88 Z395 88),Z3848,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R Z1408 u92 92),(R Z5379 u84 84),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2198,Z6616,Z2198,Z2198⟩,⟨(R u43 Z3009 43),Z7554,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4705 u48 48) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1558,Z5595,Z1558,Z1558⟩,⟨(R u109 Z2325 109),Z6850,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3202,(R Z7756 u92 92),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,(R (R Z5050 u48 48) u112 112),Z1042,Z1042⟩,⟨Z1853,Z6074,Z1853,Z1853⟩,⟨(R u56 Z2647 56),Z7166,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z286,Z3658,Z286,Z286⟩,⟨Z1313,(R Z5220 u22 22),Z1313,Z1313⟩,⟨Z2017,Z6414,Z2017,Z2017⟩,⟨(R u56 Z2851 56),(R Z7451 u92 92),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z475,Z3880,Z475,Z475⟩,⟨Z1425,(R (R Z5423 u22 22) u87 87),Z1425,Z1425⟩,⟨(R u43 Z2224 43),Z6694,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3070,(R Z7595 u92 92),Z3070,Z3070⟩⟩,⟨⟨Z764,(R (R Z4779 u48 48) u112 112),Z764,Z764⟩,⟨(R u93 Z1601 93),(R (R Z5688 u48 48) u112 112),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6877,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3244,Z7776,Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z160,Z3505,Z160,Z160⟩,⟨(R u88 Z1133 88),(R (R Z5085 u78 78) u84 84),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1880,Z6140,Z1880,Z1880⟩,⟨(R u113 Z2712 113),(R Z7249 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z323,Z3713,Z323,Z323⟩,⟨Z1333,Z5276,Z1333,Z1333⟩,⟨Z2049,Z6526,Z2049,Z2049⟩,⟨Z2942,Z7480,Z2942,Z2942⟩⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4170 u48 48) u78 78) u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1495 93),(R Z5491 u22 22),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2241 107),Z6779,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3101 u92 92),(R Z7689 u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4844 u48 48) u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u16 Z1641 16),(R (R Z5782 u48 48) u112 112),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2510 113),Z6951,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u56 Z3275 56),Z7795,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3324,Z7845,(R u65 Z28 65)⟩,⟨(R Z932 u84 84),(R Z4946 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1771,Z5972,Z1771,Z1771⟩,⟨(R u49 Z2531 49),Z7022,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z194,Z3577,Z194,Z194⟩,⟨(R Z1173 u24 24),(R (R (R Z5152 u48 48) u78 78) u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1955,(R Z6310 u92 92),Z1955,Z1955⟩,⟨Z2778,Z7402,Z2778,Z2778⟩⟩,⟨⟨(R u16 Z364 16),Z3820,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1381,(R Z5342 u84 84),Z1381,Z1381⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6582,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2987,(R Z7530 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4571 u48 48) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1540 u22 22) u29 29),(R Z5563 u87 87),(R (R Z1540 u22 22) u29 29),(R (R Z1540 u22 22) u29 29)⟩,⟨(R u45 Z2312 45),Z6833,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3180,(R Z7736 u92 92),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3378,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z991,Z4999,Z991,Z991⟩,⟨(R u107 Z1818 107),Z6032,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),(R Z7131 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z262,Z3617,Z262,Z262⟩,⟨(R u93 Z1286 93),(R (R Z5194 u84 84) u87 87),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1983,(R Z6362 u92 92),Z1983,Z1983⟩,⟨Z2830,Z7438,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z414 1),Z3860,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,(R Z5387 u84 84),Z1412,Z1412⟩,⟨Z2202,Z6630,Z2202,Z2202⟩,⟨(R u107 Z3033 107),Z7559,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u16 Z674 16),(R (R Z4746 u48 48) u112 112),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1572,Z5630,Z1572,Z1572⟩,⟨Z2329,Z6855,Z2329,Z2329⟩,⟨Z3207,(R Z7761 u92 92),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1067 u22 22) u29 29),(R Z5064 u78 78),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1862,Z6088,Z1862,Z1862⟩,⟨Z2668,(R Z7192 u92 92),Z2668,Z2668⟩⟩,⟨⟨(R Z295 u78 78),Z3674,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1317,(R Z5228 u87 87),Z1317,Z1317⟩,⟨Z2025,Z6422,Z2025,Z2025⟩,⟨(R u56 Z2861 56),Z7457,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z483,Z3884,Z483,Z483⟩,⟨Z1429,(R (R Z5430 u22 22) u87 87),Z1429,Z1429⟩,⟨(R u107 Z2228 107),Z6706,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3076,Z7600,Z3076,Z3076⟩⟩,⟨⟨(R Z774 u80 80),(R Z4792 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1608,(R (R Z5701 u48 48) u112 112),Z1608,Z1608⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6908,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3258,Z7782,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z164,Z3519,Z164,Z164⟩,⟨(R u88 Z1137 88),(R (R Z5096 u22 22) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1885,Z6160,Z1885,Z1885⟩,⟨(R u113 Z2719 113),Z7257,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z333,Z3719,Z333,Z333⟩,⟨Z1341,(R (R Z5293 u48 48) u112 112),Z1341,Z1341⟩,⟨(R u56 Z2059 56),(R Z6536 u92 92),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2959,Z7485,Z2959,Z2959⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4236 u48 48) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1504 93),(R (R (R Z5501 u22 22) u48 48) u112 112),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u43 Z2246 43),Z6785,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3108 45),Z7700,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4895 u48 48) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u88 Z1660 88),(R (R Z5823 u48 48) u112 112),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u113 Z2514 113),Z6987,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3287 u48 48),Z7816,(R Z3287 u48 48),(R Z3287 u48 48)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34874 ok34874)
