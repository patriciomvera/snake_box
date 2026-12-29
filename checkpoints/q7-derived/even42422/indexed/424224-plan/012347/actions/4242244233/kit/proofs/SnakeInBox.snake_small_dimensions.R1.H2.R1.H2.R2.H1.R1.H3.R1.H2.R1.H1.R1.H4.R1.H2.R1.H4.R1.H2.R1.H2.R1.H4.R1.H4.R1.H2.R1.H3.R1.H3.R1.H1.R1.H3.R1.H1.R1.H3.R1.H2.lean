import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s25793 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 13420736819216) (lf 3589) (lf 3589)) (node (lf 14107824679) (lf 34124362798) (lf 14107824679) (lf 14107824679)) (node (lf 8389164252632262) (lf 8176262159829004) (lf 8389164252632262) (lf 8389164252632262)) (lf 34021419701)) (node (node (lf 27017941637) (lf 13763241594896) (lf 27017941637) (lf 27017941637)) (node (lf 32932981427) (lf 33873262656) (lf 32932981427) (lf 32932981427)) (node (lf 31765077) (lf 9019453366887460) (lf 31765077) (lf 31765077)) (lf 34560391869)) (node (node (lf 38084237) (lf 26883428376) (lf 38084237) (lf 38084237)) (node (lf 97855) (lf 14526159292452) (lf 97855) (lf 97855)) (node (lf 100003) (lf 16792829880362) (lf 100003) (lf 100003)) (lf 212253)) (node (node (lf 29031214216) (lf 24200636446) (lf 29031214216) (lf 29031214216)) (node (lf 60658375) (lf 12942114313224) (lf 60658375) (lf 60658375)) (node (lf 62248653) (lf 9023580830489668) (lf 62248653) (lf 62248653)) (lf 218447))) (node (node (node (lf 99987) (lf 83484) (lf 99987) (lf 99987)) (node (lf 28592653) (lf 66649134) (lf 28592653) (lf 28592653)) (node (lf 28105872017) (lf 15968188813326) (lf 28105872017) (lf 28105872017)) (lf 64874167)) (node (node (lf 44899979) (lf 26881331216) (lf 44899979) (lf 44899979)) (node (lf 8470687271) (lf 33878505556) (lf 8470687271) (lf 8470687271)) (node (lf 114397) (lf 8316590553594916) (lf 114397) (lf 114397)) (lf 34560931575)) (node (node (lf 7400970914441363) (lf 20508) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 17062196767) (lf 16246161070122) (lf 17062196767) (lf 17062196767)) (node (lf 64346853) (lf 8319478650687538) (lf 64346853) (lf 64346853)) (lf 204071)) (node (node (lf 15281266963606) (lf 8740314044999710) (lf 15281266963606) (lf 15281266963606)) (node (lf 28104297097) (lf 7331836686534664) (lf 28104297097) (lf 28104297097)) (lf 62770895) (lf 212315))) (node (node (node (lf 39131781) (lf 47793718) (lf 39131781) (lf 39131781)) (node (lf 10633247847109646) (lf 13218583966774) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 6128138514200037396) (lf 8596688995374100) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 6777925769845846072)) (node (node (lf 27418237578) (lf 10878088920088) (lf 27418237578) (lf 27418237578)) (node (lf 7664855593) (lf 16246152157192) (lf 7664855593) (lf 7664855593)) (node (lf 32815701) (lf 15965226037286) (lf 32815701) (lf 32815701)) (lf 17346916929)) (node (node (lf 12389946041476) (lf 25786610716) (lf 12389946041476) (lf 12389946041476)) (node (lf 33849919) (lf 31730792556) (lf 33849919) (lf 33849919)) (node (lf 60657319) (lf 17617720998968) (lf 60657319) (lf 60657319)) (lf 214327)) (node (node (lf 20003) (lf 47737896) (lf 20003) (lf 20003)) (node (lf 10354461197) (lf 12941310052364) (lf 10354461197) (lf 10354461197)) (lf 17624191848656) (lf 207213))) (node (node (node (lf 6977933276680327) (lf 65095288) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 92725) (lf 17480549957690) (lf 92725) (lf 92725)) (node (lf 111315) (lf 5992772710976548) (lf 111315) (lf 111315)) (lf 66451187)) (node (node (lf 10877042234502) (lf 39869464) (lf 10877042234502) (lf 10877042234502)) (node (lf 16257413673) (lf 14521860114452) (lf 16257413673) (lf 16257413673)) (node (lf 54887) (lf 9019454172193834) (lf 54887) (lf 54887)) (lf 203659)) (node (node (lf 41758355) (lf 55617564) (lf 41758355) (lf 41758355)) (node (lf 5840189336935760900) (lf 17620560576592) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 29153899) (lf 16245763135568) (lf 29153899) (lf 29153899)) (lf 220481)) (node (node (lf 7394316839) (lf 55617576) (lf 7394316839) (lf 7394316839)) (node (lf 31863442061) (lf 8315762698642444) (lf 31863442061) (lf 31863442061)) (lf 6705727369736931380) (lf 201607)))) (node (node (node (node (lf 71301) (lf 42803216) (lf 71301) (lf 71301)) (node (lf 14103628297) (lf 17343110479918) (lf 14103628297) (lf 14103628297)) (node (lf 8389164117101710) (lf 12941579013134) (lf 8389164117101710) (lf 8389164117101710)) (lf 8742593090398388)) (node (node (lf 13763258682500) (lf 14038120553488) (lf 13763258682500) (lf 13763258682500)) (node (lf 25414683285) (lf 33338486856) (lf 25414683285) (lf 25414683285)) (node (lf 56994505) (lf 16239836557348) (lf 56994505) (lf 56994505)) (lf 9024618900871356)) (node (node (lf 38083209) (lf 8740313239693336) (lf 38083209) (lf 38083209)) (node (lf 17062723131) (lf 14522670142502) (lf 17062723131) (lf 17062723131)) (node (lf 30724709) (lf 25279623218) (lf 30724709) (lf 30724709)) (lf 210207)) (node (node (lf 15481371) (lf 8949358694788126) (lf 15481371) (lf 15481371)) (node (lf 8106588688450694) (lf 13487288905736) (lf 8106588688450694) (lf 8106588688450694)) (lf 66443981) (lf 209233))) (node (node (node (lf 5509637) (lf 42810398) (lf 5509637) (lf 5509637)) (node (lf 8468059687) (lf 8738255413472308) (lf 8468059687) (lf 8468059687)) (node (lf 54893201) (lf 8598062579612686) (lf 54893201) (lf 54893201)) (lf 127609)) (node (node (lf 7118946179815563) (lf 8950868644239376) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 5588619561984091158) (lf 34157427836) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 113307) (lf 11704605889574) (lf 113307) (lf 113307)) (lf 34291445439)) (node (node (lf 11422413333) (lf 26862443548) (lf 11422413333) (lf 11422413333)) (node (lf 17062190623) (lf 49325624) (lf 17062190623) (lf 17062190623)) (node (lf 64342693) (lf 9023440975616050) (lf 64342693) (lf 64342693)) (lf 210223)) (node (node (lf 8141337) (lf 34132786206) (lf 8141337) (lf 8141337)) (node (lf 8177095005538440) (lf 9021511193108488) (lf 8177095005538440) (lf 8177095005538440)) (lf 122605) (lf 220075))) (node (node (node (lf 51718789) (lf 99898) (lf 51718789) (lf 51718789)) (node (lf 7933291059) (lf 25817546806) (lf 7933291059) (lf 7933291059)) (node (lf 8600134121530564) (lf 8597238751192084) (lf 8600134121530564) (lf 8600134121530564)) (lf 17625670871256)) (node (node (lf 6316368399) (lf 20413173784) (lf 6316368399) (lf 6316368399)) (node (lf 8739122713) (lf 14522663326732) (lf 8739122713) (lf 8739122713)) (node (lf 32815645) (lf 15968195104806) (lf 32815645) (lf 32815645)) (lf 34560932545)) (node (node (lf 14592727393412) (lf 13769684058140) (lf 14592727393412) (lf 14592727393412)) (node (lf 34544647869) (lf 32804534388) (lf 34544647869) (lf 34544647869)) (node (lf 16267907625) (lf 16799258171448) (lf 16267907625) (lf 16267907625)) (lf 205113)) (node (node (lf 85667) (lf 33317483560) (lf 85667) (lf 85667)) (node (lf 14651005453) (lf 11426238319628) (lf 14651005453) (lf 14651005453)) (lf 64874163) (lf 218023))) (node (node (node (lf 9808654857) (lf 66668158) (lf 9808654857) (lf 9808654857)) (node (lf 7126927893) (lf 55617594) (lf 7126927893) (lf 7126927893)) (node (lf 111255) (lf 6274522567693348) (lf 111255) (lf 111255)) (lf 17488635880682)) (node (node (lf 14177456166022) (lf 8738114216421400) (lf 14177456166022) (lf 14177456166022)) (node (lf 5624718865320142872) (lf 15349983509524) (lf 5624718865320142872) (lf 5624718865320142872)) (node (lf 120549) (lf 14316489175082) (lf 120549) (lf 120549)) (lf 198921)) (node (node (lf 48049799) (lf 66123804) (lf 48049799) (lf 48049799)) (node (lf 30788651653) (lf 7328125834763272) (lf 30788651653) (lf 30788651653)) (node (lf 62248651) (lf 16386423315560) (lf 62248651) (lf 62248651)) (lf 202053)) (node (node (lf 5299825134215644166) (lf 66649128) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8317833031813260) (lf 16236615331852) (lf 8317833031813260) (lf 8317833031813260)) (lf 33484564181) (lf 215421)))) (node (node (node (node (lf 71303) (lf 21917359128) (lf 71303) (lf 71303)) (node (lf 44909706) (lf 17069305270318) (lf 44909706) (lf 44909706)) (node (lf 11827525788405776) (lf 12251140482062) (lf 11827525788405776) (lf 11827525788405776)) (lf 33354359)) (node (node (lf 3938827) (lf 24196966416) (lf 3938827) (lf 3938827)) (node (lf 12943601780884) (lf 28507678796) (lf 12943601780884) (lf 12943601780884)) (node (lf 56988313) (lf 13081976536100) (lf 56988313) (lf 56988313)) (lf 9024618093459644)) (node (node (lf 14313150027912) (lf 21218475036) (lf 14313150027912) (lf 14313150027912)) (node (lf 8740691487) (lf 28364533802) (lf 8740691487) (lf 8740691487)) (node (lf 28625445) (lf 16791473516594) (lf 28625445) (lf 28625445)) (lf 198949)) (node (node (lf 21247108234) (lf 17063668118558) (lf 21247108234) (lf 21247108234)) (node (lf 14112033289) (lf 13494286059528) (lf 14112033289) (lf 14112033289)) (lf 17074789935) (lf 217429))) (node (node (node (lf 18094597) (lf 42759214) (lf 18094597) (lf 18094597)) (node (lf 14914706987) (lf 25817022516) (lf 14914706987) (lf 14914706987)) (node (lf 109267) (lf 12941312149524) (lf 109267) (lf 109267)) (lf 16271069753)) (node (node (lf 20193805) (lf 33860679696) (lf 20193805) (lf 20193805)) (node (lf 33201942183) (lf 15346490689544) (lf 33201942183) (lf 33201942183)) (node (lf 108235) (lf 8174478943081510) (lf 108235) (lf 108235)) (lf 9024756340341950)) (node (node (lf 4974933052512019460) (lf 13218315528220) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 34275683999) (lf 29980392504) (lf 34275683999) (lf 34275683999)) (node (lf 27577895) (lf 27966611512) (lf 27577895) (lf 27577895)) (lf 205107)) (node (node (lf 17055257) (lf 26862443560) (lf 17055257) (lf 17055257)) (node (lf 104011) (lf 5780426305054732) (lf 104011) (lf 104011)) (lf 67492585) (lf 207203))) (node (node (node (lf 10228231) (lf 50366016) (lf 10228231) (lf 10228231)) (node (lf 5516420955041973266) (lf 27428165686) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 8600133718083732) (lf 17612083851284) (lf 8600133718083732) (lf 8600133718083732)) (lf 128635)) (node (node (lf 4866635141830415366) (lf 14176633770008) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 16255315481) (lf 14525347691532) (lf 16255315481) (lf 16255315481)) (node (lf 48719) (lf 17617462558758) (lf 48719) (lf 48719)) (lf 67500793)) (node (node (lf 14430743) (lf 17343110479900) (lf 14430743) (lf 14430743)) (node (lf 35395) (lf 16247776925758) (lf 35395) (lf 35395)) (node (lf 12674634408824872) (lf 16793103034430) (lf 12674634408824872) (lf 12674634408824872)) (lf 217403)) (node (node (lf 13914661) (lf 50364456) (lf 13914661) (lf 13914661)) (node (lf 31863445189) (lf 11701116228620) (lf 31863445189) (lf 31863445189)) (lf 16808995443) (lf 211321))) (node (node (node (lf 4758337233296296964) (lf 8736188997316624) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 15718443557) (lf 7261750335934528) (lf 15718443557) (lf 15718443557)) (node (lf 114375) (lf 6907841270010916) (lf 114375) (lf 114375)) (lf 13378874296035420)) (node (node (lf 10876100109) (lf 8738251655375896) (lf 10876100109) (lf 10876100109)) (node (lf 11056284949046298) (lf 14522669618212) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 120551) (lf 16790399774762) (lf 120551) (lf 120551)) (lf 208137)) (node (node (lf 7656974857) (lf 41439262) (lf 7656974857) (lf 7656974857)) (node (lf 7473132551373956) (lf 5992631513925640) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62772907) (lf 16799277049964) (lf 62772907) (lf 62772907)) (lf 211273)) (node (node (lf 30917873314) (lf 24442858542) (lf 30917873314) (lf 30917873314)) (node (lf 14919441935) (lf 13494287108108) (lf 14919441935) (lf 14919441935)) (lf 34022484709) (lf 210303)))) (node (node (node (node (lf 75403) (lf 42807320) (lf 75403) (lf 75403)) (node (lf 31451858058) (lf 54041646) (lf 31451858058) (lf 31451858058)) (node (lf 28105874121) (lf 15962004811790) (lf 28105874121) (lf 28105874121)) (lf 66974455)) (node (node (lf 40704651) (lf 37778448) (lf 40704651) (lf 40704651)) (node (lf 16792832788628) (lf 33340059726) (lf 16792832788628) (lf 16792832788628)) (node (lf 63059) (lf 16243072489508) (lf 63059) (lf 63059)) (lf 6886012574028577854)) (node (node (lf 40708755) (lf 13215362726940) (lf 40708755) (lf 40708755)) (node (lf 8471211551) (lf 14525355555882) (lf 8471211551) (lf 8471211551)) (node (lf 62247653) (lf 16243076159538) (lf 62247653) (lf 62247653)) (lf 208165)) (node (node (lf 16530959) (lf 26885001246) (lf 16530959) (lf 16530959)) (node (lf 5912387942937561096) (lf 16380504103944) (lf 5912387942937561096) (lf 5912387942937561096)) (lf 12886153763527726) (lf 213335))) (node (node (node (lf 37032581) (lf 47269428) (lf 37032581) (lf 37032581)) (node (lf 14910508559) (lf 28501387316) (lf 14910508559) (lf 14910508559)) (node (lf 109141) (lf 12941580586004) (lf 109141) (lf 109141)) (lf 6777925770117435448)) (node (node (lf 27552717451) (lf 13214557419544) (lf 27552717451) (lf 27552717451)) (node (lf 16929599868054) (lf 15349980363784) (lf 16929599868054) (lf 16929599868054)) (node (lf 104091) (lf 6697285060158502) (lf 104091) (lf 104091)) (lf 131713)) (node (node (lf 24333593221) (lf 13218583964700) (lf 24333593221) (lf 24333593221)) (node (lf 34141732510) (lf 29980457022) (lf 34141732510) (lf 34141732510)) (node (lf 62771943) (lf 32798468152) (lf 62771943) (lf 62771943)) (lf 219445)) (node (node (lf 17054225) (lf 13218315528232) (lf 17054225) (lf 17054225)) (node (lf 53843595) (lf 8595176093132812) (lf 53843595) (lf 53843595)) (lf 67490513) (lf 207209))) (node (node (node (lf 52236935) (lf 53577292) (lf 52236935) (lf 52236935)) (node (lf 16654588274338) (lf 34139077686) (lf 16654588274338) (lf 16654588274338)) (node (lf 42567) (lf 16243068295188) (lf 42567) (lf 42567)) (lf 33355323)) (node (node (lf 27821153927) (lf 12389920562200) (lf 27821153927) (lf 27821153927)) (node (lf 7664325145) (lf 15971275296780) (lf 7664325145) (lf 7664325145)) (node (lf 130783) (lf 6697285597029418) (lf 130783) (lf 130783)) (lf 17695063011520)) (node (node (lf 40185491) (lf 17481623703580) (lf 40185491) (lf 40185491)) (node (lf 100933) (lf 16246167885892) (lf 100933) (lf 100933)) (node (lf 65393381) (lf 16244152522820) (lf 65393381) (lf 65393381)) (lf 211265)) (node (node (lf 30644978820) (lf 17069305270312) (lf 30644978820) (lf 30644978820)) (node (lf 28105345677) (lf 8315212942824460) (lf 28105345677) (lf 28105345677)) (lf 16271067733) (lf 217465))) (node (node (node (lf 27015844487) (lf 17061789054992) (lf 27015844487) (lf 27015844487)) (node (lf 10844765592773652) (lf 28504533056) (lf 10844765592773652) (lf 10844765592773652)) (node (lf 102039) (lf 12943195399204) (lf 102039) (lf 102039)) (lf 34023009005)) (node (node (lf 10876099081) (lf 7472301445513240) (lf 10876099081) (lf 10876099081)) (node (lf 33873296052) (lf 29973573668) (lf 33873296052) (lf 33873296052)) (node (lf 120515) (lf 14318928699434) (lf 120515) (lf 120515)) (lf 198933)) (node (node (lf 20574709896) (lf 13215362735134) (lf 20574709896) (lf 20574709896)) (node (lf 101959) (lf 11425701448712) (lf 101959) (lf 101959)) (node (lf 121453) (lf 8177094309748804) (lf 121453) (lf 121453)) (lf 212301)) (node (node (lf 7661178405) (lf 17479207775278) (lf 7661178405) (lf 7661178405)) (node (lf 6020685853485730830) (lf 16380505152524) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 33484556981) (lf 217471))))) (node (node (node (node (node (lf 9735) (lf 26210220048) (lf 9735) (lf 9735)) (node (lf 14103629321) (lf 13769684058158) (lf 14103629321) (lf 14103629321)) (node (lf 7825252091006094) (lf 8319473550413836) (lf 7825252091006094) (lf 7825252091006094)) (lf 8883537143515348)) (node (node (lf 27017945737) (lf 14175560028176) (lf 27017945737) (lf 27017945737)) (node (lf 24340417173) (lf 34141699136) (lf 24340417173) (lf 24340417173)) (node (lf 23374361) (lf 25275953188) (lf 23374361) (lf 23374361)) (lf 34021431997)) (node (node (lf 38084233) (lf 27420301336) (lf 38084233) (lf 38084233)) (node (lf 8740697655) (lf 14527769911332) (lf 8740697655) (lf 8740697655)) (node (lf 8530729332999330) (lf 17617463607338) (lf 8530729332999330) (lf 8530729332999330)) (lf 215325)) (node (node (lf 29031213192) (lf 12528166399006) (lf 29031213192) (lf 29031213192)) (node (lf 52792967) (lf 7330049980126216) (lf 52792967) (lf 52792967)) (node (lf 34019333837) (lf 9023585662327912) (lf 34019333837) (lf 34019333837)) (lf 198993))) (node (node (node (lf 6836920372497540) (lf 99868) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 40276346892) (lf 12531119189044) (lf 40276346892) (lf 40276346892)) (node (lf 54894225) (lf 16243066722318) (lf 54894225) (lf 54894225)) (lf 66973415)) (node (node (lf 53288587) (lf 8880225021628432) (lf 53288587) (lf 53288587)) (node (lf 8470160935) (lf 34146942036) (lf 8470160935) (lf 8470160935)) (node (lf 113363) (lf 8598065532402724) (lf 113363) (lf 113363)) (lf 34560931567)) (node (node (lf 76309) (lf 33317474332) (lf 76309) (lf 76309)) (node (lf 8470158879) (lf 16383600024618) (lf 8470158879) (lf 8470158879)) (node (lf 62245573) (lf 8600953629495346) (lf 62245573) (lf 62245573)) (lf 208167)) (node (node (lf 15281266963598) (lf 8881051534403614) (lf 15281266963598) (lf 15281266963598)) (node (lf 31325522569) (lf 8177086256685064) (lf 31325522569) (lf 31325522569)) (lf 66969295) (lf 215387))) (node (node (node (lf 43326085) (lf 51211318) (lf 43326085) (lf 43326085)) (node (lf 98961) (lf 47739958) (lf 98961) (lf 98961)) (node (lf 6128983214411523092) (lf 12251945788436) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 33484559065)) (node (node (lf 27417449604) (lf 10878093638680) (lf 27417449604) (lf 27417449604)) (node (lf 7664855577) (lf 17620541702152) (lf 7664855577) (lf 7664855577)) (node (lf 24422941) (lf 13081977060390) (lf 24422941) (lf 24422941)) (lf 26405625720896)) (node (node (lf 14588969297028) (lf 27400369180) (lf 14588969297028) (lf 14588969297028)) (node (lf 33849913) (lf 31733938284) (lf 33849913) (lf 33849913)) (node (lf 8671741968485542) (lf 16244131530808) (lf 8671741968485542) (lf 8671741968485542)) (lf 217399)) (node (node (lf 22051) (lf 17066889341992) (lf 22051) (lf 22051)) (node (lf 14649955853) (lf 6696319497816076) (lf 14649955853) (lf 14649955853)) (lf 30729779) (lf 197999))) (node (node (node (lf 70153) (lf 65111672) (lf 70153) (lf 70153)) (node (lf 7664330277) (lf 52465722) (lf 7664330277) (lf 7664330277)) (node (lf 114393) (lf 11429459545124) (lf 114393) (lf 114393)) (lf 66451179)) (node (node (lf 14175577117830) (lf 17062862806040) (lf 14175577117830) (lf 14175577117830)) (node (lf 16257413657) (lf 15346493835284) (lf 16257413657) (lf 16257413657)) (node (lf 58983) (lf 25277526058) (lf 58983) (lf 58983)) (lf 205711)) (node (node (lf 48049811) (lf 17070915889180) (lf 48049811) (lf 48049811)) (node (lf 28642218693) (lf 12938087766024) (lf 28642218693) (lf 28642218693)) (node (lf 28628523) (lf 16383202090064) (lf 28628523) (lf 28628523)) (lf 222127)) (node (node (lf 13838868007) (lf 17070915889192) (lf 13838868007) (lf 13838868007)) (node (lf 31867640461) (lf 8597237677450252) (lf 31867640461) (lf 31867640461)) (lf 6705586425683814452) (lf 211325)))) (node (node (node (node (lf 75397) (lf 51191824) (lf 75397) (lf 75397)) (node (lf 14107824649) (lf 17480549957678) (lf 14107824649) (lf 14107824649)) (node (lf 107089) (lf 8385307078052878) (lf 107089) (lf 107089)) (lf 8883330578753716)) (node (node (lf 13764332424324) (lf 14175560031248) (lf 13764332424324) (lf 13764332424324)) (node (lf 32932981413) (lf 33875359816) (lf 32932981413) (lf 32932981413)) (node (lf 65385173) (lf 16377276035108) (lf 65385173) (lf 65385173)) (lf 9024618900863164)) (node (node (lf 28089588361) (lf 33325903896) (lf 28089588361) (lf 28089588361)) (node (lf 8740695599) (lf 28369308710) (lf 8740695599) (lf 8740695599)) (node (lf 27576901) (lf 13080607617074) (lf 27576901) (lf 27576901)) (lf 213279)) (node (node (lf 15482395) (lf 13215362741278) (lf 15482395) (lf 15482395)) (node (lf 102985) (lf 14311925772296) (lf 102985) (lf 102985)) (lf 34019330765) (lf 211285))) (node (node (node (lf 9703941) (lf 51199006) (lf 9703941) (lf 9703941)) (node (lf 6319525391) (lf 47215668) (lf 6319525391) (lf 6319525391)) (node (lf 54891153) (lf 5992633124538388) (lf 54891153) (lf 54891153)) (lf 16271600185)) (node (node (lf 72205) (lf 27686640656) (lf 72205) (lf 72205)) (node (lf 5588619561984085014) (lf 28364553770) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 114387) (lf 12942122177574) (lf 114387) (lf 114387)) (lf 34291441343)) (node (node (lf 7121152517) (lf 23580) (lf 7121152517) (lf 7121152517)) (node (lf 25954184863) (lf 55408696) (lf 25954184863) (lf 25954184863)) (node (lf 60132005) (lf 9023990731434034) (lf 60132005) (lf 60132005)) (lf 216367)) (node (node (lf 8141329) (lf 8883525435584542) (lf 8141329) (lf 8141329)) (node (lf 8177644761352328) (lf 9023572777425928) (lf 8177644761352328) (lf 8177644761352328)) (lf 122601) (lf 197987))) (node (node (node (lf 51726981) (lf 33337176122) (lf 51726981) (lf 51726981)) (node (lf 5514450355327091730) (lf 8738942876680246) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 7755433910044820) (lf 25271758868) (lf 7755433910044820) (lf 7755433910044820)) (lf 17144231350488)) (node (node (lf 10611335695) (lf 12389920559128) (lf 10611335695) (lf 10611335695)) (node (lf 16257413687) (lf 29967282188) (lf 16257413687) (lf 16257413687)) (node (lf 58043085) (lf 16243073013798) (lf 58043085) (lf 58043085)) (lf 67501817)) (node (node (lf 14592728181380) (lf 14182002491420) (lf 14592728181380) (lf 14592728181380)) (node (lf 67470015) (lf 32798468191) (lf 67470015) (lf 67470015)) (node (lf 12674634408839240) (lf 17624968783928) (lf 12674634408839240) (lf 12674634408839240)) (lf 210235)) (node (node (lf 87715) (lf 34124362792) (lf 87715) (lf 87715)) (node (lf 12502469133) (lf 12941578488844) (lf 12502469133) (lf 12502469133)) (lf 65922739) (lf 199029))) (node (node (node (lf 4757210232804084740) (lf 66684542) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 15717393957) (lf 65073210) (lf 15717393957) (lf 15717393957)) (node (lf 108231) (lf 11704337454116) (lf 108231) (lf 108231)) (lf 129661)) (node (node (lf 74257) (lf 12527361092632) (lf 74257) (lf 74257)) (node (lf 8471209515) (lf 14526155098132) (lf 8471209515) (lf 8471209515)) (node (lf 124645) (lf 15965762908202) (lf 124645) (lf 124645)) (lf 200969)) (node (node (lf 78361) (lf 66649116) (lf 78361) (lf 78361)) (node (lf 30791801541) (lf 12939161511944) (lf 30791801541) (lf 30791801541)) (node (lf 62248619) (lf 16798740179048) (lf 62248619) (lf 62248619)) (lf 204101)) (node (node (lf 5299825683971458054) (lf 12531118139438) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8318658068976780) (lf 16786373242892) (lf 8318658068976780) (lf 8318658068976780)) (lf 33484564149) (lf 217469)))) (node (node (node (node (lf 75399) (lf 12528862129176) (lf 75399) (lf 75399)) (node (lf 61429410) (lf 17481623703598) (lf 61429410) (lf 61429410)) (node (lf 23100636305424) (lf 12943189632014) (lf 23100636305424) (lf 23100636305424)) (lf 31780407)) (node (node (lf 11278859) (lf 12526287350800) (lf 11278859) (lf 11278859)) (node (lf 16792832795812) (lf 33339535436) (lf 16792832795812) (lf 16792832795812)) (node (lf 65385113) (lf 13494293399588) (lf 65385113) (lf 65385113)) (lf 130687)) (node (node (lf 13380115) (lf 12390725860380) (lf 13380115) (lf 13380115)) (node (lf 17062723119) (lf 28369310762) (lf 17062723119) (lf 17062723119)) (node (lf 30722629) (lf 17616110383154) (lf 30722629) (lf 30722629)) (lf 199973)) (node (node (lf 7612941) (lf 17475986551838) (lf 7612941) (lf 7612941)) (node (lf 14114132489) (lf 14318919786504) (lf 14114132489) (lf 14114132489)) (lf 12886153764588622) (lf 218453))) (node (node (node (lf 9710085) (lf 83502) (lf 9710085) (lf 9710085)) (node (lf 14910510607) (lf 8738942608244788) (lf 14910510607) (lf 14910510607)) (node (lf 108227) (lf 8314801699702804) (lf 108227) (lf 108227)) (lf 16271061561)) (node (node (lf 7608837) (lf 34129116176) (lf 7608837) (lf 7608837)) (node (lf 13081309170838) (lf 15346759126024) (lf 13081309170838) (lf 13081309170838)) (node (lf 128723) (lf 9018903879504934) (lf 128723) (lf 128723)) (lf 9024756338244798)) (node (node (lf 4974933053049678340) (lf 47212572) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 25819966622) (lf 28371355704) (lf 25819966622) (lf 25819966622)) (node (lf 29150759) (lf 31187849272) (lf 29150759) (lf 29150759)) (lf 211253)) (node (node (lf 17055249) (lf 27669322792) (lf 17055249) (lf 17055249)) (node (lf 20748875) (lf 6273007517968396) (lf 20748875) (lf 20748875)) (lf 121577) (lf 199017))) (node (node (node (lf 10231303) (lf 51216448) (lf 10231303) (lf 10231303)) (node (lf 24609384083) (lf 28501911606) (lf 24609384083) (lf 24609384083)) (node (lf 45651) (lf 13081972341780) (lf 45651) (lf 45651)) (lf 33356411)) (node (node (lf 21378702987) (lf 14588952203288) (lf 21378702987) (lf 21378702987)) (node (lf 8739121705) (lf 15349981412364) (lf 8739121705) (lf 8739121705)) (node (lf 65119) (lf 8177090283216934) (lf 65119) (lf 65119)) (lf 34560406209)) (node (node (lf 14429715) (lf 17480549957660) (lf 14429715) (lf 14429715)) (node (lf 101059) (lf 17622166470718) (lf 101059) (lf 101059)) (node (lf 12674634408300584) (lf 17617736761406) (lf 12674634408300584) (lf 12674634408300584)) (lf 219451)) (node (node (lf 5263726380768838660) (lf 17068231524392) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 27567950477) (lf 12942115361804) (lf 27567950477) (lf 27567950477)) (lf 16271074901) (lf 213369))) (node (node (node (lf 4758337233298133510) (lf 19339425808) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 15718443541) (lf 26893914176) (lf 15718443541) (lf 15718443541)) (node (lf 126687) (lf 8315216164049956) (lf 126687) (lf 126687)) (lf 13378874296031324)) (node (node (lf 10876100105) (lf 14039194301464) (lf 10876100105) (lf 10876100105)) (node (lf 11056284949042202) (lf 14523743364132) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 124647) (lf 17615036641322) (lf 124647) (lf 124647)) (lf 199949)) (node (node (lf 14955017) (lf 17475986542622) (lf 14955017) (lf 14955017)) (node (lf 8036082504795268) (lf 11288262494216) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 65918635) (lf 17623910776940) (lf 65918635) (lf 65918635)) (lf 213321)) (node (node (lf 30913938566) (lf 13218583964718) (lf 30913938566) (lf 30913938566)) (node (lf 10622897679) (lf 14318920835084) (lf 10622897679) (lf 10622897679)) (lf 34022484693) (lf 211867)))) (node (node (node (node (lf 83595) (lf 39880216) (lf 83595) (lf 83595)) (node (lf 11291149) (lf 55617582) (lf 11291149) (lf 11291149)) (node (lf 54894285) (lf 16374323245070) (lf 54894285) (lf 54894285)) (lf 65400551)) (node (node (lf 44898955) (lf 7190825392963600) (lf 44898955) (lf 44898955)) (node (lf 93751) (lf 33876932686) (lf 93751) (lf 93751)) (node (lf 38427) (lf 16380511444004) (lf 38427) (lf 38427)) (lf 6886012574026480702)) (node (node (lf 47000211) (lf 41434140) (lf 47000211) (lf 47000211)) (node (lf 17062196791) (lf 14526160865322) (lf 17062196791) (lf 17062196791)) (node (lf 64344805) (lf 16380515114034) (lf 64344805) (lf 64344805)) (lf 197927)) (node (node (lf 5155429569463331854) (lf 27421874206) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 5912387943877872648) (lf 16792820967432) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 66969323) (lf 214359))) (node (node (node (lf 39129733) (lf 51210292) (lf 39129733) (lf 39129733)) (node (lf 14914706959) (lf 33333243956) (lf 14914706959) (lf 14914706959)) (node (lf 15726848581) (lf 6274520420209684) (lf 15726848581) (lf 15726848581)) (lf 6777925770117427256)) (node (node (lf 27552717445) (lf 13764315330584) (lf 27552717445) (lf 27552717445)) (node (lf 16930540702870) (lf 14526151952392) (lf 16930540702870) (lf 16930540702870)) (node (lf 128667) (lf 25276477478) (lf 128667) (lf 128667)) (lf 17347443321)) (node (node (lf 28628560517) (lf 47737884) (lf 28628560517) (lf 28628560517)) (node (lf 34141465758) (lf 28371417156) (lf 34141465758) (lf 34141465758)) (node (lf 61197991) (lf 34409087032) (lf 61197991) (lf 61197991)) (lf 220469)) (node (node (lf 17052177) (lf 47212584) (lf 17052177) (lf 17052177)) (node (lf 61710027) (lf 5992632050796556) (lf 61710027) (lf 61710027)) (lf 131817) (lf 209257))) (node (node (node (lf 43851399) (lf 54101582) (lf 43851399) (lf 43851399)) (node (lf 8527149196461202) (lf 8953897401511990) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 42519) (lf 16792824113172) (lf 42519) (lf 42519)) (lf 32302651)) (node (node (lf 27824824975) (lf 12527360039960) (lf 27824824975) (lf 27824824975)) (node (lf 16255314473) (lf 16246153205772) (lf 16255314473) (lf 16255314473)) (node (lf 114335) (lf 8175029235770410) (lf 114335) (lf 114335)) (lf 197891)) (node (node (lf 41759383) (lf 53516316) (lf 41759383) (lf 41759383)) (node (lf 11428729413) (lf 17620557430852) (lf 11428729413) (lf 11428729413)) (node (lf 61197001) (lf 16381591477316) (lf 61197001) (lf 61197001)) (lf 213313)) (node (node (lf 15692243223684) (lf 53516328) (lf 15692243223684) (lf 15692243223684)) (node (lf 31864494733) (lf 8596687921632268) (lf 31864494733) (lf 31864494733)) (lf 16271067701) (lf 219513))) (node (node (node (lf 27017941639) (lf 10877016751120) (lf 27017941639) (lf 27017941639)) (node (lf 10844765592766484) (lf 8740318608402496) (lf 10844765592766484) (lf 10844765592766484)) (node (lf 126615) (lf 8175028430464036) (lf 126615) (lf 126615)) (lf 34023008957)) (node (node (lf 21242381) (lf 25809682456) (lf 21242381) (lf 21242381)) (node (lf 66158781) (lf 28369307684) (lf 66158781) (lf 66158781)) (node (lf 120483) (lf 15968196153386) (lf 120483) (lf 120483)) (lf 199957)) (node (node (lf 14863981684872) (lf 41442334) (lf 14863981684872) (lf 14863981684872)) (node (lf 20746823) (lf 12941577440264) (lf 20746823) (lf 20746823)) (node (lf 32823885) (lf 9021519246172228) (lf 32823885) (lf 32823885)) (lf 210255)) (node (node (lf 5513169417) (lf 25786610734) (lf 5513169417) (lf 5513169417)) (node (lf 6020685853350202382) (lf 16792822016012) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 33484548789) (lf 219519))))) (node (node (node (node (node (lf 4650039322884967428) (lf 13426105548816) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 7661177353) (lf 14044563013678) (lf 7661177353) (lf 7661177353)) (node (lf 8389164252632206) (lf 9023435875342348) (lf 8389164252632206) (lf 8389164252632206)) (lf 8883537143515316)) (node (node (lf 10464723799172) (lf 37769232) (lf 10464723799172) (lf 10464723799172)) (node (lf 32930883237) (lf 8883529998987328) (lf 32930883237) (lf 32930883237)) (node (lf 31765065) (lf 13078728568868) (lf 31765065) (lf 31765065)) (lf 34021423805)) (node (node (lf 28089589385) (lf 27688737816) (lf 28089589385) (lf 28089589385)) (node (lf 8740697647) (lf 16246159497252) (lf 8740697647) (lf 8740697647)) (node (lf 117349) (lf 8316591358901290) (lf 117349) (lf 117349)) (lf 218397)) (node (node (lf 79387) (lf 6767927609027614) (lf 79387) (lf 79387)) (node (lf 60661447) (lf 7330599735944200) (lf 60661447) (lf 60661447)) (lf 66444005) (lf 201041))) (node (node (node (lf 68101) (lf 12528863702046) (lf 68101) (lf 68101)) (node (lf 40293651468) (lf 6767930561817652) (lf 40293651468) (lf 40293651468)) (node (lf 54893257) (lf 16380505676814) (lf 54893257) (lf 54893257)) (lf 66973367)) (node (node (lf 44906123) (lf 27418204176) (lf 44906123) (lf 44906123)) (node (lf 5586648824694721558) (lf 33887942776) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 113355) (lf 8601226628356132) (lf 113355) (lf 113355)) (lf 34560931519)) (node (node (lf 7121154581) (lf 33855393820) (lf 7121154581) (lf 7121154581)) (node (lf 17062194735) (lf 16795916888106) (lf 17062194735) (lf 17062194735)) (node (lf 62245541) (lf 9023166097707058) (lf 62245541) (lf 62245541)) (lf 212269)) (node (node (lf 15281266961550) (lf 33327476766) (lf 15281266961550) (lf 15281266961550)) (node (lf 8177645701663940) (lf 8317823746088968) (lf 8177645701663940) (lf 8177645701663940)) (lf 17486886587598) (lf 218459))) (node (node (node (lf 51714693) (lf 17068650459190) (lf 51714693) (lf 51714693)) (node (lf 98448) (lf 17066889344054) (lf 98448) (lf 98448)) (node (lf 32940337813) (lf 12943191204884) (lf 32940337813) (lf 32940337813)) (lf 9024343486091480)) (node (node (lf 27418237572) (lf 21246262296) (lf 27418237572) (lf 27418237572)) (node (lf 16255315509) (lf 14519710525452) (lf 16255315509) (lf 16255315509)) (node (lf 32815693) (lf 13494293923878) (lf 32815693) (lf 32815693)) (lf 34560932601)) (node (node (lf 14592728181394) (lf 29724) (lf 14592728181394) (lf 14592728181394)) (node (lf 22007429495864) (lf 32002373742) (lf 22007429495864) (lf 22007429495864)) (node (lf 119401) (lf 15970863194168) (lf 119401) (lf 119401)) (lf 219447)) (node (node (lf 26147) (lf 17479207775272) (lf 26147) (lf 26147)) (node (lf 14651005509) (lf 8596275604768780) (lf 14651005509) (lf 14651005509)) (lf 65923827) (lf 205711))) (node (node (node (lf 9804456457) (lf 66143868) (lf 9804456457) (lf 9804456457)) (node (lf 7664330261) (lf 53516346) (lf 7664330261) (lf 7664330261)) (node (lf 111303) (lf 12941584780324) (lf 111303) (lf 111303)) (lf 66975475)) (node (node (lf 14177456430730) (lf 12389922138136) (lf 14177456430730) (lf 14177456430730)) (node (lf 16255308313) (lf 14522665423892) (lf 16255308313) (lf 16255308313)) (node (lf 6381115388755739682) (lf 13079533875242) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 206083)) (node (node (lf 41758343) (lf 17345794844700) (lf 41758343) (lf 41758343)) (node (lf 27567426181) (lf 7327988395808776) (lf 27567426181) (lf 27567426181)) (node (lf 29152811) (lf 17620152680528) (lf 29152811) (lf 29152811)) (lf 198981)) (node (node (lf 5298136284355380230) (lf 65073192) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8318658068976836) (lf 9019450145661964) (lf 8318658068976836) (lf 8318658068976836)) (lf 6705727163172169780) (lf 212349)))) (node (node (node (node (lf 83589) (lf 26212317208) (lf 83589) (lf 83589)) (node (lf 15490603) (lf 14183076237358) (lf 15490603) (lf 15490603)) (node (lf 10892384841) (lf 11701384664078) (lf 10892384841) (lf 10892384841)) (lf 8883537139837108)) (node (node (lf 13764334260870) (lf 37772304) (lf 13764334260870) (lf 13764334260870)) (node (lf 32932981397) (lf 34143796296) (lf 32932981397) (lf 32932981397)) (node (lf 56994457) (lf 16789594468388) (lf 56994457) (lf 56994457)) (lf 9024618898766012)) (node (node (lf 54862477) (lf 33862776856) (lf 54862477) (lf 54862477)) (node (lf 8740695583) (lf 29979921446) (lf 8740695583) (lf 8740695583)) (node (lf 27576869) (lf 15966836650034) (lf 27576869) (lf 27576869)) (lf 218399)) (node (node (lf 41760403) (lf 14589757518878) (lf 41760403) (lf 41760403)) (node (lf 14114132549) (lf 15961199505416) (lf 14114132549) (lf 14114132549)) (lf 17349179197644) (lf 212309))) (node (node (node (lf 18092549) (lf 83496) (lf 18092549) (lf 18092549)) (node (lf 14910510631) (lf 17066620908596) (lf 14910510631) (lf 14910510631)) (node (lf 108115) (lf 6274108103346196) (lf 108115) (lf 108115)) (lf 17345866345)) (node (node (lf 7610893) (lf 28491950096) (lf 7610893) (lf 7610893)) (node (lf 5588619561848556566) (lf 14518635730952) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 128735) (lf 6696735304340518) (lf 128735) (lf 128735)) (lf 34290392767)) (node (node (lf 11422415381) (lf 33855396892) (lf 11422415381) (lf 11422415381)) (node (lf 34276212407) (lf 58554424) (lf 34276212407) (lf 34276212407)) (node (lf 118375) (lf 25550683192) (lf 118375) (lf 118375)) (lf 219439)) (node (node (lf 17055261) (lf 15227944) (lf 17055261) (lf 17055261)) (node (lf 8177645701663880) (lf 9776970865676) (lf 8177645701663880) (lf 8177645701663880)) (lf 131823) (lf 200035))) (node (node (node (lf 69127) (lf 50364451) (lf 69127) (lf 69127)) (node (lf 5516420955310679586) (lf 8879680366084150) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 8600134121530516) (lf 16237689073684) (lf 8600134121530516) (lf 8600134121530516)) (lf 17625670865112)) (node (node (lf 10615529999) (lf 12527360036888) (lf 10615529999) (lf 10615529999)) (node (lf 7664849433) (lf 28369295372) (lf 7664849433) (lf 7664849433)) (node (lf 66435797) (lf 16380511968294) (lf 66435797) (lf 66435797)) (lf 34560930497)) (node (node (lf 77335) (lf 14594320924700) (lf 77335) (lf 77335)) (node (lf 67470013) (lf 34415147136) (lf 67470013) (lf 67470013)) (node (lf 12674634408839208) (lf 15968469307454) (lf 12674634408839208) (lf 12674634408839208)) (lf 212283)) (node (node (lf 91811) (lf 13769684058152) (lf 91811) (lf 91811)) (node (lf 14649952781) (lf 8314938064915468) (lf 14649952781) (lf 14649952781)) (lf 8813030826419378) (lf 205173))) (node (node (node (lf 4758336132710927364) (lf 10464695169040) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 15717393941) (lf 66123834) (lf 15717393941) (lf 15717393941)) (node (lf 126675) (lf 12942121653284) (lf 126675) (lf 126675)) (lf 17346914925)) (node (node (lf 2285640201) (lf 6767926803721240) (lf 2285640201) (lf 2285640201)) (node (lf 11052161375425562) (lf 14527765717012) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 117443) (lf 16240641863722) (lf 117443) (lf 117443)) (lf 201993)) (node (node (lf 6564361) (lf 21218480158) (lf 6564361) (lf 6564361)) (node (lf 28642216581) (lf 7328538151626760) (lf 28642216581) (lf 28642216581)) (node (lf 65920747) (lf 17623373906024) (lf 65920747) (lf 65920747)) (lf 206149)) (node (node (lf 31052353159) (lf 47212590) (lf 31052353159) (lf 31052353159)) (node (lf 8318657665534092) (lf 17611010109452) (lf 8318657665534092) (lf 8318657665534092)) (lf 34021435093) (lf 219517)))) (node (node (node (node (lf 83591) (lf 13426107645976) (lf 83591) (lf 83591)) (node (lf 31451858058) (lf 53516334) (lf 31451858058) (lf 31451858058)) (node (lf 23100636303376) (lf 8386131711779854) (lf 23100636303376) (lf 23100636303376)) (lf 33353271)) (node (node (lf 11279883) (lf 24465402896) (lf 11279883) (lf 11279883)) (node (lf 16792832795796) (lf 33876408396) (lf 16792832795796) (lf 16792832795796)) (node (lf 63069) (lf 14318927126564) (lf 63069) (lf 63069)) (lf 17347436095)) (node (node (lf 13381139) (lf 12528165338140) (lf 13381139) (lf 13381139)) (node (lf 17062723103) (lf 25277546026) (lf 17062723103) (lf 17062723103)) (node (lf 30722597) (lf 13081980206130) (lf 30722597) (lf 30722597)) (lf 204069)) (node (node (lf 9998687764228108) (lf 25811255326) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 5912387943877872708) (lf 15968187240456) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 12885122300288046) (lf 221525))) (node (node (node (lf 18098693) (lf 99886) (lf 18098693) (lf 18098693)) (node (lf 8468057615) (lf 8879680097648692) (lf 8468057615) (lf 8468057615)) (node (lf 124627) (lf 8596276678510612) (lf 124627) (lf 124627)) (lf 17345860153)) (node (node (lf 20199949) (lf 20411594776) (lf 20199949) (lf 20199949)) (node (lf 16930540709030) (lf 14522662278152) (lf 16930540709030) (lf 16930540709030)) (node (lf 108187) (lf 12254361707558) (lf 108187) (lf 108187)) (lf 9024755801373886)) (node (node (lf 24333593235) (lf 17066620905500) (lf 24333593235) (lf 24333593235)) (node (lf 34141732534) (lf 31733897272) (lf 34141732534) (lf 34141732534)) (node (lf 31247911) (lf 31724722232) (lf 31247911) (lf 31247911)) (lf 212277)) (node (node (lf 7614993) (lf 23592) (lf 7614993) (lf 7614993)) (node (lf 54368971) (lf 10189287729164) (lf 54368971) (lf 54368971)) (lf 131821) (lf 201065))) (node (node (node (lf 37556871) (lf 52528712) (lf 37556871) (lf 37556871)) (node (lf 32662973107) (lf 33333768246) (lf 32662973107) (lf 32662973107)) (node (lf 61017) (lf 13494289205268) (lf 61017) (lf 61017)) (lf 32831035)) (node (node (lf 27821153931) (lf 39866392) (lf 27821153931) (lf 27821153931)) (node (lf 8739121689) (lf 14526153000972) (lf 8739121689) (lf 8739121689)) (node (lf 48671) (lf 12254898578474) (lf 48671) (lf 48671)) (lf 67500737)) (node (node (lf 14433815) (lf 14183076237340) (lf 14433815) (lf 14433815)) (node (lf 102083) (lf 14527778299972) (lf 102083) (lf 102083)) (node (lf 65393383) (lf 14320007159876) (lf 65393383) (lf 65393383)) (lf 220475)) (node (node (lf 24202527876) (lf 14183076237352) (lf 24202527876) (lf 24202527876)) (node (lf 31863445133) (lf 6696731814679564) (lf 31863445133) (lf 31863445133)) (lf 16808995413) (lf 214393))) (node (node (node (lf 4758337233298133508) (lf 19342571536) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 15717386773) (lf 27430787136) (lf 15717386773) (lf 15717386773)) (node (lf 114327) (lf 8596691142857764) (lf 114327) (lf 114327)) (lf 13378667733375068)) (node (node (lf 21242383) (lf 39875608) (lf 21242383) (lf 21242383)) (node (lf 34007775925) (lf 15348377084964) (lf 34007775925) (lf 34007775925)) (node (lf 118467) (lf 13081978108970) (lf 118467) (lf 118467)) (lf 203021)) (node (node (lf 20574972553) (lf 12528165346334) (lf 20574972553) (lf 20574972553)) (node (lf 8036632260609156) (lf 12941309003784) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61707947) (lf 17624179212398) (lf 61707947) (lf 61707947)) (lf 214345)) (node (node (lf 15829951136902) (lf 47737902) (lf 15829951136902) (lf 15829951136902)) (node (lf 14918915599) (lf 15968188289036) (lf 14918915599) (lf 14918915599)) (lf 34022484661) (lf 213375)))) (node (node (node (node (lf 99979) (lf 51195928) (lf 99979) (lf 99979)) (node (lf 28595749) (lf 65073198) (lf 28595749) (lf 28595749)) (node (lf 28105874065) (lf 13494287632398) (lf 28105874065) (lf 28105874065)) (lf 65400503)) (node (node (lf 53287563) (lf 25807585296) (lf 53287563) (lf 53287563)) (node (lf 8470687283) (lf 34145369166) (lf 8470687283) (lf 8470687283)) (node (lf 63003) (lf 16792828307492) (lf 63003) (lf 63003)) (lf 6886012573489609790)) (node (node (lf 47001235) (lf 24441802780) (lf 47001235) (lf 47001235)) (node (lf 8471207455) (lf 14527771484202) (lf 8471207455) (lf 8471207455)) (node (lf 61196997) (lf 16792831977522) (lf 61196997) (lf 61196997)) (lf 200999)) (node (node (lf 25677346447) (lf 27690310686) (lf 25677346447) (lf 25677346447)) (node (lf 5912387943877871624) (lf 17617454694408) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 62772943) (lf 218455))) (node (node (node (lf 43324037) (lf 24470385718) (lf 43324037) (lf 43324037)) (node (lf 10629947297647630) (lf 33870116916) (lf 10629947297647630) (lf 10629947297647630)) (node (lf 15725791765) (lf 11702189970452) (lf 15725791765) (lf 15725791765)) (lf 6777679273082794040)) (node (node (lf 19364385924) (lf 39860248) (lf 19364385924) (lf 19364385924)) (node (lf 8668436843023510) (lf 14527762571272) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 8811378329097370) (lf 13078997004326) (lf 8811378329097370) (lf 8811378329097370)) (lf 17347443265)) (node (node (lf 28635902613) (lf 17066889341980) (lf 28635902613) (lf 28635902613)) (node (lf 98881) (lf 31193921640) (lf 98881) (lf 98881)) (node (lf 62770855) (lf 13494536666168) (lf 62770855) (lf 62770855)) (lf 210231)) (node (node (lf 19799807111184) (lf 24442858536) (lf 19799807111184) (lf 19799807111184)) (node (lf 54367883) (lf 6274107029604364) (lf 54367883) (lf 54367883)) (lf 119505) (lf 200045))) (node (node (node (lf 43855495) (lf 55658068) (lf 43855495) (lf 43855495)) (node (lf 16654319568018) (lf 50364474) (lf 16654319568018) (lf 16654319568018)) (node (lf 60951) (lf 17617457840148) (lf 60951) (lf 60951)) (lf 32298555)) (node (node (lf 27824823947) (lf 20416322584) (lf 27824823947) (lf 27824823947)) (node (lf 16255314457) (lf 14522663851022) (lf 16255314457) (lf 16255314457)) (node (lf 52837) (lf 8315766725174314) (lf 52837) (lf 52837)) (lf 199555)) (node (node (lf 40185479) (lf 17069842143260) (lf 40185479) (lf 40185479)) (node (lf 5840188786643076100) (lf 15971293122640) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 65393353) (lf 17618542067780) (lf 65393353) (lf 65393353)) (lf 215361)) (node (node (lf 15692243223684) (lf 17069842143272) (lf 15692243223684) (lf 15692243223684)) (node (lf 31867640517) (lf 12250872046604) (lf 31867640517) (lf 31867640517)) (lf 16271059509) (lf 221561))) (node (node (node (lf 20573393541) (lf 21244165136) (lf 20573393541) (lf 20573393541)) (node (lf 25414690469) (lf 8881056097806400) (lf 25414690469) (lf 25414690469)) (node (lf 8670640303869078) (lf 8315765919867940) (lf 8670640303869078) (lf 8670640303869078)) (lf 34560404205)) (node (node (lf 21242377) (lf 8738938850148376) (lf 21242377) (lf 21242377)) (node (lf 66157236) (lf 29979920420) (lf 66157236) (lf 66157236)) (node (lf 124611) (lf 16243074062378) (lf 124611) (lf 124611)) (lf 205077)) (node (node (lf 29031214228) (lf 17063668112414) (lf 29031214228) (lf 29031214228)) (node (lf 27038279) (lf 7329775102217224) (lf 27038279) (lf 27038279)) (node (lf 12815647313021004) (lf 8319481066606660) (lf 12815647313021004) (lf 12815647313021004)) (lf 215375)) (node (node (lf 14103629349) (lf 29742) (lf 14103629349) (lf 14103629349)) (node (lf 28105873039) (lf 17617455742988) (lf 28105873039) (lf 28105873039)) (lf 34021427925) (lf 221567))))) (node (node (node (node (node (lf 69253) (lf 14044983498768) (lf 69253) (lf 69253)) (node (lf 14107824677) (lf 50364462) (lf 14107824677) (lf 14107824677)) (node (lf 8389164252630158) (lf 12941310576654) (lf 8389164252630158) (lf 8389164252630158)) (lf 8883537143507124)) (node (node (lf 7047339141565572) (lf 13763241597968) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 32930883221) (lf 27432884296) (lf 32930883221) (lf 32930883221)) (node (lf 31765017) (lf 15964957601828) (lf 31765017) (lf 31765017)) (lf 9024618900871388)) (node (node (lf 54862479) (lf 28494047256) (lf 54862479) (lf 54862479)) (node (lf 8740697631) (lf 16383598451748) (lf 8740697631) (lf 8740697631)) (node (lf 28627557) (lf 9020278805920810) (lf 28627557) (lf 28627557)) (lf 220445)) (node (node (lf 8141339) (lf 24469072926) (lf 8141339) (lf 8141339)) (node (lf 54365831) (lf 25268613128) (lf 54365831) (lf 54365831)) (lf 62245581) (lf 203089))) (node (node (node (lf 3412485) (lf 13426109218846) (lf 3412485) (lf 3412485)) (node (lf 40293648396) (lf 24474840116) (lf 40293648396) (lf 40293648396)) (node (lf 28105347729) (lf 17617456267278) (lf 28105347729) (lf 28105347729)) (lf 64868023)) (node (node (lf 53302923) (lf 8739762410133520) (lf 53302923) (lf 53302923)) (node (lf 5588619561984091174) (lf 34156379256) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 128733) (lf 9023988852385828) (lf 128733) (lf 128733)) (lf 34560925375)) (node (node (lf 11416121877) (lf 25786604572) (lf 11416121877) (lf 11416121877)) (node (lf 17062194719) (lf 17620550615082) (lf 17062194719) (lf 17062194719)) (node (lf 64342725) (lf 8601228507404338) (lf 64342725) (lf 64342725)) (lf 216365)) (node (node (lf 7824008685366414) (lf 33864349726) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 7614145052117128) (lf 8599298724896776) (lf 7614145052117128) (lf 7614145052117128)) (lf 62773993) (lf 207763))) (node (node (node (lf 43330181) (lf 83514) (lf 43330181) (lf 43330181)) (node (lf 91699) (lf 17479207777334) (lf 91699) (lf 91699)) (node (lf 32939281045) (lf 8315763772384276) (lf 32939281045) (lf 32939281045)) (lf 17625670871272)) (node (node (lf 73231) (lf 8947708622027800) (lf 73231) (lf 73231)) (node (lf 8739122729) (lf 14521858017292) (lf 8739122729) (lf 8739122729)) (node (lf 24418845) (lf 14318927650854) (lf 24418845) (lf 24418845)) (lf 67501821)) (node (node (lf 7471476828873860) (lf 33317483548) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 50691773) (lf 32798468179) (lf 50691773) (lf 50691773)) (node (lf 16267922985) (lf 17623358165048) (lf 16267922985) (lf 16267922985)) (lf 220471)) (node (node (lf 84643) (lf 29736) (lf 84643) (lf 84643)) (node (lf 10891856397) (lf 9018488072980492) (lf 10891856397) (lf 10891856397)) (lf 64349875) (lf 209263))) (node (node (node (lf 9808650761) (lf 66160252) (lf 9808650761) (lf 9808650761)) (node (lf 15718443571) (lf 54041658) (lf 15718443571) (lf 15718443571)) (node (lf 126681) (lf 8174203796737060) (lf 126681) (lf 126681)) (lf 66975467)) (node (node (lf 14177456430726) (lf 24199063576) (lf 14177456430726) (lf 14177456430726)) (node (lf 5622748059043647512) (lf 28369299476) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 118501) (lf 13491852308522) (lf 118501) (lf 118501)) (lf 220075)) (node (node (lf 48053911) (lf 65073180) (lf 48053911) (lf 48053911)) (node (lf 28641168005) (lf 12938356202504) (lf 28641168005) (lf 28641168005)) (node (lf 65919723) (lf 16248984361064) (lf 65919723) (lf 65919723)) (lf 200005)) (node (node (lf 5299825684777029154) (lf 66123816) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 7754883078391948) (lf 25269661708) (lf 7754883078391948) (lf 7754883078391948)) (lf 34022484723) (lf 213919)))) (node (node (node (node (lf 99973) (lf 21917356056) (lf 99973) (lf 99973)) (node (lf 7931188747) (lf 52465710) (lf 7931188747) (lf 7931188747)) (node (lf 10892382737) (lf 12942115886094) (lf 10892382737) (lf 10892382737)) (lf 126583)) (node (node (lf 13764334260868) (lf 17474107497488) (lf 13764334260868) (lf 13764334260868)) (node (lf 32930876053) (lf 27702369356) (lf 32930876053) (lf 32930876053)) (node (lf 65385161) (lf 17614231334948) (lf 65385161) (lf 65385161)) (lf 8918858818762940)) (node (node (lf 54862473) (lf 34131213336) (lf 54862473) (lf 54862473)) (node (lf 17062723127) (lf 14523744937002) (lf 17062723127) (lf 17062723127)) (node (lf 28625477) (lf 16241715605554) (lf 28625477) (lf 28625477)) (lf 205089)) (node (node (lf 41760395) (lf 41448478) (lf 41760395) (lf 41760395)) (node (lf 10890807817) (lf 13081969196040) (lf 10890807817) (lf 10890807817)) (lf 122479) (lf 214357))) (node (node (node (lf 9705989) (lf 99880) (lf 9705989) (lf 9705989)) (node (lf 8468059663) (lf 7472305203609652) (lf 8468059663) (lf 8468059663)) (node (lf 43603) (lf 11289873106964) (lf 43603) (lf 43603)) (lf 17345866297)) (node (node (lf 10342375949) (lf 33323806736) (lf 10342375949) (lf 10342375949)) (node (lf 25683650215) (lf 14521856968712) (lf 25683650215) (lf 25683650215)) (node (lf 114331) (lf 7330054006658086) (lf 114331) (lf 114331)) (lf 9024756340350174)) (node (node (lf 4973805503337735172) (lf 34124356636) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 34276212383) (lf 28369779768) (lf 34276212383) (lf 34276212383)) (node (lf 29151847) (lf 26355992632) (lf 29151847) (lf 29151847)) (lf 197939)) (node (node (lf 8139281) (lf 25786604584) (lf 8139281) (lf 8139281)) (node (lf 8177645701662856) (lf 12938357251084) (lf 8177645701662856) (lf 8177645701662856)) (lf 122577) (lf 204131))) (node (node (node (lf 3936775) (lf 50415168) (lf 3936775) (lf 3936775)) (node (lf 5516420680164066322) (lf 8950049110786102) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 8599858840176788) (lf 16787446984724) (lf 8599858840176788) (lf 8599858840176788)) (lf 17625670340824)) (node (node (lf 10615537167) (lf 13214557425688) (lf 10615537167) (lf 10615537167)) (node (lf 16255315497) (lf 29979908108) (lf 16255315497) (lf 16255315497)) (node (lf 66435789) (lf 16792828831782) (lf 66435789) (lf 66435789)) (lf 67501761)) (node (node (lf 8139287) (lf 50364444) (lf 8139287) (lf 8139287)) (node (lf 34410429628) (lf 34418292864) (lf 34410429628) (lf 34410429628)) (node (lf 12673603213496360) (lf 16243347216446) (lf 12673603213496360) (lf 12673603213496360)) (lf 215355)) (node (node (lf 84517) (lf 14044563013672) (lf 84517) (lf 84517)) (node (lf 5984022775292528652) (lf 6274519346467852) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 125557) (lf 203659))) (node (node (node (lf 4758337232222555140) (lf 20438855696) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 7664323093) (lf 66649146) (lf 7664323093) (lf 7664323093)) (node (lf 108183) (lf 6696735035905060) (lf 108183) (lf 108183)) (lf 13378874296035436)) (node (node (lf 4464141) (lf 24467500056) (lf 4464141) (lf 4464141)) (node (lf 11056284949046314) (lf 15346766466084) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 117411) (lf 16378081341482) (lf 117411) (lf 117411)) (lf 206089)) (node (node (lf 14955029) (lf 21221625886) (lf 14955029) (lf 14955029)) (node (lf 8036632798268098) (lf 5851894024521736) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62772939) (lf 16386960186476) (lf 62772939) (lf 62772939)) (lf 209221)) (node (node (lf 24471487622) (lf 17066620905518) (lf 24471487622) (lf 24471487622)) (node (lf 8318658068973708) (lf 13081970244620) (lf 8318658068973708) (lf 8318658068973708)) (lf 34021435061) (lf 221565)))) (node (node (node (node (lf 99975) (lf 39863832) (lf 99975) (lf 99975)) (node (lf 31451858058) (lf 17069842143278) (lf 31451858058) (lf 31451858058)) (node (lf 23100635779088) (lf 25270185998) (lf 23100635779088) (lf 23100635779088)) (lf 65400563)) (node (node (lf 37558923) (lf 14038120559632) (lf 37558923) (lf 37558923)) (node (lf 16791892478100) (lf 34144844876) (lf 16791892478100) (lf 16791892478100)) (node (lf 47643) (lf 15968194580516) (lf 47643) (lf 47643)) (lf 6886012574028586078)) (node (node (lf 13383187) (lf 21221620764) (lf 13383187) (lf 13383187)) (node (lf 8471211567) (lf 29979923498) (lf 8471211567) (lf 8471211567)) (node (lf 26511909) (lf 15968198250546) (lf 26511909) (lf 26511909)) (lf 207141)) (node (node (lf 81439) (lf 8950045889560606) (lf 81439) (lf 81439)) (node (lf 5911824443228325896) (lf 16243065149448) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 12886153764576302) (lf 210263))) (node (node (node (lf 18106885) (lf 33337176110) (lf 18106885) (lf 18106885)) (node (lf 14914706983) (lf 26890768436) (lf 14914706983) (lf 14914706983)) (node (lf 108179) (lf 11427312061460) (lf 108179) (lf 108179)) (lf 6777925770117435480)) (node (node (lf 4830534739116168196) (lf 12527360030744) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 16930540709014) (lf 29979906056) (lf 16930540709014) (lf 16930540709014)) (node (lf 128715) (lf 12943195923494) (lf 128715) (lf 128715)) (lf 8989227831901374)) (node (node (lf 28628560531) (lf 24442858524) (lf 28628560531) (lf 28628560531)) (node (lf 17480567057566) (lf 34418262072) (lf 17480567057566) (lf 17480567057566)) (node (lf 27037223) (lf 31993158712) (lf 27037223) (lf 27037223)) (lf 214325)) (node (node (lf 17054233) (lf 34124356648) (lf 17054233) (lf 17054233)) (node (lf 61709003) (lf 12939162560524) (lf 61709003) (lf 61709003)) (lf 121553) (lf 204137))) (node (node (node (lf 43848327) (lf 53560908) (lf 43848327) (lf 43848327)) (node (lf 12531150963858) (lf 33870641206) (lf 12531150963858) (lf 12531150963858)) (node (lf 45591) (lf 15968190386196) (lf 45591) (lf 45591)) (lf 33355371)) (node (node (lf 21378702983) (lf 17062862802968) (lf 21378702983) (lf 21378702983)) (node (lf 16257413685) (lf 14527763619852) (lf 16257413685) (lf 16257413685)) (node (lf 114383) (lf 12943196972074) (lf 114383) (lf 114383)) (lf 67498689)) (node (node (lf 14429703) (lf 52465692) (lf 14429703) (lf 14429703)) (node (lf 104131) (lf 15971289976900) (lf 104131) (lf 104131)) (node (lf 61198025) (lf 15969274613828) (lf 61198025) (lf 61198025)) (lf 209815)) (node (node (lf 30648912546) (lf 52465704) (lf 30648912546) (lf 30648912546)) (node (lf 31864494789) (lf 6907838048785420) (lf 31864494789) (lf 31864494789)) (lf 16808995381) (lf 215971))) (node (node (node (lf 20573393543) (lf 37763088) (lf 20573393543) (lf 20573393543)) (node (lf 10840642020722708) (lf 27699223616) (lf 10840642020722708) (lf 10840642020722708)) (node (lf 126663) (lf 12254093272100) (lf 126663) (lf 126663)) (lf 13378874294458460)) (node (node (lf 4463113) (lf 17062862812184) (lf 4463113) (lf 4463113)) (node (lf 50428596) (lf 28362960932) (lf 50428596) (lf 50428596)) (node (lf 124651) (lf 13494294972458) (lf 124651) (lf 124651)) (lf 208143)) (node (node (lf 29165431433) (lf 21221628958) (lf 29165431433) (lf 29165431433)) (node (lf 8036632797480068) (lf 8174062599686152) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 8812479994762410) (lf 17624984518772) (lf 8812479994762410) (lf 8812479994762410)) (lf 216393)) (node (node (lf 15829951136902) (lf 17066889341998) (lf 15829951136902) (lf 15829951136902)) (node (lf 6020685853485732934) (lf 16243066198028) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 33484557013) (lf 215423)))) (node (node (node (node (lf 83603) (lf 26222821404) (lf 83603) (lf 83603)) (node (lf 28595725) (lf 66123822) (lf 28595725) (lf 28595725)) (node (lf 54894281) (lf 14318921359374) (lf 54894281) (lf 54894281)) (lf 66973427)) (node (node (lf 40705675) (lf 7191375148781584) (lf 40705675) (lf 40705675)) (node (lf 7664854567) (lf 33341632596) (lf 7664854567) (lf 7664854567)) (node (lf 6237280849675981850) (lf 17617462034468) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 6885977045520137278)) (node (node (lf 47003283) (lf 27669319708) (lf 47003283) (lf 47003283)) (node (lf 17062196783) (lf 15971283161130) (lf 17062196783) (lf 17062196783)) (node (lf 61196965) (lf 17617465704498) (lf 61196965) (lf 61196965)) (lf 202023)) (node (node (lf 15277104901262) (lf 28495620126) (lf 15277104901262) (lf 15277104901262)) (node (lf 31325523653) (lf 7331424369671176) (lf 31325523653) (lf 31325523653)) (lf 66969319) (lf 210267))) (node (node (node (lf 51712645) (lf 13218609922102) (lf 51712645) (lf 51712645)) (node (lf 10633247847109670) (lf 34138553396) (lf 10633247847109670) (lf 10633247847109670)) (node (lf 6128983214411523140) (lf 12942117458964) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 6777925770114281528)) (node (node (lf 14038137640068) (lf 17062862796824) (lf 14038137640068) (lf 14038137640068)) (node (lf 8739122741) (lf 15971274248200) (lf 8739122741) (lf 8739122741)) (node (lf 24422989) (lf 14315952304166) (lf 24422989) (lf 24422989)) (lf 17347441217)) (node (node (lf 28635900549) (lf 17341768297500) (lf 28635900549) (lf 28635900549)) (node (lf 17071673) (lf 31197067368) (lf 17071673) (lf 17071673)) (node (lf 64868007) (lf 16793084132408) (lf 64868007) (lf 64868007)) (lf 213303)) (node (node (lf 18979) (lf 13218583964712) (lf 18979) (lf 18979)) (node (lf 105037) (lf 11288799365132) (lf 105037) (lf 105037)) (lf 131793) (lf 203117))) (node (node (node (lf 52252295) (lf 55674452) (lf 52252295) (lf 52252295)) (node (lf 16654588003474) (lf 17343110479930) (lf 16654588003474) (lf 16654588003474)) (node (lf 6165082517612825622) (lf 8601224480872468) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 66976507)) (node (node (lf 27824823943) (lf 14039194295320) (lf 27824823943) (lf 27824823943)) (node (lf 8739115545) (lf 29979909134) (lf 8739115545) (lf 8739115545)) (node (lf 51779) (lf 8597241703982122) (lf 51779) (lf 51779)) (lf 201607)) (node (node (lf 48050839) (lf 54041628) (lf 48050839) (lf 48050839)) (node (lf 5840189336398889988) (lf 16246171031632) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 17073763371208) (lf 15970885226576) (lf 17073763371208) (lf 17073763371208)) (lf 217409)) (node (node (lf 85543) (lf 54041640) (lf 85543) (lf 85543)) (node (lf 29715958413) (lf 12943189107724) (lf 29715958413) (lf 29715958413)) (lf 16807930421) (lf 199555))) (node (node (node (lf 27015844485) (lf 19339431952) (lf 27015844485) (lf 27015844485)) (node (lf 25414690453) (lf 33336389696) (lf 25414690453) (lf 25414690453)) (node (lf 23374409) (lf 8597240898675748) (lf 23374409) (lf 23374409)) (lf 34560400061)) (node (node (lf 19499129481) (lf 7191376222523416) (lf 19499129481) (lf 19499129481)) (node (lf 33873296052) (lf 15349987703844) (lf 33873296052) (lf 33873296052)) (node (lf 124579) (lf 16380513016874) (lf 124579) (lf 124579)) (lf 211229)) (node (node (lf 14863981684872) (lf 17475986545694) (lf 14863981684872) (lf 14863981684872)) (node (lf 54366919) (lf 8174200038640648) (lf 54366919) (lf 54366919)) (node (lf 66444011) (lf 9023168513626180) (lf 66444011) (lf 66444011)) (lf 216399)) (node (node (lf 7661178377) (lf 33317483566) (lf 7661178377) (lf 7661178377)) (node (lf 32132931215) (lf 8316587332369420) (lf 32132931215) (lf 32132931215)) (lf 34021427893) (lf 203137))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22f5c8330f8c462814ec33b18ec171fcff23bfcf923bf5c7b2c49c7721487d571cccbe3585b1b309858a6c65c6f2649c6b2ea8ce1719c4920c1489b09e8899718c8462035c5f30e8c91716cab22818afe3318d0d715ca3e0eb5c5326d865671380aa0d25c4f26d86567029b9e0c68045712c99a2264e833eb8e81711cc3630b8a056eedbba3f85c432d1880170fc9b21978d6225d834170eccce3328a0570dc0820a080320615c3321a8cca2e65c2f21889962265c2b2188899224c6c62245c272188891047c23612b411b046800e0475bc72ac9bc5708cbd62fc8a05705cd9630c89b22f38be232f9c15707ccaa3385c1b1249a29705cd5e704cb362cf8a05703c9260be5c0b26d8656701c2ce0d05c032499bc16ffc31e069833d3a3cec63a35bfb2478aba3265bf73f98fe16fcc99e2c48d196fbc9a630a861e34c5beb2698c2a1938d316f9cfce3f25be33f49bda2214f1f3c78ce23eb8fd16f7c73a3c6cf1a3f38ee56f3c9266f35bdb3eb8f1d6f5c9a63298d7a6ec8d323f29bd33f38fe96f3c2b60be5bcb29c8d5d6f1cc3226c8aaa2818cce2cd8d5d6f0c2be0be4adb2188bee2b68a056efcbce2f88a05386cf523864e033f38e016eecfe63ac5bb70af8c4a15b5bb335e9baf3298ce16eacc326e9cbf66e8c9163245b9f0c783416e6c9961b1889538dc0de38d8fbe3745b972a08a7e23e5b933128d610fac3922a083e96e3c9f627880ae0f95b8b02081856e1c0826c281796e0c8f21d341df077816d6ddc20205e570b1508a665c25b0f29d9b0d6d8c14a25e418b121818306080120625b0f02d83ed5d3c8f60bf57470e6855e29d83e1143c39a14357432938c092f0cc5e2f044bf0e684bd5cfca7637c450f08d850e6d5570b0df83f211b83cd5c1c14210a56fb1a8879a1b04edb3d38ed91eac7aa1f189795b6c13610c56d31c180451afc6a221e86bd5b2c23612ec39a12e4c9f024888e0a443eb02f83e9323cc8e2338c9d379cfc23794db736d8009126c38214f84993dfcf9e3df46ef1a987c21bb47a31ee87a225e4e5f3ef8e5d353cd4e19a4d2325b87d5344cd122538d213e6c6a61bb4f9702f88f938fc6a21b08bca3b58e1f3e28f990eac38e02183a937cc0b60f94dc30f783e20089b7536ecfbe38d4ad30e3809629583b51d7cdc238f44973e28e1d0f6cace2b489790eeca0601183da281804631382d215d42630e397166d896da09884c20ee42636d896da5c5838e1d78aea5d096ca6e082625cf84960ec800e0f983de29d853615797465c28a160899726145974e21e8c622e18f9612742631d79b825b296fa09844976d896da294974e1d78aea28f87526c397165d18c6228289ce6df97066e096ca5d0806a1a8838e0f883e602680b65b4812a1258dba5cf855e5c282262e1800a2f18df236d449714d9b625b68a525d3875e2ba8a3e1d49b0e5c597463188a0a6e096ca098973e15784956dfc38e6df5b830e383865c19b7f6df83b227484256dfc00e00483e66ddc9e210a56fb5b2838e36e9706109842227496f936ec5d636e56cb0e383ae5b283a9125d70a2e184963e5cbc63978df33ef8f95098d716098853a36edb765c242636d88aea5d09b7e6dd96da5d3887a01a970a08984963978dba37c82616dfc38e6df475f0e3875e5d39b7f294972614583ad125c2261254e630e396f9371cdc63985b5329497530e380860ec56fb00483b12b5cad6109475f5be97525c2875e14d97260e384fa6d45b7b1a9809629586e56c3c87221e974237dc6a60258a561ba475f5be9b625b697162ba9742289806a21e9b7a5d18c6229884021d78dbf38d8dba3d98a991d7d7161008a620e096da1d780062a68f6a36f8df6098db0e0985b7b5d4970a0e38a3e0eb9b7713e97255d4c3826d896da5c582262e1853e1278e5e36e8f962ba9742289887a2f18c6231797462dd97516dcc08e6dbc38e0ea5b6b0af891a0c05b6726587c96d8c08e0e383aa14497251f7c8d215d47d31f7894a1f45b5f1dc87d56d6cdea5d2cf9e3b456cb02196ca004838e2748a4a5d2842a10f97052bac38e0258a560ec442f0218179053caea053842d6d5cb8e12e43bb13284e65c2974e2948b8e12e80160ee5b5312b84b200589d60ee4e130e180a611583d1073cfe638441cb0728022073519b17085961719199476c59e17291d96d3c0a229883d16d2c14210ccad610c5b473ea8fae3ae5b433ec8eef3e48eed6cdc9ae6cd55a704d8179568d5a256988f96cfcae610a4adf0c780451d7ca620f547531d788ca1d44adb2b78ada25e5b3b24883012a9cfce3c64aa32a989ba2a84f033c78fae381479f1d9879d373cdce3c05b371bf880d6ccc76a1f25b2f2e584b96cacae210c5b2731286716c8c9260c043070c485e10bcc30623482f13c2cece3f08f092b2ca5e2b28b296c7c57e1819b1b12485516c5c49213c5b1324385a231d51d34749b12525858651951d347e91e215f91d16c4c5aa16494516c3d6da0b797156c2c13204e8979) (ReplayFast.packedGroup 6 0x31d5dd71d59dd323b8c99773c07e01c87d1772c7ca1f48772771c08205e4b9b31084aa2e64b3b28187771dd8b3a2005dc33fa9be67165d7324385ba7574f33217875a1d486f21ac8f322a9887d3c6c0320a042c73c6887d090c2c6090410f008810d739c6fe20156fb7399d5234542d30b496f971fce7a6c647f31fc9c7e34d5d6b25f86b675a888175bc2320cf5d630b08045749cc22746cca634c424312982413d2dca221f4c1b1da8801303cc1a2758c0d002c00a3d25cfb32c8d31718cc4a3585c5b2649c1d713c1360615c4332f8d5d6ffcbda35747ef1d987ed6f1c76a2015bb31bf8749203cb1e2035b4f01d807e22540b302c88f91b5c6d670956fb0b18045476caaa7164adb2f48ad93f9cd9675b4fcf2469bfd3f0c92675c4fbf7469d253ebc2ce7134e3f2898e3d3eac9227584f9f30a9cf93e4cd966f14f8f15f9b153e2c83e7104f8726b9c613dec9926ec4ad70e48ad5370c3963704f770e58ad53d4ca1e5be4ec717091d9127c4066d344270e484250f2c3820f2438b0e2849d128c38a12843d30e083d10f3c3820f346bb1a886b91b0c6a21b04887217888521fc85e21f4d332698d310cdc9aa0cd4d372698d3534bc9a634b4d3f2698d3d1fdc9a21fd47f326887f11fbc9a21fb43a70df83a53aacec63aa4e773b18e753d0cf523d04f3b3d48f39382cf523824ddb3e78dd93d1cfc23d14ecf3f08ecd389cfc23894f633f08f79393cf9239348bf3eb88bd3d7cfae3ea4e6f3eb8e6d3cdcfce3cd4ef33f38ef139acfce39a4e4b3f38e493cfcfe63cf4e973f98e95394cfe63944eaf3ab8f8d3d3ceae3dd4f133ab8f113b7ceae3b74ddf3d38ddd3a4cf8a3a44dfb3e28df93d5cfbe3d54db73ef8db53d6cfbe3e149cb3d789c93d5cf562724f4b3d889c93d1cf5a272493f3d1893d3d0cf4a24f4f3f3cf893d3cdcf4224f48bf3cd88bd3cecf3a22f4f333cc88bd76fca620f5c3820f5489324489962245dbb0ad834134ec9a634e5b133099b116f2c9b26f25db72499d316e7c9b66e7411f0e6811d6c3c3926c357070e5970537cc39237c5b4b0e59b496d5c39a6d55b3f0e59b3d6cbc39a6cb5b2b0e59b290edc38e0ed46df1a986dd1bac6a61ba4b9b21a8b99090c86e09043af0e383ad0ecc38e0ec43ef0e483ed108c39610843e70e483e50f8c3920f843df0e483dd228c86222848972188895227c86222746e31a986e11b9c6a61b9480726b88051c4c6aa1c45db30e5842510ac39610a480b26b8809200c9ae200480f26b880d204c9ae2044d6f26c8d6d357c9b23574d6726c8d6512dc39a12d44af0e684ad12cc39a12c5b230af9b210d2c9b60d2433f26d833d0d0c9b60d04d6326c8d6135ac9b235a5ce332f9ce172cc65a72c5c3330f9c315b6c3965b6573f0e4973d053c3960535daf0ac82f576acc923239ce630b9c59769ccce3328b3e6f19c22323434f26d834d768c6fe2108759767c91e3689d9b2ae8c890d1c9b60d15d9701c8109764c6622505d8f0a885556f2cc466f24bdb2fe8bda7045d8b2bf9c81761c8f60be5d8335c8ca63388aba2e78c9575fc4e613a990575edc8e3855bff0be830209b9c9d6f8c9b66ff4f7f2ef9be13b4cf7e3b45b3b04182b66ce5be321789926f85d773c98fd96f8cce20969be175ccc3275bcc923268bd66f15d6b3c68729759c1a606b8045758c85604182f623c8759757cc2235d8ca62648bae3f28ce1756cfa631b5d5709e9cad6d1db461a25c570e39c556eedbba1a25d533318cc22815d4f3ae8eeb3eb8ee9383cec63835d4b04182f5751cbde2ff9c11750cc2232c86123f8cc7e3e88fe62698fe234c5d3f2c48d1174ecc3a74dcbea3245bd332c89a618d8c2a34c4e9b6f48e9974ccc3a3265d2f32c86367195d2b2fa8c8d749c9b22d18d5e3598c4a1995d231678c2631f5d1f2128b81226c91a2265b9326d86626e45d1b26d8b4606d8d5e23b9c61745c176011488321788811cdc6f61cd5c4b2459c49744c38e1495d0f3629d0730c8c91372c5267418529002c00a3d38dc9226cc022265d0b2ba8751741c08e0ec5c431bf9c41740c8f20bd4f273d48f253bdcfe63bd5cff01c817910cc39610c5cfb1929cd573dcc8a70c9bc573cce7a3ac5c4b2189c4973bc85e240825a2ee8986221489321888916e6c8626e65ceb2678b123435ce730d8aaa3225ce326c8d8a30c8d61712cbe67125cdf66587925e5489b218899a2265cdb0ad89b60cf83020be81a609a9c9d735c3c21555cd320f9b35395cf923955ccf21888993f2cc7615ac56a3f25ccb6f98eb5731c90e264885e0938baa2219cc37288c7515acfce3e9456715988f615a5cbf3828f523f65cbb32a9cb72eb8ce172ccc4a71c5caf0af9cab24682f971cc9b23649c71701c85e2ea88851ffc7fe072494325489427015ca70419b39728caa63e95c9f03e80ee0115c530c082fa01d9c51726c552725c5e2724ce7e723cfce3a65c8b21786b621f5beb3299be939ecfe639e5c871bd8f2f3f98f2e)) (q (ReplayFast.packedGroup 6 0x616d48610693e939ddcee0968f2a39d84f5608c3a216d991d4b1d2c64774bfb26688ce0e39f460ed89d22768bf9471d1c61179c7217a8c463648cbe3599cb20f8908a608854614e93d665458233648cbe359908a72c9c7231183e2471845e17a982214f99ca17a93d5608d08a65693d74f593d95f0d1225e7c3564c051c771c845e124928a45f858a17a8c4672c938e0e891c5514d1324e4c3564c751c74e383e24fe83c263191b26db91ea023824a61b4bfb2668cbe7208bfa7cf8d0d45fdcb273885ea117909751d94d612494a9117cd9232f8d66117908b2b89db1304c3167bf86327d5445f304985a71c88ce72c85ea3649f4223d9ce211780320059b6e41b909605e445f17a9cb2364985a304845e71c506f422906e10e84365f0506f63e843e5de445f7d088f62339ce2514906e11790966db83ae2b491b20238a5222791c645f9885425d45242583024719a1e69299a9425c2124e49089117dce27d0945223b88f62338cbe359845e2cd8b562d783020be80760a4899a7d38d0e720888e00a874a044508b66e98d2110979d41bd0964229ef241b445f11791c747191cb16194a9471d1c64789ef247b445f68599aa117943946cc8f62339b6e01e808e0bd4c13304985a71c88ce72c85ea3649f4223d8cbe35983020be99b601d9b6e7868b5646c843a6948c6a69051b36408c6a63d4c136169cb217a8d927d09c7230f8cbe3599ce260899b646c9a1e30491ca6868a3e69251cb10e8a5263b4c133048b5668651b372c8d9232f8d6617a9f4247291b1608cd9217a9cb27d08cbe359982247299b767099aa31a8b5666d51cb472845e685582317a8cbe6168d922668d0e2fe83ae72c9f426089a46786da1e692c43a63b5a4717a9cb246c582346c99a9516db0a7cd8179117c452117996a78698214f5c41a51551cb47285ba168841a51151cb472858a10691d5472c41a47251b34f585a216291b14f5d1b616e93d5514d4525169ef24f7585b3648cbe2d48d654e4d85a516948a4e483a216098ed624d4d6616c41a50e44eb13a989263f84e6616589313884de62444eb688988613a98ed686da1a6899a563189a49686df666918c5e6865f6731a8c5a6885f3f2339f3e7098a4600f80427205f6329283ad7d7c0820a45f5b006801e7205f5739f9c8e1765f53263816a0ca5e1b29e9e197d3c99a2c28bfa3435f4b3598d6a3119c3973ecc2273e5f4702380962255d6b3469d6a3455f3f7099f3e70a5f4312c8b962e48d617cfc0920a05b9b2449b997cec9121d65f37020808a2255d677cb9d6575accbe7629bfd759dd662b7df2e0d283460b28add3bcdc8235a4ee704b81c51e7c6f675a872a3b98ef20c9879d7ccc84e1d4470f1c381b22015ebb36a9bf13a3dbd23a39eb97cbc31a0b08341799de661ae5f2b4b48d764b55f270c58caa7c25f230d492157c7c36a4575f1b73b825a7bd5f172a780de3778f717c4dd2e3a69bd17c3c16a5db52c70da9129484c36a456517f48492c6094917d484c24a0969211758c2ca7585f0b12486327259efd3edcfb631f5f071978d61721c9a27215eff0aa9efd7c0c49218c9a297bfc6326c65a0f18b841a6834e7322184f339c84f17becaf63395ef739c9b157bcc62e10699b13f2cbae3f25eef2eb8baa51c54b702393ff29483b54fbd3ee4ff865218f93054ffd2ea19093e14fbdeea18d864e4bb52fb4be948a52d863e4fb52fb7ba93fe18c92f97bac64618b864a4c95ee75298bba5135ee3240890e4835edf12491297b6daee68f84d664f5ed729283b57b4c1b60cf5ecf26d89b219d5ecb1ad88817b1dd766eb585306498517b0d53e35d95457afc01210a4e8f3a38ff939ccf2639c5ebb18d9b193f2cfca72e5eb7124863630a9d2e72485517accbfe3445eaf2c49b317aacb463065ea730e9e797a8caaa3235e9f3828ea50a5c99e2c487c90a2c29600582897a6cbaa31d5da730c8d627698d697a5cca63df5e9332c863e34c5e8f2fa9e837a08d116c4cf5e6c45e8b04d84297a1c8362025d9702b9d957a0cb663235e7f1ab897979ecdae6fe5e772d1880179ccbbe7075e6f02183b579acd9a7415e673b78e31798dc2a7098d0e09d9e5f29186e506ec31e06e833d796c71223e5e5721f9ca231b5e5332a8f3d3edcf3a3ed5e4f2798c09792ca4e1b74eab1788eaa3f75e472e28c09790c2ba0445e232668be67885e3f04b817978ec58a31d5e3723b87591bfc6fe2005e330af830178bdbe23f35d8b2c29d895d3c8ce5d35e2b25c87d5789ca4e1ba5e232499da91fbc6f61fb5e1f1ba8a461f55dab3689da9786c0b60fb5e172a49d216ccc8366cc5e133658c323264fe730c8fe5362cd8a32f9e0f30c8d5d740c8ca7405e0b30a9d19781ca563e65e0323d830177fc2b60c05dcb244899a2c4884a6e686c67725dfb19883416f7c6b625f9bde2205df7730888577cc08a1b95def20f9ce577ac9820948bbe2215de725b87d935bcc4a1988d6d778c0260a05ddf7548979776c8ba) (ReplayFast.packedGroup 6 0x738cc3236688b96fbc6a627e89da2468896709827a3025bb32499e695a9c4ea62784c661a568b25d8d195a1dce267c567f12196734118356405566f007803a05e81860a5c8520a5566b40e836a4115663383832956fc9b221986aa31295bd0a5c6a61ab8295596c84658b47db1a986ae2678b121f6562f1ab86aa79d561b2458895574c92621986aa30e95bf0af88f9565c2ce15d556f0db9045559cbea2499d0d527d49e411548f10690694fcd03a0d4904506ac1aa1de88054fbcd967834cef20f9bb1223c88e1ba45df35e9bed176c5de24e85d9337ccde24a8ced4d6c02205e46ef003802205f46830228a461bb419706586021a09f964fb935a4fc80ae0f98a76596967e10395f94fcd5fa55b840a59653ef06586024d686827e595de4fc83b227383e602b93ed4fcc07a4fbd67e55b8416596468326c89b64fb93f25749eea18e948d065c19659c9f9a26b89b656f8486072419756581961a0968a119962d1a0c1965658b52559868258b55ff12191611a0c456586868257e419713e8196121940d065c9ae26d92f6446819650c55df29d8a3e0ec800e0f9468326b89b229e83e62d2800e1a055d326c89b64fc9eea4fb9311568c42276c80121a0559f0508421565d5960048421565cf7646395720ec89d276c55737f0959d559d62e10e9685527c35a415449f0e0849d500c21276552ff0e5842a27c8045461c01a06144fb26d89b219e867213e4cff02199b51a0c9d20ec44fb13e867a4bf967113ec68246184fa5278512804966233f9fd113ec4fa7f4518f04d842113ed1861a0867a13e85124639f9a33f44fb461868219e85f613e918e17085be48588e62318bea325852e4c9ca3e5d4518f19e9f9a59844fb461868219e89b226d84fa7f5918e19c9661463c67a26c89b64639fa633fd5fe1028cfe55c518f084940210283f2559518719e88e623a86024c9856e13f949e26c9596461862a487518726c89b64618612463559726c89b60d8931e184935133fc2127f54683802867a23988ea80486822da959633f867e57c84fa15b932533fe0121a0a00a19e88e223988ea23196625688cfe0be95d20b7832645e46831a096621a196a51a0c67e1a0966d565d5de19f95961109669577c8e223988ea23195de568601319e9f99802c67a802600f0db9189802d65a19f9f9a59c60071468c917f2ca3e7f1c07a0ec5fc357e84425a156a338b8dde03555df11096a133fc8e623a851214684fe577856e33f93265a8844257f55df23989b22318db2558cb76325549f23a88c60be54170d892354cbc35247d532726c89b64c994167f29fc64cb54174c989b226d930a5278642520540355883fe57752ff26c89b64bf94027f094157edca7a0f85f9723988ea15d54c302d83dd500d4024bfdfb64bf540326c89b6505931619494c14bfc9b226d92fe500862a4bb52ff26c89b618386124bf53f326c89b64fb92fe7e593f12b2c7e22b260034bd940e0d692557ffcd7a5105ffb35d94397fdc0760445ff302b83e57fbc0ae0f75feb02b9fe729d83e57f8cd764f25fdf076809e035535b26c935a7f7865218e93957f7c9b226d92e618f92dd7f5c9b60d99fd67f6c37243e5fd70d989b648d43670d9835a43b5fd326d9fce4b8532726d932618a861e18493054c9c9b226d9326523860e4c4532726c89b6181861a4c95fcf0d692417f2c64e18d9315505c9b226d93f64bc86425055fc718c94c17f0c63a18f932d7efc0ae7eeca7a0f95fb726c89b67ecc626188860a4c95faf02883d57eacd825545fa7157866d7e8ca5e2a75f9f02984727e35f9b26c89b619c5f9718c94014d6c9b226d92db4d6936e19092d97e4c2e60355f8f29983d17e2c67215b53ef26c89b64fb5f870509b297e0ca9e7dfcf4e3915f7b4b891aa0d7910945ac2de45a5f7729e8df122ec926326454f1379939152c54e22e85496d6c0621ae9b5a05b5f730379f6f3b78de17dacb2234d58fb7da84de13298f97dad9121349a1d7d9c9162668be67095f572d0870a2005d2735d9d25777c99e7775f431d18a3a01f86e904fc23204f80457cfc2ce195834931ecc262a48c797c8c91a03e82760bd58cf2e184995c6c07e28e87461b956ff4d29f224b356ef5bf990e63383fe5bb56ff5c683f210296fd5c6d71a0fd99817cdca462938d117b9cae27a25e1b2678b163465ce364a84365f95c7314c823612f51b371c91b25e9843a5e051b310f91b171cd7ee64c843667e5a5310f9ac1692c2020868805691c03a0078185690da9e67a843e5f759bb2929f5a0ec59b729283b163dd10a621d2420da91a961bd7ce31a97f95e7da9a17599f54a1d79e49951c75fe8436681512f29483ad43ad0ea05a815a44b4e772ee8e75117cd92117869d43ad0ea058928546cc442636517f10699592fec01a05e445f17a91c672c944e471917e1179c7217a8d9232f8d6672c908a4e083a216d948661b85d663591b20eb8a522fe9ee6678586f64283ae64291b22948bfa7b99a7d))) (q (q (ReplayFast.packedGroup 6 0x51894922eb858a75782aa3099e3a5418fa23e99be633889323cb86f21bd9c1f7aa94ed5b4de9a03d8c0a314885215494e6242827a4e8949283fa10a3099cd5154db9a09d827a1544c0b03d88523149e9a75582be7c88fb626485522388c0a51893a23c78fa66f99c1e52e4c0b2eb9461154c8927cc855228d8c09238de9a539455324689962189b9a1b18106791826e1d388e25b49b0a1dc85511cbc6f6206872d795c1aa7d588ee0f9867215d5d035399cc30af9ca503dc0f67a694f22408baa2178fb626494ea7b291f626a9d0252482aa3099cc221581062488f322a28c6e7958fa21ac8f2e1bc874d730cc2653c890253a94e68379cc1740de9a7b291f60af9d0272994e576bc1560ca5d032408baa3ed89927a686b621f9bda3f49c5a52e4fab7b29e9a4cb917103dde9a03d94622eb9eca47d94ea74094ea4e885b62eb8f1e31c94e62a28fa9740cfa66f9a0593eacfaa091a05d735dcd63e85ce70cd87621d9818e73994ed03dde9a3ed932e755827a53a93a252480f652e5cd739e940e229c2aa1919cd503dd09e429891a2648caa8439b4684294e6229885604180f676b9d021d386ce01181aa53b87667948fc67be610f32a89923e99be67be610b6d19d225398a8a3ea60ff524a0df16793a1819c0820a15ecb0d48fb56f1cb1e1fb4fb77a6929d20ec83a6f14f1f16da0dd32bc2be0bc9d8681946fb2608f1d154c84e1b187cd03ac97e240885e0aa8c2626a8a923d29b463f88fb63e88fa61be8e7a6fd8aa61548d327b28cae03a60bb02a80457a6c98a82e5e172409e99262c98a0d6927618685961a2835a49082aa18685963098eb239e85560f092556d1c90a785498b262a0e6755835a83f9bc224892c24ab8baa490928a1708a921839b4583fe0fe4b09bda2608baa3f49c1e4a2610701583a5787de1e1f3610309c82f183fc24681e92c183ec8521f4462318893e183dcf423a960f302d81c11fbc81a1fb607b260a079837ca9231c5f331b181067cc498b837835a26292d183bc8d625e60eb7c99275838c6c61d4498b262a0e16d1db4631c60e33148c0e2eb85ae19e85f269c498b8398bae16b898a8388366214835a4a292421839b4631c8a8a2a492ae1b181061d460e70d8835a45e60e30d692b5791c96e25388921b19e4629087c9776c8ae776498b837835a16b928a4b4860e32a898a70adcca72d5743225974270a60df0d69265836c8f672960b322ba0b1835c36245e60bb0d692d103ac22603a5d4f753872969ec6b669e5eef82e9eee51e60d317085964e060cf29186dd832cd8e3ef60c732f8d8e1998d61830c60e1a25ccb732868982fc5c21a260bb1309eee2ee954182dcbfe2f78a05795c9027954deb1d78de982ccf5e77660af6aa879a5f94ebf3938ebd5b4c6aa5b460ab3798dd5829cc4a3574f1f0948f1d811c7661285b37262a045210c8426cd464319094ba18a94dd190c60e1909505302c9fe3025e4f2739e4d3aaceaa70760a34dda09f167944d77dc90277d609304ba091826c92204460431bca041825df26529609302a81c1310c5761598c4212e5e070259e0524fc8be24f608f7cd86dd3f8cc2232c86423f8608b02383b5821c08e7b55c7371c8525820c12e070607f0f783e202e9b95814e052190863252c6053537864e5214d93364a05181ec90270147fb1fe897981dc8ce234856d2e2cb8a334607327489ee3025c631969c6181bc4c6623606b3128d69231c8c625e5e5326a9e51819e01a72760632a99c05817e05a0e88fd239b84f5816caf63376057815864219493f9815d4de18e94416c4db123f4605332f8d19813ca924e34f4b2a4897e1ad8f49812c7022a1604732a9ef91f7c8ce1f76043063881178ecc2678e603f02b811180eca8a1d65b4f10685e553edb4e0bd456b15a8c7151ac00e00481c1517d46a2eb8baa517546b51a8bba53e60376a799fa1759a3180cc6aa21988f976bc91a09b9dad80bc81a4af4f4b2408f4980ac36648d602727489e22af602323088de0be5d872339d85807df620eb8a523435aff1ad8a926bf601b0e6839215c4dc7236886a12e8571320c75a1d38a3a3e64bb302a80720444ba77e98cb212489cb3fa9c8e17844a3217897e3cd42c7242898a1ad8baa0b1872903acbb22e984a237189c9039c0e600080e931ccc7222a8c813d2cf4a3205e530c59e5103dc2ba03d82f5739c8427395cc326286b6730601724c8d31804c97e7b2600b0dd90ed31ec59e31e4c131248c117c2c3167c25bdf23f9bdd3f0cd963f0532f0d6932d633c4ce6335fd70b0833d153c4e61535fd37b8953d7e9cd7e7e95eeb26c9ee979ac5ea79a488f293888d177cca61775fc301e9b6d77ec2ce77e5deb2419de93e2c9b23e24f530188f5152dc51e52d5fa732c861234ccc2234c4c3f3118c3e70e9c123595cc32ea9cc221f5f9b14c85222e38c057e5c2b60c09be27275eeb21986aa2498c3223e5e6b3698bea3444f1f2ef8f1e2215d973fa9be66eb500f05a900d) (ReplayFast.packedGroup 6 0x774480f2d1880d293df4201f86ea2938c952d8cc962dc8b621f44c7316a85865264c6f3298ce52edc86e21a84b52e9cd967414aaf1668f9d2a9dbfa2479d8126ac91670b489700b803a1aa81c220148332ac8c8d203c9ae1da883683b8c191decbb600247332ad87311cec63a52047332ab8a051cbc86679f470b2d186c51b6c86e21a84bd1b1c76a7a142ef1b688950bacece3da42431da88321bf4217312865a35a41b31da883679d41ab1da8f8903dc84679d40ef1c28f8503ac0f61f98f4a03a899e06a80ee06c80c6429909e51893a22a485b608582420ba929e0bb8fce1dc8641090d3a216d8a924a782420bbd4f22ee9cee7288c71090d3a22a4899e2469c2e2258b9e1ac82ee1bd94ee1da8641085d3a216d8a9242790a6031817208581fe4a79c9e0e88e7653c891a09b9c2e2258b9e1ac87a60bb86f21bd8241190c99e71e42ef2428c726d0873106cc7e603b946206a82ee53c8bba06c8f1e4e841b31f994f203b81b251842ef19087e60bb46436da8f4903bc7e603b82ef5248c8206a40ef03d8f4a03a889a06a871626787e6190909e084821e03b424320194ed03bc0fa78786ae25c877203b9c9e0bb8241190ccae0c38f4a03d80ea1f986c6541940e19494ba1908cb210686cb3a28fe906ccfa62a99cee4a741ab06a80ea3d288523ef81b224881060bc9ca623c82b21d386ca0a441b33d28fbe248810606c80f603a885206a87e626a86c6541949253c864e0aa89022e946c71548fb614682f1129c5ee3ed40ef78c9bc203e80ee09a80461dc817278741ab3d2891a03a88523ef81061b19b8272940eb1f994ea06a87e603a94624a794f20969cee0c384a33ca8e0e7d441ab12980f61f98f4a1cb94920aa81aa128950506ac7e603d84a652481aa24287163d2872e246899a32f8d8e7988b9e78e8fa239e9efe52e44a703d8f4a06a87e61cb84a624293a254185b62a48fe252e44a703d8f4a24681aa1c587e631295be4278cbe246899a129472f2269461129cd8e6ff9e6106ac7e606a950603a946206c94920aa84a33a394b906ccf4a1f99d0106ac7e6539832e03d8f4a31b9cc23d240eb3d287e603d84c222684a21cb909a42894ea53c950606c93a206a9492193859e03a41ab1f98f4a4e88a9203b80c603d889a53c909e429832e0af81aa091826a6f79c9e205881a53b877a79541ab3d282be1f980f622694f21ad93a22a480c6242832e0be9d8623281aa1ce880e3b841ab0af909e429881620694ee06a9c9e1299f89203dbf6190d5061909cfa52e41b31f984a206c8c8252441b31f9872e5418c2212894ea3d280f622694f21ad890a1c59e320bc88ca091826a09ca0121b88f163c89bf63bb81b24e8890a2a4872a1bd94ee2119af22dd9af506cd09e429881620694ee06a940e011865206c880e34e472f03d87e63d284a21cb8c834e88c261f99b461679cd51cbd4ea22694f21ad890a5248c4a3bd82f20318f3232094ee3be8eea1cb4ef75248c4a53a889a53c890a091a0123c58ef6320ccbe3638f323579bc653b44a33d280f622687e632b8c823ef81062489e321284ba750393a21678f9e39e8ba63e886f280e9d21128c30e26a94ea19094f254194ba5248cb26f482aa3fa8ff61288e1a7394c833ef8f4a041892278c80f6226832e215a0c624888ee5d382723204fbf1f994e53edccbe3639bf13eaccbe36385527518d5d3dfc01a00f82813d2d32e32b4f3332fa0c93cbdb0a0614c3f30f8d613a2dc8e1794e472918f9932bc7e64a74c7f00589d612e4c0b4e883a2518488f1ad920d188c092223461b18686212e9cc223a28e823ce8fee80549332339e01213ceae39147e77f3835a21385c21f98a9224292d63f89289213c35a03d85c21f98a921c58c52363884e4998ba624c9a8d2e9c99a26792c24ad8bba3d249333638cbe6f28abe2c28a36343484f03d8cbe3638fbe24c85c21f98a922428c52226928a4b09a8e4af86f63638cbe1c59bca2af8a3673a92b6830a02e1ad9d4d15ec39a0e485791f9c93203d89aa30281062488cae0c5860e3cb835a4b58c2232c9fa63fa8fee3fd8f5e3869cc249d82aa1658ba60cd926622692c2217890222f8c7e1bc8a8a768875a4af884e1f984a24ad4f2f24c8c0a0cb9cc231b80f532bc35a4a24c6f836a0c5302c35a4ab49330d8932e45e48e3464819e46845533638cbe73a40f77a6950203d8552240885e7a6885224c88e230294923098c6e3e89b464e84c6f0aa89aa6fd8f2e6fa86f21bd9c1e5414c0b7a685523ed890230294623df8caa52e4c0b3ea80f67a685523ed90a621489022ea898221c885e31494ba7168fc63f69e523c98762701887e09186b20bc80fa30287d22c385f60ec9f99302c2f203e817217d8cae09084a6254852a14887ca29083b124cc0f62148faa15489022ea89827a689aa041892224c94920aa8c263cc8a8a31b82f23e9824681849337308fa9154de9a3ea94f203d9e9a31489aa2148c0a1548fb626494e624296d2)) (q (ReplayFast.packedGroup 6 0x3a58fde17885e633a843a641853e63261231a3a103124a1026845d6f0ad83027e5820675b611f1249a11844c65e4bd8cda50e8c321a5906a4198486446835e47088ba842cb5680a5e830da9119336d2567a092f6197944233684aa1a38696121911a05697ce69d9b52060918e35d9906671943e10e8b1269a60ef0d591197a0d2560d59a19336ccda686c486446593b0c7833d2a2c51e83744ab64e8a8a686868e12a9e824bd593b1a5993a323943a2a2868e29297468429a757a0d06637283b2141807a7a044ab4da869664e8c8e50e8a8a686868e419865619793ea510859e83b8a4a12a60ef3449a7635d943d12acdca0ec84aa00584bd7a0d2560bca0ed64eca8a28f9a1a1a390667f28dca0ec84aa141801649582f2470993a0d492f564ec65612f4cdb4da859e4fa86568444a8b2a2868e1a58cda323943a5d1d74631a8c5e6b557476bb8c626b64cdb2a29a1a1a385261a59746336993e66883f24da4cdb686868e14997462a286964da993a0fc999e317943a2d99e82336999564ec68e2a2869664e8c5e50e8b667a08cda64c611710283fe632610f66383f264a4a8b1a3869669c9a762a29a662d9a10b8459a712a2ca8a3168c8e50e5a1b1a393da686a12a843a10a75fdd7e625610b842a12250e610f842943a4f6a11e1a393da842943a1a59f628435a1b842943a4f6868e1a5a12684b91c216ea10e715a0866869a72136989584bd3da84ba11e843612f8219fc20bc61274f6868e84ca12d842c69632393da1a39c56849a12e842a12a84ce13213384e263c613364184d6684610b1a3a10a625612f1a393da84998b66d0a12b12a96c9849c54e75fdd7e69c611b4bda0ef0d491c112acb8e83ba11a50e84aa848d3da847c5b64da611b50e868e1a59a7669c8c5a6998b66845cd1269a8cdb336943d12ac4aa4faa0ee50e859e4da611349583564bd60ef2e38b921a58c925d3891e470a0ee4f684aa4faa1121669369844d41e470868e4da80d2121811a5c360ef2e38b921a5974e470a0ee1a58b922e39ba250d974e47082521308c8e1a3989608d828e01d936a0b584c28448c926e8891e50d828e507809202080d22de8b665c487d21ad9429844d43a2d9a10f8438d1250f610f2eb9a71842e0ee4709c024faa103160936983bc5b24da5b2f1968c4a6ed9b2e35860df7f182f17accb0a7ac4f6f3a48f6d836cc3a15b60cb7009b2201d8291229c58222960c718fa05e3a69e91736dc8e8175cc319782b676e9cda0d25bd37308349272c4922729bd1830c3126d360a3762a0632d49c41817ccaa6d3605b32a83056a0c68e1a69a8180edb923cdc97677e48b33cd8efe22c87f573ecb9e14b51a373e91a180bc0be0f9602b3e48cca4fb4eab32a8ea9805da3e64f84c669d60136b9993e802c43a6814b0f2c38a0528cca323235fdb30c8d697f5ca3a1ba5fcf1e2871e1ae5f6f1f888217ccc3ea0fb80ba23e5eff42990ce36090c57b7d43e50e8d825035ecb05e81320cf498b360898948cd2320d9929e0d5913948cd2327f6932948ce02a48c5eab00880120445e9f4598d764585e9b008801204255a708480725695e872e1838979fca1a0e95e770fc83a5798c9760d34c6f35e8c6d795c0921f35e537cb9d66727a101791c65e1175e4330a82aa0c58cb21249c9978edc66780de9e0ca5dd302a8ee5769c2fa79082f1768d0de0dc91f5760d1220dc946138fcb8638f425f089825d757d1327b79121755d73a1c89ab9753c03a007817d751c036006817d598d6623ca5d0712b811e08e82f5740ca161c880e67db86b973ec13e0d05ce70ad8d9a30c9c3d736dc3e735c8ce04f5c7b35c9c79730c92604fc3020be80aa01d813d728c07a28f83b571ecfae71e9cc27359456513863656793d67289959735d47e1179ccf17e869d730dc7a3eb868e8289976728d44e4f683c24dd5c7b3eb94c170bc86e21882913ebc2b670286560c7831a0d28c420e480b63eb9c2e0119c7a01d893215b84ba27983e571edc0a0c682b6195834a3109d8615b84ba2798df170bc9fa00784ba0a49d8615b4faf0ad86560d29c0a0c68c4202d839225494fa41d8fad53ec91a09d94f9707cb8e12c5c070c582aa18c83356ffccbe3639b916f7c09e01381da0375bd72838a621c98a9d6f1ca161279b831ae8ece38e5b6b2469ccd6d0da3a64e84c669c5a3369a853e68c5af7195869d20ccc3630b8a066ef88316bccb463625a8f29e9b2a00883e55d3c92632456d361784da64655bf6e59e592b9cae676c54832668cbe343423308c8281516cc2616788a5476c8f20cf51a30ad8349464c7221ae50a3096976d426c9260af9b227008c3a41fddb6717850e7fa85713fddcda0c69f953f8c8aa6f54fbf7fc83013e7d07e3e2c2be30ea0193d2cda26fe46d72fb89161b54f230dba00931ec90a31e4f1f23fa0112ecc1fe2ec4ef70c69fd53b8c8625164e8f36891d93a2cd967694e771db8aed320c9163204caf2e38c15320cda62f99c5d2dcc8ca) (ReplayFast.packedGroup 6 0x4fc9055527d49e40585de86f9ce601089fa55b853612f949e42d89f200e89ea00ba19212a83ee0718b4a06698162c890d5605d82a60d853e60561bf527967359c905586ec11277f45df17790a5864c03a00b82b6071834955bd56e4215d2f3669fd955bc9fa01089ea00b82be5748c3a70083e615c84ba13f819545fc3c245f549f1778fbf12190a522dcdae2498c3a7008fbe8649c5d177d49e55b90b640e9eea4358cb226d95d242182b626890460c485de42c8766263a1ba41d9d2e15f8ea67ad88b63d061bb2639caa70390be091885e3cf9daf37f9f51177d0460c48cb21a99dae41d9caa70390be09189861f690ce35e85de3fa8e026f9832a33983720558af283e90151f6d66e1f65daf0c49d2e7c48ea635e8e0a433a1ba1f689860969dad7bac2b67ba61bb1a990ce7d990bd866cbf6246a199688c49268856a713a96a613284d2646568b259895a23e4b335df97a210e97d1158ca7e37c85623128d2a23d834a81593512cbc9525a249c32cb89c22cc5fab5539faa5415c272669c25454c16a0569151144c08e1449b6d039c1fa1c980e585bc08e0ec50e705a81624395dc335d9d262ea9dc172ac27a72a5d1374486a67d95d13245a16d372dd1237261b763e989986ce1b262582e65b561b30b782da5c361af0b6973986acdaa86261a725b89762f38641868cff23bf87ed330cbde330619f25c87c9866c27a227612b09ea1297d1de4a1b78a3a3235983198a06960cdf464ff55bf660983211599d52cec8ee30b8b393e5cf9656f4bbb05d9fd513ccbba13c4e9b3a68d3d865cc2e5d3455b32c863630a9c667238fea34f8ea63868e9e3a084920aa9c067ad855a1609f9d7abc99e7ab61930af850e15c4fbf0af8fbd863cc362aa8c99145c51644b4aaf0a88aad343ce7a6c748e726688627d98be67128c8e6e886a628e80923df88e630d8c2e08c8a067548d0d313c9e631384ba15b618b17a9af5861c99a2458be676a5f1b2ee858a7c644f373b825a13c61831a3845d464c05a4645ef72cd8aed520cc025205deb2ef825277a85867bd617f196857585ec916326617784596f565ac5360f08582124a17265a602b30ca02a22e617326c9fb681f896678359730f0997185bdf662f9899a7cd96f9725dc961524c470f89fb63119c417c1c34a0d188f625d9f0585ac3e253083de27a800e2b7597318b9971859ce9e3a085491cbc03a01083221cb46ff20f86fd858c356456615f7d8912e3445c1b1819c1975ac99a32f9d697f3cbd27044d0f0f68d0d7a1c4ce7a15f7f28e9df10f4ca6210080a611583d1014c2e201480e1384ca62384449f2978a9e3d98dba116849d384ca9e7df8e110aec09e0168a1e1c79fce07982b9856c91a7095f831019f81855c0720849e3d05fc24205f5f8329887222879f8212761533d38a9d1afc06a1af614f0288a6210183d53b4ced22be5b7704b9b7581cca620f450f332390f14aec78e07c913d453cd0681c8b1943cd0f205681624ae50f3453816a43c4aa30ba8aa1775c91e775614b5cf8c8d3ebc0b27fd494325086565188fae473a1470db92653ebc9421958fae41c90768519c022499d6d851d26625086564f694621809456850947e32ca1453ebdd82499494349993da25094623eb91ce0da94fb1219121250e14251f945618f82ce49989427cb8cb241c907619e836e76091ce75994fa832a14751da1127e9614377e8d6e25d8b5a6e4613f0da91cd35bddfa25d8d6d84ecc4a15d47f32c887f174fcdaa74f5cf730c9cf5330ccc22e65efb2649ef9220c24e220613718fa0c184bc18e0d1612b2fd89a9849c9760cf4ff72498ff572fdcbe0ca61230ad9d6e0be61133faa107723a0c1840c94e35960b30a682f97e4ca3a3225e031a59a0577dc63e2c88cb234f52e724787594b7d2de18e863e4b952df4b786524e55d774f4863e4e35b070e68392159536f11b8d2a4db519328591916c0c1ee7e44dbf67d999211598410f4cdbe0f457575d59b061c89b0171fcd7e3088d39686e02a2e04caf6ba9a0611699a1324cbba77d498b335898928dcc3a2499db63248a3632b426b0ac826a70354f7124858612c9a11517c02a00d81c54d5c86a12e53470ad833d24bccaa2eb85ae1248c264d1892e72d8fca3f188ae71f534730985e2726a0b23a753434d193562ef93414d1cbae2ee93454bbc9ee12f52eb18692ee4c1860a4ba52ef18186164bb42bb3b78de203640b30ae80b1186c60e18653f7517950a53d8bbe51953e728aa1054bcd3f64bc86324f9509b175845215193e11fec2be0ad86650cec33a1fe4cdb2b9908a3574bcf080833d19dcbaa7169d7681e44ab4fe8cda50e84aa4fa869642691c219592f60d79a1912accda50e84aa1a3853619d943e2fa8bce4f684b28404fdf0569e0119dc6764708486446836a4954677844944232c853619d8cda50e84aa2e7868e180906a41989260ad9c0e0c082461439d6e446a1224f68bf6147943649589820c49fee056832a37f8e0e)))) (q (q (q (ReplayFast.packedGroup 6 0x56480663888dba00083f2589809208a956a7eb8a662d5964508ac68e038c212122409325a896623688de251963e2989dbe7eb809a029956a56e812e5a881fe071a01a1a3866a2039d45001c066024963601b8e2e38a8e1e37e8e223978dba00083f20388eda5898006592838a587822a57282de0c9825d08ac0761469c2d001d62618083be555885a23688de09995ca0f38572587853e7a18b86633822a001822e0f58a6629b849a29a964621d8f3a3a985e632a8bc25938692353449b1b087821e58bca2f18caa3158c6624f43cf21a886e13f84b9099c2de0c9887a099438b21a886e14084b9038c066024963601b8e2e37783f20f39569024ce2e37780e2564809238c8f4e0fc88620e2849a55a9f421d0963e7898a625928c622a6449b01783f20f3c0a26c0409301f809255a95ca02881ee3c2438b038959201783f258e838a01f809255a95ca02881f23c2438b58e959238c8f4e38b8dde2588862251838a58f8a622a7871678786e10e2c8627d09fd655a87160289f31038ce323d38e2e37783f2218808a0e2963e7d09fd655a871601580a20b980e10e2c8620228a622a78a9a1c58c627899649019c00225a88de0199e760128056017956a56496266dd82121a3833e48c400300080672888a1a5908b6658f40030008e423a48e3a38988da23783be15d83ca58c85420fc886221b9e760128066572867e17382d60a1400323688de0ef85760f2963215083f2218838a3978e220009dbe0f5963e26e9e7601b805658d9f4255a40030fc886200080a279d9e7e55a8a2e58f9f4258d43cb13084c62ed961d0e2d6325c2964615088da23783be15d83f225a896625889460e283ce7eb846a55a95ba081981628987fe564963a07d91290e2d62658c854223688de0ef85760fc896a259896225189c61b6961e0e2849a00183ca18f860a18ea0a21a68d626059311828c96a23783424c246db23688de0ef85761b656a301c886621b812e82e48c723088c53c2c3f601584de0b896a279d48231ae8f0a2084b2b26587d5213ca667e7884e2ca60931e696a9803c7925ac5fab3149fa97f7c02e00e81c17eadfaa7e48d765405c8b23f9c894aec71e4ae5f937ea8d7e35e954975fd52a36094e962dc6668298671153dd7e153986213898b56d0e1326d05f3b00980320705b276c986657ccc1f20375b2b6ca814e56788096cadf866ca814e77b9ea97c1d7f264d84426b75da33c891f644e836a4a74f233c89da245e5eff1b79e4a7e45ef7363a0a14bcd2ea4bc492f360892d6f1c05a6f15d030169d01790c6327904fab1f68fa97b3c04e7f74c6f2648c6d744cda27445ebf3339ef579cc65e7c15e630afa139220c9062204cdb3128cd9371c86e3714a2707fa0911afca261af48971ab88951b5c9961b5562f58b8295596d65a0a55e5f37c89e25c143bb6c183b9129dcb21294dc72378dc572dcd8272d48972258295764c98279c5d5b7b39f31750cc3629d88b9305e17a3055ce70ad9f227595bef01c9e3d6e4c4aa19a591b02286821f09f3a797423f140823e6d5590f647990e31699196d9c3a25b99aff64384066315837458836a4b4582b448a13e49942ef26582ed605c9b625e88de0d0577326785f95dac3ae6db89d27af55bf56795bd5d9c36a45256d35da977213397653b4ca1e3b486c15a9c8de25e561b5679619040c92204082f5586c68e56fc34655bc31e108549f0b38c414cbd49e4cba0d64a7549f48da00e4ca50b732f8d8e35950ab2499dfd403c3e265c500350f996a4f34fb34338d7643545df17790cd3bec15a4034eef03a92310a5c2964244eeb2c8862634e4ce7400836e4014abf26596191cac9b21ca45df2ea90bd0a5c296177904640e836a55b472b79196a5177c296121829627e804240596721ca90d617784be421949e86445df59c85de0a5472b00e802e36787291f9c65e76e472b19781c67c145df195a1910b1cbaa338429742982961ca90460db903a0d69b3a415429742a95be42985de43182c642c872a0a58852433904632a83121f98fc63a5906a1829b4d1f9c99232a86a61ab9c5a3398baa2bc9b6642f472b1ca90a51cdc9966fb42c717790b656f90a60b1872b405837241142c7431890a27a89da2af905e1708a921f990561ca87ee2c782c675090d50b1d0c64178a92206890a1bd82c635b90be4219b463ec8eee1cd80c6034903a2469dfd1cad0c62a4881a24286f63be8efe3d78eea3fc9d221cd872a7e9908603486b64359d926ff903a6fb90bd0b1ca921a99afe0b18d8e43355bf17790c65b485de27689ea2af90a642a905e2a485c227c803a27a802e10a906a0f981d256f56d317789da27a8abe42989f200e802e4318d7e7bf90aa41790d66ff8a9210a906a0f990860f0841a65856a732f872d338cce26f99d5959ac6626e482ce798549f07590b627c803a27a802e12a819a2c88b4a07183ee60545df527966a177567f59f9055177c5de55bc48640544eb5a984ea13384d65b453f3) (ReplayFast.packedGroup 6 0x26e893e32f83524d349bb24f83be0df8cbe26e85f232f94be332897677e84b25268c7284749bb0ef880e24f8cbe25d8ca21979d2e536954a0c485ba77e834250f94ae0a6862e1248c26726493f32f921923bc97625389166e88c9a29c8ad9238d4da4d3954a7c294ad21dde626cb9bb608d885b7ef82f1203cd46355837e32f9cce54047ff23b8d690efccbe51e437f32f837e51e837e4f688760df8cbe19e85f20ef87fe203897676e82b63338976352833e5c193d668147ff0df92650efcd8235c837e1ff885a21d8cca12c8cbe19e85f225d896626c926641d944e41c94763e4892681f937673d83c2661999219987fa760833e08196f644b83bd21dc37e473837e851485b182861651147ff25d9dfa1ff837e216926a2629225216c37e203c35a4c047ff216867a25d9dfa2038d561ff932d203c976203485b19e8976352880f77e83d64cb47436e59d5919fd01e3328f91186d382124938d0f2ca5270e437f18683ca32f867a17c837e36085ae2039a590dfccbe19e85f20f2861a19f87422168cca25d9dfa12c928e0df9279216ccca25d9dfa12c8cce328885a21d9dba355943a53594aa425857e7199a360f3a16521dc67a4749a120db91ee12491e1216c9923288859203cd4a69d474318683ca3288742264880e216cd8216b9c29203c67e1d087970d693491d0c67e0f292ce262923519fccbe19e85f2332867e1e5928a4cb87420f584b270692751d0d046410867a1d0932d1e5c67e4a28cca25d9dfa12c867e32f867a17c837e49d467f32f867a17c880e0cb867e1e5480f0d6867e4c747ff26c8f8a574a0291e5c36e25d9dfa25989b252191ea15f892681f938e4fe83c265d47830ef999119fccbe19e85f2332897619f9dfa12c836e1e09c1a76e91dd1e0c36e332897677e84b2352878268f868668447833558d4a25d9dfa1249082477908680a467f32f867a17c932e414905619f83d61d0cd4a355a02919fc67a33284b24c38666706461b25d861a77e867e1b8c67a4cb46c3094917919fc61a18083ca19f83d61b0898a0d6928d1b0c60218683d619f897677e83ca48b899225d9dfa0af8c4a3328cbe328894e4c89cb63f68f2673b931a1b696ca15b467f25d861a77e8cbe19e85f2332894e18386c25b29c021b68c0e4d0867e69c46db24697411b0c61a1809bb51a4c9920c49cbe716461b180861a1828cbe19e85f233284b270693e9186c61a18593f9186c61a180926e4c186220db91d5188c97676e43d733289260af9bb65b282f90f2c3ca0f58cbe12f45cf115846666644bf0d6934d0f5c3d632f94d90f5c3ca332897677e84b232f867a17c83d612494ad0f5c97677e8cbe0f594ad126cd4a0d043d73338cbe328857e1819c6668a8e9e3558e8268d854a50f83cf11c845a609970666b43cb32f92d10efc41263243a721b93550e2dbba782437f15fa11d099c26682496bd0b7ccaa0c4a0f6179407f21888d62308e46833807e1d642671e3a00d042c2ea2a7409323788c20c0400300095e202485165894093042964a0998002578808e592956a23588da2308aea0ec96365888a3e58f8c961d58c621058091099d62204295ca23788c20bf810a55a82e200095e22188aea58d887a46983fe1059612577963d042c002578810a1449625042d5ca5888002578807a21888da2309fc67f28aea294963e58d964a325887a31893c610096128088109054ca1a0fe8a622a740030009621042c86621b839202b804625a8962500810a0818151097dfaa7e494fd089c7226f140677aa8179001cc6a4f240035898002218886e00180820a19b76019851a59284fe25a896623688de089869a1a3833e593974e58c8d6215b8c5e4be42270018002020886221b828612280d723788c20848301000c006000961225a88de572a0220b7940255a840a035822608acbce4cb42270009612001a02257282de500956a102848a035c96a237868e0d09f7a25888d60809a4a56e88e24604007019800623788c2564805e035956a102822658f9e7e38b8dde08a95ca0bf82e25649ece56e95ca0c981ee039825e436422b58f956a23688de230851a5928c96318822a56e830207b82e603990e2097c20e58e4227035956a102959201780660018002584973e56e809e048822608ac2e67b342270df8dd23758e260e993e626f964a36d8502146961e08995c9035c00258480ae0358002584806602b839225a8962219886e08a851a01d8046097973e054425f59288da230963e325822f31893c908ad592572a0220c99169024c7224ec406701995ca0b780668088002584809255a80ae0019196035c40e7f9963d024c066572800623788c2031840a0b882fe4654067218828a23788c221b829201d8301001c86a13084de13195ca5b2961d000c3be00084c237183c9000c3f2218806638b8dde0008a2e2888a2a2869636590964a58f86827d0959255a805e02881ee03780d61c582e218895c9000c86a21b800214d853e12f961d000c006)) (q (ReplayFast.packedGroup 6 0x25889461f3848680c8a722a6826650a94ea543886a5ac871e560486b42b8d72258886a251843e11080027e197062008b82357951e809952e35e8b2254a960e3a38bea8074a9b08396be10f959e0004a730998a722dd8a9a5aa957a5ae87225434a9b2a695765ab87265434a7309996b656196c2299c71e5434a3b080820e25889461f382066d28b660008a3a29283b202382f629c8a665aa826257696ba0b683261c89175299cada55d96ae57587262994adb1e38a9b543871e1c6957d29cd5ae55695aa562871e299c2da4804a3b25889461f38a3a56b955a56a958e56c871e10493ad28ec4365579606580871e288c78e543473312188fa251820e080896280c968a1cc86421f58b6a2d48b663578c9a17d825e5a647332ba8202083873201f959e0008a2210f84365824733258886a2188b562d98a3a56786de3e68aee0068731288d5b610e958d271c99e1f549bb0808ee5203dfd27b88906485474316092c51b6c80e462467f6a986da68f429f0df8cbe3678a220a745f33328cce7048ef10f3d1b20c1de3e0038ee50a7c3ce0a787420c18a72245896e28985f20f3829e299831219f830629c8b8633285f212c829e2998352271891625b8a26332904a26e4a732e18cca17c84b20f3829e299828a2a68a72092988a12483524c34a730c48ca247791c229c91a90c1cb8617c83ce0a78a660c18cca1d08ada0d4930e53d8ad92e1ccbe17e4adb46296fe7c991dd2a6c3ce473829e0d4930119fde123328ca23e4867e408902629cc58229bc4920f547431d0930126fc00e77848e30d4880f0d590dd1d0c35247346db1759a0517cc37e36788e1126c36a43e43d718b83c272543cf0f3837e25d87e64c0829e0d594f90f3c37e367894e25d87e6299829e0c18cca32f85f2091825a1d083d61b68c0e0f3953e19684866cb8bae50d849a45643d736789761f98cca25b9ce224983d62898f920e6906665a90591d0c94e25d87e63328cbe41590524cf880e1b645f30df89761f98a660a7830633285f241590522038d9e25d87e64d2874226f930d1d0cbae25d87e6328858a6c58e663a59c6618b92f517cc37e0a78a6632885f27c286320d59c663a78e6e1d088ef121915d1d0c9761f98cca25b9bb27388a262e78f926c5858241645f30df8d9e26f837e0a78356121912913dc56a71643d725d87e6332896e7388a263e48f8a42043cf54fa0964cf437f2998cca32f85f21d08a720f3837e14d84b2352849268a862e14d897676e92f10dfc4f60f38d4a1d0837e0f594910f3c4f61d0837e0f38f9e23b94910f3ca7213d874232f85f2299837e332853612c8a6e2498c320ad853625d9dba333896626c8d560f34a6f2998cca14d84b232f85f229c837e4ca86667c048ef26c95d223b47831e096f523bc8ee80a8d566ed474329b837e25d874129bccca14d84b22998cbe17c8a720df89c647d44f70df946229b84f60df8cca25d84b214d874129bc4f632f85f2299837e25d874212489c6684858a47e4787096824a47c47434cb9dfa524463b0048f1913dc7862538cbe33286da5b282462468a7217c829e0c18a660c4837e328874253f8bae4ca93a216d940e18e8c0a13d8e663a59b4d1d0ccce25d896626c82b677e9dba3558d520f3c742524940e1249a360f3996d1e1ca7232f85f20a7830629983120df8cca25d896e328894e4fd8c0e5a5968e1e19dfa12c8a6e68e478748c94fe4ca899203a94f20969cee3c58f2a6f68f3e3838fd20ca8cea0558af21e19c7675f4a730df946129bc4925244a670df94ba0a78a661218a6b0da9131299d1ea25d87e64c78a37121835644c4a271aa82965969fde2d18811288c65e733429f0a79289203cf92738429f25d880e0a787e63328a2212c92660c18a262498d9a49d925665a9241289d2ce83a92350a7c29e45e4a230a7917a203865a367887526fc65a21dc87608549bb3e49e1123bcc323328cbe26c84b228d88ee80a429f499837e0a7928232f85f20b58cca25d932e77e94f649c429f4998cca4a289ba12c89be0a749c7161a11d26fd27616184921a39a110a7c9ba0a792664a28d9a30c830626c9fda411904249d88ee77a92c126ec29e36688e332f865a733429f4998306332829e4b3928a2eb85ba2388f3612c9a2249d48e3203829e1978cca32f8976793925677e92424a284b249d8492403429f20383064b392364a2829e7c988e249d493f0d790ed238d28a0c58d9e08592562d1863a4af819e0cd9cda385480f0df929d188c2524a6449b7ce863a61443bf0bea09a0bc430732f92d225d893e23887e624f88e20ad897612683be0df8cbe52f85f224f88e20ad880e3328cce328896626c998212c949a1249a361888602354830650483ce3a7996e3a0874215289261629509188c8e2188893d238c93e20383be0df8cbe5408cca32f8ca225389ba3508d4a366954a23882be15b96ca1b695423039eee096989e16d93cd26eccca32f8ca208584b223894ae5368926400493f) (ReplayFast.packedGroup 6 0x50d931651c43cf4be8d7230f92c2534831242f90ba54f93065508b065518cb2474933e4a394a60f39472162849250d8c130f593c10f3c2b62c4848626785ea7ac8d1a74f8b2e2a28f963cd83ce0cf4b072678d7253490be42e9e4672c8cbe4cf94a650d841a30494720d08d923e58d167868b066718bde2818c6a6f299f54c1cc3e4be8d7242e90be54f8d76551931247492c13cdc8367ab9f363cd52fb534930a4b095460c493064c88dae4be953d4c8c69e12184aa456841a0569a064c6d18e5fe53071a692c24c2954630f83124c1953e49c92eb4ba94a54c1d2c24c29306551530b30f8d9e4c253172e4996a4f05313730933d4bcd2c21219e464bc530b4b090be42e9cc2484d33e474c3564744c3f48392c2121921117cc5f230f53070c492fb30886ca50d52f3858933d4bad2de50d507f0af89266c88c3a7008da641f423f0af823d49acdae49c4cc76f390aa01d89263fd92690bfc9b63e295d23fd423f3ea87da26789263e28c3a3688eaa863974e331876e6fc823e15c82fe00983e54b7cc2a1b252db253896e1f344a73128d8e129a01a2ff51e33e287da478485b13f88594a3dc0a25d86566c182b60d29f2e1f68daa8629cea04f9b5681d526b0a4803e0109d6d37edbce42a8076249a18e26d899e1f6926a70b829200f831a76a8eaa2f88df94a0dd526fc5273249a18e22d4fab30e899e1f68da274e8cc22fa88d28068e8d2ffc5522f78bfe32f89b21f68b122678faa30f9c122369c826c9876e39d956e25e526f18ba0c149acb1279a51e330e8da23d28eaa4789db548ec29e4fb522f3679cc12c3cb022c342ff249a18e0bf522726791f32fa9da947bca3e2948c95478c76e2eecb1226788521908bba1f242ff0f99ff200382920bf51db20482953a3cda23a38c8d475c17274551d3121915946bc2ce1958c3a15da0da702831a0d28da68629b5685251a73658e8a31c519f6b3992e11097e92d0c3fa5bc40ef2d080ed1e1c3fa65d46231e1862245c51975db98b210f987d461d73a64f84126b651835fe9ae645dc43e681516b4b58d7a4b450e3671845660b50874f290864e850db7ed83ea3e1470f1c3876a40750af5108d7e50e4b332d190952bbcaee6768b3210d9911425c1b6211880a3e18972476508735f93d11cec73a68999021389a551cec73a64784d66a5472f0a58f0a26b81b61cb504b1c8900d409ded64ff8d11408c056403501f0038022061500f0288a627c54f0b1ab8f09400c6aa1ab88020a54f9b1aa86ae0a588463e6413704d96da6cf8d193e7e0524c3931e18d93513e6c8027e1814e201497f25f9c893e5cf762b98d193c2c6aa3c282953cfc0364614e2b38aa0564bd863e4d449a3268a0453cecbea7a84f3725b9f567544f1b84692553c5c63e18b94b13c2c8462014f03006803e0a44ef309684a273b434312183413aac9268639bbe20c974d0d0ceaa0d085ea5f04eab17a92653a4c92671782be700850e8364e6f0da9165397c25a261966273b4e2b815931d34ccc4215d8236761434317a83421219829250c0726fb9ec90d0c5ea0d0868e6f390aa01d8da60ad9f2e0d2829202a82067d98be632387467fd43430ad8e2a17a8d32397834212a834a71e93dd0d0c342250944d0d0c63e0ad8e321068cb214d868e7cb83420d299ca12b830a06399b2179853e3a88e5611e4e5f79185ea51f4d331a38d31390c3121b24e33108959e052833d1b2ccb2106863e1b29e9134cc5ea4f682b60d0830a7918e2a17a841a51f947632c863e1b28d3138bc68e3164e2b17a9455389c07a7f293fe3234e232668ad260c9c25228c99a2284e1f387987a67884da66a4e1f387988213299bd387c4e61339875385e06e86d4dfb1db9ddd0e9c032005817908fc3a608f425309485b26174dd72949e6d374c926717423f08f89791b4c6d21d44d6f35b9f760d24dc702a81ca071831e76e9e9936dd4b67288c8d355cca67658d31319cc664b84d5302396ca27583b5353da5a6488d4e13884de6a8850e6294d4f69699221319a29352c3123aa4d477cb82ce350c34a5278c4e37c4ceb4b792d9328cca218f862e4e24ca34de864a4e54c7330c829e3584c6749083564424c5b0ad9bd276e4c0b30292e1315dc8e8164c0b4908c0a0d584864424c0b490835a4e846e71b9889d2e4c4b27078b925d34bcb7058a392f1c4aa76e4bc33e585711cec4c6133994d186c61a4dd46474ba92f21ce862e19193151cec73a4c24bb72ed8bc2637843e5e14bc3110843a5ea4bb75ff994210d9a092e1d23a1709279299c2da4668a652bbcb3210f84426354adb485836e4b34a9b6c29b8929cd9e26798c5a6754a6716f858e4784a3b2478c323659d99258cf023c7486b2499d35142c50a4ff473328780621ae414305081c50b6c2da467919a46b42db0b6937e16893a50b6c5924669385036c2da036426723e8946083820208189621cc874e1f38a3a09995ae55695b656a878a29942675a288fa1cc8206083874e28e8202))) (q (q (ReplayFast.packedGroup 6 0x2e79e4a26191224529142442825a23f86b61698e72599875f1238571187c67a1878b9219a9d5e44a912215f9a1503ec26a21c80f90e2c16a45242ff249916643590d284840fb0ad89260be9dfe03e82920108c5509acda22499d3a2c541bf0ab802a06f837221c826a4338c56458426b21c826a3648c1241d90724488bc20e2426b21c90d643494424598bc234341bf0dc82ae06f90ce4328ff645841bf32182ae3308cb20c48d920ad892626d802a261887235e826a7039dfe09182722c58c3a3e282fe574911a06e91567da8fea3809be6268832a3de8aa645281562e78a4e2d841bb0ad89b606e81be1d780452c5c2b670382722499dfe09a867a19a834a6e780aa2c581b640590120114b172c581c5330cce644c4b6330e89262d88dd1321c02a0ab90d64348ff6321438b304937651e944e1638d7a0e24b172498b151b7caba33b44ef6af992a0fe998d0abc02a37e836e368887219e82ae13b86de2fa828a473825a3aa91a91b7cc3a4818da221c867a76791aa48086b63c886de0a291ce0968ea91b7d1c230e9d9e0b3920640c903a47a8da23308e323238e8e05a841a2ac89521b7833e08097ad13bc67a0db8d8647a861246a91de40c91ea470866a10683c285a95be65642af0db91ea21c867a13b82ce3ea828a473825a3c89be2470842217b82ad13bc9864778f162e78bea13b91cd3c5d03240e8da219e9cea25b89763c8864205d81723c0dd622f34eab17ba15e0e89861399c6123044dfb00a867a361836e3c891ea4868caa1848d7a4708e6237e8fe9398cd367da8b1e425920937ec61232aa105364c62618493f9361c36e4874d6f448912a7c49131343d4de51f89b6249867a19a94b21249dba7cb896a12ba07e65c93d12f0c2b626d89267e58bc20c69ed115cccba15c4ce742390923fd461f1878612449475f1d780b132ec8fa6e5a02d32dc3724464c870dc916531cc3724584c570ad89267038f0275b4bc30ad892630e82fe700a0ca6ce886e08d8bc130fdf1251e4c1335e89862ef8fe27a54b170819dfd221dec622147eb0dc915d14bc5ee6fc402b1fa8b1600a87960af866235b852d1fac02a1e58b1600a87ea304868635c943a535954a52a82b638c841a4f28c460f09951304c02a2c587ea50e94d655294aa0ad8e321068d8e4f28c460f0996522bc8ae42d47eb2c582b600a867a0dc915e304943a535831252a8cd6261885e17d8e32106a05e58a82de3a88e564f283c211e847e655818e1fa90da54c4c1352a86065354b1700a8ad928ace6210a471302a814114bcc4a19895950aed70e69a9a5e69882ba60b402b00a852d0dfc35a41442b30ac84ad00ac02a19e837e4fb8d9630c8b5622e42b300982b2796402b0d6802a28990523f0402b36589268638c326fe9eea3f0802a0068a2a1c48b46425a1b928ac2b63658c3222e89265a28b564fb452f0dc8d9614b8c7219e8a2a198932d28ac52e261836e28a8b9e47391de47a84ef2c1825a13b4b07473857e4774a2b19e837e4fb8d962d58c8d14bc52e1b84a271ab8a2524acd963238aaa2ac8f9270e8b9914bc52e15ecd9630c82ce198857a66091a622bcb460a5452f22b8bea6bc82963658872323852e84248b346a858e47748af22b8c320db921a470903247791ea3f9831232a88ca23488b22fc8bd63219c124fb897670e833e5308a8522cd0323658c8e3e491aa70c858e12383d522bd65a339452f0e6801a00f838e0a1852d20edc3a783477b163857e4dd454768499761519a591d7c96a0cf44ef1248f8e39c8e6622b88aa343441f08787d10f1d2e24bd931e182867a199930e16383c2597a07e65e42af106987d0a9c1b620e42571c9900d06fc1ba06f8045002c00a15285da32d8cba0a982ae77682560f1841e1de400b0c486161249b1e71984ee3e3854a17682a60ab892a32d8cba28a83c6107832a01780090f3c13e53c836e483413f4b094d230f921204f885a0f39522121915a0578daa791831226390be55190ba32c94a618d875e54f9bce3aa82462bf9e6a78e94711d7d21204f9e46551885a5298cb20c494361d794721628492304475f04f921221694a60f39522121915a05785ea4f0859e1d7485b195a1aa351413f04f8c3e484885a22c9bce091954250d8f161218d1645648b330f921221688b27b0954122ccc3e484885a04f83124ba954504fcc3e484885a04f48775748c5904fc6560ad834a6c19c0a42f8c5a6c1954242f954650d953e04f863e81d9d261238c563fa485b367865e1f989763598b460a590ba730465b0af8c4a196a17e6eda06a21d885a1a7476726987662c89f6a3fa88b23fc475f06097cd156c29e71843cf4be8d7230f92c242f90ba19e94d20f38c522498b06550907e5298b1651c8d8637e92f23ff933e551875e1564b1717a899e2fa9e6a2c596f92c1cc3e0f392fa35c94d24b090be42e92725298b0655191d218d933e3168cc66f384aa4568246345c9920c48fde8174b07529892653490be42e8fe6) (ReplayFast.packedGroup 6 0x19e85ee67193d62d882f224c898e0478d8e6849c42311a15e1868b566d94b637f0821264184365f347970f582b638c82b600a93d21709ca65468a926758b562de8b6642599de674953a1f8881a606952e080a0fa2ba8aed13cc37245982b638ca1420dc911a44c841a404802a19e912a16584f267185f63638b622ff81825e844f300a837244a8596404901619e9d82757879617b84f20bf91592e9cd0225e4b9b00d8bf92d8cd8e19e815a0e290122ff438b05683892cec1822658ee11e5d1221e591292cada763609ede10694d91e7c9022a486b6206879d263c3022468c0e7bb9a71203c9966da454b0f085491e5d1321e59161111c99272e400b19e932e00a800a3088d7e0e7d1c239091e9002c00a850921d002d21e47a91de00a919a40c867a470841a0028d72360921a1118bfe481816a0e7444747a903a40c802a19e85ee47382fe7c683cd0e7d1c24778c4646a83c2654918e5e4400b47a91c21068312477860600a8c26466902e40d903206e867a1a28eb23ad8eba39e8e963808e4a39a8f5e81785da002921a12391ce3638bfe481816a7d4844a11182462bc839e520880e73e8c75002c02a16b860a30984926c6800a71946d3261898e54840ff03f86d12c3c9022ea88852b6cb0e1f248b3261825a324489336588b1189ccb2224417305c86252b2cda23ce4a6719e8a652a9c4066f54a8b1218f310dfc37e4104a6f1418d511ccc79a1cc48832618881272c13e4a649ab2468aa506ecc5206e49372cf8b362d18296281492f3628b362cf9af20a59bbd241ca522a2449f101849d23ecc362ce48b34009a190cec9ae0ce489318d89c920ccda220c484f0e4a169205ca4245347f71198ac91fccda27a346fb24186f91e5c60624b476762b83265fa475f6e6851a224472f1f8847221346e70ad9ca900ac37206e802a45746272149b5d0accd8e189402b06e87961b9802a06e82b254f46e706e8ad9189cc4a7108cbe7d39d6a2f69c122e685ed178c9361fd457b7bd8b6e58b42ff3639d690acd0c643082b678b426f1aa86ae476423f69b99c6119982d06ec35a00a867a17881ba0df933e2c5823e19c82b24c38c3a0af9c026c8857609b8c4e7fc42b30d692f60df8b164c0823e4d4931e32c831215f8a6e4b8423f41589262e941bb249837226d82b61d788620ac823e4049016446862644c831232c82fe44a8c3a7009b2223ea18609d826e02c86f231c81ba011899235e91560c79f6a0cf8fea0638ee60519be61d987f231b914a2058af22ca42ff32c831218983722c5912240590122728d7a7888c7108fc2b23498b160ad89b619e9be27c886e208f866a76e9f2e0d289520c2897606b872e0119072420908e419905a32c8a6d0accb1621889b624983720bf9166404901630c857a48e8b6222c8b462cf82b10bfcb160ad89b6249867a6f89f221b8823e1b989aa7ba82fe22c9072432908e419905a0c48caa29b908122ccd9622c9cf526ad0d219a90d6739475f45690be42e8cc5178c36e00a920e40e903226a836e470867a4cb8c124878626245886226d8f223298d7a3988fea7238c3e4778c3a0b391ea0c4875e1784c3f0db867a4cb91c2304921e35e8ca61898f223988ffa3b0853614b8689304c91640c903a2e9cba622ccd9630c88b22fd8bd2704923926ae18648646e72c5892612c9c1e741811e275810626a86e52fbc9923524bbb69f990a1359a1516ac5aa5134b6330c8d9648e8a3a22c9fcd2c5c9262fd827a84aa19a0bc9d861fa48b32458bee2ac8c8914bc52e22c4aa709d82ed293df1247349a330f94d921acb5e6b247eb5c68c950f1c84a0f146cf1b3889d1decb228689f691b8cf8a5748fcd190d42a52883c24ed461f201829514bc59216f93810f5d4de10694410f1caba83842ff2458be6743426b30e9ba506fdbf674640fb1ad9ab900ac0fa1e580fa00a947606f94d61848c125528cb20c4825a19e83722b6915e09a8d7250e82fe5499dae3a5a0c10bfc2b6869852d09ac0fa0dc82fe457402b03e879603e87ea06f80fa00a867a0f19f9209a94d61848cb20b389a61a190ae03e8ada5358312261885e38c9b4e1068ea63828f421d883d609183260bc82125e843d70ca9f52055864254943c703e87ea03e879603e82ff06f94d632c861250ea1127da8d3654c8b1e425426b03e802a19e90c643083722b6879645782b66f8866a79441bf03e802a55340fb0bf826a06f80fa00a835a18783d63688dd22e78c3a3d2867a4b882be0f1848e7e2461f4c0931e399934d0f5d2e219e93024c7930e08f831232c84920f5a0010f1c9864c0933209685a623f8e710bfc1be0bf8c3a12f835a0f144bf36888690f1c67a03e81be0bf82be30e826a249898612f92327009ca635e82464cc88fe2218b9e5588dd10bfc35a03e81be13e89260f142af25b8bb909ac35a00a80fa4d441bf1b880fb00a82ae06f837203e423f1de9382169944d03ec0fa0bf826a36882b624989b621c861e08f8c3a3748f4a)) (q (ReplayFast.packedGroup 3 0x2d8431b1b4802a190831a4da943250d879e507431b10694860f0938d035cd8e3118cbe0ad89b62f6831a2f380d608489520bc85522a6431b363965a5e4831a0bc89321449c422d48aed0c6c2b66f882060cf975a0c684564199c9d2f6cd8e3118cbe0c9816a10d843e2f6851214698c673a86412f6cd8e761a0626264b6300aa0d200282b66f88d8e32f8b625e882120bc851a73a9b892d8cd8e31199520c9816a61e8642154c51a1544b2b85081ba00a800a0ad8e32834867a17d99c62ca965626d8b7e2da9a6a10f843a5f399062f38aea021895225c89761f28f2d263e0d2) (ReplayFast.packedGroup 2 0x35f9fa671f8eea2c7909653341bb0c7834d035c00a13c879606e802a00282b638ca1422638b322ca8d8e2268c460358fb6154831a1b44a9b50a841a532431b00aa0d2729831a65d46d365597a605a8641154cfb63638bce3cf857a2cb40d72ca802a002a14206e82b638c898e83480d6))))) (ReplayFast.packedGroup 0 0xc6cd7e6ee8c22))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,17059771871784),(2,20418148888),(10,31490589),(20,4758338403678032390),(25,13763259732612),(31,8354667478227141),(36,55390856),(44,4439367835569164935),(53,10943325288984),(54,4758335926552497156),(56,50403977),(57,9295900658642953),(58,13213634720287),(59,31058633358),(61,17551302691985),(62,4618595091820616265),(63,8178539054834309),(64,13833189533829),(66,11442150190387240),(67,7047339142091396),(70,26883465353),(71,24474904213),(77,9024614859626125),(79,55673428),(80,14179201261190),(83,104107),(84,24753123380773),(92,16247378223755),(95,4294723842258310276),(96,53551245),(98,53576333),(101,58554549),(106,34279889609),(108,34279889606),(110,13078080593035),(111,14539958844189758),(114,27690344591),(115,211743),(119,4830534738981950468),(133,17626474054327),(137,3699591022661129),(138,6766002680963725),(139,17058161259048),(140,12390349482628),(143,8386822673035311),(144,31998188233),(148,2959574490904021017),(149,970258356408856613380),(151,17488635068545),(152,14315832778760),(153,4439367833957769871),(154,17625662189237),(155,62490254),(162,28501422229),(165,105667),(167,66975412),(169,14252498304657),(171,4566490140439318673),(172,4602587929393589922),(174,2180469704662984978456),(177,605618033333971494940757),(180,6838365632402564),(182,8738942885065256),(183,591164467545044962530333),(186,185157),(187,14872049166469),(188,40183944),(191,8989429549594786),(193,27686674061),(198,1469132718382836641839),(205,10066995192540174),(206,2309813579994122501775),(207,21381065870),(208,34007775796),(209,25543128206),(210,25543126158),(211,13078081645710),(217,37782047),(223,42810433),(226,27418180109),(231,5356837727123992),(233,38609037),(234,47270541),(235,59861157),(236,59853444),(237,30648912516),(238,1144975072032787807147140),(239,5393536753142916),(241,17139791925896),(242,4602519764505021090),(243,28494047261),(244,2165429059816541711),(245,66649131),(246,8354875116201114),(247,47795846),(248,60386471),(249,60378758),(250,52260007),(251,30917873286),(263,8317625650452617),(264,87690),(265,61429415),(266,61429386),(267,22183746186),(268,62215818),(273,6849983639420955165),(279,34291942078),(293,204577),(294,10877012556313),(295,2003299475244469769),(296,23443683947540),(297,8989428475326102),(298,50691630),(299,24474904210),(300,32528492723),(301,16654588274322),(302,32527967890),(303,17419512408729),(314,16791486146613),(315,4186671745179099177),(317,1182847685825552740381),(318,58550849),(322,32930351748),(323,64317077),(324,49629845),(325,64322213),(331,24467505721),(337,6697973892804663),(338,5586648824694726185),(339,16792828323893),(342,17626462252724),(344,8703138018418239),(345,25549431974),(346,13414058129674296),(348,4439367835577050262),(350,34291964578),(362,6415933965102105),(371,8386822111254031),(374,21586252686378),(375,17345813475957),(376,11759150041675278),(380,9024753373904034),(390,24474838568),(391,14320815146638),(392,7472301440264725),(393,4512334934207002),(398,24199113355),(400,27428165671),(401,25817594943),(406,17626462252697),(413,2310249382205471252),(415,4618383992321278011),(416,31865277069),(420,2310249035110557708),(430,11406618723912196),(431,22280832846357),(432,10456782878741),(433,31998188174),(434,4512342854098458),(435,8599858837792901),(437,33480354509),(438,10878116182552),(439,17140195103428),(440,2300626340513438048906),(441,28635905689),(442,15696547383940),(443,27418237575),(446,4512205958834713),(447,31998186697),(450,34279889550),(451,14321472313991),(452,14179201261193),(458,17557481424577),(459,3912760448536079),(460,22279759104525),(461,8883532838831769),(462,9023990740877365),(464,3283978456552198685),(468,15970888681608),(471,14664815966901),(473,8175713487212573),(477,31595798214),(478,1182883747260702948399),(480,4185966545633038886),(481,6626083493401125),(487,1117688337233120350749),(488,4511953607518947994),(490,4511953607518925965),(500,16245767637132),(502,66427587),(503,29175148198),(505,17549412349081),(506,4494257380991797897),(507,22967089928777),(508,34022455477),(509,12885122160547343),(510,25819951767),(511,17626474057406),(512,16383207118022),(513,14321487285390),(514,16383207117966),(515,16796194531993),(516,16383071587470),(517,8742592413006516),(520,923799119578130554884),(524,8918790501401762),(526,2365785690349556040866),(528,16383071298190),(531,25549164191),(534,34007772831),(538,17624313430096),(541,4493409240769707673),(543,11970670340647492),(544,23376048437785),(545,1182883855358457063956),(547,7469542597233176),(548,8989158038151330),(549,27968486544),(550,34013014681),(551,16796599290004),(552,17418832677012),(553,5588619080542999071),(555,34291943102),(556,2310108438557911581),(557,17142070472345),(558,17625670865049),(559,7588219999861902358),(561,17209454072986),(568,20438859293),(569,9024618758498456),(571,33336651792),(574,4494291464779302050),(577,32930876057),(586,4602449322206653090),(587,17557489052322),(588,64828040),(589,17556010027170),(591,19335493657),(592,10946567281289),(600,19596479599124),(607,23380213668425),(610,16808968735),(616,4545970424536657437),(618,28642194053),(622,27686410886),(623,24199113351),(624,25168269057070),(625,8917891906114700),(626,28476211228),(648,7191366692014605),(649,66946718),(650,31466804901),(652,17625670343397),(653,25919241757),(654,34290919625),(659,1662949667542235101720),(665,17066897736249),(666,19342572057),(667,47008405),(668,4620286970984427562),(674,34291949201),(678,53516331),(680,22349963628584),(681,12673878489058825),(683,10915890115400217),(687,17139791923348),(690,34022477493),(692,51734693),(693,62215847),(694,1144938034923066876855458),(695,6838846670838916),(697,128683),(698,101029),(699,16240656586808),(705,6415945644143128),(707,2310320030668073492),(709,33476143769),(715,17626205091995),(716,34279866001),(718,8811377792983181),(720,2995182450250107400),(732,34425131207),(737,8738239961918492),(738,17488635882218),(740,9024334879352473),(742,42803341),(745,2374973067671561140890),(748,26881104521),(749,8316591373621310),(750,4402210521105330229),(752,2300445528026483864209),(753,13284240077358),(754,8989434383271074),(755,10947105727117),(763,2310249035521090589),(767,4620675446902712994),(770,80936),(773,1211254603625369786501300),(774,16383207119558),(784,6697630563904658),(785,17626477980839),(787,8140671262207122),(790,8774265772523161),(793,41492520),(798,13237654550507049),(799,30783137413),(800,17419503764151),(803,34425137384),(807,16862759955090),(808,17479191256616),(811,4620072841106751535),(813,19344415773),(814,8670640303853206),(822,34426678955),(823,26130613856364),(824,605618033333973108701272),(826,34132753960),(831,62212749),(836,17626207213756),(837,2253985305519728657),(840,8847524773337740),(843,13449243308649582),(844,3429186850468213398),(846,13449243307596862),(847,13449173917031486),(848,6697630562069650),(849,25549432991),(851,13081976536117),(853,2310320030674368574),(855,17626477227246),(856,17626477227198),(857,17626477223102),(858,17626476174526),(859,3284963628519537168),(868,33325631),(877,9024334606969481),(878,199463),(879,4185966820780986415),(880,47797927),(881,14181751398025),(882,16798203341490),(883,219983),(884,17625670315673),(885,32930613901),(886,203529),(887,207625),(889,201485),(890,151309),(892,60378767),(893,28506688165),(896,213789),(898,219933),(899,221981),(900,1895035234288684559),(901,2179928144054429436436),(902,219935),(903,8597241712372266),(904,17415074572453),(905,17625653529225),(906,66665535),(907,4492424285314956953),(908,44908182),(909,5316783586016496644),(911,1145808777914811966980),(912,4512342854098461),(913,16315023723140),(915,217901),(916,211759),(917,217903),(919,4263157299426316),(923,17474107488793),(925,8812479994763946),(926,211767),(928,215863),(930,8989152120498850),(932,17625656159897),(934,11091820987079742),(939,208751),(943,164653),(944,222017),(945,6767926818665001),(947,201541),(948,2237627807292230148),(950,207685),(951,208709),(955,13215379550751),(956,4263160526944794),(957,41756302),(958,14044983474701),(959,217935),(960,1792258112625822733444),(962,51192462),(964,208721),(966,41496622),(967,23376050819604),(969,219989),(973,2365749729787613116578),(976,7732475925962986522),(977,7083676930625537058),(978,34022485193),(979,208745),(980,22279762250253),(981,7011619336587609122),(982,199535),(983,215929),(984,201581),(987,185145),(989,121515),(991,24201998485),(993,16383070511758),(998,51205777),(999,34139094079),(1002,17419501661877),(1003,1163753641890675139354761),(1004,17488621142649),(1005,34291948220),(1007,51192384),(1008,8989152118129817),(1010,605618015212231006646325),(1021,4492423457056567953),(1024,62496963),(1027,970258039749507813892),(1031,53549703),(1032,970258039749513322505),(1033,9024610562558596),(1042,970257934196391547396),(1051,8315766739900466),(1055,17419498516121),(1057,17488083485224),(1058,122539),(1061,31998164625),(1062,12515413874215),(1064,3391923839000918540),(1066,33461973640),(1067,17488066937390),(1069,34291965118),(1080,6626363337367079),(1081,19347561485),(1082,27418194957),(1084,4620286975553892365),(1099,64317605),(1108,8950868644215309),(1114,17488603808284),(1117,9020141366991373),(1119,1755508979623326932521),(1120,9023442328819840),(1121,4619861734061047849),(1123,87693),(1124,22279223282185),(1125,8316453930473492),(1126,12527377613369),(1127,8319480007563368),(1128,3897948924718953110),(1131,17419498516127),(1132,16243074091148),(1137,9020141370146853),(1138,8738247343893017),(1141,3699788614818142854),(1144,4566418327640814225),(1147,17144227410085),(1148,4566418878875921058),(1161,4566418602521619106),(1163,8985372407709337),(1164,50412688),(1178,33470901913),(1179,11056284545343005),(1184,2365748992358908262562),(1185,24200636433),(1198,3681984076846471689),(1201,12527383637021),(1206,17276559788172),(1207,4512334934203930),(1209,8776879538801800),(1211,31588968082),(1215,11770662554756),(1222,17617463869452),(1225,61164173),(1227,50412696),(1233,21381067406),(1238,19364384388),(1243,8945710237765671),(1252,21221620241),(1269,47212587),(1275,34291184366),(1276,51199128),(1285,21223454745),(1300,21244179485),(1302,10915477798539807),(1303,27691655311),(1306,21244223109),(1312,9024756740369077),(1315,51148331),(1319,6697630563909266),(1325,64309909),(1328,47795855),(1342,25951234064),(1369,17557489019545),(1372,16247776430220),(1383,87695),(1384,87717),(1385,44898953),(1391,49895071),(1399,61165221),(1407,33873524752),(1414,25953654431),(1419,66953411),(1430,66946705),(1434,17626459618958),(1435,66422413),(1436,51199120),(1439,51217054),(1441,7331291516180560),(1449,8811378326975639),(1458,32527967893),(1460,4401786243832358924),(1462,62215821),(1467,8174203805159465),(1473,61429391),(1478,31326309001),(1487,61165199),(1489,9023997994922553),(1490,203589),(1491,17625670871193),(1492,59853453),(1493,2365478844541708590153),(1497,14038120544793),(1498,47273637),(1500,29715954356),(1511,4186038427002631731),(1544,9018486460541481),(1546,24199110708),(1548,8635318493604005),(1549,33860679705),(1558,47737899),(1563,9020137338622476),(1569,39866385),(1572,65073195),(1581,9024411118173854),(1597,39919656),(1598,8315765919869461),(1603,4620286970179121188),(1606,4277589541349825160),(1614,21380013195),(1632,17626474049183),(1645,62212740),(1646,17556680594597),(1667,4618382748630674991),(1676,8316454993686055),(1680,8316593791113278),(1681,53577357),(1684,8317830718051853),(1694,3537512990064802872),(1696,13288259746872),(1699,62740135),(1725,17618139442847),(1727,4185192337487710217),(1729,49901219),(1730,8811378329066123),(1731,31320526479),(1732,13414058129649177),(1734,5588725115503012374),(1736,33468265096),(1738,14321479131273),(1740,16247378778820),(1741,26130613836347),(1742,27019522705),(1743,65885834),(1744,16792832002101),(1745,13238136257932841),(1746,62215823),(1748,64309901),(1750,923708835992394799626),(1752,4511425704497862283),(1753,4185192348229069353),(1754,16797136153241),(1755,47270532),(1756,47270549),(1757,37558916),(1758,27432946341),(1759,44912293),(1760,10386271933336068),(1761,4511425704483954829),(1763,61689481),(1764,34141465646),(1766,28642218644),(1767,25543126155),(1768,17625670871253),(1770,17626476948149),(1771,13378874565257308),(1772,17556950844057),(1774,26336756530232),(1775,4566420599288202402),(1776,29039080084),(1779,33461973652),(1782,215893),(1783,9293627406424585),(1784,21380014731),(1785,213885),(1786,13449243309403679),(1788,17626208770748),(1789,211839),(1790,34425138377),(1791,34291936927),(1792,33468265108),(1793,19661703626254),(1794,25952075418),(1795,33460399252),(1800,4494221511301360290),(1801,17418833472196),(1803,28367202948),(1805,14042972367501),(1807,9024755789545110),(1808,17626478013678),(1809,8777913827689634),(1810,34022468244),(1811,27425315460),(1812,1995749956452733498006),(1813,61171877),(1814,13378874294433309),(1815,17625670332599),(1818,6849983639571445845),(1819,6849983639571442205),(1820,8601642183781028),(1824,8989020060222626),(1825,7444104398663094806),(1827,213819),(1828,161591),(1832,31320001161),(1833,27017948305),(1834,28635902614),(1835,28636426900),(1841,1182847685960440756761),(1842,26199317576760),(1844,31998186126),(1845,4456393353426447503),(1847,4258024136435341862),(1850,17626208790733),(1851,23380884744733),(1852,164663),(1855,19364385929),(1856,1894190602793263113),(1858,15970888665736),(1860,17419503761570),(1862,13449243309435966),(1863,9023586226510537),(1864,6777925768231022121),(1866,17626208522421),(1867,17556949271230),(1868,17625667186871),(1872,17625666899609),(1874,7613657560721553),(1875,27431608461),(1876,8918925657080994),(1877,4618595092905644617),(1880,6836922120737924),(1881,6838846670840452),(1884,4477021444127257),(1885,34107842088),(1886,161567),(1889,64828052),(1890,8989434124272802),(1891,5588619561984085017),(1892,13378874286306869),(1896,50409616),(1897,7613588840718468),(1900,119979),(1901,17625667169945),(1902,25543128217),(1904,2292234983696791069),(1905,20036262538),(1906,17414669832848),(1907,16245767606917),(1908,14175577119369),(1909,9024341595752584),(1913,8847524772546700),(1915,27836125838),(1916,15695473642125),(1917,13449173369910831),(1919,29032788616),(1920,6803734510764074),(1921,28507736741),(1922,13449243309407287),(1923,17626477228782),(1925,6777926045398510136),(1927,2032968233056112547972),(1930,8318658068952716),(1931,3843903804640930961),(1932,29039080072),(1933,8706511870202504),(1935,19364911748),(1936,4472477235046943),(1937,34291942047),(1938,16864779538629),(1941,3970500136124356741),(1943,44912271),(1945,10315903189158404),(1948,17626462240398),(1950,33484804801),(1951,10281059184822788),(1952,19339426329),(1954,61429389),(1956,13449243307570735),(1957,2310320026237037085),(1959,8954167179932176),(1961,33473004215),(1962,26881365641),(1963,34011454148),(1964,17626203257013),(1965,2289908344344033814),(1966,17419635884732),(1967,17555203658922),(1972,14246312750225),(1974,4620283948412502069),(1975,17350644531758),(1977,62740109),(1980,3429010225277723695),(1982,13378874296015389),(1983,2365677496891132186821),(1985,8390123629647982),(1987,6624851245939220),(1988,4512334934207005),(1990,4263158111562269),(1991,17061789055513),(1992,14657823253125),(1994,17488603836956),(1995,49888915),(1997,17626203261628),(1999,25952075406),(2000,31328406153),(2001,9024338912186565),(2002,4620674419198098594),(2004,19526673773588),(2005,31058927306),(2006,17556679805061),(2007,14592727393421),(2008,62220453),(2009,34022468292),(2010,6886012574018337839),(2011,6056748940984852495),(2012,5857215541300956164),(2013,62738063),(2015,16039071025805),(2016,3842321375841801),(2017,62740111),(2019,10351839440555526),(2022,2328765360748400822420),(2023,20218434833935),(2024,12674015933009960),(2025,26267917517371),(2027,10351222039006729),(2028,17475970563631),(2029,62745767),(2030,62738054),(2031,62738057),(2032,47270537),(2033,59853449),(2034,61164169),(2039,26213949583),(2040,17059777673768),(2041,61165190),(2042,61165193),(2043,47795849),(2044,60378761),(2045,13763931607686),(2046,17059777673774),(2047,17472093979182),(2049,4620463861109451413),(2050,9020141366991397),(2052,9023442328832128),(2053,9020142450180149),(2056,55390868),(2057,33347719880),(2061,4258096022131628091),(2062,34426678943),(2063,13766347526788),(2064,16383071522319),(2066,8671741968487078),(2067,16267907642),(2071,11056491107474970),(2073,14588969297037),(2074,17626474052791),(2076,2165429058339360262),(2077,29175148210),(2078,23381431069204),(2079,15284770008231),(2080,10877042236038),(2081,31856872085),(2082,30648912533),(2083,4620602260527876796),(2087,6415941481293865),(2089,17626477223095),(2090,137993),(2091,3753903964982386765),(2092,29031213079),(2093,4566279105339288226),(2095,11267811418864681),(2097,2310320030256750106),(2102,17136699139222),(2103,30644974228),(2105,39879199),(2107,19339427357),(2108,11497396838026),(2110,16245362598540),(2111,13218598912057),(2112,17626474068670),(2114,17556947960994),(2115,3753620981390799401),(2117,6626091412509193),(2121,33730407566),(2123,25543128079),(2125,11056636599492125),(2128,66940575),(2130,17625670307471),(2131,20217633197577),(2132,14327268701671464),(2133,37558921),(2134,16797136160921),(2135,17626192504997),(2139,59853461),(2140,9024756198239399),(2141,3392558813812118054),(2144,34291942077),(2145,17419503764642),(2149,17625670346393),(2151,8318658068973723),(2155,9020136803545621),(2156,25271799833)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25793,get4 s25793 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25793 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13cc35606fc1860db892603a81be404901643e8c3e2f641bf0db818603a802a49a81be111d44e30a83735158e424f641bf056899206f813e09685527a58fc63f688aa6fd8e0a746832a180830a76e81ce4c341bf05689aa26581be17e861624982b62ce9bce5e097ce04784c65ef436f00a836e4579122458835a0dc8652446437306180ea0db9122457802a4588bae13c8fda3c99cee04f891a405901243e8c3e0cd436f00a836e5528c220dc439f0d5934d0dcd4da390943d0dbc1860d5802a0db947630894560c4a0c64f6436f264815a03a802a0cd836e04f8bbe09686922c394d50dbc15a246873672b82460db934a4308c3d0dbc35a2eb86021a49b0630f931d0cdc0ea00a860a0d684a61e593e9073c64a4bd41bf2468ad260ca159061d0de0d580ea46281be06181ce48541bf06f8371073d1ae0dc418700a8c220e740eb00a800a47d946203a94ea11181864ca830e29394fe0db94f20969f5237f8e060739bf66f68f1e53981066c894920aa864e30a833634e818e2c7884253b819e503436f00294ea29394fe249850e5409f662f9836e5249b2230e87e90dbc00a0db4187002946253a850e540816a429909e31393a20e8898e24982b66f89f22388818617b9781143c16a3298af67be8fd6393800a4e883a2113444703a818200294ea05a9462111850e53c8c5631b94fd143c44600291f603a891a388818200294ea05a946217b97825f384c613784e25ef976e14385d9111c0ea060800a53a816a54085fe2bd97fa0d3cb6a5fb40eb002946247d802a0d384464ca830e1b880ea53f8bc252e862647894912f0c00a03a94fe42785ee74446e348c84470d3800a51890a642791f600a86e21118c4a53f898f2f0898d111c00a51894f2096913a0568446002946253c913a0568c5636894fd315c25a261800a73b8f2a383832a0c494b9111c5ee5fe844662e46e300291f60ad89b6518802a3159be231386e22634c4f0028c4d315c00a47d89aa246834e0ad913a2ce815a3158c6f36885ee5fe4c57002802a313d4fe312cc2200294ba390940d0d3c00a51891f600a9502264834e4ca8c4a53c825a7a585522c388fe3f1923253f94e66fd81066fa9b225244c4b002834e4ca85fe51891f626a8c4e29394fe1b583b631289aa1b583b626594624e883a257e990616094920af86e22da8171313d2320d3c02a002950232994620d394f27a5855222a88fe3f194e66fd8d2e2c7824253b8b22503434f00291f60ad90a64279e2e00291f626a891a0ad85fe518802a44e815a0d38db21b583b62ce8c425e04b3b26d8b3a78fa1250d3c00a44e815a26a891a0ad89b617f950251897fa2ce9e3e25d834e180835a53f86d60ed8c4b64f8c430e893a1176c00a06097f6056816a44d45c364d97f210d99fd00ac02a0029506123c4862ca44470e99f5d00ad47e002935248795060ad94de00a9bce123811e52c84460f58e321248da6670402b00295064d494de553802a04f825a1708676216955100ad54e487800a541935243490d62468c3e52c858a53784920ad83d638c944218b85da3a78e826c6802a04799a930fc2b67144c3752d993d304c69a5fb4c0f0d58bd92fec3564574bef0d591292f6cd6e4594ba73108c4e0f94b631a59a752cac3564594a4f0cb8eed268c5ba47246f70b586f5263c36e52448b30b5982921dc656351479718f864a521458716c85864e0477b628811e68946f704f828a09398b91bcc6f21bd82a653b46d318f8779185d30e7c4931d182d54e53594767c494a9170d4de51f94b27c6954d154cbbe13cc9926eb448f1959b0626d887506fc00a47d921e47a921a473918a470863e06f82ce195835a04f9216245a0da1238bee2e78dae71741bf7a59d9222a81be3f144a72649f124c793fa1929e0a3fa9be66eb8b9e2eb94d66f390aa0478dae36d8739111d35255494de51f94b243490d6510849218b8bee2e78bae5539bce42a8c5a04786963239ca21ce437348791de29391e90dbdf1252e435b2eb899235540d716288b1002c36e0d6800900ac91a82c400b035802a0028c2235f82b34bd8e424c7400b0d684460dc80d64d480d600a92e2170800a4c792f632f90564148d8e8298b3e2cda0b6336841a2d58a71002c0d64c0802a0359056414800a0af867a0ac931e129933e0c48ef24cd44470d68372035935200a80d64c3859632f89b219e92f618586664c7965e696841a672814e42284220528ba6359437311183720d680d600a934e4bd931e360860a13ca0be4b844f332a802a360800a0af80d63ad9be671b9caa4cf43730d68446035934e035930e4bd80d60dc90fa4b8800a035802a3098d8216586161a28eba3d79e164cf827a2468eb239e83c26d185564cc829a75244470d680d64bd934e4c0931e00a8d8216b84461829cc90c6c9a252b40d700a80d635f84f2364831a4fe9fa63fe8ec282f93690c6c02a3088d7e390831a170938d13cccb600a8c2235f8e420dc91310c7c29606d8f09) (ReplayFast.packedGroup 6 0x6b9993e11095a65fe41236ba9ae603e877e5ce856a0489a0610f97fa4c99ada2838aea12982e9048d73a6b98ac203e877e6df99a21699ada28384060ba85865fe804e567984e076812205b45a703e93262ba8b7a1f445871ec85866b2872e61345870229b7515adae664f843a68184424c642eb5ce82ea6ae45531009a75090c0aa26e82422ec414308180aa05082420448b7a773416f7e78dea05b4513855984d082c0aa082450f01381226f7a0aa05b42eb75591920ba9fa113cc21206044a71059a75126ca4a7f1433704881e20cd444707c878e6d6420b08281110f1c71a1ae43371c6878e2859b59049c1260488336681439f2919df10e2c40e69d4373524940e0f093a10dbcb0616485a90cddb4a613426b53a94f21ad94e503ec0fa4a292561069a060558335092dd566b6423353794b218b944103ed23608c929e4ad8a4e4b3824a30ea0e676d89262ae9a7649092ae169926609a80fa4b0435b481888e480434f2498c3a76d9c026c88aba3eb433f106940d0cdd27649592420f099a27ed94c23709aea6138466681432743780ce480423312182310c3d1c664f42c710d97f903edefe03e424b19186666a942334ad90ee06081625fe41cf1b2925506fcbaa15a418f0c386d9059cc2232982c5055c2ce38c4137261a07a3ca9bda3838fd20ca893a71a402b00a82d60c680ca33581565a7969a06f8166073828a18e89be3df887226690760639c36020877e475902608c823664f9a3e04d87c21ea9aba33c806e38f9aed04ddae604da009073c166055831a00a98ba073821286b41cf62e83265fe416705981bf05580ca0c6802a0b5824a62e863a063808206f8281063d7fa063a08664f84360cf41bf4098236805418f6b98d121108c35055c0ca055947e002946236994763088371059c8b200a4157032831a00a81560028daa36894fe16e93a20e89b726414157002802a0c680ca0928156073818e36994f20598cfa7d8854d059c1d609281be05941cf712818f073818e1a5989662985b233a41cf07394fd06fc21286c41674288336465816605a8ad27159fc26df98aa62b96d661c872246480a21019f71055c02a0c680ca05582d618e9dc67688da61a5836a0c3915e06f85ba10ca0860acd7ce641843667141bf00a82d618e9dc60c69f2e0a0808e10891b1055c2d67688da6092989616e9f1d043d7ce641844269a40cb0c6802a05581be0d386f612182d6448815a5fe818203282b26e640cb44882d651b80ca5ce807204381790d3c1be07fc00a51841bf07f848600a82d60c6815609298ba18e828a77197fa056838a45981be1b5a08a64f844210d9ae60cfc43268141ff00a831a055800a4e885b269d415707f8156002848651841ff00a815622c418f62588761614157063848605541cf16e9895063c15636b81cd055c02a092831a0b5800a5408db2541899232986fa53c835a4cb815653a9c3605a8af60d3415718e9da200290a642789961b5a08a0db815602082327599d62180833e06381b607f940e53b83c67da8b225398fea3fc86f23808efe17883290dbc8522da91b205387d50d6c00a0d68c42618435b245800a2b48abe22794ea3759f0d0d4c16a5fb433761898b2110976d0c6c00a0c685fa0d094610c6c02a0b585ee0c685fa1a683360a2802a092835262885b216e92e246b93c90cdc5ee17e831a320802a0b5835221d931e4d293523088e423c6431b17b802a09282d60c6828a1a68586628431b00a85ee0b585fa1a688e6268860a1a6824a628877a144869a60886190c3c35212641cf07380290acc63a77141cf0da8e6e06fd83675c915d061c16a53a40eb0d085f9035dfc26db808e0bc402b00a848603a402b06f80ea00a818641f81cd00ac02a035915e44c8c220ac40d70d580d50acce4244641cf30380d706f818603a80d641f81be03a80d6369818600a836e18582b642a8bda2e48942389815a5f297da131978d035c1be03a802a0ac80d60e2818206f80ea00a81ce0d0944e515831218d92de12a97dd073c38a06080ea182802a0c3858a07340d703a80d606f802a0acc85a4d28c220ac40d700a8d6e00a844600a815a185818603a802a1828c22035830f308948639093e9035c2b6035858a04f891a26a8b3a073d7ce1a697d906fc18603a802a06f81ce0c38356458430f0c38ca60c68356452850e7be9c023f682463829f510c6cca60c383564579122452835a7be864e3bc8fda44a813e3829cae0919f51073c18603a802a073934e0e78319073c18603a833649a81be0e2818206181ce0dbc44600a41cf00a8ca60db93364c39efa3f19bf60739e090dbc0ea00a82b617e8e32129985a5e9433706f838a060818603a83360e7836e4c0439f0af86567cb8d410dbd34a4cd8bae2bd836e16d92e10cdc18600a8336111436f5f597ce20597d106fc18603a802a0db892606f91620e790ca4338c3e0c641bf06180ea0db802a06f84f249a850f448832e44a8c2a6fa8fee3a0911a2298c65)) (q (ReplayFast.packedGroup 6 0x6984ceb6719a6a10e9905332ccca5c9445b66399f21169ac5339dc7212c43f30fca17665d43f30fc83f684599050fcd6ea0fc970d310cc521eaa0712cec8a61a48b3a0fe8c4131cc8a607a851126ecc162e088361ec89ba1b688a61c88b064d893aa06691012f4cb0e22985ce2f44aa707e8511207c12631c881e54c953636094ed227c89e53948435c088425cc43cb0e383c9042cc161a486da30d8a621c881091eac7aa2a99a660fc992d332d92a0fd998d331d93610e99fd287c9ce0f941e35c996c607896cd1aec6ba66343d35bd972e5ca97225b3970e5c08a1e31a83d126ec0b626e449f3058692331849e1c8972d331df822e4cb925ba46db1b69ab1330dace67d843e5fa498f2ba875254386e332d9aae1c99721098c6e26ac86e226342570989aaa6ab97e266297221fa8255098c7523208cc26af826266397e6285804e4124cc332d93ad320c752189950e32d8c826af4cb71c6871e5ca4c934389975321cc76320c262101998d31dc71a31cd5165448d825394c6f4f39fe24f446f37e186f24524c573159cde31283fa1e49931315dace1e497e9313c1261c486f31bc8c4a07898420fe980d312d7820fe97e9095c04e0954c4307a910930dca0e2869931305c8aa6b34c0f1a488a636f8b3a1158a1a5c081e61c990212f6dabe64a84125c94bd307a91192f0d3ce4e88d7a4f44bbf5ba972e2e4c43a5c04b3b63698ca115980d2a9caa61ea4b0f1b59ac12c1cb0664b96ea10599052c1cb06102840e5ca4b0769984125c34ae36b499f611998412afd9ea648843a6a74aa710083fa6414a2b5fc97a6119975d26fcdf251a89ce0ec49ab0f883de273800e0ec49a35fc979611697a5189c7ea14f862666547971b89ac21e597ed263c78e5fb48176ac97e210f99ed14fc7ea14f84066b3879a5fa43cb30c9e0e3238b722a183c91e0c8161e0493b611975e110980d1ded9226a784425f746fb1be877a1109ade11c9845239cae635748b32b98d651cbc72e66546931a4999522ad92e10e99f5205c8160fe84065ba449f6b79ace64c99fa5cb9996286849d229c88e611489f5458d7a546488f603843a60748775c0973211996cd21ad40e7ff943d210c45a5bd481764b972a0fd99911fadaae5c8840666247af16e89b281a8d6a233a07d1ead992632840e65d47971e39ab11ded93611c980d1cbd79611098c91bed7f211c975d1bddac264a84425f946f35e581e260446e382b87921e297e1193d52e1939525173c5ce66699561199811173c6e2173845a61246e367f847260746db649843a67b46d767c843a64a46bb6b1847260f4693632843a6554653492925a0f0927d193cd7654a46474a7863b4b38d7e4b54117008801204546271e69795186cbd26e846174a792ce36092d1182d0ae50345ff4c99b6e0ec8bf232345e330e9bf9049c12644e458716194e903ec0fa4e845db43590a635f90c516ec8da2598d5d16ac04e03745a745a929d161d52e35e9529154df2a4b3453f5b1972e1e69721144de9e45744473239e0e30c8cca30540b3044811a24980b10e2d4427fe943d03ec0fa4f243835a4967621e95cd049d162360915d03ecd824f3409b7df9ab1017c05e2d4809a03e805e6b9838a6b680522d78aea1f4409b64f80fa0179ae60e29ada01484425fe405301484a65ce9fbe0e04053049993e7b99a0628380525ce9fbe6688aea6ae8b5e6b2871a3848511014c12664f80861df809a66884466b2805269d44477b99a061df87b26ae82261159b7661340530288a622a987263d98f6a3dc8dba3b38dde7eb9192014853e6ae98ba68f85062b4409b0318a7a7dd83e62ba984e0269aba75591920168ede37880de07988690e2c05e0e297fa6b9844664f8a3e45d8ae228a4447017838a0f1d7fa1109ae50e2dae64c9993e049dee68024123297973a1df87c26ae9d56285810b0429191017c5526b68122017849a5ce8cfe2ba97fa6ae9d560498a161118b6e6b2424329283b2077c01210c405f04880fa64f85526b68242668805e6139b4a68184365fe87b61f0838a6b29aba3b6871a3dc8151017d93e1549ada09099a20fe81226ba80fa1df9f9e38e8de63b3838a5fe812601781dd0e2ca1a1df87b61f09aca6ae806e0f142436ba85526b68a5e64f8a1a04880fa1df838a68184365fe87b61f09aca6ae806e1c686ba3b28eda3d68f721fd8a9e6138242461438b1549ada64f81226ba9b4a61396da05397fa1619ff22a088122db9aca1f8838a48f45876b680fa1df973a46181da143872675587ae6b245532d981210baca2e01b83f6028871e6e09f8d05bc09e07981a1048daea03e9ae6048816e681843e10e97fa64f80864c99b527f19ada2ba89ce28282ea7fc838315499a10badaba1a89ae66ba9ada6bb877e0e099a232b82ea02985110e0c21202b9d1e044416f6b9877e05b9fca7f19b7e2ba9ada2748a0a29499a26ae97066bb86a261380a611c85520bac3822978ac27e3a07238e8f623d18ba22be416f) (ReplayFast.packedGroup 6 0x72946a20f820a18988421c88836543411b050810a2de8b5e019834e12180520d688360a595a22ba815e0e3811a39d8c8e2dc8a5244b8bd62819c462a1435b01995a2050810a2de8b5e0198aea0d3848601488160468c8e29494b644b8bf62419fc6775a1b20d6411b144838a154815a268410b050869e01481420198aea1e587d2121810a19795a220593b60468b562d18d5a07284aa32492b606388ba1e587d23209fc62949746549411b4ed95a22e09fca2a68771042c066568834e01481420198aea1e587d24ad84864ed9766193811a2d58c8e042898e098ca527f1411b2e08a3e2ae9fca0ec808e0bc91be47f8d424374067050848601491b21cb80662d78b7a7c184ee1de88b20fc936e34a9256312815a4474067019814201491b205387d626587d2121811a09843f311b846a7c19f8624e411b2ce87a9019c142014806646c8486098811a1ea42634428c6662182b638c411b2ae8aaa1cb84860fc826204688b6190406705080521cb91b20d384860fd877a11588b233e8b560194457144838a154815a31b846e3128b567c143f705080521cb845646c434f014834e6fc815e2b98aea46c434f344814212180520fd8bea85791b21cb839624b834e2d78b7a7c184ee14f87790d3c0520508d120fd8bea85795721cb91b2121908a46c83963448be22f990022e08aaa2ae9d527928d1a1e589464ed83f2046834e19043f70fd95a20fd85fe2de8d122949fc68578aea0148d1252d8906161a1b218991a9161cd1252d890616145ff01483f62ba87963448a527f1a15e52d890656885874eda1b21dc91be10691e50fdc142121805246c872e0fd8b5e2de9f0613b877a22c853f34a846e4db92564548c4913bc72e56786fa12a445733e84a90fdc05246c83f642280521e58142121894a2e0910a490971a05697e607e96c50fdc05246c908a05080522e091b2053872e12183f61bf93b60fc942a1c486f90fde02676c42572538d21057c94e779414309595a234e853e11582560e580520508f9a336872e0fd86921854143271853e115825601485860508b562d1878231384ed050c456095853e0578586185800a04980521f48b827b785fe05087461ae870a20745ff48c85fe6608371161d62e0e583f784287a9057c53e115825601489c61618126185800a53a815e0fd87965e5971a312458758b8396842889213b8c561bc453f11580522f085862ba853e12245871158bc20958052122853e275814e16187d62658ada2758b822cedf420fc45871cb85a6161894a05a8b563124adb2d587a92a9c95278a445709595a21158d39275cb7a0878781252c94a2e0445701489d600289c6115826253a49d7271845609892b5271cb7a1ea494b1e5971a0fdccca737894a0fd99321e49781252d72e1e496c5115dbf225b89c5095c05246c838e1228aea83e8256115894a4da80fa4908ada0028b5e1e5939d252c05246c848a09584562baa0fa0e38d128578a522f7924224d800a2a9935d095c05212291b22baa0fa20581d60e3894a14f965a275a10a3308a160d48ada2d782567f18a523234adb224820e1734353495800a504940a2bd8351275e0fa7b786160028aa62d789d52a9c5ce08389d71e594e914fe0fa169858605a87965e58b7a087853d252c05246c838e344a15e2948bde2fa9fc60ec87722758cbe24d8d1a710894a7af9f59275c60a191841a201c00a52e477365599c60ff97011a4c00a0dc45ff5e596f607c998d115cbc242180a73448bea85740671ea9369014d18e01993260219b76029805e6689a066b6984e00284560148212121973a129935d014caea6ae93266b69ae6060842e1df80520898b825ce884a7aa40a701980866d48d126dd8aea4c980a608682121218c8e1d49ede03e8dbe32187e90f4e0ee4bd40a701981822ba842e1dc93260219b766d48d120ec89ce274848a17f80a679c8c661a784aa36f8c9231a84026249955042d98e69884026af40a70e2855214485ce36f8b5e2d29dee2018c927aa88ca23c8c6a0da83d20c083264f2406780480662d78b56029820208487822c38c0e4da40a70198b5e2d589d63058b0e04288a62ce84aa2af80a62a99e720cc92f5029c6920298c1630d8c412a9c0662d5810a2d78b0e2a98c71042c1821dfa15678f87822ef808a0424aa70198b5e2758b0e2d58c162e681827ae966e3cd83062ce84aa1a749d70198b561ea8d39127d2826fc899e2759f3625b8ad9019e01234d848606080662de88361278306173406734d84862e08aa62ae80662f49e3e51a90aa352c3f263d4aa734d84862a98bd20609e3e0c1808a51a9b32197a1012a9cd362c384863528aa631ca1562ef4d4b34d900212181822e69eba3cd83062f44d43033884134ed24200293a134dc48a0808d2f17386db495800a503449f0608b8221287b21b6849e019c0720194cfb4228cf9343cc9a247811933bdfbe0859fed098c7aa0fc8b7a5c6826233b4cfb56786f933cc21201ca03d33be10e))) (q (q (ReplayFast.packedGroup 6 0x30c894e25b8ace003855e0b89bfa1119baa2c69e1e7958521003c3ea0f89fee0f7a07e27392e600389167878b1910cc60a12186f20148b6605f846a097886a2f0812a370843276d8b06178811511ac05218284862d9817e11a842e170908511ac0522bf8b1218284861bc8b6e2d9826e05f839220c861e3d280ee76c96860ac868611a94e91bcc0522db826e05f839226a8aea1be835a82992da1bc46fb014817e6df8b661be886a04a8bc11bec05205f9f626df8b661fc842e04a90851bcca4a26a8b1a2b3a0a51b5c9e22c646bb2b8841221d46931a49935170cad604acae208f8416103887604a85c21a4d80e11998d9191c77e1f0846f11b86276ad983a11999ed116c45a5b1461f6ef8c8d05fc17e182cb52014453714d904117fd1f61689491174d4fe173c00a4b345ab0e98321161c23a12b453f6af97261c89aa9116d70210d96e9102cb1206243cb1aa86ae187417f0148f7605f41c300294ed05fc17e014849a0f28486102805205f81c233f8a4a0e38b6e0ec9f62400800e0048c8e2dc853e07188fa1dd8a86708440b2d98051044caba04443cb070817e014849a0f2840a2d98b6e2ba8bc221a87521fa845a32d889d102c05205f81c21fc9f610f2cb662db90020f241c3014817e070849a292838e2d98b6e1218cfe0ec8aea1d4842e02389a2116818615e80fa18587ea31d8765061c25e1918b120028185070c05205f8b6e4008a4a0e383b20038012161848a070840a1979f49102c17e01485861228b6e1268b662ba875205f805229283b200380120709af6023849a1a782f26e48842102832786c8325161c05205f8cfe2db849a14fc5ce078911914dc00a427446b539881a53b43f707a83f510bc60a7b7906615e435b7629c410b8ca4228c417f0b8848605f41f764b97ea10d99f505fc35a0148b6e10b817e5a1936a26881f6442417f01c936a1738bb2774812e05f442f0d680522db936a102c45a21081fa44243f707d975d0fcd21e0da92d50d6c0522d987a90d3d05a4219c8205042e30b8800a0d392410d4c202122434f0148b6634b878208184890b8cd2e0148b6612282061e093a1014c0520b89b7e026c09a15a42e30ae82e2026833f6819ae601484860cf85850b8c2ba02680520b89fbe69d973a017800a2d58b5e6b69aca105872674293990b8c2ba0269a060269ae6161932617f42bb026a011078c34e07841a32c18bc1026c05202681a201482ba02641a306883e50aec9e210941a30088421039c47644540a71059a69026c0a6014809a46c95de6b38aea0689fbe2d7972e6b0872603941a3026805246c8aea20580a667e95de6b39ade2e081a2121821e215820e5cb98461c88466501800a49441a3014809a46c89aa02999fa5778b826b78aea2059ace5fb848a04a82165cb8722068984602d8df226f89ce19583b269080121188d2a071883e50941a311981da439910e2129111029c05202691b20299fbe2ba95de33083f62058722039cb5e1e587d21d4950d029c0e6014809a46c84862ba95de330a0fa2058b82087885608383f61c880a60d4950e1e68a29029d1b2029835a0fc84164f2416f0bc846a69940e7026805246c80e604a83f6330848a26a821605b83e600383b26db8a527ac8c8e0d6841631b416f14d867a46c8aea205872228389ce29683b20eb808e13091960d683f20b885d23db8a9504adfc62739ff1039c09a46c95de014409b03999fa05b81d60848202086972e611809a014821a084972e080984602781d629e83e66b0901e1df8b566b3872620b8f0e5d28dda4649ab22ba99320158412037409b027812a6b09ade11987e20688dee3c48eae20a88261fd87161c7877e0269acd05bc49e0149fba039816e06080520cf8b822128cf226e972d05bc0525cf85aa2de98467fa9ac25cb81e610240e7014816e0398486060833e0ae8a7a12783e50cfc42e5d4802228742bb2e0884a33c848626e8b91039c0521898a7a37c86262d780527ef8a7a05b839212281d63c283e20f9800e02f901e1c3877e14f80e62ba9b525d49b6e2748b4a59a892a4cb86160b5800a0ae974653f40e722a8b921b5872620b8f0e376864e59a932e0b59db60398616104800a636833e52e464f09792e6227464376d9d420fb462705b85ff2e0821a122416f05b805216ac4867f9849f0039359102c22644e416f4c980522d59fea2ef8d3a4c980525cf888e2de86d629d8392331826e1f8840a636812a119816e37b8eae2708d267f9886a127901d102d3261028ce9161c43e5fe453f59b849d13bcd5e39d9c8111bc7222a8919111ad72a1d982e61a19171115d9f269497e50d6c35a5f343f75b1843e5c043f331a986e0d6c43e671434f0d397e6076983d0d3c1f2079975d089c00a43b420b0899ab9050c0fa7109085019c952867405301480666b997fa110993e10f95a2681411b02885a9042c3fe69a4067019869e05040670428b7a2d781420198aea1218052046865e56888163308c6612a85ce) (ReplayFast.packedGroup 6 0x9c818e11b8a6a47a446f0b883124b192de0ba427312185f502ad0aa6f3846e02a8272044446f22e8c8e1469d8511ac92624ca0060bc41670af893205982f1116c2b62509dc60bc444720d9f5637c442f159857613f9d85071c29607180b60d341bb56781ba10843eb56f99c90f3c00a4b543cb4ca800a48d435320192890d3db0673585750bade8247042e330e82ce195834a8368576140869a85242b31808d1612a41e746a91de45f91c1066c5f606681e66ec851a0ac8c3279e89261219da50acc01a0078fc1079c5f607982b2079868e2898e8a121904223890510accd9a197848674b8b460a58e8a5179e7109fcd966ea427b3b0a0bd085c21654042436c49c59085c00a4b4420b4228e3223d88e5072cb9e2ea81c906ac24609e867604f419b06692d206681e643290ce48b934e0d595fd066c19a4b3819a07990c6430922e4d2835623b419b079819a4a28486410904648b923608590ee49d9256064c6320c58192082a05d066c1e6090819a12181aa4c7419b12181e606a8199072c80e04f41ab367865e1f982b60d29c3e25d89323598b46371419b079821632a824226490fa4c3815a4bd841a49b862e3a78ea23458f5e6f68e4e091844a2bc8af64cd819a04f891a0bb875e769419b085930e2408baa21f86b2066933231e92e1066d2f64c390fa06a884a4ce81ca1f48c0a066918e1679819090ca361218241093d26e7249459090ccaa07982162fb8356446926e3a78e825169109085cd9e19641e7079917a07982164a2423f09f89121b3421707992ce09081e648d865e56f9256106823e0859275090c1e645e8486079893d085c69a80e41e71218242085877e0608d9e05a91ea063a03a19791c2079824e477421709090de09092060568d9e47a818e197a03a79c821647081e64778306093c41a18b97a9090c36a367915e44c818e197a03a44681e644a841a08fc5a218b99c9085cb461ff81b1082dd7a70141f72e1858e1659245079d08a22c41e31ad824e1288881074ccb217941bf47587d1068c2d63b1859a525418706f805d05fccb21b4416f3099d8d059c4fe15b41472408baa050c982221412b2629229048cec60b640fb18a922102ec3ce272405f2609c69014c902059400f001973a014805e1218b522db8b666ba9aca6b6872603e80ba6d2812a681993e10d800e5fe40bb6ba984e07987e202e40fb00180522d99ada129973902ed1027349105017c0065ce805266884862d48b6e2d99aea6b29ada10180fa6139b4a6818cae01780ba5fe40fb11c81e643f405f001805e10d993e05a8aea08240bb00180520808cfe6dd818264f808a1df82ea6ae400f0488181001c0ba0018206122817e00180ba7fc8a827fb80527ef82062db800e1958dc67d58972702400f072a0f20518801001c17e02e973e01480fa0018b522db900237c89ce278816e05f80ba01480060d48b6e2d4814203e973e00381a1050c00603e80ba0149b4a05f973e2d48b6e2bf8b0a4008df20d48a8211681f65a1872605092e605bcb060d3400702e805205f80b600184862d48b6e37c94c227389e22a08b1a30681ca07182ce1959b9d001c0fa02e80526d2817e5cf84862db8b12530818211681f65a1872605b81f62c180060ac416f7a981432c193ad03ec17e02e973e02d805229283b22ba89aa7dd8df200489e22a0812a122820e03e8b1a30681d2660825e19385a676d86e200291f65c982e669840fb5cf8aea122820e1d49f6229283b20238cfe37c839215e8aca061816e5b197e61c980f904acdf22a089e229283b20049f7602d812a2c684862db8c1a071412b26a848621689bd049c6e214f40bb02e848a049817e6e38052126812a02e8cee078838a31b9db202b9fe67ef8141078dff229f80ae7f98642343412b05f812602b80ba0149fbe1269fe62c48b6e0608ad65a183f6442812a44641431a48ae2103823d049c05218282422d98b6e04981e20b896da33f83ca4da93ca31a823d049c05202e8142090817e2d9860a0fa910a049821626a8b050facc6e1448b6e0f28cfe078424305f805218280ba0508b662db8c5209081e20b896da33f83ca4da887619186ee0f989ce1b543cb2f681fa07a96cd090d10a4468b6609088762b8812a1048cfe1a442430908b050b8d8425ca81e66af414302e80522c48182014817e2db80ba2d48b66078910a4468b066df812903ed5125468d7e53940bb05f839201483ea33f821a08483ca5b68b662d4848602e842e1a48ae221d8412050843276280f902ec4860148b5205f83ea08682120f28b665b68cfe0e48c52111835a1eb9e0e25d8ace02e9d3223282e26468b1a1df8b064da8ae211b887502ec3de19980ba2f3444712180522d483ea0848b665b68cfe111886a2f086ba1a444470148b5205f83ea08682122d996da33f839274486821d48b064da8ae221d86261c893ad10cc48642143eb05f8392014860a09b84862d98b6e1bc84320d6800e10b85c203e400f1eb85ba26c9e0e)) (q (ReplayFast.packedGroup 6 0x2a85ea4a286da106929e45e9bfe0798592363924231183c202c995102ac16601485ea4a780aa48d81aa0598052045889a4b080aa4a285ea4a792d6184815e4ad8da2051924207181e619b858e4ab9f4669e411701480aa17a932d02ac166014815e4ad80aa43b8162060928a17a929e4b586121b6811610682b605f866a06e97a905fc11601485ea059929e4a292d61848272051cc3a12f40ab01481664b5815e4ad928a17a929e14d82aa1b681160ad9b3a3fd92ae4b3863a308817e1b280aa4af411701481664a285ea1b6841a4a792d6184917a078924204581e619a8aae0f08e7e3a19c8e39581d20518479045c166014917a17a929e49085be368928a1b6841a05792b613e821617892c24ab9f461ad80d25c499ce0458421057c05217a85360578d8e2ff41ab4b3863a293415f01481664a292d617a929e18481aa768815e09c41ab01485ea059929e4a292d618481aa45e81ce09cd2ce18e9fa63fe8ec282f924106ac052059928a17a929e14d82aa07881aa50541e34b586124b3863a7e985c66ee41d318f81d1059c1660148d8e0788cbe17a824e09c9ca6122427301485ea002816636385362ff94ea122800a01485ea53981e222694f2059956653f89862a294ee1e793a1093c8f61fe8d61078c16601485ea00294ba0c485360aa932e47d8d8e6ff8bfe1b680b253a841a09394f207894e62f294fe0dc8c4617f9951093c05236385ea14d82aa300827e52094fe0d68b4e17f8a71059c05217a800a54181660ab82724ca800a01485ea0b794fe52e949232c86da09393a109cc2ae002805217a82de53f827254142df01485ea002889a53c94ba0c485360aa84be2498da27619226071824653a94e62589f510abc00a01485ea54181665248c2a52e86364cb9da21b68cb200282de84d416701485ea00294ba54182ae53f8c220ba889a53c898621782be32c89a60c486da84d8ea67238f423fa876277d94ee09c923219c8846059842e7d59ff109cc00a1b68c2252e8cb284d9c8e3fa863e34f827212242eb32c800a4cb9da21b6a13618f82df09c8e990abc05217a800a52e831214d82aa30e8da21788faa86184be53994ea53c81e247d42170149c4a13f891621882ce30e857106acbea36881a9073cda22268bea74a81c60ab9ce9057c052368815d071caba74a415f01487da2c4899e22689262fa9d2a47c9cea2ae8ab20068b9a1ba815d06ac99e2c4885205c9cea25d825605d8f01066cd8e32f98b642d414b6578b7a65841470c2a12d02cccbe26d814e0828e32108814a34096a502ac30a7b44053014821601494da50f841a066955232c92d284d8486458815a3a983564d38e0a18f831260d921a0ad86e638c954226181aa0ca405306680520f3805206680aa4d4950612392d502ac052066950602a954e12180b21b995462ea82b64b5916605694de43490d651083d638c814608c81c5051c2b61958c3e059a07625085025ed40b3014819a54184860fc916502ac05206692d6537848645980aa0fc405317d80b2066805235d8552051934a1218356144414702c805235d94d60668552121851205681460ad8e320e2989218f81c734581ab09182f2250868e5ea414735d82dd014c05212181465149289051c05212180b20178c2205192360c581cd051cc2239083d1017d2ce2fe9349014c48602c82ea1b9813e01789820ad94d6051805209182fa248a04e531405f02c84860ba86e604f8ca606a92ce308805e3f19bf67a4925506ac0b212182ea1b9813e0ad8ca60d88c2206a805e2ea9dc239082fa3f6860218d906a2f189223c9834a6e793ea25c834e507897e071844650a43630ad8e320c4989250e915e18f92de0568d1652a824619582f26e79cfe5ea42eb0ba835f47a8a6a4a242eb0ba917a4b39256308863e8319a820c285a270292750bac3120b78c221b282e90b7df1e48542b30ad91a102cc0b217d42ab411800a42941e7524800a49d40b302c81e64a2848644c9392424908e38b41930ac927502cc1e6121926a0aa80b2410904649d92560648e2e48d40b307984860aa8b1604f8982217926a36b8ca6269819a05680aa38a82b230a83564bd841a84d8d160b78ea272382461d88e4e3fa844a77d8d3e2bc8af64ce8b1e4cd846a761a02226b86fe20d9dce02c42b32fb930d02acdae6f382b602a82460ac83490aacb1604f8982217926a32989a643b911a44a831284d863e1068c2a3a78ea672382de3828e1a3fa876277d8d3e4558b1e1bf914223f835e43e82aa701a04222f435f43b8dae6f380aa09186c67d491490b8c3624cd41e717d81e645e848643b82e20d7928a49d8636495841a1a3924216683e90b8d0ee45e82e20d7c35e48d42732c78b2242594ed079c5f609c8d72121846e329818e4b18c2a0ba864a079836a44ca1363a78e822ab9109079cca647a90de106a1360568ea27238e4e3fa844a77d8d3e2bc8af64828b1e48188361b18b825869b0e1a381e511bc4860b8818d09cc5f6) (ReplayFast.packedGroup 6 0x10c80d641b8bb62bb853a0d081427cb801a06c85d607b828a0a484860fa801e056a07616d948907bc68e02a801a222801e121835d06cc0aa1a39f2e327843241b8aee131832e006867a5dd98e263981b221c888a3d4801e3b5828212580765b881ee0b9837906cc68e7cb80aa10c801a0a28292121801e01d815a81d884e0d9414313a8d0641b8aee03d84ca05040d70d080aa2ba85165da9f626dc80d62288e1e06c813e10f96d209686c1056d24201d938e4428312056988609d90aa04f8e5e4f244470e980827719e3e0a081324d144337cb8d4612b42b30019ae5007c01e0ac442f00784ed107c01e20e43f300791d50fac01e31643df00785f10f5c01e86142ff00782fd0f4c01e84242d300782d10f1c01e75943bb0078add0edc01e3a2439b0078fc10e2c01e70843770079c81011c01e011436b1b897250d9d6e263083fe635435747ba16d0d3c34e10387850d3d8ca1009905071c006071431f00181d10bac212107429b38a82e906fc01e06f41930a682b6064805e162831e0178192162834e0e292890d3c34e0d59e4244c431f4d492367ad931d0bac4c21178bba0ba805e16281910bac31a10c42c716085b652542ab0aa97d613597b90aac4c613897c501bca2e01b840e1c69e6679f42a76e8974e0a242970a599e213199bd0a5c4e213599a909bd90609b8b662da817e2c481825df9906341990e43c426f12181666414247539800a4ab41c71a5868e07182c664f41d30f1993d071c68e78041b306c81c668784da6a441c706c84e61329a4d06cd8be62384ce6264143050985504dc13663a4143619843e5d84137652843e5e240f703d84d213798fa10e99a903dce1610e987a131987500fdc2e57b95c213295e500dd5f257a84ca571401b14d80f604d8342423801e27f89f60e5803e0068036277839a1a383ba42084927bc906504dc17e03dd0720e5839a06c838e001814203d813619f98f210e8b6a80d4143007839a27f89f60e3803e00680360e489de0508d4e0ee907a14e854506cd0721a5838e0e6800664f9a3e1318b61050c3960e6839268a99ae65b8452418413703d90720e385d635340f741c83960e3839a66b98da13199c5032c00678040530019aa5010d46200ec00a499402f0ba9265007d04604d8052007899a0aa872a4358c2200b90923909069007c2aa01481c600e8736007403b00b89f22768b1a69190ce41190b22bd816a3049809007c29600786aa00e804205e82a64fc404301482961a986ae26583d500bc1c6431805227e886628089da032899a00b836632f893622b826e289402f032842e1f684867538376007804200e89ea276802e4bf906a59c83e60ec91b20fc80aa03a8bb65278aee16d8ca1032d0ce0a5801e1ab89f201086aa00e89da00b8cd604d8fb203d81b24059d4e42c8b1a0588af642492fe032413707190c5032d48e5ec40530aa9046074805205f8005014c1d243381c643185de04f89fa2768c06007804201480aa0a490760ed9cee0969bda61a81363f48442337405301481d207190c617789fa2768c063679aed014c1d243381c6431813e24085de276801e03290d605082460ec8051074c1c6431904600281d20da83de59f81d30f4836a007803a0aa831e05e904607490160568daa5fe43df293904d0dac36a0f4c2aa0ddde46289436b411836604f84861f68efa07190c6424831239782710d9c5da071c1c63ef83660f7836a40a800a406436b0d9836a401800a402436b0da83660dd903d0d9c2961ab86aa0d988967f78b5e204436727c803a10a801e05e83de27683ea10b83b20f480aa2bb8d46417982a1d0836510bcb6e2d490010fac03a007817a27683ea0ec8b520fcc68e0f443eb007803a05e89da40083b21a38b6e0f443df24982961a9802e1b7967277f9ff66f343d720d87cd0f4c9f200e842a46c40b382f9cf202c43cf53a800a4ad439f3199822017438b79092d50d9c5b2160916d0d8c2be34c85650d6d97e6a284065c5431b0c6947616094a90d3cb2a4d4433b0668236065423308c863618f93e90cac92280f431b16da09d0c5c0066b6430b0f883de279802612d42eb0018029063c18e238893e45e418f06392350b7c4b66d042af367855909fc07a01d819909bc29658b833a09b427303a8005093d19a17f421704c85a9076c1da14341f702a9c71078c0aa372416f168816d068c5be06840eb02a80e9074c0aa0c641cf2839fa1071c00a41141bb30b861906ac0aa5dc419f02a8529066c0aa14c419702a852505fc0aa17e416702a85ed057c7c20e7414b02a8195051c40640340530149f99045c00a07d40b31678549001cd7200140ab01485ea059815e4ad80aa04580b24a2929e48d860e3638cbe1b6819a093841a2c78b464af819e12083663969ca637387ee4ab40b301485ea122805217a80aa1b69bfe079816649083c23638c464a2841a04595664b3815e4ad8a8a6ce92be02c92ae2068a920524117059805245e85ea4a794160598052)))) (q (q (q (ReplayFast.packedGroup 6 0x21288d6230874e7f2874901cc026001800e126830d019c0360ce82366d08029017cf760178176009849a003405f05d818a03081c61a74037066854e00a4027121803646380361278066820812e116a15601781821da80261a68b7e7d58df235240671a686960098d9e2da8abe38a834a7cf82b608c835d017c03600986961a68b6a2d68b762df8dae2e683064638cea2af8c162c388a60cc81ea017802e06983ba103869243d405f06398f67cf915e167912900dc0261a5869a2da8b5a2dd8b7e030803656f8c6500dd19e04386f61038b066ca8dc664d980e64883f61f880e5009c6961a684863678b6a2d68b762df8daa36b8aea00980c61d495a2019805e00d808e0bc832500dc3b22739a422ba803637c807238a405f0e380866d49b760ee8e2a064805d019c38e0198086069db760ee8c65019da4275d936900dc7d2031875200d81a607e81aa01987261c7980106ac0c61e481f21b8913d069c1a64ae9a861059af9009d5a206a9fc67f089ce2828a527fc80266718aea0e19a6669a9a5a65d9a626979a722b18a621a8878a1c681ae1af989614185664269a1106bceca3b68f563e08f722be8ba22a5406b69a843e5f340277f189ce7fc8a527f0802601a9956680840208b406b01a998666681ae667406b10093ca4da845206440272ba9a9a6af9aae6649ad66b399f615084521e2936a50e99f62ba9aae10f97ea2b185ca009979e68b8a6e62b806a21e8ed206081ca47040274f8802646e41af318846250e41ab5c3972a2ba87525cb971e5c097320da843e11894225b18c626d49735064daa20649a59069d8065f484025e641a369a8402665404723788d621b8045029dace029972d032ca4a85b40737cf834a0b283ed019d1462bd913d00ec14e2b99b62108402b00a928600e402f01c80820bc402b00b804200e81d6019944e00a93da60a82b65158e324f582720329a0d00ac04235c8d9e00a402f01080660ab802d00ec03a53e81fe498402b00a9265064cc626a640370318035050c5ae05040f701680f505dc01e05f41230488a660b681a247e40c32da91b1011c0c2011415b000968210e95f503ec00a7ec80fa4974143002857e49e413f2e58cd104ec55e0c240631c68062285878e208413736583dd03acb6a2d99db5019c0aa03a8041005c8522ba81360058bce33f8065005c0162ba8852047a0f904dcaea00588520e382ca0b081be0fc811f1268221005c01604787ba1f18b02292894e06d88520eb99b67f180aa023813901ec00a540401701e801666d811f2148aea08087d101ec1b606981ae214838e01183f2047808e025807a04d876e1f49f6202a813b2d484862d98b6a04e99ba357413b1d4800604e800a09292aa4ac92522c89ae904ec75204e924e4a592924a98b225d5413b6ae8766539871a6b2411f0e380460fc811d04dc96e2538086047c0961f34113001969903dca161c88145035c00669d409325a895e25d81326e19cfe0bc407764e804500fd28a124927500dc35a0ff8416669403352d8a52837402715987de1419bc1007c01e1a683421a3848603580f6009856681d8c6606383a20af8e9278c856e017839e7ef85b664585626424027121801e06380d6121a1821a3801e0d08c660e8802601785b63e79909009c026341801e035803e860868e00d8032108811d00dc9260098d0a33d8d060d0801e1218c660e880f6035803e860868e04480120c8803601d80920c088ea25e814e047cf9e2ed40370d08142808814e00d41132498be612180aa0a49d8679e9da5009c0f60358486860868e00780aa006869a0d084ea0478c8e0a9893200980760f58291009c0260058111047c69a0d0829a1ce40f7121801e02a80f616184ae047802600583be06340f704d8b8e27b80d6121803e1a3801e1a6834202a813a0d88e9210980f62d9805e31983a216d990d04ec486007818d04dc4861a3801e02a84ba5b284b2005823a06383620bc832a0be40f72bb8c6606385b63a4805d035c03e02a83ae6db8c7e035403f121801e00f808201c82f2063403f12783a602a868e007803e06382be2e9403f02a801a0e9849e011813a007821606281aa0eaa1820d084ae319818e0e8803e00d9f5e24683d677281927fd830100dc4ea00d8cf625e401f02a801a007818a1a3813603d9e3e0ee40f7007918e02a801a062868e04d84460ea834210c840a03d8d4621381aa004808a01c845a7ab835e0c183460d2897223487ca0bb8b7a04f98f60d99b66094841a16091b504dc1760f1401f1a395be02a868e10c80d60d0801e34181360a598d263a84ce635413702a868e10c869a03583420078d061ce815a06c81ee63f977a31781361068d061a684862c48b664398c8e50b41ef10d82a906cd7ba10d98ed056c0aa1a3843203583420078d060568bba17584862c4826e43a82a9056c0aa1a3843203583420078d0613184ce651978a17581371218b1243a401f02a868e10c80d60d0906e2bb84c6133813602a868e) (ReplayFast.packedGroup 6 0x79424f003824d06ec00e17441b7254896a00e409f1818596027405b00382460168d8e14d81ba06d829a09a81a10a6c00e14d81ba01683ce363800a4b086b6068c00606841c300381c24a5429300391f50a3c00e0d4406300285ce0188b3e0038262365853649580060a483e20a39275018c00e1738d966608536001828a14b8061034c0d201c9fee017429700386d90a4c01a19883b5091c00e091428f0f080710a2c39a0064283003940d01ec00e01e92a109dc1a2017871e05842730039da1006c01a09c8d9630c83d2326427300382722498d964cba03a0db80d509cc00e2498916365802a0a2862200180f509bca3a2cf8b360e242630038d39096c00e0f342532df822d06cc1b207c87e2039424b001918e072423b0038a4d08dc00e48c4127003932d004cbf6004401f0078125024c01e024406b0078069050c01e05040d700780d508cc01e0c5422f0078455056c01e056421f0078bbd085c01e24e41ff007830d039c01e03941fb0078ce907dc01e30541f30078b0d030c01e0304113007811107bc01e09241d300781d107ac01e0d341e30078b05076c01e1bd40530078051072c01e80441c7007919d06fc01e2cb41bb00782fd06dc01e82341b300788a506bc01e57e41ab00797e9069c01e5f841a30079ab9066c01e67b4197007983d062c01e6b1416b00797f1054c01e6ba4147007993d04fc01e64d41170079925043c01e46c410b007969d03dc01e62e40ef0079a11037c01e59440bf007972902dc01e66340af0079975029c01e67d409f0079a59026c01e5fe407300799a1018c01e69d405f0079739009c01e15a400f0098006003805e018801e0cf406f0079181018d5a2017c01e026800f0098f76007800601b969a5a7800e130805e01c821273f849a1f1806204c9b0a0f6829e2e2813e7b6406f00180263dd801e017877e003807212687c21ed993e6ae8162035806e2d98315025c01e46c81d608482022ef88a61c99f6d00bdda200b9231018c48a2c4801e00982b9016c01e3ed40570078f760c3404f045a0fe53f4017066848a007801601680965cb804e6ac805602b9ac21c79fe61d480620808a225fb4063007805a0159fba6b783e6278804e02580ae7f987526b3972e6ac9ac21c781d661180ee1f8806250697ee1199e8a67e405700780f600780965cb804e6ac9ac21c7805a02d984602f81d6121819635c8b762d69ace1d49ade3e187e201893aa50694e2104841611d8189013c01e025972e0168016075804e0299ace2ba820208699326119ac20158412286809e1c980de3788f4e2a78a5a40783e5013c01e02b804e0299acd02bc01e03d404f007805a01398462ba9e5e46c404f00780965cb9ac21c997ee013805a075809e2ba993246c84122869a8e0379ade3788a5e8544097007805a02b82120f99b8e2739fc610991b1016c01e0059996016972e0259ab25c69ace08482060878aea6119ac264c91b20fe814e0658b5a6b7880a1f884724d940970079996016972e00580a66b38486084820608797ee6119ac21e3833600281a24e7405b007810a007805a02580a66b387266b080f72df82b1016c01e01680566ac8aea64c409700780a207580de3788f4e0299ace03d8152051816a6ac993228480966b8850a68c40a70078b760ac4017007801664c80a65cb80562149ac20ac877e075819a04397ee46c8b766b387261048a1a05193a2665800a79781da611410f00780a65cb801664c88526b082b22d682022dd9ade1b198466b387e210493bd029c01e00599320ac80260848b766b38d3a103810d005c01e005877e07581aa5cb8aea6aca0fa4c981a66b382d60299d0106acaea0ba41a74cb819b009819700782b1064cb522da8d5d058c01e6b24067007a0127b981d100dd2ee76c40130048c8d001c01e00140132dd801e004932600d9ba206e8c3a07d816100dc01e004932600d80820648196007806600d8162865828d065c01e065819a5d38c2e339419b00780668198035064c01e00d8066374a065004c01e0048b760c7401328f83b20048b76108818f0078006460417f78c932d02ac0aa5bb817e2d096e505fc4126bf40c7031944a4dc859e51941672339e35024c57a3638d11007c17e007816500bc02e0249e3e4d140ab5bb840e02a418b1138ebe1a2416b0288e36853416301982de00a414333a975201ac06a671411b2478c8a8128389039ccc66b740c705082c64e9858a4df40ab10084165b740871c88f6a3dc8ece37791920588119000caea03180e6141851e23588c205d875612688c203180e6147850605d88da32580aa021816a062843e59d9692595967a000879a3189b7e4ee8402585418b03180aa5a0417728f81e105ac0c602a817656640e703988c22358169039c262039817702188d6230932613c8755039c8c223580e605ac74e2de8755039c49a03180aa02189662518d1e039838221895224b28af65a040e72188382548816a56640c723588c27f09c561d54087)) (q (ReplayFast.packedGroup 6 0x1b849a07f401b00682be0088c3a03a89267038356092802d008c00e06e800608e8061006c126003c02200d800e2da801a03740370038b6e0069b4a5b68046088400f006826200d803a2d68b762df909600f800e07680aa005820601e8216012c7e202b400f00d803e00e8b76006826200380a900fc156370403b00d820a38c95be0b3803900dc01a056801a038821e0988b7607d841607e401b00680230038001006c01a7f08001006c01a0818001006c01a2db811d006c01a2748021006c01a29480237f18001006c01a0e3819e00f83b228f802200d403f09f800100dcef600f807623488f60b38c9600d811201a40232ba8021006caea6dc80ca141808e52d83b205d89d2013801a008c02210a8002005809603c80a6022822e1c68245006cef652d808e2ba838e00f807623488f60b382860d5801a7098066012404f0838206007404b01380d5011c2122da8006015400301280460009326016404b0118002012805b007821a2df809e060404b011804a2dd8249011c046012805a2df802d017c1a61108115016c04601280020078b7600b404b0008049011c002011804b2db805d011c002012801e2d78b7e005807e0118006020805a068823202680720548086073404b005807e011800228f80c20ec81d6012808e2de8b7600181a2026827601c80f61cc80a23b78de2036408b069843e066407f01f9b7e00580460228a3e01a80a61058261029c0a610f81a9025cb7e063408b011807e6df808a098814210595de2df8231022c002577801d01fc0025778b6e007405f2d9801d011c0460008b762df801d011c006017400301180022ba800601f808a00a9c4e072407f0988aea01180060748b76078407b05a844204f404702c8b6e2da80022d9807e011807a78180dd011cb6e2d98b6a025800608c810a058805e1c982460598912011875902cc0b22db8b6664640b305787061c0873e2da83e602540af070800a4af409f21280d2091409709880830018232017840601c407b0778e45016c71603480026de4043016920500ac04200a40770ad803d00ac07600a82360ad894100ac26200a807601e808202582b608d409704082f6091892603381ba2a48b7602f407b01d823603182b605e802204b803d01dc272010c2620848b7e2dd8041016c2e201640430078aea078403f3bd8075007c752007824500ac22604c401b010828e00f80960c4809e0a081220318602039801a6ce80b20a481ba044816e39f9c8e00aa05e01e402b36380d5006c26200a801a0c6849202b813a03b40b32ae8d9628e8c32247a17209b8bf204689e2107403f09a809e00f8602098858e00280c60a392566ce841a0f080061a2917a3ac82a23948e7a11f816e1558b1e06e8c1e4fb8aba365891e85c8cce046403f027802a00681ba180800a495803e00180b2098409f02e800a031813606e826a027928902ec26a031813606e8c2602580fe0f78d72363807a26483c66ce8292093890e731828e02e82423f28b9e08f802903fc0c62158ab603f83c504dc01a28e8bf204d40e3084810d003c00e038404f003804d04cc00e44e41230039491044c00e04840e70038371030c00e1224097003929d019c00e36c403b0038669004c00e19b40032ba80020048132022817a00e8b760048212078826100ec0120258249004c09601980022a9884a2df802e00381be257896a2548ad237d8012097803a01b40971f08b022da8aea76c80dd019c00e14d800225d80662918b020dd8191019c00225d895e25a89520198aa62df8b5e00e810e295842d019c0962d68aea0018065025c00e00089764fb80c21ec8d261df8aea12281f2039820206c826206e800600580262b08b7607d8a8e0258b263d68f05030c00225781b500bc006074400300380022148489000c00200b8aea0308b6a2dd81c676c8422278826200883e607a402f00b8aea0008262051814a00181d204487a1051c02a0e88006051402f2ba80020958b6a00b80df00181fd00bc0023dd8255000c7be02287b21f0800200b81722ba895a2599b3e0378b76056c00607240df00381f2084821e09880aa07d8726091816603788d22488229037c39281f82d232e404723c8cb900bc00e1ef802d000c00e12280de00088de1e987be2318bce0114003218800237d404700387be1f0817225588d623688de022815a09982120e5804605f8dc1037c7a61ef897a052802a2b482620e881ad034c00607b40c70038535018c00e0f2405b00394e9010c00e016828e091a14209880420028062314890a2a486160798606748827a3ee40430038262850824614d800601081ba0a28d9647d837203440430038006850949209882462428a923099d221678fa201091f603782a27219da22cc81c1010c00e0a3805a001807a4a7899232a8246242a14252482622a49d223e99be6167818653c8c263388b9e0109b6a2659b360f34043003a142016807a098828e091804200680c600181ba2a48bae13d929d09ac00e) (ReplayFast.packedGroup 3 0x2df814e0008206202801a6df800a2da801283e810609182960088196062847202d4023096881a02b401b00280062da80122df8b7600381da07180020498106091871a0178015004c00a0018b762da8aea04380120819e5e02a8261004c0062d68b7e2da800a2ba810e053880a08581da005804a01e400b00a80070048022002800e04980060df857a02480320094013008801a0038011008c01a008400b006800a008c0020019fee0398071002c01a003800a004c01203e8051002c00a0068262003800200180227fb81260e580720a2829619483c204a81b9008c0020018212))) (ReplayFast.packedGroup 1 0xc2000800a0018b6a2dd8b7e004801e094a0fa0038016029808a1e2871a0918106010400300381260018b5a)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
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
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z802:=zl 15 0 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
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
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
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
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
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
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  intro h16 h22 h30 h48 h78 h84 h87 h88 h92 h93 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25793 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [7,11] [32] 0 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z998,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u87 87) u93 93),Z998,Z998⟩,⟨Z2043,(zp false [5,33,51] [] 0 0 (by decide)),Z2043,Z2043⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨Z182,(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),Z182,Z182⟩,⟨Z1340,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1340,Z1340⟩,⟨bk43.2.1.2.2.1.1,(zp false [17,24,63] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zu 61 1 [63,45,29] (by decide))⟩,⟨⟨(R u88 Z382 88),(R (R (zp true [11,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1572,(zp false [17,33] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.1.1.1.1,(R (zp false [20,29,57] [] 0 0 (by decide)) u30 30),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 13 1 (by decide))⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (zp true [14,25,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u30 30),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u120 Z2763 120),(zp false [33,54,63] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩,(zb 38 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (R (R (zp true [13,47] [16] 1 0 (by decide)) u48 48) u78 78) u112 112),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u22 Z1114 22),(R (R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2082,(R (zp false [6,29,51] [] 0 0 (by decide)) u30 30),Z2082,Z2082⟩,bk107.2.2.1.2.2.2⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u48 48) u112 112),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1365,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1365,Z1365⟩,⟨bk109.1.2.2.2.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zu 62 1 [63,60,58] (by decide))⟩,⟨⟨Z455,(R (R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u48 48) u78 78) u84 84) u112 112),Z455,Z455⟩,⟨Z1588,(zp false [20,53] [40] 1 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.2.2.2.2.1,(zp false [24,51,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 18 3 (by decide))⟩,⟨⟨(R Z773 u80 80),(zp true [14,41,59] [] 0 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1876,(zp false [3,33,39] [] 0 0 (by decide)),Z1876,Z1876⟩,(R u120 (zu 54 1 [55,50,38] (by decide)) 120),(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (R (zp true [26,47] [16] 1 0 (by decide)) u48 48) u112 112),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R Z1172 u24 24),(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2177,(zp false [9,20,57] [] 0 0 (by decide)),Z2177,Z2177⟩,(zl 59 0 [57,63,51,43,27] (by decide))⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1415,(zp false [3,53] [40] 1 0 (by decide)),Z1415,Z1415⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zu 63 0 [61,59,31] (by decide))⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u16 Z1635 16),(R (zp false [29,53] [40] 1 0 (by decide)) u30 30),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 26 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [19,26,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1950,(R (zp false [5,17,29] [] 0 0 (by decide)) u30 30),Z1950,Z1950⟩,(R u120 (zl 55 1 [54,53,51,63,39] (by decide)) 120),(zb 53 4 (by decide))⟩⟩,⟨⟨⟨Z139,(R (R (zp true [47,59] [16] 1 0 (by decide)) u48 48) u112 112),Z139,Z139⟩,⟨Z1307,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z1307,Z1307⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R Z347 u87 87),(R (R (R (zp true [11,22,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1431,(zp false [9,17] [40] 1 0 (by decide)),Z1431,Z1431⟩,⟨bk49.1.1.2.1.2.1,(zp false [20,24,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1756,(zp false [39,63] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [29,39,53] [] 0 0 (by decide)) u30 30),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 31 5 (by decide))⟩,⟨⟨Z941,(R (R (R (zp true [19,41,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z941,Z941⟩,⟨Z1988,(zp false [5,24,53] [] 0 0 (by decide)),Z1988,Z1988⟩,(zl 57 0 [56,59,61,49,25] (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (zp true [7,47] [16] 1 0 (by decide)) u48 48) u112 112),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1005,(R (zp true [22,31,61] [] 0 0 (by decide)) u87 87),Z1005,Z1005⟩,⟨Z2048,(R (zp false [6,18,29] [] 0 0 (by decide)) u30 30),Z2048,Z2048⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨(R Z190 u84 84),(R (zp true [7,22,37] [] 0 0 (by decide)) u87 87),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1350,(R (R (zp true [35,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1350,Z1350⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨(R u88 Z391 88),(zp true [11,41,59] [] 0 0 (by decide)),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1576,(zp false [18,20] [40] 1 0 (by decide)),Z1576,Z1576⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 14 0 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [14,26,62] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1833,(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92),Z1833,Z1833⟩,(R u120 (zu 53 1 [55,61,37] (by decide)) 120),(zb 39 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (R (zp true [14,47] [16] 1 0 (by decide)) u48 48) u112 112),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1159,(zp true [25,26,59] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨(R u120 Z2091 120),(zp false [6,30,57] [] 0 0 (by decide)),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z244,(zp true [7,37,62] [] 0 0 (by decide)),Z244,Z244⟩,⟨Z1383,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u48 48) u112 112),Z1383,Z1383⟩,⟨bk109.1.2.2.1.2,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨Z475,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z475,Z475⟩,⟨Z1592,(R (R (zp false [27,29] [40] 0 0 (by decide)) u30 30) u92 92),Z1592,Z1592⟩,⟨bk113.1.2.2.2.2.2,(zp false [24,53,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 22 0 (by decide))⟩,⟨⟨(R u16 Z778 16),(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1886,(zp false [3,39,63] [] 0 0 (by decide)),Z1886,Z1886⟩,(R u120 (R u88 (zu 55 1 [54,53,23] (by decide)) 88) 120),(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (R (zp true [28,47] [32] 0 1 (by decide)) u48 48) u93 93) u112 112),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1255,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1255,Z1255⟩,⟨Z2202,(zp false [9,24,57] [] 0 0 (by decide)),Z2202,Z2202⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩,⟨⟨Z308,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z308,Z308⟩,⟨Z1419,(zp false [5,20] [40] 1 0 (by decide)),Z1419,Z1419⟩,⟨bk45.2.2.1.2.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u30 30),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(zu 63 1 [62,61,31] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1655,(R (zp false [29,57] [40] 1 0 (by decide)) u30 30),Z1655,Z1655⟩,⟨Z2648,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z2648,Z2648⟩,(zb 27 3 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [19,28,59] [] 0 0 (by decide)) u84 84) u93 93),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1959,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),Z1959,Z1959⟩,bk113.2.2.2.2.1.2,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (zp true [47,62] [16] 1 0 (by decide)) u48 48) u112 112),Z161,Z161⟩,⟨Z1315,(R (R (R (zp true [28,41,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1315,Z1315⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,20,24] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u93 93)⟩,⟨⟨(R Z352 u87 87),(zp true [11,25,59] [] 0 0 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1436,(zp false [9,30] [46] 0 1 (by decide)),Z1436,Z1436⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 3 0 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u48 48) u78 78) u112 112),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1773,(zp false [3,6,39] [] 0 0 (by decide)),Z1773,Z1773⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [29,51,54] [] 0 0 (by decide)) u30 30),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 33 2 (by decide))⟩,⟨⟨Z959,(R (R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z959,Z959⟩,⟨Z1992,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z1992,Z1992⟩,(zu 57 1 [56,59,41] (by decide)),(zb 61 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [11,22] [16] 1 0 (by decide)) u87 87),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨(R Z2072 u56 56),(R (zp false [6,24,27] [] 0 0 (by decide)) u92 92),(R Z2072 u56 56),(R Z2072 u56 56)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [7,25,47] [] 0 0 (by decide)) u48 48) u112 112),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1354 u92 92),(R (R (zp true [37,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [17,29,30] [] 0 0 (by decide)) u30 30),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨(R Z401 u80 80),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1580,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1580,Z1580⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 17 0 (by decide))⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1853,(R (zp false [3,29,33] [] 0 0 (by decide)) u30 30),Z1853,Z1853⟩,(zu 54 0 [62,38,22] (by decide)),(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (R (zp true [22,28] [16] 1 0 (by decide)) u87 87) u93 93),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1163,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1163,Z1163⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [9,17,29] [] 0 0 (by decide)) u30 30),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R u22 Z263 22),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1404,(zp false [3,17] [46] 0 1 (by decide)),Z1404,Z1404⟩,⟨bk109.1.2.1.2.2.2,(zp false [18,20,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨Z483,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z483,Z483⟩,⟨Z1617,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Z1617,Z1617⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u30 30) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 24 3 (by decide))⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [19,22,35] [] 0 0 (by decide)) u84 84) u87 87),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1890,(zp false [5,9,17] [] 0 0 (by decide)),Z1890,Z1890⟩,(R u120 (zu 55 1 [53,51,63] (by decide)) 120),(zb 48 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (R (zp true [31,47] [32] 0 0 (by decide)) u48 48) u112 112),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1279,(R (R (zp true [26,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1279,Z1279⟩,⟨Z2206,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),Z2206,Z2206⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z323,(R (zp true [11,19,38] [] 0 0 (by decide)) u84 84),Z323,Z323⟩,⟨Z1423,(zp false [5,30] [40] 1 0 (by decide)),Z1423,Z1423⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [18,29,63] [] 0 0 (by decide)) u30 30),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(R u120 (zu 63 1 [61,59,55] (by decide)) 120)⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [30,53] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R Z2653 u56 56),(R (zp false [29,30,57] [] 0 0 (by decide)) u30 30),(R Z2653 u56 56),(R Z2653 u56 56)⟩,(zb 28 3 (by decide))⟩,⟨⟨(R u22 Z894 22),(R (R (R (zp true [19,31,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1975,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z1975,Z1975⟩,(zu 57 0 [56,59,61] (by decide)),(zb 59 0 (by decide))⟩⟩,⟨⟨⟨Z165,(zp true [7,11,59] [] 0 0 (by decide)),Z165,Z165⟩,⟨Z1322,(zp true [31,35,38] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨bk107.2.1.1.1.2.2,(zp false [17,20,33] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u30 30)⟩,⟨⟨Z357,(zp true [11,26,59] [] 0 0 (by decide)),Z357,Z357⟩,⟨(R Z1489 u30 30),(zp false [17,20] [40] 1 0 (by decide)),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 3 5 (by decide))⟩,⟨⟨Z579,(R (R (R (zp true [14,19,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z579,Z579⟩,⟨Z1779,(zp false [3,17,20] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [29,53,57] [] 0 0 (by decide)) u30 30),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 35 0 (by decide))⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R (zp true [22,26,28] [] 0 0 (by decide)) u87 87) u93 93),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z2006,(R (zp false [5,29,33] [] 0 0 (by decide)) u30 30),Z2006,Z2006⟩,(zu 57 1 [59,61,49] (by decide)),(zb 62 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (zp true [11,47] [16] 1 0 (by decide)) u48 48) u112 112),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R (R (zp true [22,38,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2076,(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),Z2076,Z2076⟩,bk107.2.2.2.2.1.2⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (R (zp true [7,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R Z1359 u92 92),(R (R (zp true [38,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u30 30),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1584,(zp false [20,30] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.2.2.1.1,(R (zp false [24,29,53] [] 0 0 (by decide)) u30 30),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 17 5 (by decide))⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [14,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1861,(R (zp false [3,29,54] [] 0 0 (by decide)) u30 30),Z1861,Z1861⟩,(R (zl 54 0 [55,50,62,38,22] (by decide)) u56 56),(zb 42 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (zp true [25,47] [16] 1 0 (by decide)) u48 48) u112 112),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1167,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1167,Z1167⟩,⟨Z2155,(R (zp false [9,18,29] [] 0 0 (by decide)) u30 30),Z2155,Z2155⟩,(zl 59 0 [58,57,63,51,27] (by decide))⟩,⟨⟨Z277,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z277,Z277⟩,⟨(R Z1410 u92 92),(zp false [3,30] [46] 0 1 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.1.2.1.1.2,(zp false [18,24,30] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(m.sepC 63 (by decide))⟩,⟨⟨Z499,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z499,Z499⟩,⟨(R (R Z1622 u87 87) u93 93),(R (zp false [29,30] [46] 0 1 (by decide)) u30 30),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u30 30) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 25 4 (by decide))⟩,⟨⟨(R u16 Z791 16),(R (zp true [19,25,31] [] 0 0 (by decide)) u84 84),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨bk109.1.1.2.1.2,(zp false [5,9,57] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(R u120 (zu 55 1 [51,63,39] (by decide)) 120),(zb 51 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zp true [37,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z1302 u93 93),(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u30 30),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z333,(R (zp true [11,22,25] [] 0 0 (by decide)) u87 87),Z333,Z333⟩,⟨Z1427,(zp false [5,51] [40] 1 0 (by decide)),Z1427,Z1427⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [20,24,30] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112)⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1731,(zp false [33,53] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨(R u120 Z2665 120),(R (zp false [29,33,53] [] 0 0 (by decide)) u30 30),(R u120 Z2665 120),(R u120 Z2665 120)⟩,(zb 31 0 (by decide))⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1982,(zp false [5,20,53] [] 0 0 (by decide)),Z1982,Z1982⟩,(zu 57 0 [59,49,41] (by decide)),(zb 59 3 (by decide))⟩⟩,⟨⟨⟨Z174,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z174,Z174⟩,⟨(R Z1330 u30 30),(R (R (zp true [31,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [17,24,29] [] 0 0 (by decide)) u30 30),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨Z366,(zp true [11,31,41] [] 0 0 (by decide)),Z366,Z366⟩,⟨(R (R Z1568 u78 78) u93 93),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [20,29,39] [] 0 0 (by decide)) u30 30),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 9 0 (by decide))⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1784,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z1784,Z1784⟩,⟨Z2734,(zp false [33,39,51] [] 0 0 (by decide)),Z2734,Z2734⟩,(zb 37 1 (by decide))⟩,⟨⟨Z991,(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),Z991,Z991⟩,⟨Z2021,(R (zp false [5,29,54] [] 0 0 (by decide)) u30 30),Z2021,Z2021⟩,(zu 57 1 [59,49,25] (by decide)),(zb 62 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z999,(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),Z999,Z999⟩,⟨Z2044,(zp false [5,51,53] [] 0 0 (by decide)),Z2044,Z2044⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨Z185,(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),Z185,Z185⟩,⟨Z1341,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1341,Z1341⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zu 61 1 [57,53,29] (by decide))⟩,⟨⟨(R u88 Z385 88),(R (R (zp true [11,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1573,(zp false [17,39] [40] 1 0 (by decide)),Z1573,Z1573⟩,⟨(R u113 Z2521 113),(R (zp false [20,29,63] [] 0 0 (by decide)) u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 13 2 (by decide))⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,20,39] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2768,(zp false [51,54,63] [] 0 0 (by decide)),Z2768,Z2768⟩,(zb 39 0 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u48 48) u78 78) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u22 Z1116 22) u24 24) u30 30),(R (zp true [25,26,28] [] 0 0 (by decide)) u93 93),(R (R (R u22 Z1116 22) u24 24) u30 30),(R (R (R u22 Z1116 22) u24 24) u30 30)⟩,⟨(R u120 Z2085 120),(R (zp false [6,29,53] [] 0 0 (by decide)) u30 30),(R u120 Z2085 120),(R u120 Z2085 120)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨bk65.2.2.2.1.1,(zp true [7,35,61] [] 0 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1371,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1371,Z1371⟩,⟨bk109.1.2.2.2.2.1,(zp false [17,30,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨Z459,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u84 84),Z459,Z459⟩,⟨Z1589,(zp false [20,54] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.2.2.2.1,(zp false [24,51,57] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 18 5 (by decide))⟩,⟨⟨(R Z774 u80 80),(zp true [14,41,61] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1879,(zp false [3,39,51] [] 0 0 (by decide)),Z1879,Z1879⟩,(R u120 (zu 54 1 [55,62,38] (by decide)) 120),(zb 44 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (zp true [26,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u120 (R u88 Z1247 88) 120),(R (R (R (zp true [26,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z2178,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z2178,Z2178⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1416,(zp false [3,63] [40] 1 0 (by decide)),Z1416,Z1416⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [18,29,30] [] 0 0 (by decide)) u30 30),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(R (R (zl 63 0 [61,59,55,47,31] (by decide)) u48 48) u56 56)⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u93 93),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u16 Z1644 16),(R (zp false [29,53] [46] 0 1 (by decide)) u30 30),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨Z2626,(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z2626,Z2626⟩,(zb 26 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1953,(zp false [5,17,30] [] 0 0 (by decide)),Z1953,Z1953⟩,bk49.2.2.2.1.1,(zb 54 0 (by decide))⟩⟩,⟨⟨⟨Z141,(R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u112 112),Z141,Z141⟩,⟨Z1309,(R (R (R (zp true [28,35,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1309,Z1309⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk109.2.2.2.1.1⟩,⟨⟨(R Z349 u87 87),(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1432,(zp false [9,17] [46] 0 1 (by decide)),Z1432,Z1432⟩,⟨bk49.1.1.2.1.2.2,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(m.conC 3 (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1768,(R (zp false [3,5,29] [] 0 0 (by decide)) u30 30),Z1768,Z1768⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [29,39,54] [] 0 0 (by decide)) u30 30),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(m.conC 11 (by decide))⟩,⟨⟨Z954,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),Z954,Z954⟩,⟨Z1989,(zp false [5,24,57] [] 0 0 (by decide)),Z1989,Z1989⟩,(zl 57 0 [56,59,49,41,25] (by decide)),(zb 61 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R (zp true [7,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1009,(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),Z1009,Z1009⟩,⟨Z2049,(zp false [6,18,54] [] 0 0 (by decide)),Z2049,Z2049⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨(R Z191 u84 84),(R (zp true [7,22,38] [] 0 0 (by decide)) u87 87),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1351,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1351,Z1351⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨Z392,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z392,Z392⟩,⟨Z1577,(R (zp false [18,29] [40] 1 0 (by decide)) u30 30),Z1577,Z1577⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 14 1 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1837,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z1837,Z1837⟩,(zu 53 1 [49,61,37] (by decide)),(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (zp true [14,47] [32] 0 1 (by decide)) u48 48) u112 112),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1160,(R (R (R (zp true [25,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1160,Z1160⟩,⟨(R u120 Z2094 120),(zp false [9,17,20] [] 0 0 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(zu 59 0 [58,57,27] (by decide))⟩,⟨⟨Z247,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z247,Z247⟩,⟨Z1385,(zp false [20] [40,46] 1 0 (by decide)),Z1385,Z1385⟩,⟨bk109.2.1.1.2.2.1,(R (zp false [18,20,29] [] 0 0 (by decide)) u30 30),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨Z476,(R (R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u48 48) u78 78) u87 87) u112 112),Z476,Z476⟩,⟨Z1604,(R (R (zp false [27,29] [40] 1 0 (by decide)) u30 30) u92 92),Z1604,Z1604⟩,⟨bk113.1.2.1.2.1,(zp false [24,57,63] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 22 3 (by decide))⟩,⟨⟨(R u16 Z779 16),(zp true [14,59,61] [] 0 0 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1887,(zp false [3,54,63] [] 0 0 (by decide)),Z1887,Z1887⟩,(R u120 (R u88 (zu 55 1 [54,51,23] (by decide)) 88) 120),(zb 48 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1275,(zp true [26,31,59] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨Z2203,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z2203,Z2203⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨Z309,(R (zp true [11,19,25] [] 0 0 (by decide)) u84 84),Z309,Z309⟩,⟨Z1420,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z1420,Z1420⟩,⟨bk109.2.1.2.2.1,(R (zp false [18,29,53] [] 0 0 (by decide)) u30 30),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(R u120 (zu 63 1 [62,59,55] (by decide)) 120)⟩,⟨⟨(R Z511 u78 78),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u88 Z1660 88),(R (zp false [29,57] [46] 0 0 (by decide)) u30 30),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R Z2649 u56 56),(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),(R Z2649 u56 56),(R Z2649 u56 56)⟩,(zb 28 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [19,28,62] [] 0 0 (by decide)) u84 84) u93 93),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1961,(R (zp false [5,18,29] [] 0 0 (by decide)) u30 30),Z1961,Z1961⟩,bk113.2.2.2.2.2.2,(zb 57 0 (by decide))⟩⟩,⟨⟨⟨Z162,(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u112 112),Z162,Z162⟩,⟨Z1316,(R (R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1316,Z1316⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(m.sepC 61 (by decide))⟩,⟨⟨Z353,(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),Z353,Z353⟩,⟨Z1477,(zp false [9,33] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 3 1 (by decide))⟩,⟨⟨Z565,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z565,Z565⟩,⟨Z1774,(R (zp false [3,9,29] [] 0 0 (by decide)) u30 30),Z1774,Z1774⟩,⟨bk113.2.2.1.1.1,(R (zp false [29,51,57] [] 0 0 (by decide)) u30 30),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 33 3 (by decide))⟩,⟨⟨Z960,(R (zp true [22,25,26] [] 0 0 (by decide)) u87 87),Z960,Z960⟩,⟨Z1993,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z1993,Z1993⟩,(zu 57 1 [56,59,25] (by decide)),(zb 61 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [11,26] [16] 1 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨(R (R Z2073 u48 48) u56 56),(R (zp false [6,24,29] [] 0 0 (by decide)) u30 30),(R (R Z2073 u48 48) u56 56),(R (R Z2073 u48 48) u56 56)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1355 u92 92),(R (R (zp true [37,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk107.2.2.1.1.1,(R (zp false [17,29,33] [] 0 0 (by decide)) u30 30),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1581,(R (zp false [20,29] [40] 1 0 (by decide)) u30 30),Z1581,Z1581⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 17 1 (by decide))⟩,⟨⟨(R u16 Z682 16),(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1856,(R (zp false [3,29,39] [] 0 0 (by decide)) u30 30),Z1856,Z1856⟩,(R (zl 54 0 [55,52,50,62,38] (by decide)) u56 56),(zb 41 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (R (zp true [22,47] [16] 1 0 (by decide)) u48 48) u87 87) u112 112),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1164,(zp true [25,31,59] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [9,17,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 59 0 [57,43,27] (by decide))⟩,⟨⟨(R u22 Z264 22),(R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R Z1407 u92 92),(zp false [3,18] [46] 0 1 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.1.2.2.1.1,(zp false [18,20,63] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨Z485,(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z485,Z485⟩,⟨(R (R Z1619 u87 87) u93 93),(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u30 30) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 25 0 (by decide))⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [19,22,38] [] 0 0 (by decide)) u84 84) u87 87),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨bk45.1.1.2.2.1,(zp false [5,9,24] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R u120 (R u88 (zu 55 1 [53,51,23] (by decide)) 88) 120),(zb 51 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (zp true [31,47] [32] 0 1 (by decide)) u48 48) u112 112),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1283,(R (R (zp true [26,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1283,Z1283⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [9,29,30] [] 0 0 (by decide)) u30 30),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨Z328,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),Z328,Z328⟩,⟨Z1424,(zp false [5,30] [46] 0 1 (by decide)),Z1424,Z1424⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [18,39,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zu 63 1 [61,59,31] (by decide))⟩,⟨⟨bk43.1.1.2.1.2.1,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [30,63] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R Z2654 u56 56),(R (zp false [29,30,63] [] 0 0 (by decide)) u30 30),(R Z2654 u56 56),(R Z2654 u56 56)⟩,(zb 28 4 (by decide))⟩,⟨⟨Z907,(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),Z907,Z907⟩,⟨Z1976,(R (zp false [5,20,29] [] 0 0 (by decide)) u30 30),Z1976,Z1976⟩,(zu 57 0 [56,59,41] (by decide)),(zb 59 1 (by decide))⟩⟩,⟨⟨⟨Z166,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z166,Z166⟩,⟨Z1323,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1323,Z1323⟩,⟨bk107.2.1.1.2.1.1,(zp false [17,20,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u30 30)⟩,⟨⟨Z360,(R (zp true [11,28,37] [] 0 0 (by decide)) u93 93),Z360,Z360⟩,⟨(R Z1490 u30 30),(zp false [17,24] [40] 1 0 (by decide)),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk113.1.1.2.2.1,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 5 1 (by decide))⟩,⟨⟨(R u16 Z582 16),(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1780,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z1780,Z1780⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [29,53,63] [] 0 0 (by decide)) u30 30),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 35 1 (by decide))⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2009,(R (zp false [5,29,39] [] 0 0 (by decide)) u30 30),Z2009,Z2009⟩,(zu 57 1 [59,61,41] (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (R (zp true [11,47] [32] 0 0 (by decide)) u48 48) u112 112),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u22 Z1101 22),(R (R (R (zp true [22,41,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u120 Z2078 120),(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),(R u120 Z2078 120),(R u120 Z2078 120)⟩,bk107.2.2.2.1.2.2⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [7,31,37] [] 0 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1360,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1360,Z1360⟩,⟨bk45.1.2.1.2.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u30 30),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1585,(zp false [20,33] [40] 1 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [24,29,54] [] 0 0 (by decide)) u30 30),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 18 0 (by decide))⟩,⟨⟨Z750,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z750,Z750⟩,⟨Z1862,(R (zp false [3,29,57] [] 0 0 (by decide)) u30 30),Z1862,Z1862⟩,(R u120 (zu 54 1 [55,52,62] (by decide)) 120),(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [25,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1168,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1168,Z1168⟩,⟨Z2169,(zp false [9,20,24] [] 0 0 (by decide)),Z2169,Z2169⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨Z286,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z286,Z286⟩,⟨(R Z1411 u92 92),(zp false [3,33] [40] 1 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zu 63 0 [62,61,59] (by decide))⟩,⟨⟨Z500,(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z500,Z500⟩,⟨(R (R Z1624 u87 87) u93 93),(R (zp false [29,33] [40] 1 0 (by decide)) u30 30),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u30 30) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 25 5 (by decide))⟩,⟨⟨(R u16 Z794 16),(R (R (R (zp true [19,25,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨bk109.1.1.2.2.2.2,(zp false [5,17,20] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R u120 (R u88 (zu 55 1 [51,63,23] (by decide)) 88) 120),(zb 51 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (zp true [38,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1304,(zp true [26,59,62] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨bk43.1.2.2.1.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u30 30),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,bk45.2.2.1.2.2.2⟩,⟨⟨Z335,(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),Z335,Z335⟩,⟨Z1428,(zp false [5,53] [40] 1 0 (by decide)),Z1428,Z1428⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [20,24,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 0 0 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1742,(zp false [33,63] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨(R u120 Z2666 120),(R (zp false [29,33,54] [] 0 0 (by decide)) u30 30),(R u120 Z2666 120),(R u120 Z2666 120)⟩,(zb 31 1 (by decide))⟩,⟨⟨(R Z933 u84 84),(R (R (R (zp true [19,37,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1985,(zp false [5,20,57] [] 0 0 (by decide)),Z1985,Z1985⟩,(zu 57 0 [59,49,25] (by decide)),(zb 59 4 (by decide))⟩⟩,⟨⟨⟨Z176,(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),Z176,Z176⟩,⟨(R Z1333 u30 30),(zp true [31,41,59] [] 0 0 (by decide)),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨bk107.2.1.1.2.1.2,(zp false [17,24,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 61 1 [60,57,29] (by decide))⟩,⟨⟨(R u16 Z368 16),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R (zp false [17,29] [40] 1 0 (by decide)) u30 30),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [20,29,51] [] 0 0 (by decide)) u30 30),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 9 1 (by decide))⟩,⟨⟨(R Z613 u80 80),(R (R (R (zp true [14,22,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,18,29] [] 0 0 (by decide)) u30 30),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u22 Z2754 22),(zp false [33,39,63] [] 0 0 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩,(zb 38 0 (by decide))⟩,⟨⟨Z992,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u93 93),Z992,Z992⟩,⟨Z2022,(R (zp false [5,29,57] [] 0 0 (by decide)) u30 30),Z2022,Z2022⟩,(zu 57 1 [59,41,25] (by decide)),(zb 62 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zp true [7,31] [32] 0 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,(R (zp true [22,31,37] [] 0 0 (by decide)) u87 87),Z1003,Z1003⟩,⟨Z2046,(zp false [5,53,63] [] 0 0 (by decide)),Z2046,Z2046⟩,(zl 57 1 [56,59,61,49,25] (by decide))⟩,⟨⟨(R Z188 u84 84),(R (R (R (zp true [7,19,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1342,(zp true [31,59,61] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zu 61 1 [57,45,29] (by decide))⟩,⟨⟨Z386,(R (R (zp true [11,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z386,Z386⟩,⟨Z1574,(zp false [17,53] [40] 1 0 (by decide)),Z1574,Z1574⟩,⟨Z2522,(zp false [20,30,53] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 13 4 (by decide))⟩,⟨⟨Z618,(zp true [14,26,31] [] 0 0 (by decide)),Z618,Z618⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(R u120 (zu 53 1 [55,49,61] (by decide)) 120),(zb 39 1 (by decide))⟩⟩,⟨⟨⟨Z35,(zp true [14,26] [16] 1 0 (by decide)),Z35,Z35⟩,⟨(R (R (R u22 Z1119 22) u24 24) u30 30),(zp true [25,26,31] [] 0 0 (by decide)),(R (R (R u22 Z1119 22) u24 24) u30 30),(R (R (R u22 Z1119 22) u24 24) u30 30)⟩,⟨(R u120 Z2087 120),(R (zp false [6,29,54] [] 0 0 (by decide)) u30 30),(R u120 Z2087 120),(R u120 Z2087 120)⟩,bk107.2.2.2.2.2.1⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u48 48) u112 112),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1381,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u48 48) u112 112),Z1381,Z1381⟩,⟨bk109.1.2.2.2.1,(zp false [17,53,57] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨Z471,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),Z471,Z471⟩,⟨Z1590,(zp false [20,57] [40] 1 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.2.2.1.2.2,(zp false [24,51,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 21 1 (by decide))⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [14,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1884,(zp false [3,39,53] [] 0 0 (by decide)),Z1884,Z1884⟩,(R (zl 54 1 [52,50,62,38,22] (by decide)) u87 87),(zb 44 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [26,59] [32] 0 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u88 (R (R (R Z1248 u84 84) u86 86) u87 87) 88),(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),(R u88 (R (R (R Z1248 u84 84) u86 86) u87 87) 88),(R u88 (R (R (R Z1248 u84 84) u86 86) u87 87) 88)⟩,⟨Z2197,(R (zp false [9,24,29] [] 0 0 (by decide)) u30 30),Z2197,Z2197⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (zp true [11,14,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1417,(zp false [5,9] [40] 1 0 (by decide)),Z1417,Z1417⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [18,29,33] [] 0 0 (by decide)) u30 30),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zu 63 1 [62,61,59] (by decide))⟩,⟨⟨(R Z508 u78 78),(R (R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u48 48) u78 78) u93 93) u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1647 u24 24) u30 30),(R (zp false [29,54] [46] 0 1 (by decide)) u30 30),(R (R Z1647 u24 24) u30 30),(R (R Z1647 u24 24) u30 30)⟩,⟨Z2628,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z2628,Z2628⟩,(zb 26 4 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1955,(zp false [5,17,57] [] 0 0 (by decide)),Z1955,Z1955⟩,bk113.2.2.2.2.1.1,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨Z159,(R (R (zp true [47,61] [16] 1 0 (by decide)) u48 48) u112 112),Z159,Z159⟩,⟨Z1310,(R (R (R (zp true [28,37,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1310,Z1310⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [17,18,29] [] 0 0 (by decide)) u30 30),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R Z350 u87 87),(R (zp true [11,25,28] [] 0 0 (by decide)) u93 93),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1433,(zp false [9,20] [40] 1 0 (by decide)),Z1433,Z1433⟩,⟨(R u49 Z2505 49),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 0 4 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1770,(zp false [3,5,39] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk49.2.2.1.2.1,(R (zp false [29,39,63] [] 0 0 (by decide)) u30 30),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 33 0 (by decide))⟩,⟨⟨Z957,(R (R (R (zp true [19,47,59] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z957,Z957⟩,⟨Z1990,(zp false [5,24,63] [] 0 0 (by decide)),Z1990,Z1990⟩,(zl 57 0 [56,61,49,41,25] (by decide)),(zb 61 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u22 Z1044 22),(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z2050,(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),Z2050,Z2050⟩,(zl 57 1 [59,61,49,41,25] (by decide))⟩,⟨⟨(R Z192 u84 84),(R (R (R (zp true [7,22,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1352,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1352,Z1352⟩,⟨bk107.2.1.2.1.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨⟨(R u88 Z395 88),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1578,(R (zp false [18,29] [46] 0 1 (by decide)) u30 30),Z1578,Z1578⟩,⟨bk49.1.2.1.2.1,(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 14 4 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1849,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z1849,Z1849⟩,(R (zl 53 1 [52,49,61,37,21] (by decide)) u86 86),(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (R (zp true [19,47] [16] 1 0 (by decide)) u48 48) u84 84) u112 112),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1161,(R (zp true [25,28,59] [] 0 0 (by decide)) u93 93),Z1161,Z1161⟩,⟨Z2102,(zp false [9,17,24] [] 0 0 (by decide)),Z2102,Z2102⟩,(zu 59 0 [57,63,51] (by decide))⟩,⟨⟨(R u22 Z261 22),(R (R (zp true [7,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1386,(zp false [3,5] [40] 1 0 (by decide)),Z1386,Z1386⟩,⟨bk109.2.1.1.2.2.2,(zp false [18,20,30] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨Z478,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u78 78) u87 87),Z478,Z478⟩,⟨Z1605,(R (R (zp false [27,29] [46] 0 1 (by decide)) u30 30) u92 92),Z1605,Z1605⟩,⟨Z2575,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u30 30) u92 92),Z2575,Z2575⟩,(zb 22 4 (by decide))⟩,⟨⟨(R u16 Z780 16),(R (R (R (zp true [19,22,28] [] 0 0 (by decide)) u84 84) u87 87) u93 93),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1888,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),Z1888,Z1888⟩,(R u120 (R u88 (zu 55 1 [54,63,23] (by decide)) 88) 120),(zb 48 1 (by decide))⟩⟩,⟨⟨⟨Z88,(R (R (zp true [31,47] [16] 0 0 (by decide)) u48 48) u112 112),Z88,Z88⟩,⟨Z1276,(zp true [26,31,61] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨Z2204,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z2204,Z2204⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨Z310,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),Z310,Z310⟩,⟨Z1421,(R (zp false [5,29] [40] 1 0 (by decide)) u30 30),Z1421,Z1421⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [18,29,54] [] 0 0 (by decide)) u30 30),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zu 63 1 [62,59,31] (by decide))⟩,⟨⟨Z512,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z512,Z512⟩,⟨(R u88 Z1666 88),(R (zp false [29,63] [40] 1 0 (by decide)) u30 30),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R Z2650 u56 56),(R (zp false [29,30,51] [] 0 0 (by decide)) u30 30),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zb 28 1 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1962,(zp false [5,18,53] [] 0 0 (by decide)),Z1962,Z1962⟩,(zl 56 1 [57,58,60,40,24] (by decide)),(zb 57 3 (by decide))⟩⟩,⟨⟨⟨Z163,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z163,Z163⟩,⟨Z1317,(R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1317,Z1317⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [17,20,29] [] 0 0 (by decide)) u30 30),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨Z354,(zp true [11,26,31] [] 0 0 (by decide)),Z354,Z354⟩,⟨(R Z1487 u30 30),(zp false [9,39] [40] 1 0 (by decide)),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 3 2 (by decide))⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [14,19,22] [] 0 0 (by decide)) u84 84) u87 87),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1775,(zp false [3,9,39] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.2.2.2.1.1,(R (zp false [29,51,63] [] 0 0 (by decide)) u30 30),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 33 4 (by decide))⟩,⟨⟨Z982,(R (R (R (zp true [22,25,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z982,Z982⟩,⟨Z1994,(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),Z1994,Z1994⟩,(zu 57 1 [56,61,41] (by decide)),(zb 61 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [11,31] [32] 0 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R (R (zp true [22,37,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R (R Z2074 u48 48) u56 56),(zp false [6,24,54] [] 0 0 (by decide)),(R (R Z2074 u48 48) u56 56),(R (R Z2074 u48 48) u56 56)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u48 48) u112 112),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1356 u92 92),(R (R (zp true [37,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk45.2.1.1.1.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u30 30),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨bk1.2.2.2.1.2.1,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨Z1582,(R (zp false [20,29] [46] 0 0 (by decide)) u30 30),Z1582,Z1582⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [24,29,30] [] 0 0 (by decide)) u30 30),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 17 3 (by decide))⟩,⟨⟨(R Z696 u30 30),(R (R (zp true [14,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1858,(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),Z1858,Z1858⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u56 56),(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (R (zp true [22,47] [32] 0 1 (by decide)) u48 48) u87 87) u112 112),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1165,(zp true [25,31,61] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [9,17,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 59 0 [63,51,27] (by decide))⟩,⟨⟨(R u22 Z267 22),(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1408 u92 92),(zp false [3,20] [40] 1 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨Z488,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z488,Z488⟩,⟨(R (R Z1620 u87 87) u93 93),(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨bk49.2.1.1.2.2.1,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u30 30) u92 92),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zb 25 1 (by decide))⟩,⟨⟨(R u16 Z788 16),(R (R (R (R (zp true [19,22,47] [] 0 0 (by decide)) u48 48) u84 84) u87 87) u112 112),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨bk109.1.1.2.1.1,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(R u120 (R u88 (zu 55 1 [53,63,23] (by decide)) 88) 120),(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [35,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1284,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1284,Z1284⟩,⟨bk43.2.1.1.1.1,(R (zp false [9,29,33] [] 0 0 (by decide)) u30 30),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk45.2.2.2.1.1⟩,⟨⟨Z330,(R (R (R (zp true [11,19,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z330,Z330⟩,⟨Z1425,(zp false [5,33] [40] 1 0 (by decide)),Z1425,Z1425⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(R u120 (zu 63 1 [61,55,31] (by decide)) 120)⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [33,39] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u120 Z2659 120),(R (zp false [29,33,39] [] 0 0 (by decide)) u30 30),(R u120 Z2659 120),(R u120 Z2659 120)⟩,(zb 28 5 (by decide))⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1979,(zp false [5,20,30] [] 0 0 (by decide)),Z1979,Z1979⟩,(zu 57 0 [59,61,41] (by decide)),(zb 59 2 (by decide))⟩⟩,⟨⟨⟨Z167,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u78 78) u93 93),Z167,Z167⟩,⟨Z1327,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1327,Z1327⟩,⟨bk107.2.1.1.1.2.1,(zp false [17,20,57] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R (zl 61 0 [60,57,53,45,29] (by decide)) u30 30)⟩,⟨⟨(R u16 Z362 16),(R (R (R (zp true [11,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1558,(zp false [17,24] [46] 0 1 (by decide)),Z1558,Z1558⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [20,29,30] [] 0 0 (by decide)) u30 30),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 5 2 (by decide))⟩,⟨⟨Z593,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z593,Z593⟩,⟨Z1781,(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),Z1781,Z1781⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [29,54,63] [] 0 0 (by decide)) u30 30),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 35 2 (by decide))⟩,⟨⟨(R Z986 u84 84),(R (R (R (zp true [22,26,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2012,(R (zp false [5,29,51] [] 0 0 (by decide)) u30 30),Z2012,Z2012⟩,(zu 57 1 [59,61,25] (by decide)),(zb 62 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (zp true [11,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u22 Z1102 22),(R (R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2079,(R (zp false [6,29,33] [] 0 0 (by decide)) u30 30),Z2079,Z2079⟩,bk107.2.2.2.1.2.1⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u48 48) u112 112),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1361,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1361,Z1361⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [17,29,57] [] 0 0 (by decide)) u30 30),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1586,(zp false [20,39] [40] 1 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [24,29,57] [] 0 0 (by decide)) u30 30),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 18 1 (by decide))⟩,⟨⟨Z764,(R (R (zp true [14,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z764,Z764⟩,⟨Z1863,(R (zp false [3,29,63] [] 0 0 (by decide)) u30 30),Z1863,Z1863⟩,(R u120 (zu 54 1 [55,52,38] (by decide)) 120),(zb 42 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [26,28] [16] 1 0 (by decide)) u93 93),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R Z1169 u24 24),(R (R (zp true [25,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2175,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z2175,Z2175⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1412,(zp false [3,39] [40] 1 0 (by decide)),Z1412,Z1412⟩,⟨(R u109 Z2328 109),(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zu 63 0 [62,61,31] (by decide))⟩,⟨⟨Z501,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z501,Z501⟩,⟨Z1625,(R (zp false [29,51] [40] 1 0 (by decide)) u30 30),Z1625,Z1625⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 26 0 (by decide))⟩,⟨⟨(R (R u16 Z802 16) u48 48),(R (R (zp true [19,26,28] [] 0 0 (by decide)) u84 84) u93 93),(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨bk109.1.1.2.2.2.1,(zp false [5,17,24] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R u120 (R u88 (zu 55 1 [51,39,23] (by decide)) 88) 120),(zb 53 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [41,47] [16] 1 0 (by decide)) u48 48) u112 112),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1305 u93 93),(R (R (R (zp true [28,31,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [9,29,63] [] 0 0 (by decide)) u30 30),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,bk45.2.2.1.2.2.1⟩,⟨⟨Z341,(R (R (zp true [11,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z341,Z341⟩,⟨Z1429,(zp false [6,20] [40] 1 0 (by decide)),Z1429,Z1429⟩,⟨bk49.1.1.1.1.2.2,(zp false [20,24,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(m.conC 0 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1754,(zp false [39,51] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨(R u120 Z2671 120),(R (zp false [29,33,63] [] 0 0 (by decide)) u30 30),(R u120 Z2671 120),(R u120 Z2671 120)⟩,(zb 31 2 (by decide))⟩,⟨⟨(R Z934 u86 86),(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1986,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z1986,Z1986⟩,(zu 57 0 [59,41,25] (by decide)),(zb 59 5 (by decide))⟩⟩,⟨⟨⟨Z178,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u48 48) u112 112),Z178,Z178⟩,⟨Z1338,(zp true [31,41,61] [] 0 0 (by decide)),Z1338,Z1338⟩,⟨(R u107 Z2241 107),(zp false [17,24,53] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨(R u16 Z371 16),(zp true [11,31,59] [] 0 0 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R (zp false [17,29] [46] 0 1 (by decide)) u30 30),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [20,29,53] [] 0 0 (by decide)) u30 30),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 9 3 (by decide))⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨bk43.1.1.2.2.1.2,(zp false [3,18,39] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R Z2755 u56 56),(zp false [33,51,53] [] 0 0 (by decide)),(R Z2755 u56 56),(R Z2755 u56 56)⟩,(zb 38 2 (by decide))⟩,⟨⟨Z993,(R (R (R (R (zp true [22,28,47] [] 0 0 (by decide)) u48 48) u87 87) u93 93) u112 112),Z993,Z993⟩,⟨Z2026,(R (zp false [5,29,63] [] 0 0 (by decide)) u30 30),Z2026,Z2026⟩,(zu 57 1 [61,49,41] (by decide)),(zb 62 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [7,37] [32] 0 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1004,(R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1004,Z1004⟩,⟨Z2047,(R (zp false [6,17,29] [] 0 0 (by decide)) u30 30),Z2047,Z2047⟩,(zl 57 1 [56,59,61,41,25] (by decide))⟩,⟨⟨Z189,(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),Z189,Z189⟩,⟨Z1343,(R (R (zp true [35,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1343,Z1343⟩,⟨bk43.2.2.1.1.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨(R u88 Z389 88),(R (R (zp true [11,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1575,(zp false [17,54] [40] 1 0 (by decide)),Z1575,Z1575⟩,⟨bk49.1.2.1.2.2.2,(zp false [20,30,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 13 5 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u48 48) u112 112),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(R u120 (zu 53 1 [55,49,37] (by decide)) 120),(zb 39 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [14,31] [32] 0 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R (R (R u22 Z1121 22) u24 24) u30 30),(R (R (zp true [25,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R (R u22 Z1121 22) u24 24) u30 30),(R (R (R u22 Z1121 22) u24 24) u30 30)⟩,⟨Z2088,(R (zp false [6,29,63] [] 0 0 (by decide)) u30 30),Z2088,Z2088⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk65.2.2.1.1.1,(zp true [7,37,59] [] 0 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1382,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u112 112),Z1382,Z1382⟩,⟨bk109.2.1.1.1.1,(zp false [17,57,63] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨Z472,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),Z472,Z472⟩,⟨Z1591,(zp false [20,63] [40] 1 0 (by decide)),Z1591,Z1591⟩,⟨bk113.2.1.1.1.1,(zp false [24,53,57] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 21 3 (by decide))⟩,⟨⟨Z776,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z776,Z776⟩,⟨Z1885,(zp false [3,39,57] [] 0 0 (by decide)),Z1885,Z1885⟩,(R u120 (zu 55 1 [54,53,51] (by decide)) 120),(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (R (zp true [28,47] [16] 1 0 (by decide)) u48 48) u93 93) u112 112),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1254,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1254,Z1254⟩,⟨Z2201,(zp false [9,24,53] [] 0 0 (by decide)),Z2201,Z2201⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92)⟩,⟨⟨Z300,(zp true [11,14,62] [] 0 0 (by decide)),Z300,Z300⟩,⟨Z1418,(zp false [5,17] [40] 1 0 (by decide)),Z1418,Z1418⟩,⟨bk45.2.1.2.1.1,(R (zp false [18,29,39] [] 0 0 (by decide)) u30 30),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(R u120 (zu 63 1 [62,61,55] (by decide)) 120)⟩,⟨⟨Z509,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),Z509,Z509⟩,⟨(R u88 Z1653 88),(R (zp false [29,57] [40] 0 0 (by decide)) u30 30),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨Z2637,(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),Z2637,Z2637⟩,(zb 26 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (R (zp true [19,28,47] [] 0 0 (by decide)) u48 48) u84 84) u93 93) u112 112),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1956,(zp false [5,17,63] [] 0 0 (by decide)),Z1956,Z1956⟩,bk113.2.2.2.1.2.1,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨Z160,(R (R (zp true [47,61] [32] 0 1 (by decide)) u48 48) u112 112),Z160,Z160⟩,⟨Z1311,(R (R (R (zp true [28,38,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1311,Z1311⟩,⟨bk107.2.1.1.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R Z351 u87 87),(R (R (zp true [11,25,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1434,(R (zp false [9,29] [40] 1 0 (by decide)) u30 30),Z1434,Z1434⟩,⟨bk113.1.1.1.2.1,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(m.conC 10 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u48 48) u78 78) u112 112),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1772,(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),Z1772,Z1772⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [29,51,53] [] 0 0 (by decide)) u30 30),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 33 1 (by decide))⟩,⟨⟨Z958,(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z958,Z958⟩,⟨Z1991,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z1991,Z1991⟩,(zu 57 1 [56,59,61] (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [11,19] [16] 1 0 (by decide)) u84 84),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1056,(R (R (R (zp true [22,35,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1056,Z1056⟩,⟨Z2056,(R (zp false [6,20,29] [] 0 0 (by decide)) u30 30),Z2056,Z2056⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R Z193 u84 84),(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1353,(R (R (zp true [37,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1353,Z1353⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨(R u88 Z398 88),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1579,(zp false [20,24] [40] 1 0 (by decide)),Z1579,Z1579⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 15 3 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [14,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1850,(R (zp false [3,29,30] [] 0 0 (by decide)) u30 30),Z1850,Z1850⟩,(m.sepC 54 (by decide)),(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (R (zp true [19,47] [32] 0 1 (by decide)) u48 48) u84 84) u112 112),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1162,(zp true [25,31,41] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 59 0 [57,63,27] (by decide))⟩,⟨⟨Z262,(R (R (zp true [7,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z262,Z262⟩,⟨Z1397,(zp false [3,17] [40] 1 0 (by decide)),Z1397,Z1397⟩,⟨bk109.2.1.1.1.2,(zp false [18,20,39] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨Z480,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),Z480,Z480⟩,⟨Z1608,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),Z1608,Z1608⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u30 30) u92 92),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 24 0 (by decide))⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [19,22,31] [] 0 0 (by decide)) u84 84) u87 87),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1889,(R (zp false [5,6,29] [] 0 0 (by decide)) u30 30),Z1889,Z1889⟩,(R u120 (R u88 (zu 55 1 [54,39,23] (by decide)) 88) 120),(zb 48 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (zp true [31,47] [16] 1 0 (by decide)) u48 48) u112 112),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1278,(zp true [26,31,62] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z2205,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2205,Z2205⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨Z320,(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),Z320,Z320⟩,⟨Z1422,(R (zp false [5,29] [46] 0 1 (by decide)) u30 30),Z1422,Z1422⟩,⟨bk109.2.1.2.1.2,(R (zp false [18,29,57] [] 0 0 (by decide)) u30 30),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(R u120 (zu 63 1 [62,55,31] (by decide)) 120)⟩,⟨⟨bk43.1.1.1.1.1,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R (R Z1674 u80 80) u92 92),(R (zp false [29,63] [46] 0 1 (by decide)) u30 30),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R Z2651 u56 56),(R (zp false [29,30,53] [] 0 0 (by decide)) u30 30),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 28 2 (by decide))⟩,⟨⟨Z883,(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),Z883,Z883⟩,⟨Z1965,(zp false [5,20,24] [] 0 0 (by decide)),Z1965,Z1965⟩,(m.sepC 57 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z164,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u48 48) u112 112),Z164,Z164⟩,⟨Z1321,(R (R (R (zp true [28,47,62] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1321,Z1321⟩,⟨bk107.1.2.2.1.1,(zp false [17,20,30] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u30 30)⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [11,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1488 u30 30),(zp false [17,18] [46] 0 1 (by decide)),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 3 4 (by decide))⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [14,19,28] [] 0 0 (by decide)) u84 84) u93 93),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1778,(zp false [3,17,18] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [29,53,54] [] 0 0 (by decide)) u30 30),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 33 5 (by decide))⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (zp true [22,25,59] [] 0 0 (by decide)) u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1995,(R (zp false [5,29,30] [] 0 0 (by decide)) u30 30),Z1995,Z1995⟩,(zu 57 1 [56,61,25] (by decide)),(zb 61 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (R (zp true [11,47] [16] 0 0 (by decide)) u48 48) u112 112),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R (R Z1093 u86 86) u93 93),(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R (R Z2075 u48 48) u56 56),(R (R (zp false [6,27,29] [] 0 0 (by decide)) u30 30) u92 92),(R (R Z2075 u48 48) u56 56),(R (R Z2075 u48 48) u56 56)⟩,bk107.2.2.2.2.1.1⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [7,28,37] [] 0 0 (by decide)) u93 93),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R Z1357 u92 92),(R (R (zp true [37,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [17,29,51] [] 0 0 (by decide)) u30 30),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.1,(R (R (zp true [13,14,28] [] 0 0 (by decide)) u78 78) u93 93),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1583,(R (zp false [20,29] [46] 0 1 (by decide)) u30 30),Z1583,Z1583⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [24,29,51] [] 0 0 (by decide)) u30 30),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 17 4 (by decide))⟩,⟨⟨Z724,(zp true [14,31,62] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1859,(R (zp false [3,29,53] [] 0 0 (by decide)) u30 30),Z1859,Z1859⟩,(R (zl 54 0 [55,52,62,38,22] (by decide)) u56 56),(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1166,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1166,Z1166⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨Z269,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z269,Z269⟩,⟨(R Z1409 u92 92),(R (zp false [3,29] [46] 0 1 (by decide)) u30 30),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.1.2.1.2.1,(R (zp false [18,24,29] [] 0 0 (by decide)) u30 30),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z489,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),Z489,Z489⟩,⟨(R Z1621 u93 93),(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨bk49.2.1.1.1.1,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u30 30) u92 92),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 25 2 (by decide))⟩,⟨⟨(R u16 Z789 16),(R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u87 87),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨bk109.1.1.2.2.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u30 30),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(R u120 (R u88 (zu 55 1 [53,39,23] (by decide)) 88) 120),(zb 51 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [37,47] [16] 1 0 (by decide)) u48 48) u112 112),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1301 u93 93),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [9,29,51] [] 0 0 (by decide)) u30 30),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk45.2.2.2.2.2.1⟩,⟨⟨Z331,(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),Z331,Z331⟩,⟨Z1426,(zp false [5,39] [40] 1 0 (by decide)),Z1426,Z1426⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [20,24,29] [] 0 0 (by decide)) u30 30),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(R u120 (zu 63 1 [59,55,31] (by decide)) 120)⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [33,51] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u120 Z2660 120),(R (zp false [29,33,51] [] 0 0 (by decide)) u30 30),(R u120 Z2660 120),(R u120 Z2660 120)⟩,(m.conC 5 (by decide))⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (R (R (zp true [19,35,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1981,(zp false [5,20,33] [] 0 0 (by decide)),Z1981,Z1981⟩,(zu 57 0 [59,61,25] (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨⟨Z172,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z172,Z172⟩,⟨(R Z1328 u30 30),(R (R (zp true [31,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u30 30)⟩,⟨⟨(R u16 Z364 16),(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨bk113.1.2.1.1.1,(R (zp false [20,29,33] [] 0 0 (by decide)) u30 30),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 6 5 (by decide))⟩,⟨⟨Z606,(R (R (zp true [14,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z606,Z606⟩,⟨Z1782,(zp false [3,17,51] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2731,(R (zp false [29,57,63] [] 0 0 (by decide)) u30 30),Z2731,Z2731⟩,(zb 35 3 (by decide))⟩,⟨⟨(R Z988 u87 87),(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2017,(R (zp false [5,29,53] [] 0 0 (by decide)) u30 30),Z2017,Z2017⟩,(zu 57 1 [59,49,41] (by decide)),(zb 62 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u22 Z1105 22),(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u120 Z2081 120),(R (zp false [6,29,39] [] 0 0 (by decide)) u30 30),(R u120 Z2081 120),(R u120 Z2081 120)⟩,bk107.2.2.2.1.1⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [7,35,37] [] 0 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1362,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1362,Z1362⟩,⟨(R u45 Z2312 45),(R (zp false [17,29,63] [] 0 0 (by decide)) u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1587,(zp false [20,51] [40] 1 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [24,29,63] [] 0 0 (by decide)) u30 30),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 18 2 (by decide))⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [14,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1866,(zp false [3,30,39] [] 0 0 (by decide)),Z1866,Z1866⟩,(R u120 (zu 54 1 [55,50,62] (by decide)) 120),(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [26,31] [16] 1 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z1170 u24 24),(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2176,(R (zp false [9,20,29] [] 0 0 (by decide)) u30 30),Z2176,Z2176⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨⟨(R Z296 u86 86),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1414,(zp false [3,51] [40] 1 0 (by decide)),Z1414,Z1414⟩,⟨bk45.2.1.2.2.1,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zu 63 0 [62,59,31] (by decide))⟩,⟨⟨Z505,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z505,Z505⟩,⟨(R u16 Z1631 16),(R (zp false [29,51] [46] 0 1 (by decide)) u30 30),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 26 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1943,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z1943,Z1943⟩,(R u120 (R u88 (zu 55 1 [63,39,23] (by decide)) 88) 120),(zb 53 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (zp true [41,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1306 u93 93),(R (zp true [28,31,61] [] 0 0 (by decide)) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2225 43),(zp false [9,53,57] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk109.2.2.2.1.2.2⟩,⟨⟨Z344,(R (zp true [11,22,37] [] 0 0 (by decide)) u87 87),Z344,Z344⟩,⟨Z1430,(R (zp false [6,29] [46] 0 1 (by decide)) u30 30),Z1430,Z1430⟩,⟨bk49.1.1.1.1.2.1,(zp false [20,24,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,(m.conC 1 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1755,(zp false [39,53] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨(R Z2678 u84 84),(R (zp false [29,39,51] [] 0 0 (by decide)) u30 30),(R Z2678 u84 84),(R Z2678 u84 84)⟩,(zb 31 3 (by decide))⟩,⟨⟨Z936,(R (R (R (zp true [19,38,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z936,Z936⟩,⟨Z1987,(R (zp false [5,24,29] [] 0 0 (by decide)) u30 30),Z1987,Z1987⟩,(zu 57 0 [61,41,25] (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨⟨Z180,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z180,Z180⟩,⟨Z1339,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1339,Z1339⟩,⟨bk43.2.1.2.1.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zu 61 1 [63,53,29] (by decide))⟩,⟨⟨Z380,(zp true [11,35,37] [] 0 0 (by decide)),Z380,Z380⟩,⟨(R (R Z1571 u78 78) u86 86),(zp false [17,30] [46] 0 1 (by decide)),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [20,29,54] [] 0 0 (by decide)) u30 30),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 13 0 (by decide))⟩,⟨⟨(R Z615 u92 92),(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u120 Z2762 120),(zp false [33,51,63] [] 0 0 (by decide)),(R u120 Z2762 120),(R u120 Z2762 120)⟩,(zb 38 3 (by decide))⟩,⟨⟨Z997,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u87 87) u93 93),Z997,Z997⟩,⟨Z2032,(zp false [5,30,53] [] 0 0 (by decide)),Z2032,Z2032⟩,(zu 57 1 [61,49,25] (by decide)),(zb 63 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
