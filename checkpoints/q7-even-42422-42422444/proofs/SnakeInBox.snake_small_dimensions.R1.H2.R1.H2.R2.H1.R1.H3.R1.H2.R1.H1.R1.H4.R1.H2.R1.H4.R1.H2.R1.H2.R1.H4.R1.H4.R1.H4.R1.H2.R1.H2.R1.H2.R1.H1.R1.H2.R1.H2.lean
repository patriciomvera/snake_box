import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s34920 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3326251) (lf 8560172033800502018062) (lf 1155209)) (node (lf 24741897609229) (lf 7379535382582227583000) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 9298122878036193493036) (lf 1630279) (lf 1630279)) (node (lf 1777825) (lf 93467145748502) (lf 1777825) (lf 1777825))) (node (node (lf 113261375897743) (lf 3408225) (lf 9224480003735157653524) (lf 113261375897743)) (node (lf 11879702697) (lf 7822230220953321111580) (lf 11879702697) (lf 11879702697)) (node (lf 100344827939109294114947084) (lf 7379535399074901999670) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177937) (lf 1157536166317735978) (lf 16175177937) (lf 16175177937))) (node (node (lf 50029859676187) (lf 6862873421732043227152) (lf 7305676355290286866468) (lf 50029859676187)) (node (lf 3825639465) (lf 8043600158137004769310) (lf 3825639465) (lf 3825639465)) (node (lf 102762974726248130400518164) (lf 9298077857433082495048) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445854497302812229816) (lf 17248977012) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 160532187643941) (lf 7600761203478323494936) (lf 8560181060790966075442) (lf 160532187643941)) (node (lf 12684992669) (lf 7822338313941447966760) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 137449759055994) (lf 6241869909) (lf 6241869909)) (node (lf 3252619) (lf 78074720927756) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188972293469110281) (lf 3522875) (lf 801722100888027156) (lf 1188972293469110281)) (node (lf 130304812884139) (lf 8043699234030272217112) (lf 130304812884139) (lf 130304812884139)) (node (lf 57729796874311) (lf 8043735274921919152174) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803241) (lf 891797397272313882) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7674638256168252850316) (lf 3178861) (lf 882798990016725014) (lf 7674638256168252850316)) (node (lf 12550840499) (lf 9150422815860589019164) (lf 12550840499) (lf 12550840499)) (node (lf 8707854109071898083468) (lf 9298077847537477845046) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727329169461) (lf 1044932977064558625) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119859250970779) (lf 9150287701274697891856) (lf 111061680865316) (lf 119859250970779)) (node (lf 67624059232299) (lf 8043735266125826129950) (lf 67624059232299) (lf 67624059232299)) (node (lf 12617996333166656798742) (lf 8043735291414593568844) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 13946306040904549089338) (lf 7453115184498247565320) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1384489) (lf 8043492068447412797464) (lf 111063828348996) (lf 1384489)) (node (lf 12819325087) (lf 9298275998224501112872) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 1157509776025010188) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 9002749775282748817420) (lf 3326221) (lf 3326221)))) (node (node (node (lf 42334217707533) (lf 3227975) (lf 6567788569145960087572) (lf 42334217707533)) (node (lf 26941189316623) (lf 9371927857734559154200) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035209) (lf 7896044232040197341236) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727060930637) (lf 1157532867380150308) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46732801187861) (lf 3277175) (lf 1107994367903711254) (lf 46732801187861)) (node (lf 101716973740181) (lf 9371900838335818137628) (lf 101716973740181) (lf 101716973740181)) (node (lf 14966972615) (lf 9372062982216054931510) (lf 14966972615) (lf 14966972615)) (node (lf 66528440148023) (lf 1157559257807093828) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1302559) (lf 7379472327789397770256) (lf 127554489745446) (lf 1302559)) (node (lf 103916399583387) (lf 8855211866882985787432) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385241) (lf 8043744303011894837332) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658288700) (lf 9224065665972369047560) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 97318121824393) (lf 7600833261072361553944) (lf 9224480031222948347974) (lf 97318121824393)) (node (lf 466993) (lf 9371756731943835041836) (lf 466993) (lf 466993)) (node (lf 14967070927) (lf 1157552656979132428) (lf 14967070927) (lf 14967070927)) (node (lf 3522841) (lf 135249326424076) (lf 3522841) (lf 3522841)))) (node (node (node (lf 25840603766799) (lf 3490125) (lf 9076680871163843870740) (lf 25840603766799)) (node (lf 11745452175) (lf 7822176177757792567324) (lf 11745452175) (lf 11745452175)) (node (lf 119860593524939) (lf 7822347327737772490804) (lf 119860593524939) (lf 119860593524939)) (node (lf 1135039063399170220) (lf 1157518573862993958) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 3691241495) (lf 3473789) (lf 93468823470106) (lf 3691241495)) (node (lf 65424633159703) (lf 6641602572536254922782) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027448525) (lf 9298113878533520130106) (lf 14027448525) (lf 14027448525)) (node (lf 1144050661371592886) (lf 13556596769) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 999903581619609754) (lf 9371864802941729341456) (lf 8560181056392919564330) (lf 999903581619609754)) (node (lf 4094124077) (lf 8855256902879259574312) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978075) (lf 9150666044325327929434) (lf 67626206978075) (lf 67626206978075)) (node (lf 14093889002893577470014) (lf 9002812823478508863496) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 58827026571307) (lf 7379508360984463310872) (lf 58827026571307) (lf 58827026571307)) (node (lf 1515681) (lf 7896107278036934131756) (lf 1515681) (lf 1515681)) (node (lf 729169) (lf 801722100888117268) (lf 729169) (lf 729169)) (node (lf 3309861) (lf 1044913185855029262) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1220749) (lf 3506477) (lf 8560181040999756775438) (lf 1220749)) (node (lf 26941055082509) (lf 8043618169236979400728) (lf 26941055082509) (lf 26941055082509)) (node (lf 179226167328839) (lf 9150666019036560490540) (lf 179226167328839) (lf 179226167328839)) (node (lf 2900074) (lf 1318934) (lf 2900074) (lf 2900074))) (node (node (lf 44531361898509) (lf 3514795) (lf 10334978070) (lf 44531361898509)) (node (lf 11879686289) (lf 9371756723147742019612) (lf 11879686289) (lf 11879686289)) (node (lf 112713566560397) (lf 8043618185729653817398) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445818463007429755056) (lf 1157554858015686698) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3959676955) (lf 7895891089861657165840) (lf 9224137738959569895460) (lf 3959676955)) (node (lf 8120639529) (lf 7822257243650597011486) (lf 8120639529) (lf 8120639529)) (node (lf 1098999269854716100) (lf 9371900862525073948744) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 69827377979499) (lf 1157554862176436328) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 12148088997) (lf 8855139800492854706200) (lf 9002920932959310135346) (lf 12148088997)) (node (lf 4228341815) (lf 9371864816135868874792) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 1157506477221642248) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 7453151215494289850380) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11342585993) (lf 3440961) (lf 9932292116) (lf 11342585993)) (node (lf 130304812884133) (lf 7896134288639582126104) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120437257) (lf 9298140893534214635566) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355549880488) (lf 10805788698) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 221205) (lf 3285391) (lf 1044928579017981974) (lf 221205)) (node (lf 33538661834789) (lf 7896107269240841109532) (lf 33538661834789) (lf 33538661834789)) (node (lf 52232104534087) (lf 7896161326730020814902) (lf 52232104534087) (lf 52232104534087)) (node (lf 1675407238955171892) (lf 1107983372787269665) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 85835946946058649289785356) (lf 6641539514444890226704) (lf 129753378816036) (lf 85835946946058649289785356)) (node (lf 34638576050203) (lf 8855419026968287068190) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060287959238) (lf 9298122895628379537484) (lf 122060287959238) (lf 122060287959238)) (node (lf 16980599003) (lf 78074452492296) (lf 16980599003) (lf 16980599003))) (node (node (lf 57727112241189) (lf 9371657641756916432920) (lf 129755526299716) (lf 57727112241189)) (node (lf 17114325175) (lf 7600842279266732589100) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 1157518572118163468) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 7453286323483111211020) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1207006484530167821) (lf 3408201) (lf 7231889370199221420052) (lf 1207006484530167821)) (node (lf 11142112670088899674150) (lf 6346391615862070296604) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 8560262138234951729288) (lf 7527172400960118521908) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429788193594314408012) (lf 11006148641) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 117110136316053) (lf 3424633) (lf 1126010965704917014) (lf 117110136316053)) (node (lf 134702859460773) (lf 8855419025868775440412) (lf 134702859460773) (lf 134702859460773)) (node (lf 8191291231262545068174) (lf 8043681238323460374586) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1684412239320891446) (lf 1157562556342026308) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 34636696870927) (lf 8855211853688846254096) (lf 137450094542886) (lf 34636696870927)) (node (lf 138001528610987) (lf 7379508369780556333096) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564384981) (lf 9371927890719907987540) (lf 14564384981) (lf 14564384981)) (node (lf 139105067180221) (lf 8707601867903835865096) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 128104447402121) (lf 9150359763266782461976) (lf 135253487173706) (lf 128104447402121)) (node (lf 1056817) (lf 7896026213243641315372) (lf 1056817) (lf 1056817)) (node (lf 17114587351) (lf 1125988426924900364) (lf 17114587351) (lf 17114587351)) (node (lf 3473693) (lf 6272559595874242691086) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1215997190170869775) (lf 3391829) (lf 9076689878363098628116) (lf 1215997190170869775)) (node (lf 7010555477762724118670) (lf 6715389547731715719196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 7896161325630509187124) (lf 1679437) (lf 1679437)) (node (lf 17114456239) (lf 11140382753) (lf 17114456239) (lf 17114456239))) (node (node (lf 1253401) (lf 3383707) (lf 9224173762259030786074) (lf 1253401)) (node (lf 135802102669479) (lf 9297933719155262193694) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027432137) (lf 9371909862027747311674) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955258445950812216) (lf 1062960569982205985) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270367) (lf 9298122862643030704144) (lf 129753781469226) (lf 270367)) (node (lf 4094074909) (lf 7896044225443127574568) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357895706) (lf 9372063002007264231514) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445881521099733975230) (lf 108860778528776) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1342130966965354539) (lf 8043591147639215128600) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 2105505) (lf 9298059827641410191404) (lf 2105505) (lf 2105505)) (node (lf 106390194915959185433296928) (lf 9932382228) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227943) (lf 91268994875406) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1613973) (lf 3473717) (lf 127552879132686) (lf 1613973)) (node (lf 90673421238059478307651596) (lf 7822320290746845429784) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13826064583) (lf 9372080991117006307372) (lf 13826064583) (lf 13826064583)) (node (lf 62129453998121) (lf 141303082745878) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82209907429036952849072140) (lf 3228003) (lf 909817289648668694) (lf 82209907429036952849072140)) (node (lf 16174686353) (lf 7822239228152575868956) (lf 16174686353) (lf 16174686353)) (node (lf 130306960629957) (lf 8043681236124437119030) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056439) (lf 1157532868319674418) (lf 2056439) (lf 2056439))) (node (node (lf 102815008792731) (lf 9297843639466133225488) (lf 8707664933691781955620) (lf 102815008792731)) (node (lf 12416639129) (lf 9297996769550045495326) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269653250196) (lf 8855419050058031251528) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727732002875) (lf 1157559260491448428) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 161631296618535) (lf 6198817661073102192664) (lf 134152364916786) (lf 161631296618535)) (node (lf 4228309039) (lf 8043744278822639026216) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 1157533965012746248) (lf 6241755165) (lf 6241755165)) (node (lf 3383707) (lf 765688905285681164) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13490266249) (lf 3547567) (lf 6125012668180596998164) (lf 13490266249)) (node (lf 8707709976289488486564) (lf 8043735262827291246616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99135754527527676485877768) (lf 7527091336166825705524) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8255283307) (lf 1157559254988521498) (lf 8255283307) (lf 8255283307))) (node (node (lf 417819) (lf 3482023) (lf 1062947375842476054) (lf 417819)) (node (lf 64325255864357) (lf 7896125283639350624284) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322848423588720623686) (lf 9150548930943806783542) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16443416757) (lf 1157533969039278148) (lf 16443416757) (lf 16443416757))) (node (node (lf 85837127663781805736230924) (lf 7822131135164449013776) (lf 9224434976534976888868) (lf 85837127663781805736230924)) (node (lf 67623924949035) (lf 9298239963929923944478) (lf 67623924949035) (lf 67623924949035)) (node (lf 135254830145734) (lf 9298276018015710412876) (lf 135254830145734) (lf 135254830145734)) (node (lf 17114816699) (lf 6567707497755597504520) (lf 17114816699) (lf 17114816699))) (node (node (lf 31338833158153) (lf 7527028270378879615000) (lf 111063962566726) (lf 31338833158153)) (node (lf 9371806279240076607646) (lf 7527082324569524437036) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087583) (lf 882782497342234636) (lf 6376087583) (lf 6376087583)) (node (lf 3522833) (lf 107761535320076) (lf 3522833) (lf 3522833)))) (node (node (node (lf 95118293082253) (lf 3539273) (lf 9224137730163476873236) (lf 95118293082253)) (node (lf 11879702699) (lf 7822131141761518780444) (lf 11879702699) (lf 11879702699)) (node (lf 50033081294923) (lf 9150485879449511854132) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104396091597) (lf 1062939679260966945) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14295670933) (lf 3539321) (lf 16509747222) (lf 14295670933)) (node (lf 9002857885867424759956) (lf 9298239962830412316700) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7583965263) (lf 7896125300132025040954) (lf 7583965263) (lf 7583965263)) (node (lf 16712130743) (lf 17248600134) (lf 16712130743) (lf 16712130743))) (node (node (lf 52231030431767) (lf 7822230214356251344912) (lf 8560090984400371990570) (lf 52231030431767)) (node (lf 138001260044443) (lf 8043591156435308150824) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564368585) (lf 9298140915524447191126) (lf 14564368585) (lf 14564368585)) (node (lf 139104127525053) (lf 91268592222216) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6789194545579406164104) (lf 7379481339386699038744) (lf 135255500439656) (lf 6789194545579406164104)) (node (lf 1564849) (lf 7527109346167288709164) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 17248141326) (lf 17114587295) (lf 17114587295)) (node (lf 3408159) (lf 81373390077966) (lf 3408159) (lf 3408159)))) (node (node (node (lf 96217938927759) (lf 3424599) (lf 127553281785876) (lf 96217938927759)) (node (lf 7583703087) (lf 7895981168451274506268) (lf 7583703087) (lf 7583703087)) (node (lf 42336231399437) (lf 8043744285419708792884) (lf 42336231399437) (lf 42336231399437)) (node (lf 139654084542638) (lf 1157554857747251238) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 84628054252200188107194376) (lf 3506559) (lf 111061009776666) (lf 84628054252200188107194376)) (node (lf 9076653869361651925158) (lf 6862999530218191224862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14027399313) (lf 9371927876426256826426) (lf 14027399313) (lf 14027399313)) (node (lf 136905775554777) (lf 1157560357721391178) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1319071) (lf 6198808653873847435288) (lf 9076843012845057409066) (lf 1319071)) (node (lf 8389107741) (lf 9297996775047603634216) (lf 8389107741) (lf 8389107741)) (node (lf 138003407790235) (lf 9372081028500401651824) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056889) (lf 9224281838754483224584) (lf 1056889) (lf 1056889))) (node (node (lf 102266259734699) (lf 7379517368183718068248) (lf 102266259734699) (lf 102266259734699)) (node (lf 178125984563269) (lf 9371864818334892130348) (lf 178125984563269) (lf 178125984563269)) (node (lf 2105567) (lf 1044916484390002708) (lf 2105567) (lf 2105567)) (node (lf 3408169) (lf 7231925395697705566222) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 22541666230281) (lf 3522871) (lf 137448483930126) (lf 22541666230281)) (node (lf 103915460059301) (lf 9371846792941266337816) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535120453701) (lf 7822257252446690033710) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621357445551554600) (lf 1157515274522755098) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 97316511015049) (lf 3178857) (lf 909818389160312854) (lf 97316511015049)) (node (lf 3959857203) (lf 7600896313666168111132) (lf 3959857203) (lf 3959857203)) (node (lf 8117504253868195217548) (lf 9371846809433940754486) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007157) (lf 11945787425) (lf 2007157) (lf 2007157))) (node (node (lf 102265185861787) (lf 6862891436130552741904) (lf 7453376408669798318116) (lf 102265185861787)) (node (lf 12416524441) (lf 7822338308443889827870) (lf 12416524441) (lf 12416524441)) (node (lf 65427317907527) (lf 9372026963314640552008) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827243499579) (lf 1108019656671526945) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 100067236446375) (lf 7379409281792660979736) (lf 9003056040948131495986) (lf 100067236446375)) (node (lf 8523341871) (lf 9298140890235679752232) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 1157554855733985288) (lf 16980353243) (lf 16980353243)) (node (lf 3326217) (lf 6125057699778824273932) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110512261243017) (lf 3293509) (lf 8707556838504631844884) (lf 110512261243017)) (node (lf 8707709976289488437388) (lf 9298122867041077215256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035271) (lf 9297978767246163886132) (lf 128107132035271) (lf 128107132035271)) (node (lf 8255266859) (lf 801730896981164065) (lf 8255266859) (lf 8255266859))) (node (node (lf 5704687637) (lf 3277173) (lf 1126007667169984534) (lf 5704687637)) (node (lf 93091568025198314593337380) (lf 8043708243428550230044) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 13893198023) (lf 9298140897932261146678) (lf 13893198023) (lf 13893198023)) (node (lf 1135043461982617780) (lf 17248583748) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 8117288054694580748428) (lf 6346436645261274316816) (lf 8707664934791293583398) (lf 8117288054694580748428)) (node (lf 94905178124558541550600218) (lf 6715389554328785485864) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901719) (lf 9371900865823608832078) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084829) (lf 891787497707847688) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 89464347826477860678565896) (lf 6641602569237720039448) (lf 134153707094086) (lf 89464347826477860678565896)) (node (lf 1056831) (lf 8043591158634331406380) (lf 1056831) (lf 1056831)) (node (lf 8523604047) (lf 10805673996) (lf 8523604047) (lf 8523604047)) (node (lf 3408153) (lf 111060070252556) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13758734477) (lf 3293515) (lf 8560090972305744085012) (lf 13758734477)) (node (lf 96218744414351) (lf 6346436651858344083484) (lf 96218744414351) (lf 96218744414351)) (node (lf 1486246157188956235) (lf 7896125296833490157620) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 138554573168844) (lf 1157560355171254308) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 5838675991) (lf 3375485) (lf 90170288537626) (lf 5838675991)) (node (lf 30239992635415) (lf 6715371534432717832222) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436448785) (lf 7822347331036307374138) (lf 5436448785) (lf 5436448785)) (node (lf 17114783959) (lf 1157559257941311558) (lf 17114783959) (lf 17114783959))) (node (node (lf 105014032031887) (lf 9371765723749927010320) (lf 107763548586026) (lf 105014032031887)) (node (lf 9224218816401005428890) (lf 7379517376979811090472) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564270233) (lf 9372026971011221946454) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513899808129212) (lf 7231925392399170682888) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8560118009301034123400) (lf 8043564126041450856472) (lf 137454792163436) (lf 8560118009301034123400)) (node (lf 1548465) (lf 9297996777246626889772) (lf 1548465) (lf 1548465)) (node (lf 1056863) (lf 1125977980355747854) (lf 1056863) (lf 1056863)) (node (lf 3522847) (lf 693632409685639182) (lf 3522847) (lf 3522847)))) (node (node (node (lf 95668115996815) (lf 3490139) (lf 137448886583316) (lf 95668115996815)) (node (lf 3288670225) (lf 6715425576528734748700) (lf 3288670225) (lf 3288670225)) (node (lf 59928820162573) (lf 9298140896832749518900) (lf 59928820162573) (lf 59928820162573)) (node (lf 13577380161132188794928) (lf 1157562554328760358) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7969822190145161560200) (lf 6198790635077291409424) (lf 135250265948186) (lf 7969822190145161560200)) (node (lf 3825655861) (lf 8043591150937750011934) (lf 3825655861) (lf 3825655861)) (node (lf 64327135043605) (lf 9372062984415078187066) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641238713) (lf 17248878696) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1351717) (lf 6715317487938654404632) (lf 8560172053591711318066) (lf 1351717)) (node (lf 16980091067) (lf 7896107275837910876200) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029609626) (lf 141300398063649) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105593) (lf 135249057988616) (lf 2105593) (lf 2105593))) (node (node (lf 1417261) (lf 7896026202248525037592) (lf 1417261) (lf 1417261)) (node (lf 13758963909) (lf 8043735273822407524396) (lf 13758963909) (lf 13758963909)) (node (lf 2105565) (lf 1157560354097512468) (lf 2105565) (lf 2105565)) (node (lf 3162411) (lf 9002812826777043746830) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 1220745) (lf 3391789) (lf 9076680867865308987406) (lf 1220745)) (node (lf 59926403964965) (lf 7527109335172172431384) (lf 59926403964965) (lf 59926403964965)) (node (lf 47834058006599) (lf 9371909854331165917228) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105553) (lf 141298653020182) (lf 2105553) (lf 2105553))) (node (node (lf 1187857) (lf 3440993) (lf 747682203089190934) (lf 1187857)) (node (lf 11879702673) (lf 7896017197248293535772) (lf 11879702673) (lf 11879702673)) (node (lf 100344827939109294114897932) (lf 7527109351664846848054) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175177905) (lf 11408850977) (lf 16175177905) (lf 16175177905))) (node (node (lf 3959660571) (lf 7526956208386795044880) (lf 7453250307880231714852) (lf 3959660571)) (node (lf 3825639449) (lf 9297978755151535980574) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771141) (lf 9371864833728054919240) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445854497302006923448) (lf 17248993398) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 160532187676709) (lf 7822122132363240767512) (lf 9224263847445717893170) (lf 160532187676709)) (node (lf 16980091053) (lf 7896125290236420390952) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 630578723279699976) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 6051198665889813790732) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188989886728896521) (lf 3350935) (lf 882786895388655636) (lf 1188989886728896521)) (node (lf 130303739125901) (lf 9298077831044803428376) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120453641) (lf 9298113871936450363438) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789159081) (lf 1157533966220705818) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7674638256168252850312) (lf 3244397) (lf 891806189405683734) (lf 7674638256168252850312)) (node (lf 12550856883) (lf 9297996768450533867548) (lf 12550856883) (lf 12550856883)) (node (lf 1695823) (lf 9371864823832450269238) (lf 1695823) (lf 1695823)) (node (lf 1675407239156768852) (lf 1157552659529269298) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1286173) (lf 6198817656675055681552) (lf 8707773020082839044132) (lf 1286173)) (node (lf 67624059232283) (lf 9298113863140357341214) (lf 67624059232283) (lf 67624059232283)) (node (lf 12618104422856315822102) (lf 9298113888429124780108) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 17114833147) (lf 76974940848136) (lf 17114833147) (lf 17114833147))) (node (node (lf 26940786663461) (lf 8855148807692109463576) (lf 9002920942854914785348) (lf 26940786663461)) (node (lf 17114325179) (lf 9372062974519473537064) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 738667307118895116) (lf 16980353229) (lf 16980353229)) (node (lf 3211535) (lf 91268860657676) (lf 3211535) (lf 3211535)))) (node (node (node (lf 42334217805837) (lf 3260743) (lf 7453232284685629177876) (lf 42334217805837)) (node (lf 34637770743847) (lf 9372026936926361485336) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262142083443769540) (lf 8043618184630142189620) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68727060930605) (lf 891802890870751265) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339658901) (lf 3342711) (lf 1126008766681628694) (lf 99516339658901)) (node (lf 103915996995749) (lf 8043744272225569259548) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609439662223) (lf 9372080996614564446262) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826975031351) (lf 1107993268392067105) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 17044242358287) (lf 7822194185559232315408) (lf 129753513033766) (lf 17044242358287)) (node (lf 138001394393259) (lf 9371720700947792756776) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901705) (lf 9298122900026426048596) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672121417788) (lf 6567779555349635563528) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 128104984289447) (lf 7822194189957278826520) (lf 127556905664586) (lf 128104984289447)) (node (lf 466977) (lf 7379517379178834346028) (lf 466977) (lf 466977)) (node (lf 17114587355) (lf 1062926485121409036) (lf 17114587355) (lf 17114587355)) (node (lf 3375389) (lf 137448349712396) (lf 3375389) (lf 3375389)))) (node (node (node (lf 43432789811215) (lf 3539277) (lf 9224254823753788719124) (lf 43432789811215)) (node (lf 105015105872015) (lf 7895963154052764991516) (lf 105015105872015) (lf 105015105872015)) (node (lf 13826097355) (lf 7896134304032744914996) (lf 13826097355) (lf 13826097355)) (node (lf 17114734799) (lf 1157522971909570598) (lf 17114734799) (lf 17114734799))) (node (node (lf 5838725143) (lf 3506557) (lf 9224137733462011756570) (lf 5838725143)) (node (lf 93696104730989123407855638) (lf 6862963501421172195358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027448521) (lf 9371900854828492554298) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 13557047370) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104910) (lf 7822347307946563190800) (lf 9224263843047671382058) (lf 8191210140627843104910)) (node (lf 4094124061) (lf 9150404808059149271080) (lf 4094124061) (lf 4094124061)) (node (lf 67626341195803) (lf 9298239996915272777818) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711704186634616894) (lf 9224173752363426136072) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1342104577880981547) (lf 7527082313574408159256) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 2105529) (lf 8043681230626878980140) (lf 2105529) (lf 2105529)) (node (lf 1056857) (lf 801722106189856788) (lf 1056857) (lf 1056857)) (node (lf 3326245) (lf 6567734522651896659982) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1351821) (lf 3359023) (lf 9076689875064563744782) (lf 1351821)) (node (lf 33538124849165) (lf 9297996766251510611992) (lf 33538124849165) (lf 33538124849165)) (node (lf 118211393167559) (lf 9372026947921477763116) (lf 118211393167559) (lf 118211393167559)) (node (lf 1908841) (lf 1056790) (lf 1908841) (lf 1908841))) (node (node (lf 26939175837705) (lf 3539297) (lf 747687700647411734) (lf 26939175837705)) (node (lf 16174686381) (lf 6863008536317934354460) (lf 16174686381) (lf 16174686381)) (node (lf 130306960629963) (lf 7527172402059630149686) (lf 130306960629963) (lf 130306960629963)) (node (lf 2023669) (lf 1157559256062263338) (lf 2023669) (lf 2023669))) (node (node (lf 6107160603) (lf 8043465042451602014224) (lf 7231925407792333471780) (lf 6107160603)) (node (lf 8120639513) (lf 8043618172535514284062) (lf 8120639513) (lf 8120639513)) (node (lf 990910679573102740) (lf 9150548940839411433544) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 69827377979483) (lf 1157559260223012968) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12148121765) (lf 9150287705672744402968) (lf 9224281861844227407922) (lf 12148121765)) (node (lf 4228341807) (lf 7896161319033439420456) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 1157516372826439688) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 81373255860236) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13490069641) (lf 3473729) (lf 1044916484389912596) (lf 13490069641)) (node (lf 130303739076749) (lf 9298086838244058185752) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 9372080992216517935150) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957033337000) (lf 17248239642) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 417813) (lf 3408241) (lf 1125993373518610454) (lf 417813)) (node (lf 29140480991253) (lf 9298059818845317169180) (lf 29140480991253) (lf 29140480991253)) (node (lf 43435743043599) (lf 9298113876334496874550) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980582645) (lf 1157560356110778418) (lf 16980582645) (lf 16980582645))) (node (node (lf 85837127537679366701088780) (lf 6862900443329807499280) (lf 134151425392676) (lf 85837127537679366701088780)) (node (lf 67624193450027) (lf 9150566932148176764958) (lf 67624193450027) (lf 67624193450027)) (node (lf 135254830153943) (lf 9298140910026889052236) (lf 135254830153943) (lf 135254830153943)) (node (lf 16980598971) (lf 8559928836122088685576) (lf 16980598971) (lf 16980598971))) (node (node (lf 57727112241161) (lf 6346436649659320827928) (lf 134153572876356) (lf 57727112241161)) (node (lf 12819226783) (lf 6715425585324827770924) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 801717702841606156) (lf 6376087639) (lf 6376087639)) (node (lf 3440913) (lf 97865930522636) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10537279629) (lf 3424585) (lf 7305676346494193844244) (lf 10537279629)) (node (lf 11142112670088899641358) (lf 6641539521041959993372) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8560262142083443769480) (lf 7822320306140008218676) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429788193594314407980) (lf 17248321572) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 12147990677) (lf 3449251) (lf 15570108438) (lf 12147990677)) (node (lf 134702322458773) (lf 9150566931048665137180) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712209) (lf 9298059835337991585850) (lf 1712209) (lf 1712209)) (node (lf 1684415537855774774) (lf 909835981346619425) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 52228882915343) (lf 9150359758868735950864) (lf 9224434977634488516646) (lf 52228882915343)) (node (lf 102816351084699) (lf 7527082322370501181480) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384969) (lf 9372026969911710318676) (lf 14564384969) (lf 14564384969)) (node (lf 139105067049149) (lf 9002749773083725561864) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 128105521160357) (lf 9297933715856727310360) (lf 137452510462026) (lf 128105521160357)) (node (lf 96718788214909369626001440) (lf 8043600165833586163756) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 1157562552583929868) (lf 14967038111) (lf 14967038111)) (node (lf 3490077) (lf 6567707501054132387854) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1216014782356914191) (lf 3424597) (lf 9224263830953043476500) (lf 1216014782356914191)) (node (lf 3288719405) (lf 7379472334386467536924) (lf 3288719405) (lf 3288719405)) (node (lf 59928820162635) (lf 8043735278220454035508) (lf 59928820162635) (lf 59928820162635)) (node (lf 17047617742) (lf 11141128230) (lf 17047617742) (lf 17047617742))) (node (node (lf 13745439023113) (lf 3408255) (lf 107762474844186) (lf 13745439023113)) (node (lf 105015642841255) (lf 8043564129339985739806) (lf 105015642841255) (lf 105015642841255)) (node (lf 16174948557) (lf 8855419042361449857082) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445145505848) (lf 1157554860163170378) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270365) (lf 9372026932528314974224) (lf 134151828045866) (lf 270365)) (node (lf 8389107765) (lf 8043618178033072422952) (lf 8389107765) (lf 8389107765)) (node (lf 121510733373595) (lf 9372081016405773746266) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105473) (lf 9224263824355973709832) (lf 2105473) (lf 2105473))) (node (node (lf 1342130966965370923) (lf 9297969744653746339864) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 9445588753034933305504) (lf 9371846803936382615596) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827037) (lf 10805739540) (lf 1827037) (lf 1827037)) (node (lf 3260711) (lf 6567806580245934718990) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1613989) (lf 3506485) (lf 129751902421006) (lf 1613989)) (node (lf 90673421238059478307602444) (lf 7896107267041817853976) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14362935495) (lf 7896017207143898185774) (lf 14362935495) (lf 14362935495)) (node (lf 66527500509225) (lf 141303619682326) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82209907429036952849072136) (lf 3260771) (lf 11006148630) (lf 82209907429036952849072136)) (node (lf 1466419) (lf 9297978754052024352796) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 8855337975369133785142) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 1157533967831318578) (lf 2023603) (lf 2023603))) (node (node (lf 120407194837147) (lf 9371630615761105649680) (lf 9002812838871671652388) (lf 120407194837147)) (node (lf 16711622839) (lf 9371783745845017919518) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834291348) (lf 9150566955237920948296) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727731871803) (lf 1157560360003092588) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 161631833489447) (lf 6346391613663047041048) (lf 135251876560946) (lf 161631833489447)) (node (lf 4228309023) (lf 9371909852132142661672) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 1157536164036034568) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 9395421196) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92919001391241) (lf 3178821) (lf 7231817312605183361044) (lf 92919001391241)) (node (lf 8707655931444491223180) (lf 9298113859841822457880) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 99135754527527676485861384) (lf 7600878312461798129716) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742795) (lf 1157562553523453978) (lf 7315742795) (lf 7315742795))) (node (node (lf 1234013787435221012) (lf 3506545) (lf 1125997771565187094) (lf 1234013787435221012)) (node (lf 64325524299813) (lf 8043699236229295472668) (lf 64325524299813) (lf 64325524299813)) (node (lf 12322848423588720590862) (lf 9298122883533751631926) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104933028053) (lf 1157536168062566468) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 86322065875085) (lf 8043492064049366286352) (lf 93469628776486) (lf 86322065875085)) (node (lf 67623924949019) (lf 9372026940224896368670) (lf 67623924949019) (lf 67623924949019)) (node (lf 1777753) (lf 9372062994310682837068) (lf 1777753) (lf 1777753)) (node (lf 1144052860663316666) (lf 81372987424776) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 57727112224777) (lf 7822176175558769311768) (lf 9224281872839343685702) (lf 57727112224777)) (node (lf 516153) (lf 7600869300864496861228) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 882782501436162060) (lf 6376054863) (lf 6376054863)) (node (lf 3358995) (lf 108861046964236) (lf 3358995) (lf 3358995)))) (node (node (node (lf 112710479126669) (lf 3162443) (lf 7231925398996240449556) (lf 112710479126669)) (node (lf 97318524477583) (lf 8043492070646436053020) (lf 97318524477583) (lf 97318524477583)) (node (lf 58829174317131) (lf 9298059832039456702516) (lf 58829174317131) (lf 58829174317131)) (node (lf 139104396091565) (lf 1157554857613033508) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 954862087519273109) (lf 3187075) (lf 16778215446) (lf 954862087519273109)) (node (lf 9002857885867424645268) (lf 9372026939125384740892) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436465169) (lf 8043699252721969889338) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672215) (lf 1157552660871446598) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 86441664369572614550798358) (lf 8043591143241168617488) (lf 9224173771055123808298) (lf 86441664369572614550798358)) (node (lf 9224227824150620029098) (lf 9150395800859894513704) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885013) (lf 9371927891819419615318) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513900345131228) (lf 9224119709167897591816) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8560118009301034123428) (lf 7527055291976643887128) (lf 137454523727976) (lf 8560118009301034123428)) (node (lf 1564833) (lf 7896044227642150830124) (lf 1564833) (lf 1564833)) (node (lf 778333) (lf 1157552657113350158) (lf 778333) (lf 778333)) (node (lf 3440927) (lf 8559955861018387841038) (lf 3440927) (lf 3440927)))) (node (node (node (lf 113810124972175) (lf 3473751) (lf 129752305074196) (lf 113810124972175)) (node (lf 3288703017) (lf 9371720694350722990108) (lf 3288703017) (lf 3288703017)) (node (lf 59929625469003) (lf 9298122882434240004148) (lf 59929625469003) (lf 59929625469003)) (node (lf 17047339182) (lf 1157559255793827878) (lf 17047339182) (lf 17047339182))) (node (node (lf 828750302635262088) (lf 3539327) (lf 127553684439066) (lf 828750302635262088)) (node (lf 1107989974287311026) (lf 7527082316872943042590) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16174948497) (lf 9298239979323086733370) (lf 16174948497) (lf 16174948497)) (node (lf 136905775456473) (lf 1126010965704917025) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319069) (lf 6346382606463792283672) (lf 7305793456577180106802) (lf 1319069)) (node (lf 12685107381) (lf 9371783751342576058408) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967399051466) (lf 9372081032898448162936) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1056881) (lf 127552476479496) (lf 1056881) (lf 1056881))) (node (node (lf 11678351531) (lf 7527091320773662916632) (lf 11678351531) (lf 11678351531)) (node (lf 178126521434181) (lf 7822347323339725979692) (lf 178126521434181) (lf 178126521434181)) (node (lf 1826977) (lf 1157552657516003348) (lf 1826977) (lf 1826977)) (node (lf 3424553) (lf 7453286324582622838798) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 40133852274697) (lf 3359035) (lf 9076842997451894620174) (lf 40133852274697)) (node (lf 95119232770189) (lf 7600977376260437671960) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166964805) (lf 8043618181331607306286) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621361843598065704) (lf 1157518573057687578) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 97316510998665) (lf 3211625) (lf 11140382742) (lf 97316510998665)) (node (lf 3959873587) (lf 7822257242551085383708) (lf 3959873587) (lf 3959873587)) (node (lf 8707800064226900869260) (lf 7600977392753112088630) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727597867093) (lf 11946696754) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 119857371906203) (lf 7379400270195359711248) (lf 108862657576996) (lf 119857371906203)) (node (lf 16711622825) (lf 8043699237328807100446) (lf 16711622825) (lf 16711622825)) (node (lf 65427317907479) (lf 9372062992111659581512) (lf 65427317907479) (lf 65427317907479)) (node (lf 67627146502203) (lf 1126034055449444385) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 11678318759) (lf 7526983234382605828120) (lf 9224471013028577312818) (lf 11678318759)) (node (lf 8523341855) (lf 9371927866530652176424) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 1157559253780561928) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 6567779557548658819084) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1155085) (lf 3342661) (lf 6567779561946705330196) (lf 1155085)) (node (lf 1433647) (lf 9371909843336049639448) (lf 1433647) (lf 1433647)) (node (lf 128106595147913) (lf 9371765743541136310324) (lf 128106595147913) (lf 128106595147913)) (node (lf 7181262891) (lf 801730902282879012) (lf 7181262891) (lf 7181262891))) (node (node (lf 29139004497941) (lf 3309941) (lf 13288128534) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 7896161312436369653788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 113813078204559) (lf 9371927874227233570870) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 1157552660737228868) (lf 2023543) (lf 2023543))) (node (node (lf 8117414157133615939732) (lf 7822176171160722800656) (lf 107763280150566) (lf 8117414157133615939732)) (node (lf 103916399648939) (lf 7527046293573482151976) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973401625) (lf 9298122896727891165262) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084797) (lf 909801896485765128) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 97318121824421) (lf 6715389545532692463640) (lf 135253218738246) (lf 97318121824421)) (node (lf 499769) (lf 8855247897879028072492) (lf 499769) (lf 499769)) (node (lf 6375989279) (lf 9396297740) (lf 6375989279) (lf 6375989279)) (node (lf 3424537) (lf 127552744914956) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112711552966797) (lf 3342667) (lf 9076599806370551054356) (lf 112711552966797)) (node (lf 11745452199) (lf 6641584557038233780252) (lf 11745452199) (lf 11745452199)) (node (lf 1486246157188972619) (lf 8043699249423435006004) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 138554573168812) (lf 1125990074983677985) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 30238650343447) (lf 3391869) (lf 6567788572444494970906) (lf 30238650343447)) (node (lf 65424633258023) (lf 7895963155152276619294) (lf 65424633258023) (lf 65424633258023)) (node (lf 7583965257) (lf 8043708259921224646714) (lf 7583965257) (lf 7583965257)) (node (lf 17114783927) (lf 1157560357452955718) (lf 17114783927) (lf 17114783927))) (node (node (lf 122606218076303) (lf 8043618164838932889616) (lf 9224254835848416624682) (lf 122606218076303)) (node (lf 9224227823600260169882) (lf 7527091329569755938856) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711884953) (lf 9298276023513268551766) (lf 16711884953) (lf 16711884953)) (node (lf 9445872510601273245884) (lf 7305712368694143107080) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8560118009301034107016) (lf 9297942723055982067736) (lf 135256305746036) (lf 8560118009301034107016)) (node (lf 1548449) (lf 9371783753541599313964) (lf 1548449) (lf 1548449)) (node (lf 761945) (lf 693635715132768276) (lf 761945) (lf 761945)) (node (lf 3178789) (lf 765690004797308942) (lf 3178789) (lf 3178789)))) (node (node (node (lf 113260302041231) (lf 3539291) (lf 9003056024455457079316) (lf 113260302041231)) (node (lf 7583703081) (lf 6862999529118679597084) (lf 7583703081) (lf 7583703081)) (node (lf 59928551661581) (lf 9371927873127721943092) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161131920359472) (lf 1157522972178006058) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1269787) (lf 6346364587667236257808) (lf 137449289236506) (lf 1269787)) (node (lf 3825655849) (lf 7527091324072197799966) (lf 3825655849) (lf 3825655849)) (node (lf 12544308438262711230532) (lf 9372080998813587701818) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136904835801273) (lf 15838576673) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 29140078370853) (lf 6862891440528599253016) (lf 9224254840246463135794) (lf 29140078370853)) (node (lf 12685058221) (lf 8043681228427855724584) (lf 12685058221) (lf 12685058221)) (node (lf 1126020867820175514) (lf 141300800765985) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2105585) (lf 137448081276936) (lf 2105585) (lf 2105585))) (node (node (lf 26941055131685) (lf 8043600154838469885976) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295834821) (lf 9298113870836938735660) (lf 14295834821) (lf 14295834821)) (node (lf 1810593) (lf 90162369667094) (lf 1810593) (lf 1810593)) (node (lf 3195179) (lf 9076599803072016171022) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 1351817) (lf 3440941) (lf 9224254820455253835790) (lf 1351817)) (node (lf 59927477723179) (lf 7822257240352062128152) (lf 59927477723179) (lf 59927477723179)) (node (lf 179225630408775) (lf 8855419034664868462636) (lf 179225630408775) (lf 179225630408775)) (node (lf 1712289) (lf 141300532297750) (lf 1712289) (lf 1712289))) (node (node (lf 9346855575561) (lf 3473761) (lf 765696601867108374) (lf 9346855575561)) (node (lf 16174686383) (lf 8043591149838238384156) (lf 16174686383) (lf 16174686383)) (node (lf 130306155323595) (lf 7822257256844736544822) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145169) (lf 17248370730) (lf 16175145169) (lf 16175145169))) (node (node (lf 6107144219) (lf 7600743184681767469072) (lf 93469494558756) (lf 6107144219)) (node (lf 8120639541) (lf 9371765731446508404766) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206597) (lf 7896161336625625464904) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445854496202495295672) (lf 16778215457) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 99517413531813) (lf 7895909108658213191704) (lf 111062620389426) (lf 99517413531813)) (node (lf 16980091037) (lf 8043699242826365239336) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 1157502079175065608) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 6567707499954620760076) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989886728962057) (lf 3375425) (lf 891794094777614356) (lf 1188989886728962057)) (node (lf 130304007577765) (lf 9371864807339775852568) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259986953) (lf 9371900848231422787630) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835670185) (lf 909811795781828634) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7674638256168252833928) (lf 3309933) (lf 909820588183601174) (lf 7674638256168252833928)) (node (lf 102266796671155) (lf 9371783744745506291740) (lf 102266796671155) (lf 102266796671155)) (node (lf 44535523139655) (lf 7822347328837284118582) (lf 44535523139655) (lf 44535523139655)) (node (lf 1675407239156768820) (lf 1157554858552557618) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 15944730714125) (lf 6346391609265000529936) (lf 9224281854147646013476) (lf 15944730714125)) (node (lf 34638576115755) (lf 8043744273325080887326) (lf 34638576115755) (lf 34638576115755)) (node (lf 103367511432038939215052822) (lf 9371900864724097204300) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204713140443) (lf 9224002615577585745928) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 31338833174565) (lf 9150296712871999160344) (lf 9224281871739832057924) (lf 31338833174565)) (node (lf 12819292335) (lf 9372080988917983051816) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 738678858970333196) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 93467883945996) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1207006483456327693) (lf 3293511) (lf 91269397528596) (lf 1207006483456327693)) (node (lf 25841409253391) (lf 9372062965723380514840) (lf 25841409253391) (lf 25841409253391)) (node (lf 7969930299079227113608) (lf 9297996781644673400884) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129722466349) (lf 1157533966891794468) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525703317) (lf 3375481) (lf 13556596758) (lf 117108525703317)) (node (lf 103915996995733) (lf 9298122869240100470812) (lf 103915996995733) (lf 103915996995733)) (node (lf 13893165199) (lf 7822320309438543102010) (lf 13893165199) (lf 13893165199)) (node (lf 1684415537923154006) (lf 1157560357318737988) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 34636696870935) (lf 7895981161854204739600) (lf 134151559610406) (lf 34636696870935)) (node (lf 105015911276715) (lf 7527055300772736909352) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973286937) (lf 9371909876321398472788) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792886373586534460) (lf 7453223270889304653832) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 101716168335497) (lf 7895981166252251250712) (lf 129755928952906) (lf 101716168335497)) (node (lf 1056825) (lf 7527091331768779194412) (lf 1056825) (lf 1056825)) (node (lf 14967070879) (lf 1157554856002420748) (lf 14967070879) (lf 14967070879)) (node (lf 3391773) (lf 666610811652964366) (lf 3391773) (lf 3391773)))) (node (node (node (lf 43433863553039) (lf 3359055) (lf 108861583835156) (lf 43433863553039)) (node (lf 12819226791) (lf 9371702679952213475356) (lf 12819226791) (lf 12819226791)) (node (lf 14631403723) (lf 9298086853637220974644) (lf 14631403723) (lf 14631403723)) (node (lf 17114734767) (lf 1157532867514368038) (lf 17114734767) (lf 17114734767))) (node (node (lf 5838921751) (lf 3539325) (lf 7231925402294775332890) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 7600833264370896437278) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16174948559) (lf 8043744288718243676218) (lf 16174948559) (lf 16174948559)) (node (lf 66528440393833) (lf 17248632906) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 999903581619609742) (lf 7896161305839299887120) (lf 111062083518506) (lf 999903581619609742)) (node (lf 8389107771) (lf 9371765736944066543656) (lf 8389107771) (lf 8389107771)) (node (lf 67626072629275) (lf 9372026973210245202010) (lf 67626072629275) (lf 67626072629275)) (node (lf 14093889002893577273406) (lf 107761266884616) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 10994736881380318609451) (lf 7822230218754297856024) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1450145) (lf 8855337969871575646252) (lf 1450145) (lf 1450145)) (node (lf 729121) (lf 1157522970701611028) (lf 729121) (lf 729121)) (node (lf 3162407) (lf 84671925010446) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1613965) (lf 3391797) (lf 9224263827654508593166) (lf 1613965)) (node (lf 59926403915789) (lf 9371783742546483036184) (lf 59926403915789) (lf 59926403915789)) (node (lf 117661570236615) (lf 9298276000423524368428) (lf 117661570236615) (lf 117661570236615)) (node (lf 66528037642313) (lf 2105366) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 44531361882121) (lf 3162467) (lf 765702099425329174) (lf 44531361882121)) (node (lf 11879653521) (lf 7379517370382741323804) (lf 11879653521) (lf 11879653521)) (node (lf 121509793849485) (lf 7822320307239519846454) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056437) (lf 1125993376136511530) (lf 2056437) (lf 2056437))) (node (node (lf 50031738740763) (lf 8855121781696298680336) (lf 7453286336677250744356) (lf 50031738740763)) (node (lf 12416639157) (lf 8855274911780210950174) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269854716052) (lf 9298122893429356281928) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 69827377979451) (lf 1157562558757945448) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 98967590600869) (lf 9297861658262689251352) (lf 127555295051826) (lf 98967590600869)) (node (lf 4228341791) (lf 8043735271623384268840) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 1157522969896304648) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 9002677717688710758412) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11342651529) (lf 3506497) (lf 1125981278890541076) (lf 11342651529)) (node (lf 130304812884109) (lf 9371873814539030609944) (lf 130304812884109) (lf 130304812884109)) (node (lf 99135754527527676485877828) (lf 6863008549512073887796) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136355079848104) (lf 1157552657918656538) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 221207) (lf 3441009) (lf 909824986230177814) (lf 221207)) (node (lf 64324987412517) (lf 9371846795140289593372) (lf 64324987412517) (lf 64324987412517)) (node (lf 52232104534031) (lf 9371900852629469298742) (lf 52232104534031) (lf 52232104534031)) (node (lf 16712114389) (lf 1125997774183022642) (lf 16712114389) (lf 16712114389))) (node (node (lf 85837127663781805736280084) (lf 7379409277394614468624) (lf 135250937036836) (lf 85837127663781805736280084)) (node (lf 67624193450011) (lf 9298140884738121613342) (lf 67624193450011) (lf 67624193450011)) (node (lf 135254427492550) (lf 9298239989218691383372) (lf 135254427492550) (lf 135254427492550)) (node (lf 139105067032763) (lf 6051198663690790535176) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 26940786647049) (lf 6641584554839210524696) (lf 135253084520516) (lf 26940786647049)) (node (lf 17114325167) (lf 6862999537914772619308) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 801717708143345676) (lf 6376087631) (lf 6376087631)) (node (lf 3457297) (lf 8560090967907697573900) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11611021453) (lf 3457353) (lf 7453250299084138692628) (lf 11611021453)) (node (lf 97318524510375) (lf 6862900449926877265948) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262142083443753096) (lf 7896107282434980642868) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429734148749316948012) (lf 1044925280483049505) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 14295474325) (lf 3473785) (lf 15838576662) (lf 14295474325)) (node (lf 6936804533563976614036) (lf 9298140883638609985564) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436465229) (lf 9371846811632964010042) (lf 5436465229) (lf 5436465229)) (node (lf 17114800375) (lf 1157536168196784198) (lf 17114800375) (lf 17114800375))) (node (node (lf 52231030431771) (lf 9297933711458680799248) (lf 7453286339975785627690) (lf 52231030431771)) (node (lf 138001260109995) (lf 7822230227550390878248) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711885015) (lf 9372081013107238862932) (lf 16711885015) (lf 16711885015)) (node (lf 139104664527037) (lf 9224110701968642834440) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 128104447385737) (lf 9371720692151699734552) (lf 129757942218856) (lf 128104447385737)) (node (lf 1564861) (lf 9371765739143089799212) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 1157506477624295438) (lf 17114587343) (lf 17114587343)) (node (lf 3522845) (lf 7231790287708884205582) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1216014783430656015) (lf 3539285) (lf 111060607123476) (lf 1216014783430656015)) (node (lf 3288719401) (lf 7527046286976412385308) (lf 3288719401) (lf 3288719401)) (node (lf 51132458688581) (lf 9298113875234985246772) (lf 51132458688581) (lf 51132458688581)) (node (lf 17047617710) (lf 17248337958) (lf 17047617710) (lf 17047617710))) (node (node (lf 84628054252200188107210772) (lf 3441023) (lf 9224254827052323602458) (lf 84628054252200188107210772)) (node (lf 135802505322663) (lf 9297942726354516951070) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027432081) (lf 9150566947541339553850) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955257345633878072) (lf 1098989367538040865) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270361) (lf 9372080975723843518480) (lf 135251339690026) (lf 270361)) (node (lf 4094009373) (lf 8855274917277769089064) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 9298276037806919712880) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056895) (lf 111059801817096) (lf 1056895) (lf 1056895))) (node (node (lf 102816082665643) (lf 9371756720948718764056) (lf 102816082665643) (lf 102816082665643)) (node (lf 1613893) (lf 7896125292435443646508) (lf 1613893) (lf 1613893)) (node (lf 1827033) (lf 9933168660) (lf 1827033) (lf 1827033)) (node (lf 3309863) (lf 7231889366900686536718) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 882795696851353736) (lf 3359031) (lf 134149948997646) (lf 882795696851353736)) (node (lf 97318390292645) (lf 8043681219631762702360) (lf 97318390292645) (lf 97318390292645)) (node (lf 14362984647) (lf 8043591159733843034158) (lf 14362984647) (lf 14362984647)) (node (lf 1621361844068098120) (lf 141303753916438) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 82209907429036952849055752) (lf 3309923) (lf 1125990074983677974) (lf 82209907429036952849055752)) (node (lf 32439284441139) (lf 9371765730346996776988) (lf 32439284441139) (lf 32439284441139)) (node (lf 130306960629901) (lf 9150485880549023481910) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056371) (lf 909824986230177825) (lf 2056371) (lf 2056371))) (node (node (lf 120409073885339) (lf 5829873768000938803216) (lf 9224173767756588924964) (lf 120409073885339)) (node (lf 12416622761) (lf 7822320294045380313118) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 9371927884122838220872) (lf 1761367) (lf 1761367)) (node (lf 69827243630683) (lf 1126029657402867745) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 161631833538599) (lf 6641539518842936737816) (lf 137450899849266) (lf 161631833538599)) (node (lf 8523341879) (lf 8855419032465845207080) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 17248092168) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 1125976880844029964) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110511187435657) (lf 3195205) (lf 7453178241490100633620) (lf 110511187435657)) (node (lf 8707709976289488486540) (lf 9371900836136794882072) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147973) (lf 7822239241346715402292) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742763) (lf 1157516374705487908) (lf 7315742763) (lf 7315742763))) (node (node (lf 1220629) (lf 3539313) (lf 891820483057057814) (lf 1220629)) (node (lf 64324987297813) (lf 9298077833243826683932) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448523) (lf 9371909859828724056118) (lf 14027448523) (lf 14027448523)) (node (lf 139104933028021) (lf 13153894433) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 103914386186389) (lf 8855148803294062952464) (lf 7453286337776762372134) (lf 103914386186389)) (node (lf 67623924883483) (lf 9372080983420424912926) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973401685) (lf 9372081008709192351820) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 9002677715489687502856) (lf 2072701) (lf 2072701))) (node (node (lf 89462576903014139050622984) (lf 7895963151853741735960) (lf 127556637229126) (lf 89462576903014139050622984)) (node (lf 516145) (lf 7822230229749414133804) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 1157532865769537548) (lf 8523604055) (lf 8523604055)) (node (lf 3424531) (lf 9076689873965052117004) (lf 3424531) (lf 3424531)))) (node (node (node (lf 112711552868493) (lf 3195211) (lf 7453286327881157722132) (lf 112711552868493)) (node (lf 11879702695) (lf 9297870667660967264284) (lf 11879702695) (lf 11879702695)) (node (lf 1486237360290627659) (lf 9371846808334429126708) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 132507057627309) (lf 1157559255659610148) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 2080579607) (lf 3219847) (lf 1126029657402867734) (lf 2080579607)) (node (lf 1499191) (lf 9372062967922403770396) (lf 1499191) (lf 1499191)) (node (lf 5436448841) (lf 9298077849736501100602) (lf 5436448841) (lf 5436448841)) (node (lf 140204444672183) (lf 1157554859894734918) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86441664369572614550798350) (lf 9371756716550672252944) (lf 7305793452179133595690) (lf 86441664369572614550798350)) (node (lf 9224227824150620029082) (lf 9371756729744811786280) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368537) (lf 9150666042126304673878) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513900345131196) (lf 7305676339897124077576) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8560081976655523119240) (lf 7822203197156533583896) (lf 134156257230956) (lf 8560081976655523119240)) (node (lf 2105535) (lf 8043618180232095678508) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 1157554856136638478) (lf 778329) (lf 778329)) (node (lf 3473695) (lf 9002677718788222386190) (lf 3473695) (lf 3473695)))) (node (node (node (lf 113811198713999) (lf 3359067) (lf 134150351650836) (lf 113811198713999)) (node (lf 3288702993) (lf 6715398554930970476572) (lf 3288702993) (lf 3288702993)) (node (lf 59928551710733) (lf 9371909858729212428340) (lf 59928551710733) (lf 59928551710733)) (node (lf 1974385) (lf 1157560355305472038) (lf 1974385) (lf 1974385))) (node (node (lf 972878685320454292) (lf 5756068777307456864272) (lf 129752707727386) (lf 972878685320454292)) (node (lf 1107989974287311014) (lf 7822230222052832739358) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1744981) (lf 9372026955618059157562) (lf 1744981) (lf 1744981)) (node (lf 136905775456441) (lf 1157562556744679498) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319065) (lf 6420169582758764707864) (lf 7453367409167124955186) (lf 1319065)) (node (lf 12685107373) (lf 7527172394363048755240) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253801626) (lf 141296371245064) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2105599) (lf 129751499767816) (lf 2105599) (lf 2105599))) (node (node (lf 12483657899) (lf 7600878297068635340824) (lf 12483657899) (lf 12483657899)) (node (lf 178126521466949) (lf 8043708252224643252268) (lf 178126521466949) (lf 178126521466949)) (node (lf 1810649) (lf 1157554856539291668) (lf 1810649) (lf 1810649)) (node (lf 3457321) (lf 97866064740366) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 40134926016521) (lf 3391803) (lf 747678904554274836) (lf 40134926016521)) (node (lf 130303739125925) (lf 7822338305145354944536) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259987013) (lf 8043699246124900122670) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196226605859799080) (lf 1157522971104264218) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 6493974569610265067656) (lf 3309929) (lf 1062940778772611094) (lf 6493974569610265067656)) (node (lf 102816619602099) (lf 8043618171436002656284) (lf 102816619602099) (lf 102816619602099)) (node (lf 8707854109071898132620) (lf 7822338321638029361206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727597867061) (lf 11946434610) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 981886983952629915) (lf 7822122127965194256400) (lf 8560181053094384680996) (lf 981886983952629915)) (node (lf 16711622809) (lf 8043708244528061857822) (lf 16711622809) (lf 16711622809)) (node (lf 65426780905495) (lf 9372081006510169096264) (lf 65426780905495) (lf 65426780905495)) (node (lf 13946306041455445885018) (lf 6051162634893771505672) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 12215189671) (lf 7822131139562495524888) (lf 108864805060676) (lf 12215189671)) (node (lf 12819325111) (lf 9298239969427482083368) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 1157506477490077708) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 90169349013516) (lf 3244301) (lf 3244301)))) (node (node (node (lf 24740957921293) (lf 3162439) (lf 90169885884436) (lf 24740957921293)) (node (lf 26941189349415) (lf 8855419023669752184856) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107668906181) (lf 7379535397975390371892) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 1157522971775352868) (lf 1941613) (lf 1941613))) (node (node (lf 46731190542357) (lf 3211639) (lf 1044943972181000214) (lf 46731190542357)) (node (lf 93091568025198314593222676) (lf 8043735265026314502172) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14966972619) (lf 9150666024534118629430) (lf 14966972619) (lf 14966972619)) (node (lf 69827109511255) (lf 1062957271447273505) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8117414157133615939724) (lf 6641602564839673528336) (lf 108862791794726) (lf 8117414157133615939724)) (node (lf 103916399648923) (lf 7822194198753371848744) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973385289) (lf 9372026966613175435342) (lf 5973385289) (lf 5973385289)) (node (lf 68727732019293) (lf 9126985736) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 101716168335525) (lf 7379472332187444281368) (lf 137452242026566) (lf 101716168335525)) (node (lf 499761) (lf 9150395803058917769260) (lf 499761) (lf 499761)) (node (lf 8523603999) (lf 17248124940) (lf 8523603999) (lf 8523603999)) (node (lf 3473689) (lf 129751768203276) (lf 3473689) (lf 3473689)))) (node (node (node (lf 918828892453732493) (lf 3391821) (lf 9224173758960495902740) (lf 918828892453732493)) (node (lf 105015105904783) (lf 7379454319987958022172) (lf 105015105904783) (lf 105015105904783)) (node (lf 120410416455883) (lf 9298077846437966217268) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957301805228) (lf 1157562554194542628) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 47830836387863) (lf 3416479) (lf 91269800181786) (lf 47830836387863)) (node (lf 65424633258007) (lf 8043537107742221467678) (lf 65424633258007) (lf 65424633258007)) (node (lf 5436416017) (lf 7896161328929044070458) (lf 5436416017) (lf 5436416017)) (node (lf 16577650871) (lf 1126008766681628705) (lf 16577650871) (lf 16577650871))) (node (node (lf 855771900802187406) (lf 7822320286348798918672) (lf 7453376411968333201450) (lf 855771900802187406)) (node (lf 1548349) (lf 7822239234749645635624) (lf 1548349) (lf 1548349)) (node (lf 9150562459341049888920) (lf 9372062999808240975958) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2089087) (lf 7453286321284087955464) (lf 2089087) (lf 2089087))) (node (node (lf 1400875) (lf 6715425574329711493144) (lf 137455329034356) (lf 1400875)) (node (lf 2105533) (lf 7527172396562072010796) (lf 2105533) (lf 2105533)) (node (lf 761937) (lf 738671705165406228) (lf 761937) (lf 761937)) (node (lf 3195173) (lf 801718802353143822) (lf 3195173) (lf 3195173)))) (node (node (node (lf 113261375783055) (lf 3318163) (lf 9076843000750429503508) (lf 113261375783055)) (node (lf 7583703057) (lf 7379508363183486566428) (lf 7583703057) (lf 7583703057)) (node (lf 100344827939109294114947140) (lf 9372026952319524274228) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 111225898279994892218925104) (lf 1157532867782803498) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 2080612379) (lf 6420151563962208682000) (lf 91270471270436) (lf 2080612379)) (node (lf 3825655833) (lf 7822239229252087496734) (lf 3825655833) (lf 3825655833)) (node (lf 12544200349672429617172) (lf 8855355999663247949896) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 9445854497302812360920) (lf 17248911468) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1315079681447624741) (lf 7379400274593406222360) (lf 7453376416366379712562) (lf 1315079681447624741)) (node (lf 12685058205) (lf 9371846801737359360040) (lf 12685058205) (lf 12685058205)) (node (lf 1126021967331803290) (lf 141302814277665) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3187075) (lf 9224416946743304585224) (lf 3187075) (lf 3187075))) (node (node (lf 59926672416811) (lf 9297978751853001097240) (lf 59926672416811) (lf 59926672416811)) (node (lf 14295867589) (lf 9371900847131911159852) (lf 14295867589) (lf 14295867589)) (node (lf 1777873) (lf 141298250317846) (lf 1777873) (lf 1777873)) (node (lf 3244331) (lf 7305793436785970806798) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 1613961) (lf 3457325) (lf 108861181181966) (lf 1613961)) (node (lf 59926403964941) (lf 7896044216647034552344) (lf 59926403964941) (lf 59926403964941)) (node (lf 179226167279687) (lf 9298140892434703007788) (lf 179226167279687) (lf 179226167279687)) (node (lf 9445732885817342951584) (lf 270358) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 26939175854093) (lf 3490145) (lf 882790193923571734) (lf 26939175854093)) (node (lf 11879686313) (lf 9297969746852769595420) (lf 11879686313) (lf 11879686313)) (node (lf 130305886871749) (lf 7896044233139708969014) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145137) (lf 1157552658992398378) (lf 16175145137) (lf 16175145137))) (node (node (lf 50031738724379) (lf 7822104113566684741648) (lf 8707628904894762926116) (lf 50031738724379)) (node (lf 3825541145) (lf 7600896314765679738910) (lf 3825541145) (lf 3825541145)) (node (lf 134704470204565) (lf 9298113886230101524552) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 17249026170) (lf 2056315) (lf 2056315))) (node (node (lf 11611218085) (lf 8043483061248158040088) (lf 8560199075189475590194) (lf 11611218085)) (node (lf 1564735) (lf 9298077839840896450600) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 666607520298729480) (lf 6241869853) (lf 6241869853)) (node (lf 3416479) (lf 7231790286609372577804) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10268844169) (lf 3408193) (lf 909808493555531796) (lf 10268844169)) (node (lf 130304007577741) (lf 7822347312344609701912) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874309) (lf 9298122879135705120814) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355549880520) (lf 1157536165243994138) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 188437) (lf 3342701) (lf 11408850966) (lf 188437)) (node (lf 1482805) (lf 7822320292945868685340) (lf 1482805) (lf 1482805)) (node (lf 44535523106831) (lf 9298086854736732602422) (lf 44535523106831) (lf 44535523106831)) (node (lf 1675405039931916340) (lf 1157559256599134258) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 51129237069845) (lf 6420178585559972954128) (lf 127554355527716) (lf 51129237069845)) (node (lf 67624193450035) (lf 9298122870339612098590) (lf 67624193450035) (lf 67624193450035)) (node (lf 1108007568621101254) (lf 8043744298613848326220) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204713140411) (lf 7305550239107557474312) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 22542605918217) (lf 9297870665461944008728) (lf 127556503011396) (lf 22542605918217)) (node (lf 12819292319) (lf 6641611587432091074604) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 1157515273583230988) (lf 16980353181) (lf 16980353181)) (node (lf 3293455) (lf 7231925394598193938444) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1207006484530069517) (lf 3342663) (lf 9224119715764967358484) (lf 1207006484530069517)) (node (lf 34637770743823) (lf 9372080980121890029592) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560226109437932765320) (lf 9371783757939645825076) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792233005) (lf 1157536165915082788) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295441557) (lf 3408249) (lf 1062960569982205974) (lf 14295441557)) (node (lf 134702322573461) (lf 9371909845535072895004) (lf 134702322573461) (lf 134702322573461)) (node (lf 14966972559) (lf 7896107285733515526202) (lf 14966972559) (lf 14966972559)) (node (lf 1684415537923153974) (lf 1126007667169984545) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 52228882915351) (lf 8043555114444149587984) (lf 135251071254566) (lf 52228882915351)) (node (lf 105015911211163) (lf 6715425583125804515368) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901657) (lf 9298140914424935563348) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245757) (lf 90169080578056) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 128105521160359) (lf 8043555118842196099096) (lf 134153975529546) (lf 128105521160359)) (node (lf 401441) (lf 7822239236948668891180) (lf 401441) (lf 401441)) (node (lf 14967038159) (lf 1157559254048997388) (lf 14967038159) (lf 14967038159)) (node (lf 3440925) (lf 5682263785514463297550) (lf 3440925) (lf 3440925)))) (node (node (node (lf 43433863667727) (lf 3457359) (lf 8560181044298291658772) (lf 43433863667727)) (node (lf 11745419407) (lf 6641602571436743295004) (lf 11745419407) (lf 11745419407)) (node (lf 14631420107) (lf 9371873829932193398836) (lf 14631420107) (lf 14631420107)) (node (lf 16174932143) (lf 1157533967026012198) (lf 16174932143) (lf 16174932143))) (node (node (lf 47832447049751) (lf 3359103) (lf 97866870046746) (lf 47832447049751)) (node (lf 101717107957927) (lf 8043555122140730982430) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027448465) (lf 9298122885732774887482) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445950943320) (lf 1157552661139882058) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1318945) (lf 9298113855443775946768) (lf 127554758180906) (lf 1318945)) (node (lf 4094074925) (lf 7379535391378320605224) (lf 4094074925) (lf 4094074925)) (node (lf 12765696389844770185242) (lf 9298276025712291807322) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 14093889002893308837950) (lf 9224254817156718952456) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1342130966160048171) (lf 7896017195049270280216) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 2105521) (lf 9150485875051465343020) (lf 2105521) (lf 2105521)) (node (lf 663585) (lf 891794094777704468) (lf 663585) (lf 663585)) (node (lf 3211559) (lf 90169483231246) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1351829) (lf 3424565) (lf 111060204470286) (lf 1351829)) (node (lf 90673421238059478307651620) (lf 7527172385566955733016) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 117661570236615) (lf 9372062976718496792620) (lf 117661570236615) (lf 117661570236615)) (node (lf 66528037642281) (lf 141302814277654) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82209907356971112272592904) (lf 3195235) (lf 801730896981164054) (lf 82209907356971112272592904)) (node (lf 16174686377) (lf 7527091322972686172188) (lf 16174686377) (lf 16174686377)) (node (lf 130305886871693) (lf 7896107283534492270646) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007219) (lf 1157562554597195818) (lf 2007219) (lf 2007219))) (node (node (lf 6107389979) (lf 9150269686876188377104) (lf 97867541135396) (lf 6107389979)) (node (lf 12416639145) (lf 9150422816960100646942) (lf 12416639145) (lf 12416639145)) (node (lf 1098997070629994644) (lf 9371909869724328706120) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 68727732002907) (lf 1099008062255956076) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1368103) (lf 9371648634557661675544) (lf 129754318340146) (lf 1368103)) (node (lf 8523341883) (lf 9371900844932887904296) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 1157532865501102088) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 9224038646573628030988) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13490135177) (lf 3522881) (lf 6051225691885624573972) (lf 13490135177)) (node (lf 6936768500368374268044) (lf 7896161310237346398232) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 99135164195684672269221896) (lf 7379517383576880857140) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1117024664621220008) (lf 1157554856941944858) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 417815) (lf 3457393) (lf 11945787414) (lf 417815)) (node (lf 64324987412501) (lf 7822338307344378200092) (lf 64324987412501) (lf 64324987412501)) (node (lf 52232104501263) (lf 8043744286519220420662) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980549845) (lf 1157562555134066738) (lf 16980549845) (lf 16980549845))) (node (node (lf 85837127663781805736280076) (lf 7526983229984559317008) (lf 137449960325156) (lf 85837127663781805736280076)) (node (lf 32439015923739) (lf 9371927861033094037534) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108007568621101254) (lf 9372026965513663807564) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 17114816731) (lf 6124985639985762959368) (lf 17114816731) (lf 17114816731))) (node (node (lf 57727649128485) (lf 6715371531134182948888) (lf 137452107808836) (lf 57727649128485)) (node (lf 17114325151) (lf 7379508371979579588652) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 1157522970164740108) (lf 8523604059) (lf 8523604059)) (node (lf 3490065) (lf 9002812825677532119052) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13758505101) (lf 3490121) (lf 93468420816916) (lf 13758505101)) (node (lf 97318524510351) (lf 7526983236581629083676) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663051) (lf 8043681235024925491252) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845393964) (lf 1157552658589745188) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 117110136348821) (lf 3506553) (lf 16375513110) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 9371927859933582409756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436465225) (lf 7822338323837052616762) (lf 5436465225) (lf 5436465225)) (node (lf 16712130775) (lf 13288128545) (lf 16712130775) (lf 16712130775))) (node (node (lf 52228882882575) (lf 7379508356586416799760) (lf 97867943788586) (lf 52228882882575)) (node (lf 138001260109979) (lf 7896017203845363302440) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564384921) (lf 8855419057754612645974) (lf 14564384921) (lf 14564384921)) (node (lf 139104664395965) (lf 6567788562548890320904) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 128105521160329) (lf 6641611576436974796824) (lf 134155988795496) (lf 128105521160329)) (node (lf 1564857) (lf 7379535393577343860780) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 738668406630522894) (lf 14966972575) (lf 14966972575)) (node (lf 3359007) (lf 7305577264003856629774) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1216014783430770703) (lf 3359063) (lf 9224281845351552991252) (lf 1216014783430770703)) (node (lf 3288719377) (lf 7822194192156302082076) (lf 3288719377) (lf 3288719377)) (node (lf 59928551710789) (lf 9371900851529957670964) (lf 59928551710789) (lf 59928551710789)) (node (lf 16107815086) (lf 1157552658723962918) (lf 16107815086) (lf 16107815086))) (node (node (lf 84628054252200188107210760) (lf 3473791) (lf 108861986488346) (lf 84628054252200188107210760)) (node (lf 855785096552530086) (lf 6715425577628246376478) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16174948553) (lf 9298140900131284402234) (lf 16174948553) (lf 16174948553)) (node (lf 136905775554793) (lf 1157559258209747018) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270353) (lf 5829873772398985314328) (lf 137450362978346) (lf 270353)) (node (lf 8389107757) (lf 9150422822457658785832) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356763) (lf 9372063014101892137072) (lf 138003676356763) (lf 138003676356763)) (node (lf 1056893) (lf 8707773004689676255240) (lf 1056893) (lf 1056893))) (node (node (lf 102266259734699) (lf 6863008534118911098904) (lf 102266259734699) (lf 102266259734699)) (node (lf 46734412161093) (lf 9150503889449974857772) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827025) (lf 17248190484) (lf 1827025) (lf 1827025)) (node (lf 3326247) (lf 93468018163726) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1122313) (lf 3424567) (lf 135249460641806) (lf 1122313)) (node (lf 130304007577771) (lf 9298059816646293913624) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646665) (lf 9297969756748374245422) (lf 1646665) (lf 1646665)) (node (lf 1621361844068098088) (lf 141304022384662) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 79724190736521) (lf 3342691) (lf 801731996492808214) (lf 79724190736521)) (node (lf 3691421747) (lf 7379535384781250838556) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 9298059833138968330294) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 137455464251570) (lf 909824989921361970) (lf 137455464251570) (lf 137455464251570))) (node (node (lf 120409073901723) (lf 6198808649475800924176) (lf 107763145932836) (lf 120409073901723)) (node (lf 16711622837) (lf 8043681222930297585694) (lf 16711622837) (lf 16711622837)) (node (lf 65426915254295) (lf 9298239987019668127816) (lf 65426915254295) (lf 65426915254295)) (node (lf 69827243630651) (lf 1157562559026380908) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 100617059377319) (lf 6862900447727854010392) (lf 8707908135768241799218) (lf 100617059377319)) (node (lf 4228243487) (lf 9150566937645734903848) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 1157552656710696968) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 84671790792716) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110512261177481) (lf 3227973) (lf 84672327663636) (lf 110512261177481)) (node (lf 8707709974640019669132) (lf 8043744270026546003992) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 7896026217641687826484) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255266891) (lf 1157518573728776228) (lf 8255266891) (lf 8255266891))) (node (node (lf 3557007381) (lf 3178869) (lf 13153894422) (lf 3557007381)) (node (lf 93089501971846011145191444) (lf 9371864809538799108124) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027448519) (lf 8855419040162426601526) (lf 14027448519) (lf 14027448519)) (node (lf 136905641074869) (lf 13154394180) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 6936696433977169445004) (lf 9297870661063897497616) (lf 97867675353126) (lf 6936696433977169445004)) (node (lf 94905178124558541550665754) (lf 6641602578033813061672) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401673) (lf 7896161339924160348238) (lf 5973401673) (lf 5973401673)) (node (lf 68727732084845) (lf 9224038644374604775432) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 89464347826477860678582280) (lf 9371702677753190219800) (lf 129755660517446) (lf 89464347826477860678582280)) (node (lf 516129) (lf 7896017206044386557996) (lf 516129) (lf 516129)) (node (lf 6376054815) (lf 1157533965281181708) (lf 6376054815) (lf 6376054815)) (node (lf 3375385) (lf 9224263826554996965388) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11611119757) (lf 3244363) (lf 97866467393556) (lf 11611119757)) (node (lf 105015105904807) (lf 9371657643955939688476) (lf 105015105904807) (lf 105015105904807)) (node (lf 1486246156383649867) (lf 7822338320538517733428) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 139104127393965) (lf 1107975676205760545) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3691192343) (lf 3244411) (lf 6567779565245240213530) (lf 3691192343)) (node (lf 65424767508519) (lf 9372080982320913285148) (lf 65424767508519) (lf 65424767508519)) (node (lf 7583965261) (lf 9371864826031473524794) (lf 7583965261) (lf 7583965261)) (node (lf 136905775308983) (lf 1098987168514752545) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 86441664369572614550765582) (lf 7527091316375616405520) (lf 7453367404769078444074) (lf 86441664369572614550765582)) (node (lf 9224227824150619963546) (lf 6863008542915004121128) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885001) (lf 9298239994716249522262) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345000124) (lf 93467615510536) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8560118005452542083208) (lf 7895990173451506008088) (lf 135255768875116) (lf 8560118005452542083208)) (node (lf 1548473) (lf 8855274919476792344620) (lf 1548473) (lf 1548473)) (node (lf 778321) (lf 1157559254183215118) (lf 778321) (lf 778321)) (node (lf 3490079) (lf 9076464695083194810382) (lf 3490079) (lf 3490079)))) (node (node (node (lf 113811198828687) (lf 3391835) (lf 135249863294996) (lf 113811198828687)) (node (lf 7583703085) (lf 6862972507520915324956) (lf 7583703085) (lf 7583703085)) (node (lf 44535388872717) (lf 8855419039062914973748) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577380161132188991568) (lf 1125991174495322145) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 972878685320454280) (lf 5829855753602429288464) (lf 134150754304026) (lf 972878685320454280)) (node (lf 1515577) (lf 7896017198347805163550) (lf 1515577) (lf 1515577)) (node (lf 64327672045589) (lf 9298276008120105762874) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641238745) (lf 15570108449) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1319057) (lf 6641530511643681980440) (lf 107764085456946) (lf 1319057)) (node (lf 12685107357) (lf 7822320299542938452008) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967399051418) (lf 88520082333708) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 2105597) (lf 134149546344456) (lf 2105597) (lf 2105597))) (node (node (lf 12483674283) (lf 7822239225953552613400) (lf 12483674283) (lf 12483674283)) (node (lf 117111747322053) (lf 7896161321232462676012) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810641) (lf 1157559254585868308) (lf 1810641) (lf 1810641)) (node (lf 3522857) (lf 8707664921597154050062) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 40134926082057) (lf 3473723) (lf 765693303332192276) (lf 40134926082057)) (node (lf 103915460059277) (lf 7896125281440327368728) (lf 103915460059277) (lf 103915460059277)) (node (lf 40136939708425) (lf 7896161322331974303790) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803273) (lf 1157532866709061658) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7674566190327676371080) (lf 3342697) (lf 1125991174495322134) (lf 7674566190327676371080)) (node (lf 12282405043) (lf 8855274910680699322396) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 7896125297933001785398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528305913909) (lf 17248436274) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 119859250954395) (lf 8043483056850111528976) (lf 9224263839749136498724) (lf 119859250954395)) (node (lf 1531963) (lf 7896161313535881281566) (lf 1531963) (lf 1531963)) (node (lf 12618104422856315822150) (lf 7896161338824648720460) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 13946297033705294348346) (lf 6567671468958578475016) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 12215238823) (lf 7895918115857467949080) (lf 9224263857341322543172) (lf 12215238823)) (node (lf 12819325103) (lf 9372026945722454507560) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 141296639590412) (lf 16980353237) (lf 16980353237)) (node (lf 3293453) (lf 8560027917512914272268) (lf 3293453) (lf 3293453)))) (node (node (node (lf 42333143965709) (lf 3211591) (lf 9224110708565712601108) (lf 42333143965709)) (node (lf 26941189349391) (lf 9298140881439586730008) (lf 26941189349391) (lf 26941189349391)) (node (lf 128106595131529) (lf 7527109350565335220276) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930667) (lf 882795691481792545) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 46732801155093) (lf 3252619) (lf 1098987168514752534) (lf 46732801155093)) (node (lf 101716973740197) (lf 9298113862040845713436) (lf 101716973740197) (lf 101716973740197)) (node (lf 13893197967) (lf 9372026953419035902006) (lf 13893197967) (lf 13893197967)) (node (lf 69827109511223) (lf 1157554859760517188) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8117414157133615890572) (lf 6862963493724590800912) (lf 111061815083046) (lf 8117414157133615890572)) (node (lf 138001394393267) (lf 7895981175048344272936) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901717) (lf 9372081009808703979598) (lf 8120901717) (lf 8120901717)) (node (lf 68727732019261) (lf 84671522357256) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 128104447402149) (lf 7527046284777389129752) (lf 9224416980828165046342) (lf 128104447402149)) (node (lf 499745) (lf 9297969755648862617644) (lf 499745) (lf 499745)) (node (lf 14967070935) (lf 1044912086343491596) (lf 14967070935) (lf 14967070935)) (node (lf 3490073) (lf 134149814779916) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1171471) (lf 3457357) (lf 107762072190996) (lf 1171471)) (node (lf 12819226795) (lf 7527028272577902870556) (lf 12819226795) (lf 12819226795)) (node (lf 119860593524939) (lf 9371864822732938641460) (lf 119860593524939) (lf 119860593524939)) (node (lf 138554371571884) (lf 765703206922960934) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 47832447000599) (lf 3441021) (lf 6567806586843004485658) (lf 47832447000599)) (node (lf 65425170161703) (lf 6420241643651337650206) (lf 65425170161703) (lf 65425170161703)) (node (lf 7583965201) (lf 8043735281518988918842) (lf 7583965201) (lf 7583965201)) (node (lf 140204310192311) (lf 1157562556476244038) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 999887088878043278) (lf 9298059812248247402512) (lf 108863060230186) (lf 999887088878043278)) (node (lf 4094124085) (lf 7896026211044618059816) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 9372081014206750490710) (lf 1794139) (lf 1794139)) (node (lf 69827243728991) (lf 97865662087176) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 32438747504683) (lf 6862999526919656341528) (lf 137455463252086) (lf 32438747504683)) (node (lf 1515697) (lf 7822320301741961707564) (lf 1515697) (lf 1515697)) (node (lf 761889) (lf 1157515274120101908) (lf 761889) (lf 761889)) (node (lf 3227941) (lf 9529638926) (lf 3227941) (lf 3227941)))) (node (node (node (lf 927837191354318991) (lf 3375457) (lf 9224416953340374351892) (lf 927837191354318991)) (node (lf 11879702701) (lf 7527082315773431414812) (lf 11879702701) (lf 11879702701)) (node (lf 100344237589254090412032012) (lf 9372080995515052818484) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175177961) (lf 1157533967294447658) (lf 16175177961) (lf 16175177961))) (node (node (lf 32437673631771) (lf 6641512492847125954576) (lf 6567806592340562624548) (lf 32437673631771)) (node (lf 8120639543) (lf 7896026205547059920926) (lf 8120639543) (lf 8120639543)) (node (lf 12544308438262711230484) (lf 9150503904843137646664) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 9445854497302812360888) (lf 16375513121) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 160531650773029) (lf 7526974227183351070744) (lf 108863597101106) (lf 160531650773029)) (node (lf 16980091061) (lf 7600977385056530694184) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 141303619682337) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 9224434961141814099976) (lf 3219847) (lf 3219847))) (node (node (lf 33538124898341) (lf 9371765728147973521432) (lf 33538124898341) (lf 33538124898341)) (node (lf 116561924391109) (lf 8043744281021662281772) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105561) (lf 141298384551958) (lf 2105561) (lf 2105561)) (node (lf 3309867) (lf 107761669537806) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p34920 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33043b583e90dda231c46487870f121f143d58883025e02442f480fb0296017c95b8b0482a31ddc3ba8cc30ed617c41f483d50b260dc42f4812f0796054407d816116094bce01d805512b205bc9795301880e4bfe1f992fda41a20f297ac5ff07c649ba979c4df012910b63ba877919821dec3bb85ff0bf217c432c842d0a7214fc2a18cb5195a32641fb850925bf1a2c295442d8ef61ddc32c92df0c7a1dd43bc8cc119861dac2ff85f90be24bcc05a92f50d321a6c34e8cad1876142406480cf07da121c1fb89ff152a32640b6859306e210b43c387c511b604b43a180fb0aea32ec97cc5651dc910b63ba877b197e136c3bc8cc1061605b43b585ff0be21ee442488c701da10b4375851d0d7614ac65a52f5a5e602d496f863d0eea1de4660877b197e1ddc661876b0c060fa41f392f5152a05ac2c9837125e21d141e083090616236c4718b6513fe1e1c3c688ab0f9619f409884db09be00ec64c89590072029297ad2f3016a1dec3bb86590cb64b7c31e87750ef2330465f876b25ea1bb446388c9119e1e1c3c4878d11b622b43df92f913fe05b4078801725ce256497dc27d09be19f297cc7770eea330c3b580c5018632b461d858b25ef0dac3a252f586160c144ff80c318754bce3bd87770cb2196c3ba85f907d20f7497992f5152a016c09f52f5a5be18f43ba877919821dec65f877719861dac2ff83e907c6164c1b8874525e2236c1e0830906161e1c5b289ff115603e433e803909b63262979c7750ef233043bb8cc30bfe17e434c869b0a1a32b2978c3710b261bb43a292ef918e4bb646e88daa5d703d44ff52e9a3e607a2973c60307d20f9c02a80a4a5cb1de4971c77b0c514b866aa8192a4a31f843f1c87d107105f67278ebb02fa1f8c92883f4a5bf1dd43bd8cbf0ef233043068c990eee19641fc87750ef632fc3bc8cc10c1a32643078b650c16180c2ff803108994b763c787c09bf337e43728df2a5b70fc496cc60910664b5e469888c9ca73a246e282011ca54b563bd87770cb54b4e2ff83e907c603d2968c34b05490d3e1a78118a59f1dec3ba866aa59b180c2ff800d00021132965c0230fca1e4e4698792a4931fbc9248406a5930ad40c152c78ef61ddc32c52c58eea173430352c38c421c12960c5870b564aea95fc5390ee20bfc1c886c1257b0f2c375929910514aee94b8130a5731dd433652b787aa17c40b1528f8bd24a3c28052b58eda160438c92b18bd24ac43b152b38bd2498c958d27f10fd203640682bc91cf239c47488d8a55f05cc1bb839d07d54a6e1d2819725424a6a956c27f04691a263bd84ef0d114aae34882f2a5530fdc2ce8498a54f1dec34452a588ba1322413c827079547c630491f103cd4a8e22e849ca50b4a141e552a18d260bd294fd27f0f854a763c7888aa537065c17752998f12232294bc5e90f8a237444052918b024a4294ace6102514a4e46e8802a52316ac94842b787120ada948c5350bd213f4947c881251b237443448878f1a221c2f4528b8bda1322944c58f0c8e084c241880910c32224430528785f21b0c1e59263250b209493fc8e911cd0ade1af82f9052a0f2c93f82b6a50723744065281879649fe40688dd104d49f62ab87028c4b1894382527b934e1a744d24da5850e0dec0c28da71b4a0faa93cc17524de17fc1f55277857a1f1c93ac8cb101d03ce0ba80f282bb05c40ae527387ee1132730c7cb07961e344164e5f9cbe39841f5527182ea156407b526f82ea03da936c635224549ae0b883a102b948b6304922d0321210603787a510811fa63f487a5917e1e923b3c76d0b6a1d9a40dc8e9103549a61a681f6a4cf217c45887c8a4cb1db42dc8766a4c71db43b3526191ba1f1292fc7730cf649761e588af116220aa92dc76f0ee6192a5b7c8dd11552db645f88d690df23a4437486591d22192450c8d311411c6e1f383dd0026003411c470f8eee1dd438787110e2e1c6c6b547158ef61de45b78b670c1a2db2387c7770eea1c54678870f19f51c5638a870919dd49169228404a3fb21f442247818f0247f292cc23b03d5495e12281eaa4ab06440c08d55a43e1f92400c77b0ef235523c2c7851001494e40083f124a31e1441d524f800a08ba909d213080949363c287eea4971fbc20492498f0a211a3d1c8d50f45490e2559242a48f1dec3bc86270c52105c0d0840503224916422887d0fd932f63bd87790c22184c65e4d558c22184c6aa52438c66486690c860890af22fc42b52418f0a1f8a91fd1e7247b1a5474f523b8ef61ddc9155239830648de90f87f8a4671dec3bb9232a46b01046e25233843a196a918c4350c4d48be304922d8fce2354447522b890e1962914c1a90301489e20e8404a44b02fc6fb52238bfe17e400780130a25488616c8e14a43f234c3ed479b91a61e6a90ec6332437485422c51efa3de215a90cc895242f216422d520fa41e0fc242cc87d10b1485642c86090f062252909d1ff10a9484622c83f5241f214c906c8d31065482e04b807ca4131fec3bf87e70321481e1708192a40b11bc1fa52038406060a900c88f23ff235441f51fd8ffa07a28fdc60923e207aa8fcc8bf0ff947de3c091f5912218228f9c60923e31ff48f7c8bf112147b63fd91eb91aa1f9a8f4c77b0eea096c33651e7816238aa8f2c4db04f6184433d51e387ce0f8c8f0c19703a5) (ReplayFast.packedGroup 6 0x340c305863f258e1de43ba8d330eee34d43bd8d2f0ed617fc1f483e307ba005c6ea800901f228942a3830b10062584026804b17e22adc3218df525e202ec34c82d318bd200e3bc87751a660fa41f180170bfe375400480f9144a0c2c2a3800d0076340c8f7860b258e1ddc69a877b1a5e09f426f801b10062fc402b8ab725ce317c5b7869d017637da973c3dd0c7e0f8c16692e38d1e0b4a401c76b0c86200c33e8ebf115a0fc43c4883911921e0c37687e10d3a06026eac01707c60f9c31f877523de2e240e892c70eee34d43bd8d2f0c0617e41f483dd047202945f889610c86394c6e2803d010a2adc6ea813d04b207bc0888078a3df1de40d092e31a0718fc96387790eea34cc3bd8d2f07ce0f748f7823925ce2e2430792cd000201346818d97003a2582975c0191b2d4b9e31f92c723de0f741f3823907c600040ed51ef8c7e4b1c3ba87791a661ddc69a877b1a5e0f9c1f18bf10c863c24306860f1a062e2401881da9e234804304463f801618fa5b7c7790eee17fc2fc850b0d71200e13b864306de084c33e8b6f100518fe3bc87751a661dec697863f0c1e2e240c387750ef234cc3bd8d2f0c7e1834681860f171236444b092c70eee34d42fc83e907ba2fc43218dc5007a2adc007813e9b23180c1f483e7006e029231fcef90ef21dec31487750c7e062462f477f8ef61de40df86288c7f3be496387790eea34cc3bb8d350ef60f8c1ea869d0c7e3c443478ea50d1618a478981bf1b2239c231fc7791df21dec1f183d50c7e1a3c3458629037e0bc402c82971d3d18fe3ba87771a6a1dec697863f0efe18226c8c2f11aff0b6c02c477f911e1dfc41f87e7111a1df441987790eea34cc3bb8d350d3a35fc1b58ef90ef634bc30183e907ce18a431381a1039a06fc20b80a51ce625840c8819304fa0fc495f8ec1080e10d476c4cc18c1247bc22b4cbf87e249440bf4b058ef21dd469987771a6a0f8c1ee86990d3a1a6c62f8d2505a602d406780c9156e28940b5859306e204c42a3830b01e225663e288dd0f7120363c588ae8feb151c97847a987ce0f740c58001047110b66c88d8f083a365a0bec6ed086623340a8c8b110990346009800703b503160e9800503b101663bd87790eee1dd43b585ff0bf2330c65f8cc12606326426d85430c1a01640be80c513fe05b418580d1179a09dc321867d115a1e243dd884b02a203c43fa843282a3054401d8775018a27fc9818c990c060fa41f38017003602944ac41518eea1dec65f93031932136c3bc8cc10c1a1ddc66180d1179a190c3b582770cfa22bc3c58885105622b43c487bb11561e1c40187c502fa10b4788869d18760dbc06289ff061605b402c854307c60f74109817905a602d406780ed02a22a52068c77502fa01643bd8cbf0ef233049818c990c1a10b43bb8cc307c60f74406869d18761ea465186411e122c1406882d2960b1dec3bc81850c5d1fd61f680b50a251ea63ba8779198203144ff830b02da4c0c64c85430ef632fc26d87f5160a00ec02d8055152a256413e92f30f521eac3d687870f121e2c3e287bb105622140a880ee960b1fd43ba877919821ddc661880d0d3a30ec06289ff06161dec65f9303193218342a184db085a180c2fc83e707ba128411c83ed02f206142198b6510a209ec0dc87f78f1e1fda406c7750ef2330406289ff061605f43bd8cbf26063264306854309b610b43bb8cc30ed6180c2fc8f110dda19044668ca30f1621343fa8433160a0fb425047f58eea03144ff93031932005c00d92e712b1031602c87750ef632fc3bc8cc1260632643068543085a1ddc661876b07ce0f7498592eb25a602d406480c518762a541b583050dda1fd446382390f0e05e440652eb80b21dd43bc8cc10eee330c34e92eb18754c2e0be80590eea1dec65f8779198210b43bb8cc30bfe17e41f483e3179a190c788869d187603242899307800e03e20bec77b0ef24c0c313817ca5d703249694b0580761dd43bd8cbf0ef233049818c990c1a150c26d876b06161bb446487890fea05b43d58a9500a2256413e80948feb00ec3ba877b197e1de46609303193218342a1877719861dac9788b050c82256402a8ca282fb1a6402c84f50eea1dec65f877919824c0c64c860d0a8610b43bb8cc30c0617e478486430c822f3465187f5094200ec02a805b12b22a545828309060a2d9461d818502f91fd63ba877b197e1ddc661842d0ef233049818c990c1a3c243208ca30c862f3434c80590a8617fc1f483e30a0e1fd401d805500b6256454a8b0506164baa3fac7750ef632fc3bc8cc1260632643068df30eee330c2168f090c862f342ff85f907d20f9c1f183dd047204fc54a92eb02f21dd43bd8cbf0ef233049818c990c1a150c3b5830b01761bb461d88cd030a1e2c5b287f504f6007c0dc40598eea1dec65f877919824c0c64c860d085a1ddc66180590e362f3498486431e1101663ba8cad26064c242fc8603085a1dd43bb8cc30ef632fc9818c99260e328c250877919821834784864300b22f32984c77b0ef2189a983c64107de3afa981c42d0eea1dec65f877719864c0c65186411df94c163bc877707c60f7435c868f0022004c1665303a60610b477e5303885a1dd43bd8cbf0eee330c30185f90c862f341fc805909412c163bb877519860dc42c9877b197e137c13e816f0ef2)) (q (ReplayFast.packedGroup 6 0x180c1f483e7014a25ac4348d4b0a0e1a6434e8c7d25e64bac01e8c0b030a384c68c91ef01924c7a709cd030eea1dec30183e707d202944b587771ae2164c0b582c70f0e1f1428386990ef235bc34e8c7d25e64bac01f863f10d2352c2ff8e1324e54bce3bd877510d2352c30183e707d2340c052896b10ba1f143bb8d710b2617fc2fc83e3016a4bcc07c851314860fb41fb863f007e136499484828a0f1dec3ba82c70f0e21a46a5860307ce0fa468180a512d6236c3e287771ae20dc42c9876b0bfe0f8c3a2863d0a0e02d407c8a43017631f49798e13089a0fdc31f803f26531e0c6c2818500322e7a979c7750ef60fa41f185ff016a03e452180bb18fa180c1f38d03014a25ac68c91ef25e6061401e8c0a8a0f1dd43bd860307ce0fa468180a512d61ddc6b8859302d617e4975803f0c7e12841fb8d19263e141c780531f8eea1dec30183e707d2340c052896b0bfe0f8c07c8d890036290a434c7750ef6180c1f383e91a0602944b588db10d21f143bb8d7106e2164c0b587791ade1dac2fc869b0a7e1d1431e928925d6140401f83ed094218fa944c77b0eea17fc1f483e3016a02f494452f38eea1dec30183e707d2340c052896b0eee35c41b8859302d617fc1f181311b0a02d400d928981f2290a709c7750ef6180c1f383e91a0602944b582c70f0e21743e287771ae20dc42c9816b0bf217c470983ed07ee18fc01f84d9025e11fc07d923f089e372c2bc931e9c271dd43bd860307ce0fa468180a512d60b1c3c388db0eee35c42c987791ade1dac2fc86291b3e00f401f8c0b0c7e06142508c7d0c7a3aaa163c7770eea1dec6b8837102d6340c3bc8d6f0ed6180c2ff85f907d20f9c3dc88c7265e31f41638a430a8e0c2c07780ed002e02d405e80a51a9625ac00c801b173e34649798179030a302c01e9289089a384c289528984ea0fb41fb863f09b24a22979c76b07ce0f8c1ee82d303b6384e34c860b0dd90b1e3ba877b265e31f446387791ade17fc1f483e307aa03d498e80c91c26352c163853f25e60bfc99452f387d20f8c2ff80f5263a0f543ba87790ef635bc3b586e90d760bcc9798058a65f1dd43bc877b1ade1ee49978a4325a60f9c1f183dd07aa000c93c532f860a05ac2a380bb01d94cb60b6859301764baa6fccdf91bed4cae2ba8d649a5f05b4697532980b24c6e34582f2a5e71dd43bc877b1ade17fc2f88e150a564bca753c8cb0f75340e00487750ef60034005931b14861ddc6b887791ade17fc2fc83e307ba340c347877b0eea1ddc6b887791ade0f8c1ee800b001200341668c7d0d3a2dbc72a8df705563a9a989d3131db14c9e41483ca9a07144c1698d4b1a0631f295cc77b25714c960b680f1012a4c8e3dd88cb0f55033e6a580cf18f94c866ac80df00b14c7e2b28d64a63b1ddc3ba877b1ae21de46b7869b0d3a352c0648c7c90331e3c40c481591d2205298dc3e707c60f741ea800124f14c662bb87070e814c5e9378a42a52f4a5c097531591121efa989cd9b083e3b02985c61126154c3e3bd877504ce19b2986c77b0eee4bde2348658a5d70dc40984eab8d3a4bda6bac0110ef21dd430185ff088a34cc2168eab1a3510b66ba842d1d62109475d4eab9a660f9c1f18eab0bfe180c2228d331df24b9e3bd877525ce183498752e78ef61dd49868d18a44b183c97552218bd202443c588849e271f3c43f4ec58bd23afe3dd88cb11051e2e3c587ac9d4b1e3c43d47cf91d21f3a6d7c8df1b331e2443584fe9a5f03c44ac8130917b235445e42cb9a5e000c1654d7f9c223a941f183d505e63c4c16e80589aeb10b42159220859718fc3bd877907c60f546cc86290c4e068420b92c70d1e36bc165868b1d8a35d43bf82f11afe39926bad2251d7d1e0e3bd87770eea35d49738d70859718fc3c182cb1dfa48960048e9187ce0f7411c8d7524491e0e0d087790eee1ae427a8efd0c7e1dec3bb877508f63a441f988390f061f8498a817e9d2300240078da69b5f1a3c31f8ea51d2211ec9898daf001638f2989c63f0ef61ddc3ba931309ea0fcc41c87830fc205fc3478ea5262b19143238d70a6271de43bb86b9058e3a9423d80091b5d494692883f2a62302944b54d998c7e4b1c97a8d98a61f184c5cf4d9987ce0f8c6cc8eab801e076a6ccc6030bfe11343bc87770eea47bc6cc86411ae634745238ba50c1a3aaa6ccc6030bfe11343bc87751e123afc6cc842b261a346a778cec508de3bc2986c60f16f94c2e00e8d96a60b29143608a3aa6071ddc3ba87791ae61dec6b886030bfe113468e860d0036365a979c6c11ab14bc63bc87770eea35cc3608d5ea5cf191460852258eee1dd43bd8d710c060fa41f383dd014a08e44b68c11008219146e24d758ef61dd46ba5221883e3b4a8f7c77b0ef218bc3ba8d6f14862e7c68c86131d57007c6cb4e759d56488473a4d758c82191c6054d338ef61de430185ff088a189a697c5072609340e34e9224960b49440c048038ef61de40e486288c7f340c31f92c70eea1ddc69a877b1a5e1de42fc83e907ce0f744018b0504722fc43218dc51b32000c09f8ab7007a2584014802b0c5d2c164018d030c1618fc96387790eea34cc3bb8d350ef634bc3b585ff07d20f8c01d800100122c146cc8d7501f2190c5128bf10a8e0c2c02686ed12c2234413e84df012a37563c787b09007) (ReplayFast.packedGroup 6 0xcd473d4b338eee1dd456b8acf154a1c4c4b58ad39d1e0cbc7574a438eee1dd4399478f8f1e1f624b5ce1b1c660cc470e48699c5e37140928df4901f497433e478381921de43ba8cf90c1e2dca34dc10701fe2cba163c3e707ba1ac206ac33503d1033e295841281931dec3ba85f907d20f7468180c915a604fc00180cf1a060b1c06a8dc6858f340c3ba877b01922b4c1ee85f907d204fc065c7790eee032c06686b881ab03543ba877b0c060f9c1f48d03014a25ac06785f907ba0324569813d027e17fc6cd80851bae4bd4521801b1a32004424c84450976119c089807a81ab1dd43bd860307ce0fa468180a512d6033c2fc83dd01922b4c09f85ff07c60b2c6cd80d5173e006498b40cf87ba340c2fc83e90eea1dec0648ad3027e1ddc6b887791ade1a6c34e80ce81ab1dd43bd860307ce0fa468180a512d603543bb8d710ef235bc4078c7d0d3a17e468183dd07d21dd43bd80c915a604fc1658f0081ab18fc681877b0eee1dd460586610f0648d2064cd030eee1dd43bd8d710ef235bc30183e907ce0f8c1ee83d5058e0324052927912d6290c06a863f007e361407580191b3a2e7c1658dc70d3a31f440788338cc21e0c6e2480f87ce0f740c286b1a58e08e206ac6031a0603542fc8dfd0931032606a82c70eee1dd43bd8d7106e2164c68187791ade1dac30185ff0bf217c400b86b11a9603245218547061621a434c880f0c7e4aa424e863d0e8a236c3c388c70dd21aec2958d590a3a104c768480f82d61ddc3ba877b1ae2164c1b88d9f106604bc68183e707ba010c605930d101d21a63bb87750ef635c42c98371002e1ac46a58d9f0192290c3bc8d6f0a8e0c2c3c480b50bfe17e4003851290671dd43bd80170d62352c0648a430eee35c42c983711b3e1de46b7854706161e2405a85ff0bf220cc34c850c90671f2c3c688e30eea1dec3bb8d710b260dc43b587451a0603542fc86030c7a127431f83dd07ce1e0c407c00504711f1671384751b411e260b588688193367c06a87770eea1dec6b883710b2605ac68187791ade1dac30185ff0bf20fa41f383e307ba03d498e80c9016a31f409687c70f961e243c6880f11c6384c3a281790c7a08e48f746b181aa1dd43bd85f90be20fa41ea86b101f60584599810126551ac63ba87790ef635bc29f87771ae21a6c06a83710b2605ac681876b0c0617fc2fc83e907c633d452180f5016a04b43e387cb0f121e3443588e30a021d141f684990c7e0b2c23d8dc681ab1ddc3ba877b1ae20dc42c987791ade17fc1f483e301aa03ec35880170f8a352c67a8a43106603d267ac53f02d60c2c05e886981e22564096483380061ac23e2c6b101aa1dec3ba80fb0eee35c41b8859302d6340c3b586030bfe17e4003850b0a1202d434c82cb025a12843e5863d0f1a238c3a246b1906636543bd877501aa03ec4348d4b0ef235bc1f383d507ba0f8c163927914860c2c2a386b11aca15c43bb8d7106e2164c0b5876b0bfe17c4075812d0f8a1e1c4638cf50c161bb437586990d3a1aec63e86970a560a7c9904cf58c0617fc1fd844c90d31dd43bc877b1ade0f9c1ea83dd07c649e4521830b0a8e180c1f48d03014a25ac3bb8d7106e2164c0b5876b0bfe1a6c05e8869025a1e1c3e387b9118e1e2407886ed10d6006c30585011a320fb422648338eea1dec1f383d507ba0f8c93c8a430c060fa468180a512d6346400d8d948f2320cc1fa46b18eea1dec2ff85f107d20f5435885ad0b6216ac69e8b331ab2059425d85288d63157c06a8123023e157c06a80fb0ef61dd42ff83e907c61ac467a80f50f22290c05d82a118f933d62af80d501f61ddc3ba877b1ae20dc42c9816b016a04b43e5878d11c633d468186030bf211946fe84a099eb1ddc3ba877b1ae20dc42c987791ade1dac2ff85f90c7a1d1423286990d36121c2848d4a8d63035407d81230be20fa41ea84670d621e4408d81650976000c6ba47919a061dec3ba85ff07d20f8c07a8d9d1c62290a358c77b0eea17fc1f483e307ba02d407a8a43017602f463e8d4b0d620b4206ac44f058e340c3bd87770eea17c41f483e307aa058459980d51aca04042d88da10f22290c06d80591c6202ec63e8cf51c661ccc14e92aa99eb1ddc3ba877b1ae20f741ea87070e2633d414e83549c631dd43bc877b1ade0c2c2a387771ae20dc42c9816b1a061dac30183e907ce04b43e287870f72220407885e9002e023498847918eea1dec1ea85f107d2058459985b102021ddc6b883710b2605ac2ff83e307ba03d405a931d025a38c43e1879110ea15a4383871319ea141e347835481ab1ddc3ba877b1ae20dc42c9816b0bfe0fa41f18d9f01aa290c07a80b5263a04b471887cb0f1a238c28340d5858e1dd43bd83d50be20fa40b080d5166549ce97786e89bfb1dec3ba8011000e0fe41fe8d191a964a2498f4d9f815a0b1a283c3710b261dac2fc85f10d324c62163c7770eea1dec6b883710b2605ac3bc8d6f0ed617fc2fc83e307ba0b1c3c387c511b6141c6cf863d1d561d143a18c7d0d321a6c1698d4b016a04b46fe923b0a1137f607d87070ef61dd42fc85f10af24be46b24d9f9a06367c70887750ef6340c1ee83e70a0e08e4605820d1bf9141e0028506a3df12743c1863e9c271a7418282bc8a0f0b1c3c387c50eee1dd43bd8d710b2605ac68187791ade))) (q (q (ReplayFast.packedGroup 6 0x17e41f183dd016a04fc1698ad7017631fa0a7c7770eea1de46b9814f0f5a053c3e28833087e1ebc3ba877710d225b40b7801712c2222452b88af116223343df87791ae61dac5228ba500720734523854701e21bb405a852e94af03243b5867a948b06849724961829e20cc21f87af0f8a03243b588db916619ea434c02b029d213605e858d1a5d1ebe00b80590eee1dd43bc8d7301920fa430185ff0bf20f9c2f085dd09be135c4b68d35014200dc01a805500a600ec5d28a4718222b5c184836d1a5e02f43d748338c0617fc0a7800708851f2e6f982d3056a31fa3e2c0c90eee1dd413d827d174a00dc4b647a980b21ddc3ba85ff0bf20fb427c87a88a5f01643bb87750ef235cc2ff85f907c60f74169851309ef31fc34f8d4c829f1ddc3ba8d1d002e01641f485f107aa059459a852f148e4c247858dd31c1e053c27b452f87d217fc1f1800301e913de0b487770eea1de46b985430192183426d80590ed617fc2fc85f1061603746af852f0d761bac46488cd119e232c4588889110621343df85e9086603c427b83ed0f5f02d43d4c5131a991e1e459870f91121eba163c27d09be024202cc70f002e016430582c70d321ddc3ba87791ae603243bd876b07d217e41ee800700022dbc09f8ad702d61e1c68e862f09b6150c0168029148e25b4185827d0dda232446587ab115a025497d803d0c7a1ea460847878eee1dd41ee82c70bf20fa4000813f15ae05ac002801700b2182c34c87791ae603243b583e7005e00ac523896d0616151c13e84df0dda232446587ab115a025497d803d0c7a08e4608470f8e1e17fc2f892de8e1f1dd43bb83e907c60b1c2ff80f9148e1a3c34587770eea0f8c1ea878680b30b1c3bb87750ef235cc06483e90bfe17e41f183dd00b204fc38780f9148e1f1468e860d1b2e006c025896c8f8b0fa416383dd0bf20164966813e8e1f0f7416385f907d20164000813e8a3725b49128ba480b31dd43bb870f18fe0b1c3bc8d7301920fa430185ff07ce0f8c02c851b01f211345238d1d0c1a365c00f8ba50312076a28dc7750eee1de46b980c91df200c6306860f1a3a00c45d2417d830a0b3202cc7750eee0b1c34c87791ae603243b583e90bfe0f8c1f680591a3a146c00b817d061603d4523451b81921ddc3ba87791ae618341f486030bfe0f9c1f180f91b2e291c00d896d001a029202cc7750eee2b5c30185ff0a36112c00680588a371ddc3ba87791ae6146c3d6c30906162e9401c8a468a3710dc00b82c70d321ddc3ba87791ae603243b585ff0be21f1452385471df2183c5d2803712da09f426f87cb0dd21aec2938d5f0a3634d41fb8d4d017a37ba28dc16b0b2200fc04a87b10f5a20c4458888b0f7a17a428d80ee8f97032426f827d0eee1dd43bc8d730a8e05ac46488cf119622243d587bf012a03c401f80bd1a6a0fdc6a647c58eee1dd43bc8d73019200e45d2860f1df11c3e3bb877515ae0a9c38787c5148d05f626d860d0a8605f23e2c2c716de0fa41f185ff260d1c3e3bc8777054e1a2c34782c716de1ae43ba8d73019202ec6f9860d1a3a0fdc69a92c70e1d1e1e1798786858f000c16387770eea180c2ff87c508963474008842c8f8b0b1c0088d328f1b330c370877c8f0f1df4661450781921ddc3ba86030bfe0f9c1f181db08962e941fed30b1a390b2e1018e4e858f002402c40cb8b264bac434874480b3032c02c82cb00220b1a0c5c77b0eee20cc31f4059831601641f183d50d1e4c6a163c6030bf24b54250418b8d160fa41f185ff01ea0f742fc813f01961a6406487790eea17c4295818b0efa141c32182c715aa0ff456345078ef21dd46078c0307fb1b041fe42c78d1617fc2f8852b0d32032c1ee85f907d204fc1f180f503161df428380fb0ef21dd41638d5d01be4b54708477d8eee1dd497883fd1abd0b1e2a382fd02da03243ba876b0bfe17e44b5859306e21f1405e87450c1e183446d88e30f0e1e3446387cb0dd204bc3608c031a8a2e4c687803d0086142c6c883f712c1062e06487790eee1dd43b589cd131e29145238a3b0efa0dbc2c982ff0c8614e493987448197141c30185f903160b2c0658011058e12624b5c59306e21d14096886991c61fd644487ca8f8b0c2c3fa42c78bfe17c416392df08290b1e2f883e907aa12ec22e81650235062e0c582c68efb1de43ba93048317062c0098b6e8e1f03243bb87750bfe17c41f483e307aa14ac6bf80f505e6190402c92f11abe291c1fec0df1c290b1e163868f0ef21ddc1f183dd059a1ae41fe8b6e8a0f1a341ea83dd0a0e17e41ee83e9027a1dd44b5868d15a607d40fb81f90f8a11a43be869b0e1e0874434469b8d362b3c552810d14ad1df630185f907d24adc03b8b9f08220fe424c470f8ef61de47198e190e1e38b431486270342105c21a8cbf1c3d1c3e38780c90ef21ddc3ba8609111a1df43ed817f0342183c3c18d730e2635a2434c68d15a61f1430185f9093a12e4233469b8d362c4c0808cf08f8b17e41ee83e9027a03243bd87770eea18fc16584650cb2302c434864116661f12605c0c90eee1dd456b8acf154a1c4c3208f16966735ac0838cfa95a717e42f8857692d717e42f8896b0d1a15da4b5c68d0d1e25ac2fc83dd07d204f45998ad31c552e7e25d846695a71dd467885f107d20f540808161162525ae4b58ad30666) (ReplayFast.packedGroup 6 0x34660f6865a9a1f18c43044ce9a48a0652599c7770eea2ccc52b8ce90e16339a681d2d907e933ee31b8565243133e631b856508b52cce3bb87751666339246bd1f711ad2e563bd87791a2235843098b9499e3479c7314cbd9da23256781851d1c19324e251823b0ce12d8e5b18dff1cea0b747314ac78ef61de43bb8ac6974747f420448398ef21dd406492e71746184468d471790fa107441c83f08e231c4438b80309127224c3044c7d85c238125b0c77b0ef22d8465e8c930c1e32525cec2e11c2d2d8e5ce8e7496c31dec3bc8b6116c618345ac4c2ba45e064a607ce05015e3a4a5d1c7790eea4b9c5d14c0b83f2196a5d2c4a308b52e7e9258194973b0b6c74f4b339aa21c346a94ad5a45e0652569c8970c112b3e4478608958f35b45ce86131a2d295e38c871300612916234845892db10741f8496180c6019457548db8c12480420248af82d602f418380f08f8303c421888af0f81232600d8275007a4c92066c0cd07021eba13dc77304f6184433e413f8c0217d41be813e90d30a24050444989e60a440514447888e17f42244833870a1d623ecc4e1254904e6000800302711f2e27485970c0d19ee3b9867a8f8b05d40b247bf89e202823ddc2710cf11ec63bb83170d6a1c023d7c173027d1eb61b887428f570c4402c47a98a96171c27186068f1b0fbc26a848282af05a426680670bd23c4c0ab46b1821a1c4c14a90e88a5f05ac1b181070259141e0a985671d4a1f6227bc53b01ba03b21fdc16f007e164409841ef82d60db401e813083171dbc2c586a10e89053e185854701ef17a475f80ec80b3153c07a40318eea1ddc02c8a4725a6000c0184059806203dc001803107f601646fb80050a5d03de1fd80590eee1dd41f485ff0bf20f7405a85130f1a04fc28340318eea1ddc30183e707d21e34052896d02de0fec3bc8d730ed617fc1f180f7148e0c2c2a393030c16062c46588c90f761bb40188d1d0036363c07880b50f5100c63ba877707d20f8c2ff80f7148e180c1f3878d014a25b41fd93030ef21dec31487750eee180c1f383e90f1a02944b683fb07c617fc07b8a472606111401887791ae61dac2a3830b0c16062c46588c90dd61aec376814f09ee180c1f383e9014a17e42f883e307ba0f540e88259033e01e403e82f302c212ec1a584990d6207ba27bc0590eee1dd43bc8d730312488c27b418b8eea1ddc30183e707d21e34052896d07f64c0c30580c909be09f40b7803100be1dac2fc87ab115a024c97d80190c7a2e942508d350316061c748414f829e1e361fd8001001600243c6414f87f601643bb877507ce0f740a78005000608bc2978c111caa371c1008e8a829f1ddc3ba877b07d2180c1f383dd014a25b40a7818b0cb208d20c5c7750eee34d460880410315053e30183fb006217e424c814f09764b3a0a7c7750eee180c0a783fb80b21ddc3ba87791ae60fa430185ff0bf20f9c1f183dd000e00340098011027e029416980f915ae25b463f8a47017637dc6c4869f00360fec6a6477da492064a1fdc3fb1a39146e12c81f68a0f353405e8ad687fb1dec3bc92308063374401883e90bfe0f8c283851b087603dc3ba87770c060f9c1f480310a0e146c21d80a312da10d41fe80590bfe17e42f883e307ba0f545238d950a1200643d68ba5059e074434981650a562cd43be80611986065c61547ad8eea1ddc63f83fd0062141c28d843b086a1e3430183e707d2028c4b680590ef235cc6a6869f1b3602140048dc68f1b01643bb877507d217fc2fc83e307ba0b4c07c852f0a2631fc523878d1bed146e28383fd006201643bb87750ef235cc06485ff0bf20f9c1f183dd0a360b4c3d68c7f0c1e2e940ed8437007220cc2898a470f1b02fc6a6451b8a0e0ff401887770eea1de46b980c907d217c41f383e307aa146c3078ba503b600dc01c896d148e059459a806100c630ac69f91e308161e3228dc0b50a0e1ddc3ba83e90bfe0f8c28d8a47000603da28dc7770eea1de46b985470062146c00b84370f5e1ec228dc3fd0eee1dd43bc8d7301920fa430183e707c6028c0ed851a8f631ddc3ba87791ae60c2c6be80c90ed6365c07887c50f7e222446d45078a0e03243bb87750ef235cc68e860d2612365c1fe80030f5b01647858e4f0eee1dd41f183dd0f95141e3bb87751a3a0fa430185ff07ce0f8c00b80a312da006c07b8a4687fb003c3bb877507d2180c1f383fd12da001405143fd800a002c3ba877707d20f8c2ff80f9148e05e402c80c90bf20f7409f896115ae02f405d8d4d18fe144c283803d007e304469a818507ee2e9497283fc8a0f0fb43bb87750ef235cc06483e307aa36143d880191a3a2e941fb8da50315053e3bd87790bfe111468e8627085900c63ba87770c060f9c1f48031014625b40a78011001e34cc283414f829e1dd43bb860307ce0fa401880a312da17fc2fc83e307ba03e409f8a4715ae21a400987ad12c336746c480851b99053e0048031029d1ec62a384df04fa05bc306801b012a10cc3d888af90622142434c7750eee0fa41f185ff01f2291c02c86030bf211142898d1d1a9a006c05e8d88829f01643bb87750c0617fc006800b088a14bc9898d1c80631ddc3ba87791ae60324018814e906701643bb87750ef235cc1f183dd1bf237dc1698ddf0d2631fc1568de48f5b01643bb877507d2)) (q (ReplayFast.packedGroup 6 0x3a9612281949d2310d42094e8b9e22101a73fc46f198139d696c8b629cdb15343804e6798fa1d0497688aa9cab0ab40c14e33a3ea09148fc81e69c63069c9164e2f8d2a1f9a716c24503cd389e6a987649c4710942034e1f8822105c5b14e1d889a17bc2954e1b8dca1a9a70cc19f0336056470bc30f05e538562518cc09c27169c1c287ae9c23231c97687409c1f09540dd819a9c0b0e9c0b24dff88ea37f604280469bf3080c6fa4d85840636126fbc4a30d961d743394df3a3ea47e410181e704762bfc90f8df29beb06cc0bf4df3833637be0d0817e9bcb128c20a4ddfa3f2487c6c24dd784ce066a6e9c411082e0fc26e8c1e708ae193411d888e9b9b0e0c3ad4dc5833e067411d81a11b89371e20b84a3082137160f38da5a46e05fa6d0c23b0cea19ba6cfc1c1033536763f087ff1b09366e2378d91a41e115a6c7c85310b6487c6c4c7851b0b05fc6bfc1e71afb06846bac23b033535ce3728d65959e22f43644157872e055a6a9c88711e133d636286150eba19d43354ba5840e11d4327496b8266047a474c47508ad237634a913891ab1d74362488d911a19cc2af8ba491a712ac20448cb872a4a1a3e0c5450f81141e0b48506919305ac95d48bf82d64a5245cc16b258122de1c792b491631374464414f82da053a065c16b019522be187929a909b150442648a98b1a33d2451c16b12d5226e0a18d729113050c742487d8a8222ba3ddc7730f7513de0b684f68f1b16243c647ad8ede1eb243cc7711d5520c63bc92c28c4b1de431246ed8ee21bb2375c7710dd51b9e3b886e6825f05ac097412d82d604b2094c16b025104ae0b5812a826305ac09847638eda1d8a3b2c76d0ec91d863b68760811f05bc04746e98ee21ba204ac16f012902460b780908cef1dcc33b467d8ee619f2078c16d01e103b60b680ec81df05b407747418ede1d023a2c76f0e891d0e3b787428cf31dcc33c4821906220823e6c8310f99213e44488789047222442747d791121f5a3d0c8230f411e6641187988f3f21f43cf479790fa1e5a433c8b110cd217e458885e900f22c440347b591961ed2438c8cb10e121ae465886a9097232c42548179196205a43bc8dd10ed217646e885c903b237440e40b391d202ca43ac8e910e9226645488b8912b22fc451479d917e1e72445c8d511351e5646a8794910b234c45b488391a62262304c8950c1117a644585e8910322142f4487f910617a2416c8810bd120ae43f85e8879720b41e547b390560f2a059c7b301651ed63da80b282a705a40a9415582d20552049c16f012509ee26d827a8f8b172c3e2413982e604e2066c057019934ce3bc927c90671ddc419486982ee21a23dfc1770f7d01660ba805883170dac0c542c782de0b1a297c5870a5d33c63b992fa814b05dc052409f82ee027a04ec1770139028e0bb80a2827705cc09d40a182ee028209bc173026d04f60b9813c82cb05c40b2416182e20582658c63b08b131f63b991e481f305d407c40f582ea03d23adc7770eb51c163bc87048e071de438147018ef21c0237fc7790dfd1bf63bc86fc82bf05c40af416382e2058a3b4c7750ed11d663bb87588eaf1ddc3ab47558eee1d523a9c7770ea511260bb84488f5705d43d54b97828639fa414c1b7079620a43f9c8cb0fe5223e33a882f894619ba3fec3cb0bd24a7441747e78ffa2e5c8cb91110352182444788d50fce064c17090b0972f463488781a904062cca412c82507951ff616d87fd172e47325cec3cb106220ba3fecb9d0ff922462628414911b1ccc39a864b0cea19b23fed1270fb7080c3048891111a22fc46987fd0fb6303e0f4829903052e7616d8b978c12223c05788d50fce064c0d4909296c711bc1f84803900634ca405c8e910152cce6a9817e95ff223430448c384b2020244bc34b03ed2116221883f800e112a400c22303e91fbe12c819e8fb30964151819e8f23234c3c846e1a5fe1012294d2fd07e10fa62938cbd1665050e8f481430d261de43ba85ff0be20f8c1ea82ef0a51050e8f48e6d0286303c8f487750ef619ac251866d0476050c5b18cbd173d050e3ba877b0cda19ac11d84a30286491c76841438eea1dec336814306961a5411d91e90ef21ddc34783e91db63b4c76f8ed90dca1b8416a81950fde208c44b88c30c121b1c388870919ed1b8676d85ff0be2149c3bc8cbd18fa32c21f4c143069647a43ba877b0cd6128c336823b0be2098434a83e907aa059465e812108121f6441f92c711aa223c3708b971e191b8665e8409108a21f43f681910bfe17c42938801173a3c0a0a1caff23d233c4768877515fe47a40a1877907c60f546b2851505de1b826b2c7750ef619ac251866d0476050c2f887790bfe2e7c16a85298a521b823d3c87d0f4d343e28e8408973b1014674883f173a0b8446a8e11111e343a57fc69302871dd43bd866b0cda09841f492b70476128c8f48dd11e0632f41f183d505ea17fc2f885290286359473641439c46381463e814315fd35966b28b9e9ae739fc743841d1cf935c637286c89adf1b2442188c1915223025cbcd0f1e112d8616d8b60972b1de45ca8b7b972e18345bd4d69840607a26b2c2e11c1931f663e8e669abb11bc90e4b9d973a39e26acc1831aa7182496b87da9a974be47154d3d8ef21dd40648d690c1e2e6a68dc77b0eee03246b1870d19d5) (q (ReplayFast.packedGroup 6 0x17fc4224e7b8bf217c42b947838f063c1a725d23b0d2a380e73d80af1c052dc631d8b709aab07e495c823b246647a472e8e7918a306a40bf8b539aaa0642384c7091e0e2914305877907ce0f8c1ee8f030d1a3c04372923b1d0a050c91986951da2392c1678e9f055a314421b8d9503b606cc5a9523ba57208ec31d92d29da30fa430185f90be24b1c52184990aea399e1a88800948b0fa47724709948a18e43844d3d88d207e45b8ce6708ad1e0e5b8878299ef4ae43bd877507ce0f5413484c50cd5291652283e90ef61ddc30185f91da22e6440092c307f24b1a3c1c78314ae34f25ccd2b90ef61ddc68c4b718ef61de43bb8b9914ae1c2c6798cf70c1e2dc25ccc7771a36359c3078b990e1a2daa6b3c7790eee359c3868cec9da31dec3ba866b09460fa47408cbd8c6e1dec3bb92f71981291652292f3082529161f488891dca149e31c860915a621643c285268e134ae411d92d28a4f18e495c823b0ef61ddc0f381eb03f2295c522866087d34c349548ef90be21c242ff930d0a4e48ec1f492a91da2180c221877919793b469868ed1261a4aa498b841d1df11c2698692a924761a4495592bb0e124b3a95dc89b0c724b02384d30d02861a4c1ee83d50d220d4c95585ff0c0648ec95484430eee1dd495d8711199a1c2466552bb89464c3434893171dbe101441e920d2575342e3bd877507ce0f5413484bf0cd532f678186e5197a342a955d23b261a4aa495c823b0ef61ddc32c865b08d207e49555317a4763ae2989c63903cd4c4636e852aa61b1dec3ba84b90cd50fa69868f01259e0fa425c814287d312e43bb877b0cb2117438383dd07aa1a3c1a9868b0bfe17c41f4530d9e021a34783530b88d20fc2521d2b90ef61ddc68c8a42a60f088c0f952ff82fe1f8497f87dea60b4bb44165303a5b20fca90bd2170ffd4bfe42c91f908b64bf652b81e8a5f7004c11740d187ce0f8c06852f986a207da97ac45d0ae54bce2ff85f10a554bc631d8cc0a5c34b840bf52eb959e222c30d5213a426115a6efc2011bbd4b9e2af831f0e654b9638592189db71b9476d52df8d260d4a969c77b0eee4b4a96bcee71d9a107475952d3a3e6302c0f352c389321962960cedf1d92107478652bb8ef61ddc97b83f0a56f107465f52b5891e118a955c14323ea18248fc87e303ce39f444d83f0a55348ec0a1877b0ef21ddc30185ff07ce0f74313865b0cb218a4222848f039a08ba952c20116654a760c3822e8a531074294529ba5fa1012294c5290809365e20e92da9b174a6c6cb81a91b154a6e0d381b31cdd18fe31f870b08b14a5614180a10002028a944c16f110221fc3c58ea701260f04078528780720c6407c5285912a47d293ec6e50c2d49e620b862a8c2b465c30a485b8f42216a939c37b04fe0faa6decf8b09f23efa6dccdbd1b720faa92dce2b1c520faa924c6e50c35491627592a6a46b155407a52258342488e371862ca43b4a64376520f8d2a3fd2902c4ab08ad25ae2af896aa403002c7d151f789ca10428f7c1bf0335479e9428764a3cb10ac5b151cd801a1272858c4f924093f8610380469e27081c6fe4e679e26216a70fc695221d37ce25590b09ba7065c6e24dd186261c0221cc4b70872104211ec23d1be6374c88b91f50c1239fc8fc8857112a1f8c2518dd11f3a387c88d84ab1fce099c9058f47083e2d8a717c0ad2125374e8fa91f910ae22546e94df78d2a45da6f2c00920bd371e8bf8cf5815e42ea3c0c7810fbd08f66fb8dc719ea08f488d86091cfe1f8c5678de505c2424a6f2cde508062d8a6f2d1eb1bca06526fbd1f5112a215c8fc823d222e374e6e98dd1840e11d46e84de5847637da67accf5181f11bc6074cf5847a33d2283c5b10a0d33d688b91f5159e215c44588bd1bca115c2518411082a105c21a8515224e33d4372868d2255379623a8dd3801a3e726e3c23d21f9303e73f860909461f8c6e9423d8e0e080c11e846f23ea182457f8857112a1f8c90f84590c9e19341f883f5030605fc2c0836b0d42399a5d2c7ff111b1f8c42c83f11b8e115a3f3cfe1014e3f4a3edd09b0d8b1a54235c0af226d08f636287e70c16080c8fa860915fe1e748fc8857112a47f490f81e903ce496c11d838b0fb6473489d8eb5233a3afc11e8dd11eca2234239846b1f62482c251845b0812101429b85ab0866054444047db95fe487c34a8203174a3afc00387db1ebd2e96101913723ea47e4607488d840611d40248047174a05fc22b864d02d60dc426981a9034a497a3f3c63d0fce38bc89d47e78c7a38bc57f921f000e47ba362cde50fce47cc10181e903ce0c7c11d91f5159e2bfc42b8895117a487c4468dd10eba11d436286e323ca3afc8f384110cc6189a8f3c43508763d928f2d1e522751f9e8f384110c7a2bfc90f86950fce44ec21b91efa28237e47a851e7a3e61314251820303ce18f48e691f510ae115c23a8e2f23cb00347d151e3a43e3afa8e6d13b048a3ffa6f2c51523ea215c8e68de508ad473623982030a2a47d48fc81e903ce0e2c57f921f10ae1c1c20a84a308b616ac08781830ace0d7c14c887b10420cda8cbc417082142c67888d0e974718242558ba29e2f070c0cd496b863e25aa6efd1f51bbe2bfa789c78503cd3c2e18587fc9da710d42084ebf834e05fa757c2e1032937de8ff88bd1bee1022755d29911d9) (ReplayFast.packedGroup 6 0x1daa624c51d05c21df2606c33123f52fbe67780ff159920e61f383e300024b340ed88389743081c5b84b9588de32fa5c3c8590fc12d8657f921f03012d063bc87771a62190c5f74b1388e23302563c00d1b81291694c887e8e371f8c1f9469d8ef61de43bb8d2d170e183c69842cb85e20b2c7844443883a236a1abc8950c9908c63858b128437122423140d18956484a067c0d1001a034438a80cf028603243bd8775259e128c10d8b971b6e11d4103871b16e1086e31992130ef61dd423a8da90436372c336823b1479086e23a8da905e2149c009876a81a3033c38a863306ae03240688ec108de214a068c6030bf20bc424b85ff0c16110c0a1823108de1a7473e86330eee1dd48fa821b23f2157c0f4831f14ae1ccc068469d8ef61ddc563423185e21dec3bc877707ce0f7467e8d0119fe291434e860f17ba08c4624435785e23bf41ab8888966318644458ace95a311bc5224ac78c8a191c68b4a458ef61ddc67e86431a010d5e1ab80ce8e3708ec33643578c661dec3ba868d23ea47e442b866b0cda128c11d845b03d6295c783423184622dd2067cb990192050c7408ecd05e23bac31a88da8193182c3bd877501921c6c336866b0476128c0678a3d1111033e766842506ad03260648f07082e17fc2f88691019d28f631d87770eea2b4c304878510b207ac973845a8ed7394c3b58e37040e369a3b5c203041a36a239fc03f252d1c6e0648f0687f33b6c76c4357a5ae001c6c94305918a49fc3b1421b95a618243c2885907f1034677a846f1d91032610d80c90e2a18c4522870b01a2486c772417da39a0ffa068ca450436032438587070ef61de40688e7b1ac1034652287150c8e086c064870b0e0e1dec2fc85f107ba0f5406880fb0af2346c602835703da4ae2068c60b0436291438a86470c26034431880c902fa16e418280c925ca3aca182c7150c16086c52286470c260344064817d0ebe3bc439b846f0d163bba0bec7150c16086c52286470c26034438d854309aa1cf43b5882d02fa4984182471b9af211bc6bd40d185e21dec38d80d116810c162fc87070be2105c10d871501922914385873d0e7e184c2b9860b0ef62e5456480d1025e11ec23a8eb282fb1c54522873d0a861dac26a88870c26191c39b821b01921c2c38384170c161dec2ff85f90be205f42b98b9501a23bc435e852b1a9d05f646787070bf217c435d86e906160bfc18285730ef60f8c1ee8b951a36301451e8cb718ee030c14e817c948b1c54318821b01921c1c20b860b0ef61de43bb876b0bf217c45638d6d0a8615cc6b18a570b5e352c57f8cf301f62284324864b09aa160c0688a450d762e84568811116c22cc25d0c16b06da010c94b4b618ed605a41cd92b2948b1dec3bb85f101921de46b685ff1de21af42958d569487054c3c785e884373b9410d87150c8218dc429ce15259d086e772860d0c160bc43bc87770c0617e45d0821b0e2a191469880d1092d1e0e31b877b0eea115c65884a314ae4964338421b84361c561788efc843718dc305821b0e134a14327421b88de11d406887770ef230346da821b1cfa149e31b8ad323ea1e1442b8493a5fa0fe210dc3e707c6086c74243f98ef61dd40f38c9308b50fa64428afe8463061411842f187d23b942498a45094648ec17883f9197a3a3a1fcce4b05e3124c522877b0eee196c0fc92c708d248cc29383e707c647a40e9870909460fe420b82f10e2a330431b8d550f061a54346921f1cc63954739471587f2105c2498a4509461c2491991e90a4e0f9c1f181d3258e11a495c82f10ef61ddc32d81ed174220e491d863d0352330438a863706ca0e3c6aa923f01f60ce440d881d11b223ac3a185d30ec90bc61f183d51c6a330431b8e5d0d2a1a441788e3d16c239623c1d1e90e12124c52284a3257208ec3f2885308aa157c5218e471cf11c2691d8493148a128c2938e8719ee1e0c3848cc099ef124c522852724763a1c8f48e6f2466393c25192b904764b1c2348cf710aa47ac0c880071b151e0e2938e870f063aea723c1a903212e8620b87790eee2b1c308860d174129168cb83f89137180c2f8930f0991124e0a1852707f24ae411d877b0eee0f9c1ee92cf258e196c251846903f22dc444d849325f5149e1fc841726110fe63bd87790eee2914293862707f2196269ec2b50301149e2938ef899ef0fa4773845708aa18dc2af8a431e19302e10092c8948b29145ccc4a3259d29162938a4517323a1c1f48ee70c764ae411d877b0eee196c69e865897334ae411d877b0ef21ddc30185ff0c52189c0d08b99100611140e692cf258e196c251846903f2302c65f8e35248e3912605c8031d62491c7324b99a58e11a45228cf70efe1dec3bc862903420fa43bb8c0b0cb607e47688b99197e18ec7234ed19d6618ec73e4c0ba58e11a43bc877b0c524ae45228cf7032e1dfc3bb8ed11cfa39046058dc49da31de43bd862919ee1dfc0d0877718164ae411d8b9924a6079a5ccccbf1c6d29161f4877b0eee180c2fc92d50cb2088c24c478387d23b9c3bd877708d211c433082231b811c261f48ee70c6e3b4478645278a4e2e641f48709148a290c305878324660f9c1f18e85a3d2074a5cccb990a4d29162fc85f10d2215ca293ca450e121a443bd87770cb607e48f885271d0947c695c823b1d1e18ec8f84f038c06))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4c168423384660f6411b453184fa137c33d452d8a6217b42964e1589b2162443f4e0d861e0a040cb81d89c0715442a48412844b08a411283589ba71f8c44e46898d1247dc9534dcb882210542a5844c9b834bb43f84db9897e118a6dbce0f013936d622684129b5307d40fb8219042a095c1ac4da7837e0c4c0ce4d9583da47ba6c9c4e50cce07cc10a821d254d363e1418075014136361d683a303ed362e1d2839d03ed35ee2e683a987521da26bcc5cd1adb0e8c3b44d6788c6119c208841519e716fc6794d6388e20fc26b0c21d0cbd356e98287409aaf08ec0f94d5586a2047a6a7c1f503e60e7c14083589a9716943d74d3188560fc2696c0850045346e133819e9a2f460420f91789a2706fc0ce449f843207d224dc49f0bee126a688c41f07e12b1e563861a98ef096463b851a9a1707dc1ba81f299ff0934147819a99fb096c0f94cf78392066a679c54b0c0d334e1a88120997b096c97c4cb7868607d264ac0090275324e0fb8c77833607cc1ce830f17292f760fb8b9503e52e661d385cb02c92e5e1d08164972b0a1c1ba835896f713e41f94b6f82ee05c412c80789683478c3f24b058cb619741bf8ae38b461d5a568c41d0c321014563d1fd11392a8e12d81f694af11bc22b41178742171408b8160949347ac8ff84070d82064a51ec6d71ba122ee2a687028c4b0c6c312489b817614ec076488987120be441348538b264bb493092930e8604bc19a821084ef09dc33c412b807e04aa41cc5c907521b7c3b4480383ee07cc1ba828904711f2e31a81e68f53121c23147838706195c3ac477f852202923bdc55b01e91de6346875a8eef000c00087ae8eeb2564076476b8ab61c1238ac9ad169a02f452d471184b64c1a34ec67f0cdd125624a86718cfe1972018c03124e5181e01887ca88bb00c43d443eb80624aba1adc0310c0d0d6601883ea85e30d641e6835a8287085c0f940c9806207cc0cd819f042e0c3c1f540318062050c064845d0ce20bc43bd87770eea3bf474f863523ea47e4336823b03d60c7c19787330ae238aa338ce0308bb1a54018c0c900621a721fcc6bd081100c61fc814305e203243bd87750cda342c018877f261a1daa1fcc77b0ef200c431384170192050c3ba866d1a161dfc78386710e2208ec96784a3261a079c3fd91ff07f2101472243f98ef61dd43368f070ce21c4406481431a161de40188dd30c5100c63388f0706621c5438880c90ef61dd4336823b259e128c98680311d463a4c56791f523fe47e420281e7084a080c6c680051c7900c63478f0101924c34349868f0e2a3c1c338871114ae0c7c3bd87750cda08ec96787790eee1cdc01891f523f23be43c183f91ada359c0f3864508ba07e45a047839e0e19c43888acf23fe1a4c96784a3192a1022338cf070ce218c43bd87750cda08ec8fa91f903d6032434ed30d111119c63bd87750cda08ec0a18f0705e23a2431c91fa8c7f11a4249c4a308c5050e24981428c072fbc59645ff98da27ac05e8a868bf3351c63c80bf147d17c60808aa28a4f1f8c45d4497960a0fca249d30d01930324706442d8b7a0e6c958440ba4fe1d921fecab3163603fc66943e794922b9c0838ae287c70d440fa42cb814e04b20e8c12f039b0b1c067c78b0f91032605780c9247a3c1a064c7790ef6032431483e70c4e033c21d83e3039a074438a81a107fa3b9431b82cb1c8247a473e820302fe1f7c6c791f909250b2e0648ee5085a1c520e6c71501921dfc165840b039a0324772842d8ef61de431384170c6e39d20e6c7790ef6032431481a10c4e033c1fe8ee50c6e1ddc3ba8ec11cca1cdc0188acf245a47ac11d81930ce21b0c35f81cc8817032406783fd1d723b94064860b019e0ff43bd87790c4e18a40d084170c0617e417884970e2a102c06780c90ef61de4313843b1b29102e237863716c620d441b879510ae0094011863f0ef61de43bb8d2d081634c21eec30b0a8e0f72205c30b0a8e137c13e83dd8dd619ec1eac80d11990b2e06780c907fa1dec3bc8629001e06245b74235835606420e6c40b1ab5032677c80c9059617e438385f10ae63b94178860307ce0f8c00680010016073441c849703b61c2c11a869c85970bc4772863707ce0f8c1ee83d51dfa36e423a8852846b0bc477e846f1d7107363bd877907ce0f8c96680010016344c68881db0c1e2dea067c0cf039a3b940a18e870c7647cc06781cd1dca050c743863b242a3b940678143039a3a1c11a8f0d158e1e0a0e6c1cd257208d440180cf02863b9411d8b99085a3a1c16585271e1910b6178877b0ef218a492381a11daa2e5c7228edf0c66080c97f42359006033c772877b0eea08d4967866d0476128c0c782f10ef61de41f383e3085a18a4313924703a23b545cb8e45087e080c758846f16e110b60a18a3d1d0d08d60e680cf158e050c17886030bf20f9c1ee8f0300160014009849d046a10b45688bdc839b1dec3bc86030bfe18a40e686269007180c2f892cf09924c3c3bd87791136189c314860302863b942ff83e707c60f741ea8e5f172a07360e6801308891dae3b5880291374b3c067889b1cdd2b1e1788f091dca11bc23a8ac71d752b4630185ff08960bc40678f091dca17e424b8ebb085a2b425cac2f11ce21dec3bc8627082e18a40d083e707c638d40e88203087e2e54732476b801a) (ReplayFast.packedGroup 6 0x4940b88173028a04145264149919e1bb20a2c10b024b05c40b986df16160494675814507360e5c34d8665183505160b986df153a05c4585812519d605145f783710b2605d4504842d19da151c1858acb02ee256c191816702921a6c2de876511e223cc4438b9d09a609bc66d8667183505260bb895b02e22c2c0b386650cc6306c66d826f0b76134c3fe41479c221bb20a2c3db0bf60512092c1750dbe28242168ced159605cc54e817712b605c4585816707b617ec0928bef028b1de43ac412584fa151c1858371024a05340a5814707961c3c98a8ab8824b0dc42c984df04fa151c18587fd0bd205240a28dd5058e04940a7442d95961b7c0ba8a0902e62a740bb895b02e22c2c191860107c2059c1ed85fb14aa190c18382fd06062dac6448c431daa1b54675869b09be16f435b875b0e0218945f786bb1992164c2a2842c8d6f05d45048173153a05c458581670d321adc35a8cdf17de16342a08d5a95971b7c0b88b0b064605cc1ed85fb0ede36043bc8bee8c871b7c5868a55159605d45048173153a05dc4ad817116160c8c30083e102ce0f6c2fd83e50796209c993870f262a1cf497687f319922c1c5b5801910fa337c566875b0e0a2fbc305861f0b261eb40dc8ceb02f2137c321809517aa00ec11c4b078dbe2c3452a8acb02ee256c1918ed5160e137c6754b0d82e22c2c0b9839b07261a6c36a8c8894ab05cc36f8a9d02e22c2c1ed85fb06d20dc46218a5517dd2c1e0ba8a0902e62a740bb895b02e22c2c30081670796209c98a92ed0e7a33243128acd19be16342a080bd0ffa051c076473da62a1c3c2a2873c959b1a643598bef0b261d02565c17712b609e413e8b6b1daa33aa561c60102e20c1c1818add15f21adc31248158c020f840b888f311ca1d8c35d87010d321acc40a4aa18c0217cc1f083d30da62a7e7598700953305c40b98389071e2c0436a869a8e770c1c13c801907961ba4387873a94ab1ad43ad4a5382e203fc0bb893306c618041f087b10e06374476d8b2d0c161a643a088e11233203429846d58c0217cc1e986d51d66374240ac74116591cf600d84dd01e21cee09280948dbf040c36f46e9803209e472c80f08dbf05c40b981098212294a2f8c81505c50c8e2f983d30e0e2c443b486cd06450ee643f83b590e2148a191cb110bf60f6c383875902e205cc19183b5021a041c3898a54876b1c1c2f983d30ed21aec0bb817315420ed41dc86df0202246426f84d3153e198c54c43b98772151c18585fb07b61c1c3ac85f10ede158c2b0817702ce05cc30283e5148a221c30588cf254e1ba439d87fd0e7a040448c827d153d1cf60bb8171125609f458643b58bf60f6c38387590be20ee42f983d30ed21aec39e83b4954305c40b98b0f02022a822f8c17102e617c239ec17702e61b7c0808397123229dc26f8665153d1b7e0bb81711256137c2698b0d0cc62c1a1dcc17102e605d44bd8101132d0ed61da83b30772158c2b0817102ce05cc30283e50a8e2914443860b119e22cc95386e90e6e19e45868101153d0c8e38385f307a62c443b486bb0bf60f6c3ac817702e2059c30283e502ea1b7c9538ac306462c2c4ad8cef141233b4675876f06e20c2c2a3827d09be1cf46ea92dd173a05240a28ab9858e0494076432382ee05c40b38323065a268407f8b2b165a24cc55c8b28958705dc0b3817302ea2a745668acb123e261c5648323065a2ae63b7830b0a8e09f426f8b9d0e7b234445a86e90e6e19e236fc7070be60f4c58887690d7617ec1ed875902e205cc3058ed906660c8c196873d0dbe29d656580ff16551b7e4d086bb02ee059c0b987710616151c37588c5119a234440a880d173a3b7c5228ee501fe16ec2db8147123e2ae456182e304de19a436f8a749dcb05dc0b889330a6209bc594866515d53b7e0bb81711dbe03fc499853109a62ca43318b1c9dbf05dc0b9891f0a62134c564866315711cf62fd83db0e0e1d640b881731db62b3439c873d0d163c3a76dc0ff0b262cb24d0c17102e605d44d080ff130d29163b8830b0a8e29143754ed982ee05c40b3817302ea2c2c4ad8cef153a2824676876f0b260c2c2a386eb119a233c406853119d6198c66d85bb09a6221a76ac60507ca3b4631092a6962305c40b9869b0bf60f6c38387591d9a2c440b88b0b02e603f454e4ecd82e205cc38c870d0c052c460b881730e1617c62f88b109d9302a481e4ec184fe08e2744c20102fd36d67448db49d33381c0578e989d1710747454ea984b2066a72bcea9055a395a75dc1131d73166c09e4eb38d1a1da2758c5cb02c13a8e29b85b30bd13a7e02d8d4a8a0b0a2405245038a0614141ad4e93890e11926b4c6351ad13a3e13081f69d13104c27184149d0f0e0c13f822e9d0b119427084669d030d2c0fa4e7d8ba21da212ec25d049e0d62229c3f108a6101273dc7a90b82119273cc4350c5539ce0df862a9ce308340bf4e6f84b619ba732c17702e212ec03d4e638e6e13e415a86a896a7069c5a98ebe997f069c65f4e5f8e6e1c2272ec12d02a61f3c3e14e599d4e4c9a729c7750261393e2de839b02a9392e0fc81829c8b0e2c1e54e41a41a487c1f980bf0301125e05e80bb092d0a7614e82cc9c7b0c440ce4d8f89ce363a18ac315061a067271bc41f189138d61ac833d05e538ae08c859b0f5d0b4621d8410846f)) (q (ReplayFast.packedGroup 6 0x3dca5f7c28306b12dae11d920a965f0b9c0cf4b2d84b6067a595c4170a2a104a594c3db0c31120e96c84828a4f149c7314b25897a1da2590c7970fc12c7623185c10aed2c6e0e3819886f70dec1b981f48e3f1cdc38f4af9912a1f7a414c41f10512bc6132819e959b0e741ac4a4b883e101a086caf1021a292c0838af8821b04345664af194f6310c0808af0962f1cb41bc8756962318cc20f8e74961b159490d45138bd617b42894b018bee17f42894aeb986e2bbc06e89dc95bb2b7457b80db13cd2b7607380df13292b261d58164896f12dc340866e94eb29d47ea82ab1ff12b0e11d81989197232c7ee80ad1fc52a8605780ab1f892a762cc8752845b096c6854227845a089c1ac4a9983f20c7c0fa4a75855a0ad47e543f3a43e4834442818107e6184c3534a579fea294e0578fde949b096c0cd4a498972359a522c41f07e516762ca859d08c9116e31d845a947b1074203451183f2355a287c5110bea143a4d0c41d260524ce198893292c30cc40f44933840648e46b448cb81623f9210fc21f196d22de11d8672916302b47ef48ab9fa213e480a48a3912a20da42ec16f10b91ade0b686b691371db4465423182da08c21f2c16f07c922261ce8e3490c318cc73f47c182da1f02429c5af116d20ce0b68a449063133c751481582de3852407c0051b6d1f2e1af8888847b18cc11e47b98a8a22c20a7c771029d032e1b880ca87b709f41ed46e987261ba23d9c4871cf504ae2c8812a8f630c0c44d47ad8c66295a35acc93033d09a63b788a283af1ad41344177863605da085c547021507560eb83df03a91e0e18880f48eff31dc68d477b840e1f2a3b5c25b0ce51cf61a5812088af18ec22b473b8b261eb2387c31b10611b7e1d38eb08daf0e0474f43af875e39f2312c5570c491b5618e876a8c53153451e460589e61dfa301c31d0ef515f62d187828af7156494340cd8b420332256c5a71065125e524861a890710ac1f943fd89ce02821f0c67f0c510b26164818c87b7137c04887870dbd0ece2be85eb0af50cbe28e8406865b0f5c1ec91e0853b150c30686ea84d30dfc18b822b8eae17d438241ef8b321d5a0bbc553106105361bc872b0ead052e138867a824f0a041d2819704d1043e1ef83d90539042e18586ea81fb053407e810f01fa0534082810a824b4a343dc410b829a03f40b8817302162932084cec501dd03f60b980fd153a05340b8810881fb0534092863d02e203f44d080ff029607bc09383b3065a2a6453a85470456180c76d87ad11be3a9c0bb80ad01dd05de0a680fd01fe05c40bb89331342052c0f781270766049431e832d04563b6c30187ad11c61cf458b88e1101a0e2c57583891602005c00c8add1c1a182c3118cf1159108ae0a680fd134203fc0a581ef024e2a6453a854702e205cc1c7869b07162bac1c48b01065205dc4998363024a18f40b386651592137c11583e70cae2c6c01f8591065e22cc3878861110e024424084ad0cd22c72197c17702e224cc26f86de8457137c01e821110124a4c38788ab012a19f400b80190c16383456e41ef82ee05c40a680fd01fe24cc09281730ee61dbc5648b2d0ca2194c58d805d007e35da0a5c17702e2053407e80ff126609bc13e8aeb159219940bb8171029a03f407f893304fa2b24092817304ea0f9c32a8b1b007e194c76d860306c6268431e83e107b61ccc0a587ad1b92238c400822b0fea3a341fd932d065e02d457c92e31d59049e0b8814d01fa03fc1b189a102ce05cc1ed85fb024e17542ed853b0a82151c2a28b25164229d458b8aa115861a6c5ce88150e0e3b343598756824f05c40a680fd01fe2684092863d02e6049c17e830b06062c0453a8af90daa1a6c0f786031db63b343d688e311b249fc1fe85b5164a1b5c5868a5315910ff60bb8171029a03f407f893302ce221c26f876315921aec58641ef8c020f6c2fd87b10d6a1a443ab412782ee05c40a680fd01fe24cc1b189a1024a18f4300816702e618143d98b9d104e0f2c403885f101a239493093150e7a2c5c429873b162207bc3fe8edb0b22049c2c683fd01e22c84328801707ee2b24226860b101d07be0a680fd01fe05c40bb893306c6049431e85d30cf22b240f786030e86052c331866512c22c720f7c17702e2053407e80ff12660d8c4d081250c7a05cc329865107ce2c6c01e821303de125c2414b1182ce03f41b1882710a61ecc406878b02ee05c40a680ff1266049431e8173012200f401f83e707fa195436f8ac890a705dc0b8814d01fa03fc4998363024a18f40b984d909be0ff456486510caa180c1f3803d10a52c2e2c9874481fb05340b880fd16152c3e4358500901f09f426f880e90bb136401f882d10ba1202564c17102e62b2407f8b28961b18041f087030cfe049253ac14d14ea33b2301c14d02e205cc3014b07843a07c2566c0ff150929d60b8817314e91aa657f88850d512b2e1008d58957319a43994a558cfe1de4391865892b7208447247798cfe19b2377c4bf08cd1ba606d82fd05c91b7e13e86788d6f151c7854643891e1192216c01b179d05360b88173023a05321f2c3070dd10f4e3778626872f06a495b43238c62397a118c30b0a8e4af2092c17102e60474092814d87a60f6c1f083e524b5052e0a587130e1a2cba0a5c231161505169768742824b05140878124828b) (ReplayFast.packedGroup 6 0x2c1088991100a05ec3f98dcf036a06543f48068809705b428d816b02d225bc0a3837702de23dc74181670096169c2568351027a04ec04d8051001e0fac5668993061e265493d8990809705b428d816b02d225bc0a383770096266c2d287768097146c0a3816902da05ac4b7837702de23dc025929b1325012e234851b02d205b44d3804b02de23dc74181f90c8e07cc6c784630afa3ba2025c16d02d605a44b7816f009623da2becdc308e2001c75e4147a54226a40b7851b02d205b447b81671d0605ac4b78d8b03ee265c2f285df07860efc31e880103ea1eec189830d061e26944c8857d0e0e207c4d38811028e183e309802b133115f60b4816d132a26940b788f71b1e05ac4b785e50bbe0f0c2be89a7102221e446f92990dda183c33289a28afb0e042d3928d0afa048423185c30ae526a60b7851b02d205b447b81671d0605ac4b78d8b03ee0a0c4cb85e70bca0f1c1e189a9254218f440081f50f760e0410e8313061a0c3c4d2899513223ae472d85a70ca61d5c4d186990c1e19f41ea86ec9cb705a40b6830f13220c4c4d2830d02de23dc2f285df07860efc4d388110e1a051c78d8e5b0c2606a434789991cee385c3df4eb982da05ac0b4896f070218f44cb85df077e0edc383881f134e1ccc43c8eb911b203ec8f8481f82da05ac0b4896f070218f42f383c7077e0edc2d38653027a268c07d860f0cfa207c19c52a182da05a428d8e8302d625bc0b788f703ea0e0494dc00525353c5632087131e29248e491927b82f6392277fc3ef25790bbe0cd82ee99b70a2414181f28f7707dc0fa828307020d6228dce8300060c443dd83a70f0617b40b2816111ae146c66d834b05e5235e95082ee8f770c4491a87ba852313cc14847bb82de05a40178027125a05bc0b489310f76001c75a88d70eed3ad60b781690b4a24bc6f4c3ef1d69245675a8de909f23bfa408c16d02d249ec4ca47bb82da05ac0b7816912de009c48a46e182da05ac4c3898d0e16263a322c1a9083a14a45688645080a1b8426b883d108e487c441924d0302186c0c9819106ce0bfc34f829701720aec408880d0f751916294864515a12bae0d5842518912b361868acc95bb2b7457552c38b2a170c1ad5255834e4952960c255038606625b7c25f16dd4af687591af0aca468295dccff0cd94ae686c92b7a25e159489047d98fb2146a958c34504ae07da957d14921ba159489f481f901a207a955d13b2553411427c9144a53f14b4295854b08214a6e144805104714a1e0dd92869cc701e4731807c86030d7c18052978ba2058240cc81911e54a3625685a7100204f2180c30110490a4614880a0869b0d141a68768a50f09340cd52858f26069c720ce41004949e61d2828506b149ce2ab86fca4b719fc32e86590706167c3ab52598b2a15242df835a88b311c422c4511834e3afc2888190a4a707e474041578b76055a44dc5b51135032e3b780ca81ab18e406a41338266046270bc7ef1d52146c66d839d1c2d478e3398d939b2619b25b7c25106b11a2614786888eff2dbc3bf4d2d885606cc6964cdb84b22dbc66d91e2a48f06a4970523f8392067291ec23b09461a728f1cea904b2478c5ee523b843a07d432e865b09160532919c4d51191488e16d8ea4a42b19fc313520399ba2aec07f8b1e9fab47fc8f584051faa06428fbcb6f04b2146c75481f30692071c5ca4d57883a33c48fe87e31aad47ce0fc8c50a3e3206c19c477d883a06a43be46c98d9247a620b9222a3c70bb4131819ea3c312fc34e471b883a1c6c67851b3a5da1d128b1d29f24c533c63f087ed19e145768ae91b30c76458a8aec6390c6e4572851d0a30c72430a8e6d24d19e14606110834103e945e60fc8dc4a15713c42264ff98c7618dc8554fe38cfe18aa7eac1a124f11cb611188010c86123c396865e9f97088c247865c9f1b1d3435c4ceb99d619fc76f4f0f84761a72783cf0723893c3610e8cfc9e17088c24a4f09a24218dc8974f078c6e4762781cf0122ca18dc8b74f018c7218ec8e54efd8b32196277cc48b0ad6119277ac639219133be9208cee95f32be40bf4ef183f208ec6284933855a24ca325c8a10c953bbe96e88f28d6b096c35a4eeb8aca1162773c4c505a13b962748dca9dbf1314133866e9db7105c9854d858c6a361276cc85f0f793ac631d8eb11aed3b5610181e69d9b13e48274eb388de18cc4464eb188de2232756c7cd10d93a8e73a81828987130c20a4e9f911a1f82746c5710c8539962b8846499e306a4678485d8b222172675c4c504ce375c7328ceb00f9399626282671bae01f401b84109acf12ec7328d669cc339841fd4e7f822e020273ec34903ed39ee42f88808c2f1dcc3b886169ceb1e7c3f04d6f9ade0cba1f9c4f907e5398e2e781609cbf11ec10680489cb308349644e35826e235e1bb838103e91c7e31888d70e3d385696e88e49c230aac7c64d7f840235fc74448b58fee22d2420c8410809372631a81e89b6f14240694d9d8ae2119a664c41f1991360631a8639226135de1018d9c892711a424984049ad31074423883b1aaf101431f896c99e305fc2888e4699df0aac9014ced833e0c3c0cd4ceb851a32da66dc2e9033d332694d8d10996f066c0cf830f03b5324e20f840495f32be43264c77883e2dea621c4f923a920de1a681f486af0d5c41b4c1b883e))) (q (q (ReplayFast.packedGroup 6 0x1d044ad83368137030c00081470096177c1e383c3077e05b40b7801702ba026c0c78005042e0ddc1c281b7022223fc47d890111f224440a4817b027206d448587f10e260512088c1b70222085c1eb8147074e183a0dbc21706ee026c0ae80c3009605b40b78197036d044610b838506ee0f640ae809b000a063c061804b03ba05b40b78111024e06de01481b68223051c5cc80c30002012c2ef83c707860efc0b6816f002e04e408888ff11f6240448588f9122205240bd87130af9085e0a383a7042e093e3bb85eb02c9085e0a3809b074e059c10b830f1bad085e1ac81c104a6083a04dc09b028e0e9c46b4111852202843df83fd09da11842078661095a169204dc15d018600040a3804b02da05bc1ef83d706260c3c04d800700061ddc2fb85a10b4e028410b409b849e044404d424f9d76146c038807302da001c00280030eee00ac6a585a10b4e118435c867d049e191c5008a0307de281233ec9c7137227044e489bd137e270c228869f07de468a323c16d049e077c4e989d107de275228dc16d02de23fc47c88fb04ff05ec00280031bba029c6fd41b791fa23ec0ef890082bb059c02581dd028e0e9c0008381027e235c1c0835904fe367a09fc3df249d030e0a383a702ce0c4446b80c307020d640e0827f041d030e0a383a70622000406188d7031e059c0ae85e5078e0f0c0b78017027e24f4001802d005e1e0c3018939128215544a5861312861a7c37681b70fee234209fc13f0b4e0e143bb413f8002051c061800502ce057428d40c3818604fa28dc3a7062205bc0038003005a00bc3d587830c06083c20985ed0aaa1ae40b2891500ee25944ae893b12a2146c4b144ad829239441008dc282bb0c441d38033095a0574307c071041d12b60198311074e183c256820e8c1f0c441d383d9026a083c3c180710bfa02822d2c16d138e27044e289bf137a11442018eca8a3705ec3074147800200140b4816d028e012c0ee85a50c82146c4c94641870208ba28dc16902da05bc47b80291322001c127851b06fa49ec4ca460f8806390a28dc16d02d205bc47b802b1332000c3bb8d4b0a3516960b7816902da051c47b804b07b20a244c98007000600ac3bb824f1a96266428dc5a113360fbc4ce41478006051a0dcc3c70786184413d88b5037112b61d28bee828f009c0a3413f862204fc07a414780020c440b78169095a249c0a3838106fa146c492457d836a37043a1451b82d205bc4948005005a248a0a3c3a502d205bc0b387af1a9649e41ac85a7125e24d413f89370c82051a256c001009605bc0b4851b095a00bc49644ad800e12b228dc38106ee24940ef892a895b05a40b787af0b423ad449842838c2618b477b424f9b62080471f420f85de1a4c0cd82f48293080c1038da2828f198477d409b800604da025c51b1d0605b40b5816f0096026c0a388f5041e025c0a4420f841e146c0a3809b00960e9c7418b9902ca05b40b585eb0b8a17442e7811f1302119c1a883410eb21b846ec8ef30956105476e420f82d605b40b7851b028e23d4025820f0096146c0a3809b074e3a0c0ae814982d605b40b788f500e20014401414780960e9c7418149028e0a0c001824f026e01c41bb81f68507012c0a38149041f025c25641478292012c7418111028e01440fa4147874e07dc1418071028e02820a4c04b1d0605241078e830006000471a41398226166c09c424f82c617ac09c420f822207d20a4c0010136012c28d8e8302da05bc1c08ebb1216001400187771d8208e409b86d70b4e4be41458111120624444868f151201026e02583a70a363a0c0b3809b100207dc0fa827f04420d64189830d041e05240018ebb02da05bc485890f11fe1b5c3d7890308ca17ac2d085a702ca1ae448380770d3e24142288eec842f1ae448a8906841f0e9c0b6816b02de23d40a4c071041d026e741804b0a3605b40b5816f0136088c10b814911e9085e08880031c69052602583a71d06026c10b816704420d641878313159a087428d816d02d625dc4c58971049e1b7c256807302d605b44c089850bce17941e18017000600ac4be840f0c26100c6f384311c860ad44118148849f05ac0b6804b074e3a0c04d821702ce08841ac830f0a3625c4189898b159a25dc10e834b000600ac4be86130c5a39346f882ab1d41083e43481478bde059204dce830c7a012c1d3851b078e0f0c1df816d02d6059c00b81f3028e093c038809b12e612b48c08acd06b225dc189830f131625c40bd820f100a1fcc0dc8613005625f2256c3a702b9026e03883a70135093e31e851b0bbe0f1c1df816d02d6059c0b788f511f60ddc1f58acd06260c3c47f890f11f205ec107880711c221e448885a70eed051e0b6816b02de0a0c12788f5013704440ae404b8a363a0c0b6816f02d223dc0a3804b19b6026c31e816d0a3605ac0b4896f06ee05bc47b8e8302ce0fac5668313061e26544d28991095a264c0f6860f02da05a44d289950c7a17942ef83c30afa269c408887925de1bb22bec63d02da05ac0b4896f0bce17941e383c30b4e194c09e89a325f219f43ab88ad0d324872256c16d02d205bc47b83c707860efc00b817b041e20143f9860f0371026e31e816d0a3605ac0b4896f06ee05bc47b8e83078e0f0c1df816705aa005c01d80970136014498383eb159a264c11d830f132a) (ReplayFast.packedGroup 6 0x1865d6838d01fe05a41eb835d07b2054c0aa805f01ea03cc30180590bfa14cc2ac8bbd176e2ebc3b880e71756018449e803301422cdc01d83090c2604bc3e387f50f9a4a641e588310dd609b45d986bd174e19a45e040618ee22eb41c680ff02d20d7403084dd174e20b4930812f010e1ff418488af166d243e26a882d24c204bc01d803f121b028449e490b920a26e405e8bb4920b030405d89c292030184137809291ff23fc4808aaf0b022aca480c5830b122af247fc58d0b22161c69048fd81b60bf407748fb8b560ee202ac4ed00a923e62ad831d0e0123de361876291d323a447b89b501ce26ba47bc0db01ba2d7a474cadb1322037c56c40c38b66030a470c76f0b0a16bc3858d5a91af05b42a3888691a316942ca84eb08c615ca45cc40301be1492369c6d30a9a172454f404b8746012a308c18b017e162c3508b0f11bd137e26f86108c8f0c0c32348b789c24a8a45ac0dd01dd22b63458702911316143a2487986e60e7c0dc487784b607dc596839d019121a633f866a9087367497c857106a22ae240fc71303d120460ca91ed042d2016273810e900702c4054903a8e431c840f5875d116d1fde2ab84e3069d1fce7ac841d1eb51fc668b87e9884a10ac8b947c1a16a42f42158f388f7702f43c447ab86c60db41b48bac8f032e2c2c48b828eef080c5b84759853207a21edc24507b51c9e92881828ddb3adc94846e1a22e44ac27c903c8daf0ad47c246b59d9a4562330c0ab02590aae33082ab056a4662330d07b055a4162323c0bf01e10ca61928329065643a228cc3cb0fea04b228ac5ab0a6a366443f442d8b5a133401643e78a7620b21e2c0a3078a01cc03a8ade878b2b940388ba8829f09c472240e98a6617b42fe816d0a2a03a405d80bd17722eb45da8baf177616ac08385530ee617a443f8bbd0f9a4b7494c884b06161834097829d0076053c077851d086103a629985fd0a320f1400b80e9180a19843b980a3014a00ec46485b70b662b9c0398bf481d3005c29985fd02da16ac07488b90bd200ec3e680a50a5e10b449f40e981d21dcc5eb8c09020e154c069811f1bb50f16299816d07ce16ac32385e90ee60f145eb867d820e1e22323c7cd25ba14bc078830317590f9e29985ed02da2f545dc8be3180a0c0c3b9878901e203ec07f87bd25ba0f9c3c5883102c62fd402f8073128e184613e80928a3314cc0b687710616184407893151d4e233c43f85ab17c63014306829d0a321f02308c7710dc6145429985ed0bfa005c0a7803b119222e42db85b315ce19845fa80730145053e0b68017014a184432386610b0e16ac33e8771105a49840a780bb175e006c49e414f829e037409680fb02c20f9a33ecbe70036252a330cbe30036251a323c64717ca137c4a046478036136c4a4461197c2006c4a2460fa272181e057909c8c030d2c0fb80311d0107161008182838307040e281b88277169c1c2813a8bf717ec7a18f4b055e3cb22fdc5fb1ec20ad479845fb855a0aac79a40fd81fa2dba04dc0fd013517ce07e92788bcb03f496145a581fa49622d0c0fd159904de07e81368afb03f435a422781fa089a281c0fd0a0514ae07e88888a3703f46d4422581fa089212ec0fd04b912ce07e8cf2895b03f45ee445d81fa353a207c0fd1729032607e80c8806303f401843fd81fa181a1adc0fd08b90d6607e92c4869f03f41ad41b981fa0d620bac0fd149105ce3b68395264d015602a850482e3351c6a4870d19bd05260c18e751bf903f670480fd02910576318860881fb00440b8817302ea06e41a7815d01f90f1e0a6865a878708040f3437d83423a220bac1751c510cfe10087811d110bbe2388cb0836b128c68740fd81fa17cc0b881730bf606d2169c63311d10b360d382a1a596064a144c1a703010a0e42188c11ae10a065338973017e29ba13fc1a7032109ee23a82451741093e23a82070645085e31d81e6841f38b48f68ea4837338240578e9a836f485c0f34175815a38220aec15d0c0205cc2fd81750d1e0a846db41b5823215da0b3c245032105767048149814e37aa0a3c5a70f5d05160de819c827f171c2954137826e067c1d583588273155c6e84137833a0a040cf41118382094c0cd410f851a029204dc5490b3e0d6a025c7270ed100be27084990936168c32d402d88a2160c41688770ad1009e025802d0136012c013816b02de245c001802f0c06246c14189208187100c259404b82da026c0b5816912de030c0258b99130a05ac0b6816f11ea07742f385e5002e0014000802900560a444b8897d131218440878973029206e4100862b1b7d043e14889890c220a2411983fd0c7a260413d84031166208c21840c3813605ac0b6816912de05bc47a8073130201c44ba8099074e012c0b3810f12e6077c4bd811702220d641bc80c3067a0cfc36f929700562614370897d081e100c76e40c382d605b404d816f11ea05a44b78071074e030c088c16b02da026c1868977021e25cc187827f12e1043e0b5816d02de026c47a80970096077408783d7027d043e04d816b02da05a44b7816f11ea01c41d38029041d030e01482ee8137051c1d3809b06fa059c18683590186026412740c38186051c000837d1d7605b40b7890b074e059c18683590bbe0efc1db800500061ddc08782d3059a04dc2d389010d320a4c07d89110e26)) (q (ReplayFast.packedGroup 6 0x2eb41c28a67007200641a784bb0b522ee438c856707060de41bf8bad071e213c478876481130d3c2d4808905962b842e285d117722f041c787190ace21ec41080ab066d0b2e1a785a9071a018c5d9835b06b217045db8bc117721db438c856710f621d4427878f105623c40a985170ec5022e5d68a67069e12ec2d487c324fe21d4046816315c2018c5d983590b82022a0b1c5a90b8a17445dc8bc1071e1522046c7c310ea1f3c5d68a67097616a42308ae10b8a1744045cbb917821c642b3401986fe0e0c01a893d00720e145338379175a0d741ec83cd0bda14cc2ab854b0ab2176c5de8bb713720c2c045805f003234bc078803b007e1ef45d8878b09be2eec32892a7087a1282045c037025a1f1c75384f702ca2b8201bc0fb02c500661bf83830ab226e42ab8bbd06161dc42a58bb7070a299c2ed85330bda05ac1bc8bad07ae0d741ec83cd00be0064045808d006e053e165812c806f1f1c3fa92611d4e0f2c41684f7071616cc5708ba700ee2eca00cc5591372006459b80170aae2ef4185854b176e176c29981310f861f1c3e4880b1d4e1e2c07682c701be2eec5d586231c1a07645d3818f071609bc1254035870a0e0c1bf8a6702d60de45d6835d07b20f3401a89b9006e17b429985570a96176c5de8bb70ee20c2c2228017014a028c01d81310f8e1fd43e68ea709ee2b840388073174e2ecc1c5814f0b660f2c5dd85e904da133459b8bb10c461944922444586161e24165c0fb01fe0584570403786fe0e0c01a89b900720e14533837906ba0f641a782cb0f7e029402f8017006e2cdc183849d016a1114485449d975a299c25d8789025a14ec3e18bb70f9e127225dc0ff020e2b842e28bb8888b0f6416580a50072001c28542cb800200e41bf8383070a0de41eb835d07b2028c004805f069e299c006804f088a2ec42e585bf093a043428587d124c20b2a222c4c3088912762d48bad0b9616fc570810d08c30e340aa403587ae00d49384039870a0e0c1bf8a6706f22eb41eb835d07b217d42d1859f0ea216645d88bb9020e0b2c3e387c91d4e1e2c24e803908c200d4052800901f111865d68a671772041c5da8bb101a626e42bd80a50146003408f9033088a40e42379035097611822bdc017006e21f459b403994ce2ec424e805d127a00fc26c803901a63e2a01cd271002e00e404a8279166d127605a890b01f215ec00b8035166e24f401f84d904f20252165c12f025a00fc05a890b127a00d407c408787fa0e0c1bf82cb02522ecc1bc8bad071a0e1453380ff02d60d743e887d724c223c4097812d122212745d785db069e168c2cf8bb1176a00fc043893c8bb715442ac890a893b0d741fe838306f20dfc5d6838514ce03fc3e89261025e00ec3c782cb02522ecc3b8816b07b2150c2f484dd09aa136c49e8bb1177602842d18651097e12721fec38306fe0b2c0948bb306f22eb41c6838514ce03fc1ec857f0bb616342c88587176a2ec45dc85c10b4a0d3c5db85550aa226e45d780dd0616054c3e98ea7116a005c00d893d009e0292165c38306f20dfc5d6838d070a299c07f85ef0bfa0b2c2c8858717622ee41fe84ed09d613845d7893d17762ecc306806302aa24643ea42cb89960e0c1bc837f175a0e1453380ff0ee205ac1eb835d05961f443e79261105604b429c8547016a0c263098bb68597132c2fb8bad071a03fc3b8816b02aa0b2c930882d0a8614e45d78bb706b613c45d9806312790b2e5d6838d01fe054c1ae82ca82a32eb407f877102d60d745da853f105a17a4930878f025a02d4030890a82530e0c1bc837f175a0e341c28a6701fe1dc40b5835d07b204a45db815106121f0c930927f0f9e055402f8063127a028c00b890d176a14fc454882d1372133c01a8bae921b0e0c1bc837f175a0e342d2809b177217245e085498e321d920a8c37f070604a45db838514ce16340a8854917690c261bf838302522edc1bc8bad070a299c07f83d706ba04b405a830910930164485430986fe0e0c0948bb70ee20f5c2d2809b177217245e083090a8e184e02c89b886130e0c1bc837f175a1c641c6838514ce03fc1ae83d9121a1d92094c38306f20dfc5d6838d070a299c07f877102d60f5c1ae83d90a7204a43e887cf24c2184c097882b0076134c26884cd127a2eec5d883090149184e1ec835d07ae0dfc1c1838514ce0de45d680ff071a04a43e988710a720f342c68587176a2ee40a885ed0aaa15444dc8baf01ba100c29286bb0d7a2f04392876882a30e0c1bf838514ce161c5dc857f122e0d3a094c5390ee205ac0aa815300be018c06e893d1372028405180330076005c01a8b37175e184c2678403086221240a89261110204a42c680b5246a2ed2486c16b11d623c493087d7110e04bc0aa84d30076017c486491787060de41bf8bad071a0e1453380ff06ba0f642df85c3176e2f0435e926511d623c493087d702aa054c02f806301ce037449e8bab137202843c1803b016a04a2488c5a90b9a17042e38bc117722edc38c86bd0ec522be359870082c703fc0838ae1177217140b1408786ba1f44930812f00761e3c3e7838306fe030427a890b016a0f5c1ec808701e9180e1c1837f0996135426d8bb117760c262d18651000e1282043c5fd0ab615642a780a5177a2ebc5db80330ee22cdc4188309176620946c7826d174d) (q (ReplayFast.packedGroup 6 0x2cdc49e890b007600cc0874039805a022c1c1837f00322ebc1c28a6702d60de45d683d707b20f3401c8bbd0a8601845e086650cc607c45d38bb3099e021c04692a70c1604a45db8155177216b42f487cd0a5e02d442441558b321c943b4868b0ea504a626784030b6621fc415884b10ca10c4061801700be0194183408d87060dfc5da8bb3175e0de45d683cd0e9219443b48bb107fe1a4c1f786d9176e10342019173233e0cc48aa408787060dfc00c8baf00c22f0401686631766133c01c8bbd0a86022c1c28a6702d60f641e6859f01360d3c5db85551372021c95385b30e9221fc3b488710d761b6c45c8baa810f167c33286630d3a1abc391875280c30e0c1bf8039177a00b41bc8bad07b20e3c046834f02522ec432892a70c16018404d8555176e26e42da86bd24c63aac085406187b20e0c1bf812917621944953860b005a02341a7806106f22eb41c78019175e00e45de854307ae0f340438bb70b6a1af493188ed25321bac37382ff0d322eac3a9869505e5021e1c1837f176a19441bc8bad071e0e14533835d0a9e26e448581630d7e2eac1658ae101fe16f404388a902aa005c00d805f060f112449e42cb82a24a7a0b1c38f02162314463927f24c24994297813117662ee401d88b6825300b4046834f00c20e0c1bf8039177a00645d7838514ce0d7423481290b7a16e42da8ae117662edc04d854f176a26e448580d307de05445d586bf07fe41820a8cb990dbe01cc07d893d003622a2094c38306fe00645d784d5005a02341a78379175a0e3c01c8bbd0a86022c1c28a6702d60d742f4882b0f9a49fc93186bd0d7e2edc5d5809b0a9e05444858ae1025a03ec36f40f789aa05ac0838719085a16bc4878bb30bd2017c3e6878f08c204bc570803f00e624f2046c38306f20dfc5d6838f00322ebc01c8bbd0a8600b4045838514ce05ac2d1859917622ee426a8719011316bc713406187060dfc00c8baf00722ef42a1802d070a299c0b58379175a1aec030834f0b46167c2cc808c80c300e400c80610d1617d490a86910ea501862fa86bb07060de41bf8bad071e00645d78039177a150c016808b070a299c0b583d9079a4a9c3a486511762135495985bd0b7216bc5708bb3177215cc25f8164807300b4045838306fe00645d7838514ce05ac1eb83d900724a9c030874d0ca22f0438286d50dfe2ec429985530a9a26e448586d109aa2edc5d585b505fa037c07b403987060dfc01680391782188459b808b00322ebc1c28a6702d60de45d686ab01121aec37986cf069e2edc2d1859f0b3214dc046cbb1176a2ee426a885281130e0c1bc837f175a0e3c1c28a6702d60f5c1ae8e6d0e0223e45db85330aa626e448585b5176a007c18383e5109a03c449e803b1d4e1814301887e80730f34044803881170dfc1c183cd0ee61db43b88bbb17822ef401c806101131bcc391876880c30f641eb92a70e9a1b3437f4039879a0d3c3a580358d9a1da2016c38306fe00645d7838514ce0de45d6835d07b217ac2f684bb006a2ec401c802d0eda2f042e883590b862ecc5dc811d08a2117c71240398bda17ac1c1837f07ae14f42a18545176a2ef44dc86b324de001c284402d89aa12ec2d4816b121e17a402f878f08c22b842e285d10b9e2ee45e08bb30e3200b201ac37f07060de45d6838514ce12ec2f685a90bd600645d7816b06ba00d449e803915c20e3403088f30112022c2f484cf17660d642e08bc10a922ee2045c37f07060de45d6838514ce12ec2f685eb175e1db45e083590b8617245d9811d176e100c2068e20811317b42d4838306f20dfc5d683d70a7a150c29b8bb5177a2edc45785bf0b921aec5dc8bc10e321d8a030c35d07b21f343c7812f08c200ec02f80a0807312ec0b585c50ba2173c2e58bb917822ecc5db87190eda0e3c41888210f9a198419b403588d20dfc1c18379175a0e1453384bb0b5200645d7816b07ae0d7426e8035007204b403089b90a8a02f40448ae10b8a17442e785cb17722f045d98bb70e321db41c78403106221fc4158821109621d419c842f0ad218ec68140898bda16a42f5838d0112018c5d983590b8e2f045db876d01ba290a044c1550faa1f3c3c5882b0792024a030c35d070a0e0c1bf8a6706f22eb425d8019175e00e409680b507ae00d426e85a902d60f640458ae100c202243ea80870f162ef426f8093177609e43288ed1166d022e2f685a90b8a17442e5878317722f045db8bab0e321db41c785371aa623da044c4dd0bda16a42f5816b00c601845d987cf06b2171c5e08bb70eda14dc415403989ba2eb453385ed0b5217ac0b587c30f9a023493f816315c2018c5d983590b8e2f045db876d0a6e17a201ac5ed002e006c93789b880330e141c1837f14ce0de45d683d706ba00e401a893d00320d3c25d808b025a04bc05a803b007e2ec4044801701f2242c1fb85130e9a1282044c35d06fe0e0c1bc8bad070a299c0b58039006a24f400c834f0976022c096812f011216a40948bc10ba20d645708bb3071a055426987d50f16137c4808bbb0cca2e9a094c35d06fe0e0c1bc8bad070a299c0b58039006a24f400c834f0976022c096812f007e2ec404485a90eda0b2c2e285c109662b845d98bb71c9e04a426987d50f9e2ef4415878b0a6a14ec26f8bb513722eec359861f0da90b2e1bf838306f2) (ReplayFast.packedGroup 6 0x5ac1bc8bad07ae1dcc0168bb90b0e00cc27684e909c224f45d78bb30b5a00d45db88310a6e100c3e6887f0a5e212c05a8039085e10c41f6860d16021acc5de4039802e006c07c89b8806b0e0c1bf802d1772006401984e1176616b42748baf09da24f41c28a670b0e1dcc265816b006a2ef42a1860d110e22cc2984035803217f41eb86cf115d00ce1c1837906fe2eb41c28a67005a2ee408385870032132c1ae83cd176200cc2d585ad0b622edc5d98ae109ce138c49e8baf007e09f409781d10f92017c3c587c5012a006c4dc403387060dfc0198bbd06fe0e0c1bc8bad070a299c00c84cb0bfa1dcc0168bb9006a17dc357850c806b161c0b580b50a5e49844168547018e26e2019c38306fe2ec40198bc1003217f41eb86cd115d00ce1c1837906fe2eb41c28a67005a2ee400c85fd0bee0f5c1c787190b5e00cc5de86b3115e1aec3b188eb24c214bc05a850c806716bc1c1837906fe2eb438c838f070a299c2c387730032132c0b583d706ba0f3401980b50eca23c444388d70a720c22019c5af0e320e3c083852f00661f0c3b1881b0d761afc19b8bab05260bca016c0190bfa17dc01687470a12004428640338b22132c0b588eb11e2498444383fb0a8624f42788bae805b00642f785f700661abc016875280671abc1c18675003217dc32e8752805b12142b9401986fe0e0c1c28a6706f22eb41eb80190ba617742c685910b0e2ed45d88bb900662f041c7802d177a154c35988af0e0a1aec30580391776498c477880d0cee18f401a40398ca200d63488a9c805b0e0c1bc837f175a00cc5e0838f070a299c00c8587177216345da85a5176e16445d885d30afe0f641fe86bd15c217141a785510aaa26e401a8bbb0ca24914016860b0e0e0c14085403586162ebc5db86bd175a0e3c14e88c524fe498a016c651005900ce1c1837f070a299c00c8587177216445d8858d176a0f342e185e50aa2154c2aa8baf177a26e40198bbb0ca20552019c30b079a0e0c1bf838514ce161c5dc85c30e4a1da435d858d176a1774306829d119a203433b863d005b1abc54e4019870a0e0c1bf8a6706f22eb41eb835d00322ebc016808b00722eec0308035069e167c3a785990e0a2ee45de860d060e00cc5d9403587060dfc03a8bc100322ebc01c8bbb09b600b41c28a6706f20d741ec83cd010e15342ad8bb7137203a43928034810f0e0c1bf853300ea2f0400c8baf00722eec26d802d01160e14533816b079a2ef43068087110e20ac46788b310ea02343b486bb0cf60f04375408d870a0e0c1bf8a6706f22eb438387251772041c2b3408787060dfc00c8baf00722eec5de860d010e01d45e0802d01160e141bc835d07b20f340468bb70a9e026c3928bb90b5a058a04dc6d90ed102361c1837f175e2ef4306838514ce05ac1ae85ab0b6616dc5dc8bb315c21c941d78669174e09c495f86db1755021e1c1837f00ea2f0400c8baf00722eec26d802d079a026c2a9808d0aaa2edc5de8725137218343b486bb07ba20cc13885b3174e19a45d9407587060dfc01c8bbb005a00645d780f7069e01d42a98bbd0c1a021a03ac02d01ee0d3c299806107060dfc00c8baf00722eec26d808b070a299c1bc8bad06ba0f340a88bbd0c1a01d431e8749046216d45db854f1372242c069907f0ebe042c1ea8676846318f40b58887116619da0a8c53302d615342ad8bb7121616d40a7c5e90f9a053a07bc02d01160e0c1bf8019175e0e145338379175a0d741ec85a30b3e16645d88bb5177214f407b407587060dfc00c8baf0a8600b4045838514ce0de45d6835d07b201d41a785a30b322ec407b8bb880eb0e0c1bf8087176a0de45d6838f00322ebc2a180391776136c016808b070a299c0b5835d07b20f342fa82cb176e153c4dc890b067216e42de8bb315c205445d586bf0462042c13e8271118e24f45d3926100ea00dc0964339861605ac43f86b711923a9c13e803b01e224f400b80a4859716d435e888711e2233c3b186e70e0e1a643a9408787060dfc00c8baf00722eec26d802d0b3e026c1a78bb70aaa16d435e8833137101861c1837f003200e45dd802d0116021c2cc834f00c214cc305838306fe2ebc26d838514ce05ac1e6863d0e92485433b86f30a9a22cc3b48bb7110e16d45e0406186fe0e0c00c802d011600e40438599069e14cc5d78bbb09b60e14533816b06f22eb41e6806117820e3c31386f70a9a1d4c5db87070b6a389a043c0870c160e0c1bf8bb905960c1e1c1837f00322ebc01c8bbb09b600b4045838514ce0de45d683d706ba0f641a785a30b3e2ec45da83ef0a7a03dc5e08669174e052c45987f5104614bc21980b51216005c07c42cb87060de41bf8385010e128c3058019007200b4045835d07b20f3404681630ab6189a0b1cbb50a662eb45338bb9020e2ebc5dd84db02d626e448580e90a5e2edc3e492610a9a20344168bbd0a62052c2d888a9127a04a600b83c4811b0e0c1bf8019175e00e45dd84db005a0e14533837906ba0f641e6809b0251021e305838306fe00645d780391776136c016808b070a299c1bc8bad06ba0f641e68bb3011a021c5dc80330b3e026c1a78129976e155407489b8811b0f343a48869006a4852043c66b00c31664392876907a61d4a019cbb50a7a136c0b581070b5a221c2f488b30f9a31f4298852f025e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80410b429b8c6e2c320a8c1510321074605580af20520e34057835b0462426c14d90a703a232f486941d1815e0a6c85382312136074485d80ab20520c1456791ff1116000c79e81b3084a18642028675094639ba182c631219a096c3bf871103e63f7c7c9800303f23cf40d984251bea02145908022853702bc0e890bb06b60c1431c829b21a50c1605780ab20522b4c3c283050eb23562182c20100123e4a118c0af03a242ec1ad823121a60f2485383ad053718d431d90cd218a39941828487216d08c605580af20520eb431c8637214e431467891fd0fc608c400890b683a302ac057902906b60a6c84d8325214e0f0484983c921a60f141d690cd0c6e33c486287e30972118c3d4846903a242da1e4c3e31de24be21e2c63107590c96057835b064a0a6c84d83c1075a424a1e0c0af0156003c81443ad83520a5e5678aff23d6487c14b8192864b18ec31c90c521a612e46ce429b815e0f040cf823b0afa429c192829b075a47ea1e0c0af05aa0c942be90a6864b02bc19283ad8c7605d48624325815e02ac81480091f2610045678aff075a22f4442829906620c94869869121a21a3486786e51ae2386c36385350b6a1d9429083b390e223b21d6c0ab015e40a49748201071b003c849437f88e236421b1c0af21110d6e05780b121110a5e14b818086b311ec681433982362e5c08f430b84022582167c3d907be0b3a184c86122510c1e198833e860b367473284a308d214a217fd1fd0fc61014165c63f07e10b1e2b88d5484e31074138429d959e365c8ff849284fb18c47ba427992da0fc4138c42b1ed108c6118846903a108c623184a30972489c85d41d187e210ac0018f3c839b1e548ff842502a210120b1c0af218905561f486a682a30194011414f815602bc814410b8bc2177472940f992b204c207bc37925bd03d61b180ff01ba3972074c0bd0b1a1dd409640c781fe04b2061c4cf0185026e3b6835f0e32479a04ac59306e204ba047c3ad0ed1023632c8e870cb9022e9188e79063639b47484087907e0ffa03ac39d081d01c61bc81b880c314c43c384de80bb0c6c0dc405986ee045409e92b5076500e61b88b0a806f16e401ac4cf110d00ce0b58593260a1cea016c53d07de4a3a00ec61f1a6500661c1837f070a0f5c53380190bfa007401a838306fe0064019893d003a2ed427684f317761dcc27383cd06ba0f5c1bc8bad070a299c016858d0bde132c2fb816b006e17a43e6812d0a5e03ec5dc84630ae900de1c1837f003200cc49e84e7176613c45d784f317760e14533801d176a16342f784cb02d60de45d683d706ba0f342dc85b30b5a16ec5e08bb717722b8439286d310721da45de8bab0d760bfc3068389053a497c463827124c22e9c0968071006d00ce00e801906fe0e0c1c28a6706f22eb41eb835d079a016401985d900722ebc27484e309de2ec45d98bbb007e0fec2dc85b30b5a09f43e48bc1176e2ee43c587250da60b1c41c8bbd00be2eac17f8037071222fa01cc3cd06ba0f5c1c2837f07060de45d68019003a01640198a67005a2ed42c68039006e04b43e3929910d601745dd8061176613845d883ef09f9018600c85ef06fe0e0c1eb83cd0b7216cc2d685bb17822edc5dc8ae10e4a1b4c5cc8769177a2eac35d82ff053901761ae838507060dfc533801d176a16341bc801900b20f345d68039006e04b43e4885f0f8e21ac1eb8033005a13942758bb3176216e42d6803f07de2f045dc878d0a021c9431e8699153900e61e6835d07ae0e141bf838306f22eb400c801d00b200cc2ec85ef099617dc533816b00be00e45d985b90b6616b45e08bb717721c943698839177a2eac17f838900ba2eec2758665176236e45d3803f0af209bc07d88be80bb09f4306925e807313842728bb1177600fc0e683fa8067299c0168bb50b1a17bc265816b006600e45dd8773029d00e60418a67176a163426584ef09d62ebc5d8805d07de00fc46480111b6500ce533802d176a16342fe803301f226e401c87731b0e2eec00d84ef175d00e62fe84cb02d623242f4803f0f9a2ec409684e9006e2ebc02f8039251100ce5338bb50b1a132c0b5801700c22eec3b988810bd21e2c3e684df006604b2030c083176a299c27784eb175e001c5d8805d07de00fc7c3405987ae299c2fe8035816a03d4485402d976a17f42ea853d0a7e150429a8baf177a26e45db84e909e213bc3698bb1127a2eec5e0838f005a0fec05a8058805b1f0c3e4927f101a498c29886bb0c161c0a00ec019070a0e0c1bf8a6702d60de45d683d706ba00b45dd84ef09e613ac5d7893d176200742f185430a6e15145de8bb713721acc3148177246a2eac59b80b5071209e417d8e60803b0e141c1837f14ce00640168bbb09d62ec42c884e5176613cc49e84ef175e17bc265816b06ba00d405a83fb0f921f343c5801d0bd220c42dc85ad176e2f045dc872511a100761c2838306fe299c00c802d177613ac5d884f3127a00fc2778baf09961dc41e48bbd012a1acc0bb801d166d00d61c2838306fe299c00c802d177613ac5d8859109e624f401f84e5176601742778baf0bfa132c0b58379175a0f5c1ae83cd007200d4431806110a20fb4217847f095217a40038d8280c300642fe85f70a1500d63e68dd5025e023c019c05f006d00b600c85fd09960e141c1837f14ce) (ReplayFast.packedGroup 6 0x3dc6018a71176e2fdc5ff8bc90eda0e541b4890b0a8216bc93192b307ca23ac47688f3099a25149308ea7173a040443e826d025103de29d82811782299c5d5812f121603da140c0d3066e0a0408543379216042a109cbc702e62ff2108ceef025d06be59b8b4316722cfc52c89ab167a241429a8173825e03de777842e808304ec328865303de1d5c2bf85f50b3e169c07482f7079e063406985eb0d76010407b8b5514b62d3c5a38b4d0e2a26b43b6836d008616d429a80df066d03de07b8a6112e202fc085d03d20ea0ab482b40f786ce18f402180f7018204c43e187c70f9249fc753885f0f1a042c4d789b5136e04be1ca87668217150407688e902ca22444228b79085e2d6207bc16b171a2d745c58b8f136616bc1ca80df0a761db405d810b2565010609d86510ca607bc3ab857f0b3e169c07482f7031a034c31e827302e61db407b836702f601040b580430426202494987f5104e04c41ca80c1017627da020c17b06ce09cc02086e11522260c2618aba808305ec2fa85eb010e00340ba819d1122001c14881af00820ce495c891e81ef1aec07b8a8515062a044bb8a790b5e14d41ca80df24c60ecc29140f78eda0bdc1e786bb02d60db402180f7025e04c407d835509b608445ce80bd11e631ac2d79262842327a408389de81ef1db417b83cf0f921fd440383cb0422136c0ee80f682e7034c0b98c7b18de31d454489ed187614d42d5836d008602f406f8ded066f042c464417384e605ec0b98ac1131e02fc81e417386ce010c10988090fea04c406080bb146903a60c680d301d22e2455b8c5f17e234940bd83bc81d30bdc0c6817308ca03a20d7c17b0bf63e7c0d58f9882e7034c5d88a6d167624145f68bc502d60da444d903d035e41c2074c0d301d20cdc0b98a7f156225fc5478367098505ce0b5836d07b231646188c5713c605cc29a80bd08173a9c21743d986da05ac3b6817b07b2327c68f8d27072a030495b851887b305ac44d8c9d077b030481e433797062d2c5ad8a5f06ce05ac44d40e981a60ef41398b8316962d6c5c28b8114be26c406f80c10a6a03a4836856520f108ae7d08e111f5d051e1ec83df045504ee95383d90ea9022604486ab0dfd02261ef83d705ee0c7418b831b06264a9c31e86510ca6063435592730dfa17d4299854d0aa61d5c0a683ff0e0e1c8c34a8729028e0224205813b188e2d5462a8c5f18f630ec6378c7506c20e2413984d50b060fbc2d58eb70ff904ee19b813b1932328c65d8cad13fe0adc65a433797122e6c5c78b7d172626dc15bc4d507de02fc376413b84e605ec259813b19c6333466b83ef222d04ee14a83891c76442c8898337056e13e407d80b5017604ec56044b3943228945068a35052a0fbc885440b82da27fc4f689b7141a05ec14a8e38811312cc04484cb0816137c3618e571e31137e0b6927b135d102e1b385b50eda137c139889b081632246418c8513de13541f780bf2521102e3b6838f08160c0226fc76d09a61d9447888f3173a09ac26f84e10b0616245c644e1970a16045c044df8eda221c01b84d516fe199c5a244d3871e0e545ab44cb8b6a1db426d876511e2132c2698b511696160c26a8886899705b42ef85e713ba278c4f283ef0995134e13985b509b61d94479876d173a0d844ef801f09a5136e1c783951859134e2da876d0eca23b44798ea7173a03bc1b080df185902263b6808904e6134c6388c5913ce31042d7858309aa05b41c783610ff902263b68b5f17061e044da8b91072a13540b6808889a70d9c139817b09a6321c65789f9071e16bc0b6809a89a71db41ca84d319ca334450385af0b0613540b687fc89a70a5488744b38eda12cc6478c4d1a0a284c6638b7902da02fc139817b056d12ce3b685b5096630bc61e8b4913c20e541b0827302da479a259c4b316ce134c5ac44b386ce09cc0bd84b319222854261c16d113512ce2da912d1c921b0c640838f0135051e270814711fe12cc261890b0f5605ac26d89c5167e2ffc5e9801f0cf9136e3b685b509b6135426f887f13862cf4753801f01e113865e68bc117e22f6c5f58bfd052a0fbc8bb4147828e130e5e18baf17c2134c5e741478eda051c4e28bf7167e2fb45ff8bb702da007c2c484d50b5e3b1432341478eda16d426d84d5028e02d426184df89aa1db41f78589099626ec5e5816d2521132e2da876d072a1b0c76192b2828f051c01d84ca89b72f145e88bb109a71b0c14a9192899716d43b684d50976130e5e389c317f20e54361816d0b064aca25dc4d5122a1e342c48e7a896729a45368a6b01a629cc47f8a7114de0e5426a89150eda16d436192b28953152c2a69214893b10745bd413f882604fc20840778b9e01dc5644493837a0ba40cc447f8dca147416e8d6e8147112405184ed0cb91186054904e88bf114481980a7210d114605690b6888b02b4853443d815202b481442e785ce0512018c2bf006110ce2fe928a88630b04300433786be0a543e5881d066d10be17e80df01d90406080812c885b36bc3a043fd873e103a1f3c16d07cd0dce1b985a087f7136439f43f78b6614ec0b684cf080620ac437852087d302ec1b487b112b204b210ac2151b1a06e21eec5570e010f5623d82070c9d0f4e2558404878b4c1c7e5866725690eb6090811b06ee352a1c6c47b1a210c9637292ea860b)) (q (ReplayFast.packedGroup 6 0x5b49594109855635246a68a35195a31bc2d5876f02da0be406f8108855716d41c2926302da0efc4758a3114664bb438587428427160c2c78d46825305a40b6899c82170a3c95386550bea17b40b981d9002e0ffc31e88ff01a6042c094840f07420e1c155821306ab2abc55d8ac101d22a9a109c3e908fa16d41c2926311da3a9c0f184d5151e25fc47e8a4e83c725f409d8a7c8253034c0f1891507d211f4094821314fe135453e41e38652260c5578abb15822a9c0b680e88217034c14792a70caa17d42f6817307fe042c1c3840f03c60ca61948389071e32b2194cce3072a32120f1c387081e08940e9811f033e08ec0dc822103f206843708041065236940f1410b851e4a9c2fa85ed02e60764014810a863b278c4f080e913d908261b484b2821b002c1138af103a5042e0b580d30caa23fc14781d9002e17b4085820901f6000400281d30516063c68d837502be1a6c90183e50b6a0e1493188190639042e32a828f03b2005c2f6863d06aa03ec000800503a60a2c68d837502be0434060810a83b307640ed8af104490d5625d835506d20304265812d0b6a458a1aac3bd06aa0db44f143bd82d60ef41c28c7b18fe25542d5876f06e20fea0b9c28f254e19542b984630cce067c0c3817289970ecc1b480c10966291a261c76d0b6a0e1442e84d5077a0ecc4af437986f20d521dec4d5077912ee25d8c73186e279c1b882fd0f7512ee1d98369018228e4259c3030f11102e1f4840b08fb2a0c5588ac5130a0f64554440b8b6a0e1493188eb25da102c1aa818b14fd102e26a84d912350fa655b898f155a2a2456b83d987de1842104c33707b208245578abb15820bdc1c24209866e08246a18c69145e0dc41f4420987b208241b483e507d30c0c05d878887cb28d44838a1109ba0e121ecc16f02d62472139ca8718a609cc63943bd98aa253c26c838484e70fbc26a847d070a218c4f68c3b25ba09ca1d9c6a1018209a21c2c5b503ad0de61b8836d144a287c4f989d31206278c137889a86db0dc405e8269025a1a843e38c59081630c21aacc5d144634a455a8ca101be0fa219bc33706aa162c2c68ab486ab0cdc55785931a450cde2c4858f0b222afa18ec2f716321ba464e42f789aa13644ae42e39446135450b42ab82d205b448a899c8517074c43b822e85030a2c32992a683af1db49594173851e074a0a3c76d0b7217a209dc5410c8d04c6788832e805b13542c4802c82031db41cc932681ef1db48f340c58ab60c74381408986360312021c0af2309010635a916a803f022434880890d76075c34586930d9e1b3436886d5027618f43288653028e01041e6835d07ae0de41c287510e0a17b429985530aae034c1ff801f020203dc0218131018202fc4c24131a0ae04c414a8cc701f23342098cc9f01f2323a021c915025203040b9804301f30fbc82f40438b1a04c45f58a191932010c07c842e826316342da828117863204021838f22c604c2140c58d025e23ac47692611d4e04c41398043137905ce06082ab0502283c0b98c8a855728946518cd7060610bc06f8389052a17c43db42818b1a03043b685b505022f144f98c8306060e3c3dc9263256603d44ab88eb099e2bec9308c9b00e604c401d829085031db42c680c1025e226c47588ed11e249847538037025a09cc50d80fb137e280c333857704d614bc60e412982520a0455b897f151e02fc0b94129955a2a3454b812912f90a062c484d507de084c4c78a95154a02fc14a905284271db42da92b3071e0e5454540f7922a0e141bc835d0032084c07b828118be27b461d8c55008609cc76c878c8427316454189e7189a162402180bd0f1a499c098410181a604041048c68820304045488abb1582260c54d812985f204bc1ca80df052a23b440b82e2820304040d780bb0252084a0d7c16b142228d450e8a0509aa1db42da8591071e4aca094c0bb025234940b98c9c825302ec1818591008604c469787c7002e3a9c0ec842f09ee346c0b28afc82032fdc68f8a2f1a0a32a466e859100860c0c05d82951a5e41642159052803f0ffc1c280d3031a040400f8c69157606bc517401f870a0de400f812917062d7c5318b6916f20304155401f870a0d7400c8c59169e30dc54189e7003e3132080c38501a60de41ae81010032082448a82f701ef2a2453f8a7d0eda16d426d80f685ef0a0462f8b5513da30ec62a801f80860bec00f884c850316343b685b509b6498c47588ed24c23a9c14080bd04e604c40218c308503278c4f08043097509ce05e842e8413279462b8a81186a31bc625816d0b220e54074c76d0b6a03a2080c0d3020208245488ac114c2260c54d812f072a1db40b6927f14de09cc1804209922a04a452f8a6514ba16243b685b509a603a2080c0d302020a0406086e10b1a04a417b820905f20c0c4d742f797122dcc5b28b7d05570a541f79052841305ac3b685b509a6498c47588f324c22e74104813085030a045c08b8f13662ddc2c880430eda16d405d9232850305ac13981af146a226c4fb41af8176042a080c16b01a606bc4858101042604a637082ab035206749554101937627344df89c3137a1db42da839501ef1624074c4d5256501060a3813b0ca6194436a81d70d761d5c0f7857f0bea167c2d3870f0e0a034c0c682f701d201040d780f712e60cdc4dc40f782da) (ReplayFast.packedGroup 6 0x2afc5288a9b0d622af205eca33133a28144fb86b11461025632a8095130606bc51740958caa0cdc1ff863d02da025405d9061210241f482d80bd01963534671833304d1032e05d816d01961c341998d0708560822065cccf19ba03a466240bd86520c9c0bb8ce30732306204acac106aa0e3c54d40758d5a1a34347831b00ea0ff407c8d6105e203ec0bc840f070e0e841d1868b0e0617d445d8699017a04a40658057066e0d5404a8a35142228bc0748a1c819731b462b8af5189631bc2c785bd09aa075a05ec31b00ea103c1d183fd0d321aec38188bb0bea154c02b868d066e1a3c07c81791ac20bc407d80bd018202546348c6f0d8630d2060ca35145e1b0c4fb40bd95222aec3618ac0812b0c0c1b480bb020d00b60288699051e4a9c32a863d0636068400f867509ea0ffc346868b0d1e031438188bb0bea17b404a805701a60cdc016840f07fa0e8c1d080750ce6128c07c81791ac20bc407d80ff02d6046c2b98db9097204341bc80bd01960da40608303020f49dc09640bd95ba041c05e902520462b44815410793ce27b436189dc81ff11f41f486c3021103e60cf81d280af0e0402b828a805b13d414780d3066e042c01680f901fe280c51183b301f6041c2bb8a2081ff00b427a80d3066e03e406083690606048c07f8cd5022a03ec08385771a55045668087890856107c209906681f3032c09180c106d203e466584ff20f2415c43683330f9a04b207fc0c120bd032e06080cb01f2285a065c0c102d61dbc1d98039019603ec46f857710d614041f784771426145450a402d89ea0cdc01689e313d6278401c83ef11be21ac27d402d89ea0cdc05e802d022a317c61f8c5d075e09a407f8af2822b13d4069811518fe314c1d783a907de2b74811402d817a05ac27a83370eda04ac62e8c5318e616d4016412b817a04566d78038821713d419b828f08fa042c1d483e90eda16d408a8a7f150e29f44bb8a7b09aa0d948d983e6822b1db408a816d017e048c55a802d1555048e05f830303160dac10988df002e49d40ed8179057904563b684f5066e25fc4be898d12f613541f7818b0e1a3b1c982410b88fa13d406981090d860fa433183af08c615cc08e810b022a261c4c6896f0d6225ea08ac0df017e40a2084ca8f151a25e454983d914f1025618d8051003e0a3c95384f50d161c0c2f685f511760314346865507fe02541c382250372103c0e98381022a346c0cf866708c615cc08f815f0211045627a828f070e06e41c080d3254e104c2f68769081e19541ff863d034219d40bb8673094604ac08a80c1017a273c1cc89ec822b0fa41c7839914ed025618d8051003e0a3c953868b0e0617b42fa88bb018a1a3404a8123075204541c0813d0016088c0ec4115803e0a3c953805109ea1a2c18d88bb012a1a3438185ed0bea0314091857700ea19541ff846502e606e41d38109821204520ecc1db000208ba0b9c4f501a618f411481db02e641da0bbc5f304520cb2091c075051e4a9c32a84f507fe18f40d08675024615cc23184a30cce198c25c81f702ee089c11281db0c82000c0b9812a82ef01d41e683a70232015c94e417389ea0cdc00b802702e6030405e831d13cd05ce27a833707d211f42da838524c623b475381e309aa29fc05f897e824704841d381b90702047a04ac31b00a2007c14792a709ea1a2c38185ed0bea22ec062868d0caa0ffc04a87690cc60ebc1d183cd08c615cc084812106361c0c2fa85ed0ae6031408a8c950279045627a80d320ee042c05f898712fe3bfc4be410b94fe2a1477f8a7c821313d409180d3023a41dc06080bd13c627a477f89e0812b17b42fa828f254e195427a83ff0c7a068433a81090aee15cc07d844f1b72118c25186670972042c069810d02560cdc08a816b06f2025405e8172825741848348ad120f902560b5858909b200fc24088630f9a025409580c104e505ce0b585891226130c4844115881605bc0b688f4821b0a3c953810d0141042e1c0811502260ec40dc41098c7a076400b83bb0212042c0b982e3055605da0b9c17306da16bc0c588e724c505ce0bb821302e631520bbca1902e70fbc8d6410b877604240858173148231ec1ec8d1482e70db40c588d911be49fc753926302760ed2085c3bb05c635aa028c28f254e195431e831b003e1b5437f870502ee1aec34985f50bda15341ff86910d9a1b440b981d9002e042c1c081b9070e014410883bb8b02162c2c48d2a8423042410882e306da062c46c88df24fe3a9c3b0926302761c2c1dac5b5146d0db61b689e713c237a418e436d82da0bdc2eb84d524c6313461788ed01be0ed217bc76d070a4acc2d78c7085c70adc93188ed1d4e0b8c0b6813b03ae135462942e394720b8c50b8de907090ade2d785b51aa108461088d6b148e0aae63f8d1d1abe05b415b42118ede08444f68c7b18ea315461d816d09aa037c47d421183161a8446f8ea7027628641f791aa8213042462f8a25042634d2084c10918ba34a45118ca1042204ea084c10918b62884109c13b1c2a062a084c5af0e16498c47588ed25da3a9c3a1818b077631644f18c3101be03ba028c38103720e1c31e80511a4234946918c570b0a16bc385926306d6239c3a14051870206e41c380170c7a084c08482f700a20a2e145800f0f5d04260848d431a823514517876f0b5e))) (q (q (ReplayFast.packedGroup 6 0x4082063c395099e16e4181816d0eda00dc0a392b310264b7415d82dd01d9031618180bf06ce05b43b685330cce00fc6138d51056e0e641358581173a0f2c3fe886d262a1404214813a817b05b43b68533051e162c0918bb7189a0dbc06288d911c649fc01b8c630cce00fc6098c7100c70e642d7870b0ec900d66af8c75024628ea013c01f0636007414792a7005a15342a9855b0aae1bc404480390bda1a34019865f08d2104c0c7868f0d3214cc2fa863d0dc619d40138667032e099413381b906ba018c05d80c7019600d468e8d6b18fe34fc2b980bf0b66113c074842e806b05b43b7858b018a048c05e88e318ce16cc01a40cb9876048c66140c783720d742da80c1018e032c61c809b194e32e405f83030ae603b422780e98f6e219403a40cb8eda05b42c580c50246238c01b8c32818f325c0918c2e81831b0c1ca82fd01be028440c82e4817702ec06089f1142e028447380c4818316d406088d9018a27f451f80a10ae623bc227886700ea28aa062c58b0e8903062da927f10ca02844fa89fb0806133c2b9844f096102ee5208a47017a28b42b9858b0e8a16cc20184cf089e236443284b081431b0c097406383720d742c0803d00c61db40508a1713fa28ac36184032375028604d80a118a60fdc632409b81ba037c0b28b0280c7330c63f8a4701be028201ec5ab0b0206843b7888911be238c976886b09f602ec05e80c1110e0f9c76784031459009e32f8469031e14cc2f6863d034219cc0cf803f007a16042d5806301361dbc44488df11c621ac27d80bb017a0304443802704e23bda060c419084e46d205ecc550246286205dc76f0b561c2c78291bd23a6221c210861d1ba625b204dc5810136314c63f89eb0eda05b405e83eb01a617fc05d40bd982e2efc0f880bd1889026e031858101360bcc1ce83a703e203040b680bf0606028427f80dd10d62cd4576826b0201030652389db141602f60ef871922dd02ee28a907108424192050c0bf060613fc09280ec813716044e58c1117d205b405f83030eda145427f84dd10da253496e84f715d20e9c039816480c70d740dc839d00c6026c1b3835f17b1026e0318bbf06c23112031c36f06d60d945d6403d807a018c1b7836b1771018e603836718f100f6299803d0bf230a451f8d6b180e31e41cc826b02da0c0c3b683cb262a0364076403d8a6618f43b7858b0e8a2364976927f101600f462789e9182a31ec5dc816d073209ac2da882d0496137402f89530866123c050403d8246276452089c7073209ac2da876504921c340ee8a0905e20fac07d83b3130d00e614785ed254e1a34019868f0cbe1a6429985f50c7a00f40cb8673007e014404a806317f228c46a38c6b1a9230840b6876f060616d41cc826b173a03dc472817100720fac55e4095812a2fec1b38c6c812b0dbc1b58bb480c702540b68062812b28d404a8a3280c70a3c953868f0d3218f404d8bfd1a9a31bc612876f11120c0c13588e500c62e7204dc5ab0d1e02545fd8c6d18460c0c1cc826b013633841ce82f2812b16ac14792a70d1e1a6431e870b1112236493f876500c70e1c17940519a862fdc6348d45145e307c6a0836f02da0c0c1cc826b0b5e1c2c07b403f8bda17d497a403d851e00cc953865f1a36067c333826503720d7401e81db007e059420980511896318461a8add18de100c36190c080a3104c028804f014101460948017012a00040038499089e119c2bb80fb00a22844060899d120e100c031900a80a316cc181805701de1edc43287cf00a201d620184cf0961014658a8d090736054a01fc0171a862fdc6348d45145e341469b8ca90ede05b418184cf072a23846a08573091e0a444b282750796059498a88fd163d00f61ae8d1b0826197c31e801300160014407849908ce05942bb80fb00a201d41bb803d1a8628bc55d80bb04d100f60948095007e28444c180c11386241c201803d1f6901d60948075146a28cc5088a2f01822814513870d0806470203ac03f1a86351466e8b1f19521c3406d8295216500fe02b8095007e2f7c6468d0900ea257204acbf31a72258c652807584ea226a02bc0dd01be2bf2028cc4b18d2318456e803f88061f02019c6650752067a016c31b0065007618d801d005a14cc019c8ad0e1d007618d801d0d161892016c28f254e195431e831b003e014434c802d0d5a1a34345868f0e0622ec2fa85ed018a015c03a80d3066e00cc6368c5713ca312c6348a810ede0dc43a2816d09aa238c44385b50b6631bc3318c6080670a3c95386550c7a025405e803f146a28cc5088983145e2874502876d0e1a16d426a8032807f0a3c9538655066e0ffc31e80c706be032c6918d071a9a2afc6a184d50eda0e3c36185b50176232465580f5007600fc0bb8b2312ce19cc03980a081970d7c181874511b2237c93f8ea724ea032c6a28abb1a0a1c3405d907f20c610ac07840cb81962b041c7870d0b6a1d92065c35f060602ec13482bb066641e2063c3371536338c6678cdd19c233141b4876d0b6a1d1426a92ed07cd02f619b828f0cc619941d783a908c603e42b98179023a02f40638ccf19ba33845848cd9183203743b78156818f0d7c065881324ea1fd446f874516462afc05d80c681970d7c18182bd057202ec14a8a90812b195404a8663075e0ea42318573023a41dc05e80bb1522) (ReplayFast.packedGroup 6 0x2c404a42b7a16e02b487542ab86b60a7634a8094852b02bc84d4291a14e0a3e057914e821304248534095812a42ba145c1ab0c310a1e84b80ad21b50a0e05890e084eb02b487d42738dea073c1f0406180c21932134c1bb037a06e212bc20124823622126c43501cd092e83c8249814e434a115cd3d23b9086605790d2842b43ec109c0ad21a508461928b2b1ae50176143805c813306e412e80991cc508260d48c2a83e302b47c941e38a3a3a2a0efc33b0371076e170851d03b30a0c51e41d78c6e2b4a0e9c1a9048a48b20e0c1b3084a2b1c71141b781b200920a1c143037106be31c8afe83170d2c7474177907235ec20a4173840618d459941718ae204820b6cd7d060905ae3f087ed0a21057e2388e9f1d1101c61cf807082af0e0c32b8ec0824b1a7433884a3024901fe2478db880ab1bbc6dc84bf1d1e098408b81f300aa01fa0a9c1c10335051e9178ea4827b02b486c413b8d2a04be887812b815e424a094ce8508ca122c1a7412588d2115a079c11d01e5006600c8754824712f41a7411d863238f208dc19f19da32dc1e882f2822b18e431d91a4822749048e6410d84ae06e2085c0a7209d042605690e0820f10940d5888b092d040610c821481ff18e460640f98fd21fca07bc6351da903d631a83d481e308b443b401b8c42006a077c53b085d03b612692ba81d30cec24f40e7898a104206ec599162d036e31a8d76819709340a140c7a5960642062c1db03aa0c3c0cf40c38b8e172433940c18c7606da05fd25d0cf102f625f8d9c80a3014411586d71f3502ee84d91470a3a44f2051d0d105b642ba050c0b12105026e7e280a91fb1025e81e907103663cca03ac075015e025605690e6811317d42fe849880eb40a4039c0a92111018e05690f880b3162c2164057826a0cf408c405385da0ba40dc4051852608ac15782ad1f0500fe20e829c807b02a48414039869206e201bc42511b500d604b8e62806709149048e2c805b07d439985a31b99009e1068dfe803f080c10b401da19e40a427c90b68037007c371867506360a3c953863d003a00b42fa85ed0a6615342a9855b0aae009c37f86bb0d9a006c01c85b5007e063c2098033006e199c0cb826504ce1a4432f846902ca00d4094803d13ee289c508899d0142100c07388ed10e2149201ec0c100ae329457e8c8d0736133c2018385217e1ce4861403583720d7402880350d4200f405d405182ca16d4028926311da21c456e852280a30e6c1ca816515dd00ce0168557007e0c6c37f801b00721aec2ad85530a6617b41478033031e16d4333819704ca099c02883950142030447689eb102e0be417280e702ca269a028ccab13fa30e46538c9701360c0c05f840301da149443787b6807f0a3c044403986361bfc00d86cd0d7600b42ab855b0aa614cc2f6828f0072291c68e8c7f1a9a00cc3338d3f0b66100c01f87b710ca21bc06188b90a4a017c66180dd074a059459a403f817e04ec21780171c1a330a01cc31b0dfe006c366802d0aae156c2a9854d0a6618f43b78039146a28644f6858b0d42062c47180370cce103451685b30806133c76b888680730c6c37f801b051e00fc019802d0aae154c3668d090d7614cc2f685f5051e199c69c85b3007235240448691032e32b42b988b9089e21cc43380748073133c20185b302da1dbc2c28038807f05b43b7831b0dfe1b3435d802d0aae14cc31e828f0b1600d462a80370cce319c2d98403099e00e6415886f0a3d00de18d86ff051e00ce368819f0111006e366802d0ab6154c2a6863d051e0c6c00d8d451abe31d401a8a3a80371aec01685570ab6154c2a685330bda18f401980371a8631cc686801b072a1b44659401b980205b43b6875d051e00fc593801b0072309c6a882b70cce16040298d3a807f0c0c1b380bf02da1db42de926311da23cc7538b9d027603b4135801701b6309c7068cb2807305b43b6875d051e006c6138667075634ec2dc84cf03ae1634562811302c1006e1818c0106ce05b411d826b0ce60f2c98a813b002e006c4b48073014500de31e802d0a6615342a9855b0aae00cc0b6876d0eba1aec1478039007e08ec01b809517ee31a4028826b0606209493f92630ec216f43868b1f022e337201bc28f005a15342a9803902da1aec299863d0636162c01a8bb706de09ac01b85d70b7a0bdc57b80590e86239c3b040598e1a045c6204037805a15340b6876d0d76498c4798b9d05fa00da01fc16d0eda18f4147831b007e162c01a8c4d1826199c63185b900a7133c959403f82da1db4147809517ee31a46828c1f0606199c69b85b9099e49940eb88f30b1e164c5ce8d1f157609d44b2808900a6099c14840398c7a0c6c1ca8037006a1b4465440378da230da01ac6a1024500ce3b68a2f13ce284c51c818b0b162364471927f00660edc1cc803713ae199c51440338d76498c3b085bd0b5e1c344cf8a37022e281a013c28f254e00b42ab855b0aa6153429985ed003a18f418d801f0d321bc434680890cbe1a3c0198039004e00d402c89e7142628e40c5858b11b2238c93f80bd0cce00fc4eb8063146d02f63b686731452099c01b816f252a242202cc28f0c7a1a6401a865f0a6617b42fa80bd180231cc6868367017e03143398d3b032e099465981b9018e16042c68d51158a15dc02c8113026a339c593829501b6)) (q (ReplayFast.packedGroup 6 0x2b47e241eb8c7607aa1fbc0a9204d0c6e25591ff0636105c1e9431b88023f8c90a867f06361c047ea84331e1d0fae31983f686f302a4836435b89460b4a02ecfe300ba4852155c2011c650a7634a9184841f23041c040bd815a423a02cc0bd00b2387a05ec0590255016e0578f3c80b3016c05e80588147000c0a7405b86b6016405e829c80b3028c24a805914a61254051820f1d1a016402d80af0962433202dc05b058d083e1ad8059a41e01641078e650d2a12248bb420f801a43aa02cc20f048a1c1c1f58e651d1a1a54234918f0c6a080c07b87ff0ff21f8c90f88a107ea0fc40c1864f017214f41b586a100b1083e1f5869500b6453a051c4d50556055c0518a5309aa0aac0ab820f0146399412283791f62121c7de80f70ff647ac91186911f810de626a82ab02ae083c0518e65040202bc85b848706f24332107c2c70147399434a914f22ee3fd47d584870d2208048c791930c6a083c17080a289ab0aac6ce8e6502ae1a5425184690522135426c852914a636742518695048a02bc7c990cb04021a4471980a30c6a33a4970839b21991366155815709aa02bc0ba90ba89ab1a546ce8291094642bc7fa824502ea45fc348919309a714741708b9e858f02bc853405b9cca0b1c02d83e2899f18d456944cb8402069c5a0816682af399497c83e302ae210a261c175220112ee20f82fe86ef0b8428e837689733ddc3458f7887b70f6c01144b3847601f2258c20306f105460d38c93083e054224dc24501ed126633f808d14a9125e7c58e89209d097604c825d1cf9125634a8348891702b479e4485815a42ea240c26103e511f60d3920688d718ec30491fd15fe220c90f8793036610946fc8023254a0f4c594414785b6051a205c0a71f8d0ef61c98506818b0314596414d877a15f40a6433784b61a743bc8d79154506de3cb91fd084a06cc0db8e22829b102c0a68336876701c41bec67f0cb5053687c846b21e20ebc1d9814d077a436487090ef0c122b4c8fe9241211214744698fe5001a375c1be8f9688d70ebc0a6800721b243c41d9868f21c243dc008846b15a6490479f903721e606cc69e446ba1e210d476984a308d60ffc23492f088d710d4701813e88831b940d9861a819309643f78d0b1b160322217c2531e2d10b60e48cf708760b44333862a8667039c76f83331bad10a60fc823b042d0536205814c87fb47fc649414da1e2053487c83af21e643ec31b860923fa43ac1fe90ef083a10a21fec6370c1243ac844888d08e23e5c00483fc88530cbc84443e78c66303a0a6c3bd21e243641d7814d21f243ac87790fb0c6e075c304878510b210a487a846f07ce4814870877f1fc910a687d863721de2b3c45e91ff21121474687832f0946105c1c04177883e04c20a6c3af21b20ef487890eb029a43d4758857d21c105361cf90fb0c6e438419b868f029a05dc09c81970ef105366e281f904023e5c33f8495160a196c0a682a4873f0e7c5964427970e0b4a210c7851b91103e20f9284877b102c1de440d854e392c582440b8d260cda1fec0a7206d0ef686e83bd21f10f4618f82a4877b43641de83af07a10f9e31b860910b20f9c65843d1a1f643c431b80071e7e069c1e843fb834e4a921f5c69521cd0ef61de90ea87cf080c40f870887ab1a746bd8778877b43e41de90dc87973f8c76d8670877b0ebc87883cb05aa436487d863707aa18dc1d08f3f15fe483456788bd03ae49341f390ef077a43d423783f100023e5c589921b041a100c384870b0d950ef61de8ace87970ebc87883eb21b243cc87d81a903ae49341e543f788de48121f5c3af21e2436487d863703ae2b3c57f8609249a47fc906885907ce43bc1f590f508de34449028f3f1fca43bc844852d0a3a0b846878eaf193e128c11d920b09350fae56788bd21120ede17083b687d311c468143e78c6e422417083a11e7e0b44251800116263e5a1f2c47107b313e468143d5841243ca1e8cacf23d60f2e9039088877f11c44b643bd917a0eda1ddc1f9063e2c1415243b7832a064c11d81a10ef20f843ae86e30d8d0ed623782031aba1c2438992e8876718dc31d90e28763437c0579084875f1a5419b438f88d20e3a1cdc1a107350ea633f87310e5634643bc43a1834e30aa1cfc25b0739031612d800702ee066c07680c4873b1de41ab869c8737105c7f1439983420f821cac43b1fc50e3e0fc867082733f8c09c83e0870f168c24c4385a5b231da1c1c4410d0a18ba1c0d21510d21b8c46a43798c6a38ca17ac4e50035070e0dc81c305e90dde925819286af17341ab43718c6a051a019c20100650a3607b92371bf1048e25a8122814b48ac74980a50cb907be32e8659014b0e0c0f7404f8f5e047a014c28d09da013c01480a486df1a4c8dd436d895a07cc68583d10471081e1038fbd040244a2103c20706523e721b2d2b103710d8e756812c86c313e4354435d8ad6119a1abc6db07510d5605880a920ad0d3e19b8349816202b4857433786c6439a199c6230d110cb60578f92865308341018fa4864f45bc39b916a863b02bc8c743198632476431c9168863318c431a916e86070d5c1f842fd88d6426a17bc0a720e10bc611a8da105150bb639b80f485d3122c242834e85cb02b487a42e39e7e02a479942dd887a40da039c0a700e50af6058914e857341cc62191a8812b) (q (ReplayFast.packedGroup 6 0x16be7888c928b5b38bc0a645a9814e40f22d3c1af0e6e192a2d2c0ab016240ba247c0110b31076e88d912121fa123c0ed910e81bb037440041db83b6016489741db8d1e076a2d0cec921b1076e2d0869303b6449a2d1c2d525a1076e8959117225a076c84945a18c72016488285a1014a1ea40438667112d16863189128828703f40a14087890e3a4c3d985770bea17dc2ce8086891f446c2d0912081bb123c321822301ba197a2d0d10f224e168487e42f195fe2b4c441924d05e116862d0803f222d16862d080071e8d16868498aeb0d2644b22cfd24d1d5e424a2cdc46308d20c8a2ccd03d0b27029c849459185fe182205ec0bd21ad12ce04184b2885310a4095458ba2524c1c7ce44298852028c0578f3d034e02bc045858b052d10a6214857d05290e1e33f83870ce1163e2b9859b0231162e31b90d28b0b00448224429885204aa2bcc2011f2510a62bc82c70b0a18ec057842921351616051805a8b03417c75890728af315e4008814e8aff0044839457b80223e2a2bcc2c70aea02bc274815f1f2515d6004814e8adf02bc866433399d60cca2b5c0a3230a15a60038005014615a48bb8001221e022c8ca86370a1a3eaa2b4c007014644dc8bb8005014615a40008faa8ad3028c887857d229e057e31d815e8acf133c0b98785034235d43bd455b815641e22acc4710c76182497887e30946465c6b141e9840207a22aac50d1f15154e2868fa482db2b4c952878502d901ee20a807b02b64a7a2a8d0fd0afa44122a7c63b0c6645a22a6c0ad21350cfe19a833e8a8b105c2a24549815205321b0c2b506c1151e00782348a8b2b4c92682e1240e48946b245438d3a023c43445418c7618e48c541598a42440a090c2f302b2048229fc471053514ee27c8358823b04749374539815243c21c3c3870cb514de8648631218d14ce05390988a5f02b487840a1815e0282294d135015e4262292c6390a25030605780c0881702b420545238c7618dc8ad45218c7618dc884451f8c6618dc89845198c6618dc86a45178dc6359228ac34b001e1cf40748e2a8a270cc410092e88a1b11c4048450b833e066c16a81a10421142616984750ef601947f045058c7618dc8a9403d8a0a00f480e4505814e02b481845018cfe19c432c82290ead13f62518cf889f711c427d41c3861e070a103c1dd040d029624380a487e70ad41f944fb8c6e3baa045c17901150f6e31c8720846b0f6c11a44ef815a42521edc0af015640721dac0af213d057e238815f174a05b2145c63b076908d684b80a7208104ee0d5842b23ca08d41ed828a809b022c09d402b898a039c130866f00fa07cc277802b009a141227bc0b1029913b600480a720ad13ae056814c89cf1a3c8e344e58576378c6f09280879306a49524091911a1822045c3c90122022c1a88e8e853b02bc0559026847b0304856409180b2024411e82c702c618ec14e8429834e0a5a14ec00700b508f6048800700b213b434a91850c761a4491784288123139c272829d00b613a40d380b5079203ec045805f00b2058c163863b09d633d420f823d159e47fc3ca91eb1926292c01280230326064425280ef04de4c8c04844eb834e0024196815f8c76057a14ecdf709ca139c02c829d09d61a540d38691232638dc857429d89d6069c14e84ed0c761a548bf800902be3eaa279c0ab1e6513c679980a71e7913b634a914e89d71a547af44e9815e42da273c00309cb1a54271c14f09c3415c26fc0a7215d137683680ab2309136e26a8f8a892b125482744d5814e3e4a264d05f0937029c85b4495814e429a239d0c508ab029c836443ba3d6487c28844299ebe464c23e90ae87cf1a1c11c43c980b212540a643bd88d2051e34e84290ce1022e1de808b028e0f220e8c0af03a2432a0a3c05907ce02bc862863b028d0f260458059092a05341e483e78d2202bc86843c985b60b1c97c83e30d1a08ec0fc8195015e1f9490f8e55219d08f631d8ad30c121e8492087e310b208f21deca5301150bbe0578059218908f6100847105de060c02483f507e2160415682a9025a14f475684fe828338ac090408b8d2a3fd434a84d90116016424a814d231a0f248c6914f0c76074a060c0a720a9022e02c8495029a136434a808b01824be41f1823b028208f47fb86910c663fec569924d1d5e3f7211ec1f90956463c5a98f5f10c2001c8bb4141a5f208ec8c7917f0c6638c47af800707ce45da060c08b0d2a136424a8141047a1c1c255918f229e0914060414181161a5426c8141047b3fac7fb823d09a90506045869509b245fc8c7914f0936080c0a087f905a3487c13dcebf1ebd030624d82030eee1fec40880c108e647fc3d188d300de03941de4141800e126c3ff82d10002128c759827b1f4d022e34a84d900b212540a6808b08023fd418d914f06a24be41f191810476097c02e84170d1a1324434869102810c6e255867f048a18ec7ea87fb10aa10ea0a0c67f0956210418d814110aa04842af872525ee115221dc1e7071e115a045c6951fea016424a814d09b21a5433f869122fe1a34045917709b6453c97c83e31cce460412f81f91f5601742388417087632fc7af44c989c613242b785cf19a5136e31d867f1c66136c0fc84a30cb61c8c43444db8c7638cc1c792f0824f049c09c44d980b20a7226ac6911ff5070637281c08867) (ReplayFast.packedGroup 6 0x115c22d84690b0601ac1698acb1e4611ac24c8fba85a73ef40428f7480d701b403582470a0d0b3e10181830fc21f7c3cf885923f214247c9421f801a00641a7821f015e43148538081095602bc02d8f9305a643341cf81d0843f02bc65e90a68033294c00c83c3090a02bc055821f058f0024814421f855a434c31c84a11f2505267918f7b013b18e4250401980320d3c04083c3055a02740a48e8d015e433431a82031ab105261568e6508d2367425180af1e7a05246648fb0829308040a4409d843e0b1c746809d22d10b1e73284691b3a128c0ab915919923d5a10fc63d043e0274163421f855a055c7d2820d03061f848ac85bf1ead0276732848d1b3a15c410f92f906a21d6c55c401994a600640ee834f00b602742c7831907860ab416791d9094200347de42cf9266086204ec5711cca3a4c2348489040e027415681830fc2487c3cf8dfd1f7a18d457f409da3aa3efc31a8f130f362bfa00cc0191fde00341b64019869e016c2ca858f0ade0d3c02d85950b1e0f0c156857d064e00341198fa50652021400c894d177e0b3c04e45959cca12240ab8fef0ae23a4c732848908d245a47d2916b065237f41568ea2871b0e3445180f4851b12ac20f8d9a839b06cc6fc828d039a1f72220c42508810b2e20f884710760b2c649458f8f520294341867f0cce32da185c639061511d67bb841f235511862558cf8873b0e740cf430788720e1a040c081025d009e31c802708ea1cdc3cf88a5060d0206040846122fd1286185820124710b4e169885b004d11860408cf4888b083423d804686db096c52680f119da0db2040c4a109da05d404084a1088a11848c24445894205d412c8444810305d42be8080894310a425045819f5613b627690ae8a8305d48c2452b83660842282c1c9027248fa27ec47b1e2512860ba81628923004482b448b89163cfa242c57d058d043e2b2810e888b468421491768667029c2c042678d2a0d5212cd0af0022172203cc33304ce01e412c92691c2d099e03c869504cd108620e84bb0366227492443db8d26434219fc48521dd0c1e101864e84cf00a419f917f0842453c8c2863b221e375c0d08267232611148bb83db231e0c1c8c8860915a62b3c42c9241111605fc0fc8125231a107492444459bae068400692a51f550cfe19f82c6885f4334053907288431a4403c433f825e375c0d0833f0c760c1c1e182ad16c10f6e31d820305e611bc4478af8878702bc867433f8052058a183c68d00f10bce3d6885901b5084e31d926c83e302a487b4177a47e3d5a0b0c2030842133a088ccef099d02068a7842922c901e603c811102c200243f78ea90006362c040416180f200a40a6844500f200a40a681610222375c0d08009042605dc19f81f082c301e401485ac821f13f41ed408184b2398c402810f02c2230a03cc33302220bcc00485c1060e01e40bb808122be377c7d9417780523c0a040c5c100121a4c0018081078610bc7ab817722d910be34980090006170404083c31bbe3c8c0bb8fc08787429c1bcc1351f2502068b790d31ef63f0c8ef841f04021474203883d243e05fc0d08dd680f30c1c08882f30006002434985c1223644bc8829093225a18e4133851d1d1601e4893815b01010c1e08882f30012004400186930b8246748ac9117216e46bc7b28fb1235a18e41008609036e0f0c8d342c59eaa34c48b041c3a37e34c47b541358c72377a040cd1b05d6099c5978dd70d2610bc0e1852b058a04d4040811e85e7385c088801105e60024183835506f2453c8c2917708c3057c7d543798852058a1aac58f221d0c1e6b382f38222000c0148f0302220044179917f230a3d7c8bb910f083e00248bb8fab094220ec6b142f3805204440978dd7034200247818219015e429c1838f92823b46747b28e23234d034e28285412299020601485730bea165408e80d280f3020403c88050335044608887d91c2e04461998110824312441ff41118bc200a40888121029a1a4c1aa4121822200a40a68461005204440a68f0302420de46eb81a105e6000405492a51f150bce68d8dd70342099c0548f3308d605cc83883d520e504862d08111892a0484179826719ee001c01481110d1e3c0c2ef90b7219600744d041e3a18a46848e481e323850bce0908dd7034216640148f0305e6175c2e845d99eda46840bb91c88ba340a479e90b70c12107c57f87971c810bce7818dd70342346c133800d08e617640538f3308d605cc83883d50afd048634984e28237029c862411184ce33b468d811b02221744179852b098e0e9c090411b84ce046a1e1caff243e47d48fc8acf117a47fc0bf81a1033a066c16a823b0bb60f0a2f1c1b32549178685d80a720c9177e17b85dd0a3a3a2c26445dd814e41da2edc51d0d920cba2ecd0a7254a3e4a2ebcacf014e47fc83b8f330bae417a014c4bf04ce00a46dc45d7883e0cba2eac1d109c112867d58257229d0f0e7c983c3214d0d761ae84a108c5174e05584de8ba3386404043fd88862b3c1fe8f728b93029c05790568ab7156c8ca402980fa00a40cd45c7844a19722e0c259112d05862f781608b1f10a489041218b1e04822dfc7e3071916f644b8ec11d0100b6346802c8b771c7c54c83228b7311c46cb4591883e16422d2c8030b4a435a2dbd093014e000c81e45b59b3a399425184691991))))) (q (q (q (ReplayFast.packedGroup 6 0x4b0433f8f57083e292c0319301107a01040ecd21f241a10341f882a5001211a419e822f0ce1071e8b5851d07da10740e093011eae000c02041998a3a1a541f682d5015a43840cc83190c1216447458d6523fa3d5c8b386e31a1e00040e4838309460d720ccc2d50a3a1aec347812722d607648b34153a562096c67e822d02a607e40f28199034212b40bf81c70fc2490425d8d691ee5079612d82a303ed06de0ba915f004e0cfa08ec4d724bd042615383d081ef0a9c9684081912e1cf403b8466804f096c44b4021804e008400c8693235a42dc34a91af0102456431c8acf117a18248fe84010a3a04c40538d0f082e417c2518003023a035c1c091a88103096c44b82b6804f001c0134063821209d431c813100c501ae80980010ace3e02013c0190d26009a01bc1b70c11009e00c8021006e1a54013868f07863c0c040900f1e523fbc235901115a600343c2806b1f01020601b83c30032020407b90d0839b08047e040f78d1e429c7818acf111603dc0068ad30f0a43140358f9281ef3cf486784412195020601b83c304363c0c28e8609159e37cc8fe88bd1eda0cbc6878e23082e128c1c091c2804f006401080370d2a0c640138f291fde405c8098203099e05cc3048acf24821e140d081b323fa22f40c19011054e3f7c2ed82d507a20792013c02100321a540138037214e0064347803706322b4c92090cd1c0e3cf486990cf1bf200341698f92804f008400c869501021a3c01b8319043e03dc7bc91d723be47248ed8027073d03de28e8ad30c122e8c3c291fd23963b847b691c5238e03dc19781cd040605840b985a7048e08fc21183210362497a10fd16d1be64592040c021080214b400c80370d2a1a3c10f80810437029c008907681030c6428e8ad30c121e148fe8d0f0946086c040823303ce08ec032866f0892251210fc31922de45b48b591690c1247f4687800d094602042cd403788020064349825b0d2a021c44b814d11621a54349821f066e02b479e90c521a6432c2558637006d087e05690cd218a434c2b2924282db1a4c80b40d795a64904101816102e6060c18f81a1054e0a9431682d50a2d031634986950189021e00c80d7010d00860108fff00423f7c05380111fa100861a7802102da4672108c68f237105b68de857d22be18e457f91f5243e47e40068d7f1f6503b605690ee81af096c11681f7068a0a8c960821e810f006412d81f7068a33f41168897001a021c11c8cff01da2c94737402180321a4c1a78019004205f42168f650afa05d48d08f03216e1a3c0b680d71f6105b68d59159235e08040138dc52352049e09383d4804305d42be834f1e0600848d0915902da3ec485b80d7814e3792010c43500420dfc0ba8f0301ae05b40068f9281af003400380d7014e004483840d783ae05b49208f23014e06cc0088496804305d4781801922ce2bfc3c9916d214e00347d280071eae1a3c0d9808522d6008406b8210886b05d47819165238600340038fb90bc63db21bfc1751e0645bc0ba91cb02da0dfa0bec4351d2204fc21a843902ea17d470184a902f90ff61008dc487870064347858e873f00347e0437f801a3f0a1b6c69300310d3e34a801886534a9c73741598426056488143278a3e44943189122858f36048848631220d05661098633220d028e29081590c72449200cc12f0146006400184e0844f0b1c7c94217839248fc67b8fe307c20f2c189823b074a105c0fc82271ac6085c7d242cb8a9e459431a91c48147028c00c428da29e18ec8c24139a31218dc8cd40cb94ea060a040c329040e45a2035d2a5060a068411d81390331006600c8ff5010201ac25580cb00320a347af85af0c6e4652146c0cb010201ac2558019069e3d7c65e914f0c7616ba065c327003245da035c32700323d7c0659177230a01ac00c834f010216d43459195059616443cc8639229e1c4419b8fab1a5a4632065c019064e3d7c8bb918501020d3c00c806b051a16d416585912482032c198d1950c72453a065c0cb230233f412d805303f237bc0cc428d8b6a1a5a035c327010200640358f5f231e18cc146917680d70064193806b0d1a45dc7af918f0102107c00c91950c6242bc3458131232501ae040834f00320c9c7af833122ee15f48c8918f232a453c035873720ae0e340048faa866346140408d9d1cca128c2348cc922ed0c9e00c825885a7080c0b081730646169c190832b036206b423c925e843f2c6c0dc41e5840605cc0f281a1158500665298081090a087c2558019015e0c9c8698331015618ec304851301fe4ba40b091fd047607e41b6863b0c12216409283fd05a50db68d48c931ee90c9e242821f003202ac19380ab0c760044289800d1f150c9e008907885a7417c0048fb0843f12140408019015e087c86280af04323cf431c80af0b2242da167c01120d9087e05580af001a004486985251f1500663468018829309f47bd406b8a4e31da00cca53010201ac05780190786087c85b85750c7612ac79e841f0291087e15684ab216e3cf410f87e1030607e467e90a6843f47f4649414986fe3e4a04ec0091e6500660578019218901ae0408019069e03ec10f80af01560f0c862800d09560ab4167814900d61f842bc818280d71e9c42c845708b6160c2bd8085013a01aa167c63b055a182416787070c7612ac0ee87a710b2) (ReplayFast.packedGroup 6 0x1a5487f402182560084349910e818b12ac90c40218032008406280e1058e47d444a860923fa100422781db0c1643f4724912b225e44b489491050e6e0dc471980db05ae0b7c0fe82050946129c92f846308d21922070c0c500321004010844f03b6049c34b867f21fa44bc88282450c7238cc1dd91fa818b00642008021089e076c062912b225e44b4894815d23fa036c251846708c6157c23485ba81b7343c84940c5808208ec05184a3225a006406240d7897a19fc1f08fe30aae1fdc1748efd0251031687e84d32125028e23385430b8621a204bc609245a0e6c17f4021891e006401080a3012e028c87e911722424414255831b0886449a010c48f00420c9c04bc60910b2445c89083eb22510086247911722423c242558cc1088611c489380211f3902360ca808785aa0a92034cec90299012e33f80a480831a743bc84bd1b1a1da2013c51d0a8a04c2010c67f1002088c78583c68033006401086930081008601090930042063c2a88021004e446c0ba9121222e012c031c0090ab23e72025c0210b51009e01091170042424c010801900964414013813c80970064010836d225a147434a912f0c723a2c893868f02622b4c20f87851e8e33dc28280010476081c989404180423f9c0108041225a012c84980210032446c89086951e1237ca025c021225a010400c8695010e424c01091050032446c34a912f000e0f0c7a3912902ba47f43cf80a71a1e40f4251800908c63e742348f128083008400c817502fa001c0628041225a3d1c893800d1f3a0214849868f225647d428587a5047601a407080e31ae5010634a80a2806f146429b402180823f7c01b8041201e008400c834f2032012c0b686370a3a04c40eb8e8b082e107c3c280ad20223ca47f281c919ee009c7f1823b1fde007c809404b80321a4c0209007069e00dc80780190096405a020c0190d26010404690d0808300643498019006e02341a780210082018c06b84ab015a0534013916d012e475c013860923ea110c2d787e323f2474410b8f7881af18dc34991de812f12ac179408d808200dc010808d069e431425580971e06434c0eb860910c2110c2d787850fc6433486582171e79025e00c802721a633ec0a6408d808200dc00c851d069e0234056814d004e3c0c5d1408d869e010435d803700420fb40468f0322ca176409881e323ea2b4c0e4841723f249046c28fe32389023601b808d0031010600c804106de010401b802100320f6c34980630afa45b40af8fc100121772031c6932391010603190bb00321a3c01b834f00c643142be804081231a043338dca8083006401080371e061aec85390cf02be01048658aff07e6089a020d0a71d620104866406380c6006401b834f011a02447d980a700124192048d15f026a46f2046c02709d5018e031834f0032012e34780d7006e15f478180190d76008406d80a7011a000400484f120ea0244020c12700960e740ce8469047606844468040812341c404b842b06490236010815f006e3c0c35d83ed1f7e023421c812722f20e1a046cfbb0a161b9457f8091110611a404686750cce185206dc15f1d620fb47de80090665035e01b857d1e060084053904f0012154a031c34f006e008400c91b10afa1a3c78191652396471c03191c501ae37141008fb90012115206bd1c71e0645948e586bb05aa049c8e1852b026a3db4035c0011f71018e39b80a720da00247dc8257114e03d2025c12722f219c2020c7e10ffe060408481ea806f008400c803702da05d480381531fde012c808841d0081012e0ba900702a63fbc0258f290d761a3c282806a8097107c020cfdf0d2a058480c40378032012c1ed8019009600dc34980a7000641da01bc0190082018c025869503ba035c34780370d26049c8ef8639014e41dc6e28009039900de34a869323be3de48e88639006d035e00c869300320084020806300961a5434791df1ef2475c8ed80a70e6e41dc1c680091f81012e02080190d2a035c025800106f2434a025c0d70032010434a86bb03ba036c305868f023a049c305868f023a19fc869863915fe487c20682a5063e47ec974823b03f21a743bc865b097a012a08ece0721a63cf4867811d2199036e06b80190042036c03140d78032008402080630d2a1aec0ee80d702e648fc0e4868f0a0a0b5418c88930c1223048fe85da82e7147434a800102e618e409a8e8b1f7505ce053800320f1035e010804100c6006434a81730d1e1aec28e81dd01ae049c96081770c7204c43048893082e47f446081b5070105de33f851d1ef6107c52580a704ea20f40ec907881af14740ee83190c1247f41978a4b082e035c7ba41738a3a0fb4347817302ee18e40988e8b183505de7bd81c123a505ce8ee847502c318e409840db9e7a432c3478421219d018e0ba801906de05d485d817500c6029c001906480c705d400c802100821a54053906500c600248de863907fa3eca031c1751ed21a548de863900c646d434780a720ca1aec0ee8127236e036c004879f09fa3eca08ec2030c7205840b985a706460c8419581b1035a0472031cf6904e206cc19282108083006401081b70082054c349916c8083006401081b702a6429c00c8021036e054c28e8199008204c4745841f02ee459a020c019004206dc35d869502a6066428e83ed06321a3c0e39167247e)) (q (ReplayFast.packedGroup 6 0x80402384b303cd02ce349803f0b22040a04dc40b013501ae0188027089e06dc0c781db0d1e01ac00180090062008402c91f5159e164444a91eb1e963d3478e808f05da3d22035c0211b7211a41f686e11a05009e0db80e1019e01ac00480b50d1e2bfc90f91f523f2022c34991cb1dc23b8c7dc81cb2386472410092a503d2009c06a818303460cac059830080d7033c0db80e115fe487c836840f1eda01ac60584e6819f06dc07080f50d1e033a096c3cb1f75033e06780b500122b3c8f591f523f2182442c87a723fa04b41228e33095603145d183d300de48140b38ea5060a07fc0fd85ab083610640b4839308da06946dd87fc825b024c7c040cf8012033a081cf791ee6009c79e40cf816a017c049869303960762049caff243e47d48fc860910b21e7c10092a5162611c4023804908b207a475f81830346129404981030b0e0da4067812c83b33f047dd80271f25072e57f8883243e268420e81a9079248a430d869f1f7d041e04584b10516406207ac1b701c21a3c07a91f523f2041c0e583c916260c1491e907083973e2c30487e307da085c0008f33034e291471b801c820f03d457f921f0c121f8c3cf81cb020e02de1008471009202dc0c141cb95fe103c00084f0820f022c7df8fc3093a4b240ec838f1f7503d604580f520e60a2c83c40f595fe487c30487e307da03d414582b923aa29146058f7500023ef207ad1d921624772070c68f006244840db80f5039600c434980e11f3a00c4896800123ea47e430487e3159e00c47a3841f0b5e041c1f884a3077a449a070c6090fc6358c20f80e0839706dc01881cb07da1b841f48f9c839700c41f686e100024c0c20f84f081eb1a3c01881b7224200c4894803116223d1c34a86090fc644ac858903d10b21eb4251846f1aba008495c81cb16d603d20bdc2451c6605ec91641e5981640520dbc1b704b245da0dbc1b703ca467434991ad216e0b841048027234d083e018814c83d714749038c4906ee1fac20b84a3041d07960189117036f06dc00680070022136c1fd84f0839744ac8979129040e0c8a0dbc031091d06ce12883b280630f04018416f84760492016ce651b3a15c41a892f90cd200b20adc4af0771047e8bf85691ebd00c600784e10d2a00c2068cfa508e24592043cf73239e089c83840318d1e00c2022c0451592225a022c5eb0b8a1ebc08f403181a2003c018821d000a021c0f981f501d208ec0ad818d034211740e5923b02ea199c0c884630fda11a402287e30bc209e40b7415b857e0794582408781a200c410e8e810016003c043822f21e23e5c81b90fb03d643da043c03101a20874022ce81043d00c6002815b01a2003c0058087036600c40db8045045b02a483c81058c6241ca022cad30f4202a483a8f8b20f23ccc8398fd1010a11ec02281050b7506de7cb903721ea43dc0cc853a806314547408897075600c49688e050ada02020d9c0d100aa021e007800b02b606cc068800b010e47ac0da8ace836708b40d981b70332471429f91d8845b2bfc906822d045f02a48368f8b0a7e41e2116c15d21e240dc85890f6843f004c15b4205a1f23abc844408786961454740889704760eac0ca8031010d05de7bb8f7506463dea08fc34b023d034610880d102ea001400780d102b6081483c8f3302ee4192102c15b01a2092400785e1001e18e42c884f081a30844347800b01a2003c83a81f1814e433a068c205001e0344780815b0aaa13e4681847109a9056e009800f09910346005800f08e6003c0098f0101a241e48d791dd07ca3f0a068c22d001e004c78080d120ca3e2c82f9075049e11c4839829b25e2340c81b84a30956056c45540d1800a004c116800f1e02087c8d591b91f7e3ddc23a847103e20344909901509462c448ea815b8d26056a10fcf01043e126c1ec8385045d08b600780131e0208b411991bd235e47748e984f9134108b68328f8b045a417a119c233235646e47df85b9239d08ce1198fbb07ca469a119c1af241a126c1ec849d045f11c47d9422d8b7241c2113d1b5070a469a10fcf6507ca3c8a10dc2f72195085e34990768423003c24a4205801e11ca039c07305b9043e19a91f910ae2db4087415b8a8621a42f5815b0b860eb428041fd887a43c20f5c4710c6e0f620f2c28510f1078e7fe900909063c9a047c4bf0dde4784434823b0b86023c36683990321077e31c863b20dd07660d784f90f21075e828863720990736233856d0a850456291811522ad072685c86392141071e77a90a4838343c431b8f40836f3f0c3188fbc836b3c1c0d9c633036318c48e541ada32a18c48c74199a1f618c487a4181868a077a0bec17522bd05de31c859082e73f8c1ee83e082df12ec7b9416d802213a20b0d15f0c6a46da0afc0ad218500de056803682bb0b94866415383a2461209ec897069608ec8f981f4826b1a742e68778825718cc8ec4129912e0d2c11d81f503f22d4a093c69322e104761d282248193032400c4109a1fa01e603c801880c705bc91040219fce1664010911b003243f4031805904cd018e0319121004205d488d40638042006487e8063089e44bc2d6911b089e0d5444b8693047644b42cf81d680c7004488b80212236018c88240f59aba25ac8fd40e180063d1a010c02102561a3c88740a381ae028a010c0210032013487e40db8c76) (q (ReplayFast.packedGroup 6 0x55c06d802d8d2a00b40504207806201620abc0db0192081c34a872d02ae0282103c0db043a0f8c41b80a08193032400281fb019200c40078f2f0d2a02ac7a741ff8072146a0fdc57d01b507ae18a818c80730d0c01c41e580f244fa064c0db03ba0324045869503ca3d140a38f4283cb022c010826125f21a5400185a48193036c064869502f6074489b417b8efe0062064c0db02f603247a880db0192077404580211e8a09840a392691e85074e34a860e819303240bdd1f70031032606481d30d2a05ea0e9c0c90002022c010848104c2342c97c823907be09720d1c633028e44420bdc5290c66183a064c17b0d2a03240018021011608d20bdc3a91d1d036e0d1803103a6022c0bd80db02f6068c01884d903a505ee0d181d302f618ec01882ee82f7022c018805902f6440a05fc41d035235a417f9241249a2274914817f1c8e064c30b861905f219141b3826b0722134405f41d383ca074c0d18f0302fa0c6485381eb22da1a4c14741eb8062441435d80ad0a3a0b84870877d22ce07340f581a101ad07960e98f5703b3001c8ac41d38c723dec31c80030495072e34981cd01ae477c0d081ea836f18d431c91d88347072c0d18f570c6a3dd20d1c1a3036e001400c41b7836e00a40d141cb834601e400980051eae074c00281ca83a700140e98f5f036e00140ba8f69034600147b28173000a3dcc00286911ef210743468f7708fe3cf20e9c695000a3d5c0e5c6391ef506de0d181cb036d05ce3488172839718ec0d28f56836f068c7b681a5800a01e20b9c1bf0d1a0f846d38172834744cc31c87db229105ee0458031220a05c6018808b0042113c0bb4147828e022c0188021089e05c40bbc26125f213da0b8c147011605be018910482d31c5c678416786fa2b8c33841478c6e02bc0a38166826b04d43b4877882cf00c484a41558062472c2148f03004e45ba0a3c08b043104ee83c812d802246ba092cf6700223cda08ac1d70022045208fd02d002242e2087c4bd0ada119a083c0a92089040e0659044809b00c402640f5806218ec31c911900b2447a073c33b068a050a070c031223a022c8df40cf8a9a4372065c0a7213503168a180c38c62452205bc2611d1e12fc73f86ee8143028414340b383ee2ae423340779b3a0d4497c807702e1025e58e8464810f105c90a407b8d3a0f9c337403f82ea15ac7af4033815a083a013c07b004e150401f803315fe220c569924d2482182442c87e30f2e022c03d8027232a100408f828b034e3afc8c792a5245a07e409d823b024a463203dc02702ea01ec01f8033004e021c30487e3012e09140bd84b103a638cc916925503f206840008f7307963dd204bc08700762bfc4418ad3249a490430488590fc61e5c8078107202600047948ebf027638c40fc816f2021021e30487e30062021c12281d31c6648b40fc8201040e068409640879f021434807407b804e05d40138087001200fc019808b00022b4c920807b20f23dec0d3868f045501ee569878515fe47d401880e7082e4c0c96d84690d261a3c03d8f6d250a41b203dc0e71122152c26283ed05160ae40a3810f215601ec0a64087804e05d401f8033004e021c04b83c90a1a3b9c8e14097804e00fc019808715a649043048fb9016607e404b888c816705fc0d48ee71f75025e0458fc31f720a2c7de808708d21a3c32f8fbf0e6a0d84049c0031f15021e0498175010d024e56992410116069c1d08289245a0b5434982a70476224426280c30ce635b415240879e4614347b64033804e00fc0198009001a1322019c033010e024c10080071c663ffa049c0071f6100ce0438097034e024c7d880331ffd024e0d38011254a136a043c0e7010e3b9c21b8fb10792469a043c08700223ec41fd8f64810f13c40738417098a069c17892a51f6209347dd403f804e00fc030c0311ace008201fc031004e166401891210022445c004850d1f39009e01f802722fd014623d8061088900fe3478027007e2b4c92680510d2646ec00090bb08fa3da2028cad32482021c7d982011d7e0142043cad3248246e47d98c0b20c901460018f68807f009c018911a804f06dc013803f00a213b434c808709c2000c04982010b223c7a049c2d115fd021e276808704023eaa043caff243e47d48fc86090f3e05fc0c181e725d206940d1824306be021c05a82bb1d324a0c74e8826810f08f47d580b709c901be1b184fe80a306dc01f802700de0144004808680a3014457f921f00063eac100827a80a300c4067809304020142049caff243e38cc065405195fe487c30487e31f5e3e140288d3d093a13e45bd8155034247a47d6406f836e00fc013808700122bfc90f806f1f52080475f80031eb901be05a806f01263eaa043c02709c101be56791eb23ea47e430488590f4e47f41228e33095603141e9920524ae3a940b3830503fe07ec03785830b62106c20c838905f636b46d587fc807f00c48878027836e009c043803e812f3ca41558f22810f000c059403f8d1e00fa035ceaf1e7900fe0db806b004e038407a8591007e00041f68f29010e091425880971ee903d601f8aff243e03d41008e3303ca3f4207ac0311f023eec1228e33012e081a070c1b700d6009c0188059019e00041f68db900fe16442348d030572080c0bb40cfa3ea47e4304879f097e36e42348d031b7a) (ReplayFast.packedGroup 6 0x21c00880c3006a00c402c822c810f030c01b80350066021c0b584bb00620164054813b0c6246a2061c033006a00dc043816b097600c402c80c3014a0662061c031006a01640d680ab027618c42bf91a8814b04a40194087806200d401b8033002e015401040578fc21fb475f81e1032100de02b80370c6a18e404381d32295021e01b8035006201640db4057806a00a400c8013006a0c6401b86350066015c8d485b502b9015e01a817502c100de01b80350632081c8994037806a00a400c803306321a54009817d229e45642da8282806b0b2c2be8035227e06d401b825b011a1cc40fb40378c6600d40da88dd0c66181c01ac1b50062022c0ac86950426068c8868177004100ce0648057006a06c40198057238a00d601980c90c6e04aa019c0570192036c0ee8037000a00d40198637010e051c06180fd01ce029407091d3039e0e52070c101004102960028021014a038409e815f0299040609e8214814b039c1eb80a5039e0f8437c83170626059c0f682a481fb15ac8c140c38066036c0ee8087028e18dc06491950066030c25580870c6e032406d80fd112e1a4c11d91df09a6434a07ec0330c6e0702073c0e701f9030e01b8005006a032401986372031021e01980c903f618dc8a44033806607ec02b913e8067015c0188035010e036c01981f503f207dc11d802118a2470a019c087018600c401a8021006e18f402b80db020207cc11d80330ad63a5c74a8ff322fa461c72387ed0fca47f490f8883020a06a438d841d02fe19140b48a3d0a6a162430c84af094e221c45982768067036c018805706960534091803307ed040606d81010696015c0fe8123800600da080c0570062036c11181f9010e030c01a8021006e15ac74b8e951fe645f48c38fa9020204168ba801104790406089889f19e247f492381a9083a1c6c1cb8a3d0c36101429a858908ee1b04072815a810f00dc06480db0202021a07ec1f503ee088407e4101806e032406d83d7039e02941f086f9062e0c4c0b381ed054a032402b8031006e073c7f183e10df20f5c0b381f9087e105c0618035004245d409c800320aa0ad427c87268187015c01b80030539029609a81f68133065415385a2806f015c01b86371ed9023603c8cfd04b607dc6ca8d930ed5015e04c808d00ae036c0648f51000a00d40208f51213607440569137024a437204cc08d00ae450c02b808d0192030a046c0db0192016e03c92871e1a33f412d805b03ee17bc25e8d950651016e0bd8cfd04b607dc6ca91e31b1a0404249876880af00c4046805b00ae029404c80db0192048c1a581330209048e018808d00b6015c04c863120e6026406480db03ea016c046803103ee3b040fc80350c6208ec0528123026702a40cc412386f600c4010868f25a20b540ca87e5243e4b248ea405b8002016a052c08d019206b405780990c624334046c05b006200d406d80c9000e010404680a522ee001c0188021234e04f415b40a581b60324018805b008200d401080a51aae048c86580310042355c05690f3024b0f1408791810696225c56480030281048e018803501b600840528d57011a032402d80412319029604680db019200c402d8035008205d40188021236a05d48bf8175217602b409e90ee8147225c33381ee811b036c064805b03a201060208273010f021c0fb8d0b026901060208087039e028a043c25f028608840d981f480bb048c231405b806200d40ba802101b6032402d81491ed2355c7b280110f523ccc17180ab1ebe1a3c44b86670149016e0ba8f691ee6036c064812500b61a64347868b09723d7c02080b105b613cc11d8f3f032a00448c087ed1eca03f417f86f9010d016e09280c900963d9402e869300b50176018867f006a008406d80c90d2e010411d825f026608840f6805d082e0bfc3f087ed081a0232099c1f50676059a092c27d0131035e349804104be46041a581cd086203f4152830f01ad02660ff81250132055a092c0db006200d401081250192355c10c821f20f2474c8ca80ad21f6043c44b834b03962b240998056843f0324869421981920862092c175019246f202bc0c9024a434c01a812501b6070402b80c9015e46520e0c0c90429049631890cd063a433401a80db05ca015e08788970b7a2b2402b4099816a032409d4035806a03240e081250c6e02647b14125806a04940e09184826b1de41d18143039e04d20e0c1250382087c05780031e7504d61f086f50269087e092829d0383036c03c80c903ba18dc0a383b4824b02dc06d40998006156a01bc0c91ef500d606d80b701b6087c1308037013200d409280031f110496064863700063e3a04cc0c901b6026431b86331e4a4c1c7bf40998192036c7b88f210c624c1c7b7403781b6087c24081f91d1e0d14130802b0192026401b8693026a3db403c80c90c6e3d4c7a68f6b1efa08ac09240378132036c0648e8f069607040648036813300ec06d8e8f068a0d2c19d8481044e08e41ef8098844f036c003821f090207e4747834504c200ac03c80c90006089c117863720d908be8379047207e418c835907f045711c41cb42278d2604d210fc0db042f3a3c1a58548806b3a3c1a2834b04c200d20ffc0c90491055e12580c9819201e406480db02ae0b9c002805b80b63d7a0abd28703fd02ce398872f0e4602ca064c0c9040e)))) (q (q (ReplayFast.packedGroup 6 0x1a5c35c8e03089a04fa028c02f006a067c00c865f00a2104c36e8b99001e384c02b868f0059015e34b82a30232026a028c175006a006401c8005005e12dc6e584c1089a17d42b9800f1c260ce404d402f803200e40028051005e024432e402f82ea015c333802e80af3b942084055837a07aa028c26500320894007804385ce00b201cc175037e004c21c91ef07c2002c1c382651b4e089201bc015159d00d634a8a56806700541068050805b2a847fa402983c600560168015006600a403c9287043a00d40de81f5031a0dcc0ce4015807200dc00a4039802a18ec85340378c6e18ec057916f002a113c34a828c806b4a1c01c807e806700a400a844f010e3c0a014c0150c6e010c8a480432136010c3624015806e1a5402b8059005200540218034805300a400c4015806e1a5402c80790086033c02b8175006e00b407380590066005c02a83c500ea0054349852d05823be406b834b1d020204968810f00ba111c062831106261574066811880eb00dc01680570d1e121c749807701461ea202cc037005a0164007821d014a3a04021803c80b3003c02c807520f218e48274075806e1a54053808e80af016402b807500ae00b404b8037043a3a0429c40a585ce029202bc09700b2015c01b8043005a410c0ef82e703ae029603f92870301025e02b8043012e01e48214097808601e42994075814e071a02cc695006d015e021800f03c900de03a8059006e015c04ac00f00f101d60ba8075012e02541d7409780ea025c31c8214812f016403a83b100b20af203ac05900ea029404b80d3015e071a052c07900ad025e03a802d00ae05cc0a9407580ae036c02c8dc7006601d405790b70b6a023e853863921a501d68bb80330b6a0cc202bc04300ea015c84b407580860a5202cc05900e901fe9438b07093e043203ac08700ea015e057805680eb010c2a3908a80b3010c0bc8079213602bc0bc807900af44dc021c0b500ae010c0088075204e030405a80430022015c02c808b00ea409c1f681df012e045203ac057016a010c1f68059011600440ef81150c6e051c08f905d014a02b402b820e8087015c02c808b00fe01d431b80431e06015c04b8058808701d431b807f00ae010a03ac05700b202fc047807f00ae016404580330c76051c05e816b23fa1f8c05680c300ea029487640c38066107c229408f80ae0164045808f0186031c0aa915c818f18ec0a380c701f60382063c05901160852061c08f00ae016405fc08b2395023e04780bd80ae01640458f02811f18dc03f805700b202bc0478097814a14ba047c63700ae461203fc05700fe18dc862407f80b2022c02b90c90c76051c7fc90b3014a085202bc03300b2015c0b5807f0976023c85b80b50066015c02c816b00fe022c04791fd005a00443d487b3090e128c25a8405082e10941ff902b0a06496a047c0b5015e023c248808f006601640d38057017a02bc0b5807f09761e5c0ba802d002e01541e28ff11f4e02b404290e500463be48c08347021e105c3f8814300ba1bec90a408f80ae016405280ad011e0044039408f80ae0164052803302d601fc25d90ea80ff015c0ba805900fe02946e3407f82ea42ec0ba80ec80af05d402c808b016a00b4063808f0c72015c3f180bf20d6403403f8db900223edc234919f0402030c04b823b23c102fe0478057006612ec05f4057806601640d38056817f0164045808f0c7204b4125408f818e05d405a802d017e3f2482584bf011e1ea482440bf82fa031c7f7801122b2023e064803300b2069c25d87ed03260b6471b8e83011600b431e808f017e049c8a840c982ea3a0c0638059011602d4019802d0c7a428c7ed901f0022072425d80bf0fda023c85440c782ea016404580b50192428c0728e83203e00240198059011602d480f80110392107c70081a71f22021416680c700460e4412087950f261f7441a883d1d7e0a2452283f11926292c10582f90a6a162423b84af0ff903960198059011602d431c84cb205a00247ca40c980b2022c0648639048a092c04b800904023f0a064c0b5209e0024008817500b2022c0648fa522b200cc0428059034e107c150802301ca1e4c41e8a4a81c3016404590fb014a465205ec0bd00b1031608b85c5159207da05ec1f703ea08ec0fc809680b302f40ba8031017a0084019801700aa016407a84c280b300cc00b8031004202f402a80e1015e02f401680310042016425f87a91b721bbc2cb844f0066063c0ed808f018a1fb40e684bb0d26442a05ec101006203f431d81470c6e008413080f1020a1a5405e410581fa00c431b863b028e008413080f109de0532080c0fd0c7605ba07ec031224103c697c889722290386018908d0c7218ec84a8207212102d605a80310b2502d605a808b01c218e412540e1814e429c05380b500e602ac05290ae81b7004c03c40c9a2be18e48de40c5805a21a42e18576818700cc00b82c50c72070a04bcb530065021e078802c80ef05d40168033002e121c3d48077012e12d433f85f50b3a112c0904077805a119477e809680bb0ba402e4075a2f618dc8ba4037892a18ec26e4035a29218e4899402d806a00dc0628077006e00b403c80c3001e01d2016c0c5010e00d40168036818b021c01a803700b60312061d28701d20b9c1b24087806200d402c808702ea46f431891b6810f) (ReplayFast.packedGroup 6 0x24c88d807d002a022c0418fb30a4a46f204cc0792279024e00785e080fb01f48af40838012178203eccf522fe00f40c78121010e4904926833f00bf3a0444b81f9047602640c1404780be04b40998047034a44da023c001000e069489f8fa3227611c403e8109007a44cc100913f08e201dc05f879d23f2011a03ed13b0d1e023c00792aa80bf04b4018801500be45b48af8f57220a00040ec8fa522ca0fb406880bf020e020404b8039094603e44609167082e100c1c0916880bf00c4096805f00fa3d7c8bf910f230a0004003808b1f5645dc04180bf0272128c0a684811d1e09841a0807a80fb01f40498f6500223a3c1a582e28127001c00184c880fb04dc34a803100fa3da48de80011f6614fc09e407d826e00c40498f47000203f47ce807d224d03f62408e8f04c20dd403d80fd098e0d32049c6950062085c049413d83160532049c01b0fc601dc44a879d00be024c79980091e4602fc1df84a300663dcc130869d1ee9024e02f80010316053404981398102230400d87e300ee225442b879d017e0efc27d8d63094600cc8e991df082e100c1c091d8826f3db408d8131800641b2096c131025a04ce7a88079001e13c2096c03d0002000c0028079021244dc8998fa3025a4112098c015016e3d5c0018494825b080405980d480ab01e400581bf0336063c01e83d700aa369c1f092ac825701e40df819b0822199c7394115807a44ca083d15922ca413c0048fa508e200e406d915f083e000c7ab41038022413a036c14b0a6201b2037c58d00dd04061298263037103fe9208785038a0a6407640fd8ef20f9c33640fb846200f207bc1a7019d0146740889703f208ec03f8051243e0b5407b818281f3083406b80b900e903a601e837b0676342c152823b01870b5402840a3806e47ac03f921f007a001c2888f328143036c7c5405b80fe487c106847b01ae060c3508090809f00f403f843b006d01167b6801b0fc63c8c7b98d6301b609c201ec05b029e016c270805b009e002c039803d0fb2013c074804480b7003c027c079007901160078044807b0bf4347804f0142013c86e80fb00b6013c34a92af229244fc07c913b018600f495480a2809f016c17e834b00361f8c07f913b01fa013c95483f481ff451407f810905fa021c9208011208a494c96440ff802644ec02d80ff001e4aa404740fb8022041a07cc0f90022040a01ec05b227e11c47d180090079013e02d913f009e11c44008fa281f3040402d913d227e0454081805b01f902ce07c92c880b7016c0969045016644dc07d812a825b016c065412b82ea44f2059c05b05290236156807480b70234059805a825312ac05f41279f4604960049044820b0f3c082412385260052022c0450a29048688d80312279047e2e785cb0829046605b8020822f015c8fc8076822b10a489b40cda3b646b47bc80cd20ed043600785d4810745dc8c2918d00fb11c404b40478946011c02b808300ca08ec03e8fe8820b0f341d381368203032c007904481ff44fc238920081fb44ec89f80090d2a3e8c8a480c301b644f207dc6952292002400786930d1e451c8a2804b0187030c89d40d58d1e4512061c0d5227e030c0048fa28187006c42c84710a7e030c86e818b1fd1035600d84bb00063d42021c05701aa1ed402140f9a43e01fa013d20d00fd005600a802681eb00542c840f1802a120a076c01503d1039e00a85a681cb005409840e1802a082206dc0150a19035e00a835881a7005498140cf802a0a5a066c0150709032600a83a0818f005495240c5802a0c0a061c0152409030600a8d72817f005458940bd802a4ba205ac0150649029600a91fa81470054908409b802a484a04bc0151b2d024600a8708811f00546814089802a3302043c01515a5020600a889280ff005457f4077802a47d203ac0151ab101c600a864c80bb00543244059802a1c7202bc01503cd014e00a85ae809700540ba80070d323e8c084913d1ea22bfc44184412282012c8a1801515a6490472c8584809f013c89f4051802a2b52027c46f2285010e1c5826d264d00d60ba856a805f36d470e813e805b22ec6998412803700543044019805e401c00d8019005a06fc0d080051e52404400a8425159e01448ff8675105e1012014c68f09c5006e00a8019005a06fc0de802f000a099413482250086004c01a874d0cbe196c234868100363e3427a80292022365c7ff4035803200b40de8265008606fc002802f0026065c12d823b037606840298035202a013c34987e7200e005457f920d1fa212747f8900501fe3fb2027c015044a004c80a8893159e2bfc44c888b241a013c02b927d064a1b9433a85c70cb611a439a80710d4a0a9407c82af1f9a365c7e74057a0123cac8008c771fa5013e8058fd7203612748014043803200b413282690586014c271402d809e1a2c0168019009e015c02980590086089202cc18d062a08da016c01900a608a40c682c30059013e0ce801900a6015c00580350336096c12a804f04520b240c682c30d2d013e00c81b905ce0d4c46581411c0a17ac2e2804e80af09940cd4053801e0062028c015166100be00c80130032002c0174039802a4b6a017c0190072383c0ba8035000a00bc0cd819f19da12dc6e584c106ae19b4029805101124c446da4053800a372c1148225030a0a0402982eb05ea)) (q (ReplayFast.packedGroup 6 0x344c2ea4011801a0254264400d800e003c01890450062032a003c1090006048c0974003802e000c003801122ee005c0b68007829e1384001c043007a00c4006802b0042001c00b8003009e3d92001c007002e1a3c8d58003008600f4018800d00560084003801720be009c22f40078086003401e801102ea00c4011814d000e00ac34780211d0207e402780331e65008e021803d00220034018802b004202a4051400d8d1e010c01e8025001a008c0548017006200848d590eb004f494c05940238086005c0068023004e114400b90ea804f00f444b823b04be10c406192d08047005c82f400d808600940088023004e0b3c03980e900220d2c0878897001a2b240a04027807a00c401081f10d2600f404380a9016649340fc8e8103e608ec1024023889e009c021803d002200c4012802100fa1a5401180872482493401a805f029900d600d8859002e10cc230813a804700f40188021089e02a40118e8103f2001c019c0b31eed009e0218025007a00c40278020804b010c01a80250316013c01e8011016e00c40344025806a010c01e80170062013c88b4023841e00f200bc043002e008c0138025007a00c42db40258066009c012807d000200dc01f80db09a900fe08d80378262000400180a0804b00cc0128401006b0a4c3498046804b006c42c8025007a1a54018814d015a08547ef8461218900ce3478027006600f401880b7004205d403e8d5700360bfc01a80ad219e02dc0568fdf1c16381c865817500fa106420d803d0062008403f88a100361e9c01286950082057439b869321a200dc2af85610ac6119c2328881094611a4406806d00b900de39b807716da01fc442801b23fa16ec02c846907de118c35184a307f100d6013803d006202dc010817500fa00940198d570d2a43cc87b80351f2e016c02090f4806b42247f290f7010e493400d91fd00fa03a401e869501ba1d5487a87370d2614b410290f90476343c28e81f700ce49ac5934033807a00c405b80210d2a009410a4027891600f4043924d0d26225c7bc823b00d50096028803c8047010c00b803d00460094013803500fe228400d87e30f3e00c4214807d01f600dc05780cf03423e4c6b181290066105c8088fe3202500de012803d015612040fc8075011a02bc15481f9006210a403e80b11f26006c3f1879f08e2358c024808f083601ba01ac0230156000404e4027804600940138575006a01f407d807f003602ac0b180af05fe105c450921f2196000c01e808b00823e2c8398e71034200f404580410c5619d47c980372199009e01180271eda00f4012807f1142006c0ba807d01f60bfc20b8f731e46033c0d0862b1fc619d47ba8037841a11ec0384027804600242794025807a00c401080b7224200f4018802109023a3c1ba802b00fa09840b88f4700023e742388097224e01ec09a84a30611008e01e8031221e008c2408e8f06ea098401e808b0062006c0438859022600947af918d000204d47d5807b06b6463a011c023004b00f401f807d01163d7c8c291951aae4634020918f09da3eac106847b0646006c06b8075012200e43cf8349017214f41b5806f1cbd008e01f807d1fea04a42c040178086013c00b807d007a00c42cc80091f3a008c06d91208047005c03e80610079005e01e80310802107c0118119004244841308481004a128c337801708e211bc2c540178cea07e400b83ed0062063c06291290d3a1954893844703aa06ac5ba4025807a00c4011802109020464890841f192620f49068b632252088c7ce84710135008e02980370946107c01e8057004e0fc423484630b1213340d391ff0f2a47ac2038151004a008c13f81930a6a16cc06f826f1c16018c40a84711d4e046c0774057883e034a021c04304224412025c11f020a0592021c2910d2605e403c801f214e010c7d2916d05c2012c7f7806522b203247ab800300ae413c055804680cb05e403c801f214e45b4170800701923d5a025d0a70096010c041817900f2007c853916d05c203848b38fa522b2021c04080370f42493446091ff02fa065468783b700ca11148b44083a14e012c85380a7020d015e06d8d6722c9012e05381028087429c004810a803f0bf4021801f02ea44fa021c6950d1e4524025913b003e44fc8a280571f461a4c021405780fa03d404c4043807a44cc00f913f00fa012c89d801b0526020c7f49147006e47fc0438785035e487c7348e6b0402031c0e280ed00ae010c15882b3065608fc072851d147a20a2025c0d5003e44fc00681790095007e84d801f2276029c2c24043807a44cc1008e691cd60a4c03f8087018e02cc05e921f0f0a071415882b30d2a010c8a4401f803e032c093401f803e036c03e401f88e2007c8a186930102025c0448039228e23048a084a3082e100c1c0401f803e024c89d401f803e045489b81110b09007e00f9141022a021c9208df9000e3d4200fc0bb227e1a3c8a2801f00fa0454101800d00223b4c7d190450946109c96440bb8d1e03448a2401f85fa03e489f80bf228a01dc8fc8115003e08ec00d91fd0802080c349869501764524204888f01cd03e606880bf2289034617e817901a2012e34986950096451a068c115040602cc09240bf8d1e0bf2049d09b0126029c093409980023d42049c2fd00b60352041c07d0976011a03ec0930132) (q (ReplayFast.packedGroup 4 0x3ccc3c2800906163c8a000c001010e002c002800301fe0cb2006c04d000d002e00380150005001e003801f0009001e03c8179000b00140098006800b001c008800b004a01f400780050d261a3c278841f0036034c8fe801d065e0332005c007001a004401080170016003c015400b8016003c217800f0032008c014907480470064007800500760b540119071004e0b9c349802d20ee012c079902901821b9407180d91349009e82b80db02ea0a7200cc00f000a009c00c8085007600c434c84f90a1e02ac017802382ea008a017c4df0d2603cc01785fd013e241c07580f1219500c62e9868f03e1009e0ba80db1ed9002e0078005004e105c095800b007600c40ba8044806310ac10d400b800a009c20b812b00163c8c2158fba804f003c013802b8016136a013c47b0071008e8f78055023a0c1a00bc007001a000c0ce819f0476062401380168043000c0068007002200846898023001e067c11d81010baa0b0c013c2a5063e0292010c021053e0434010802323de04041618025801e138a010c021037e0092010c021000a003c0c681a1021a1a4c34784f1043610ac01380a720ea02d483b4027803a03c2010c1f9030e066c11d80208047051401181bd061a00960c681f9000647bc11d81168047003c17385d48043045c0014017801e) (ReplayFast.packedGroup 0 0x14003800b01ee00340058003000a00047bd80ab010e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34920 : (runProg 6 (evenMask 217) (s34920,get4 s34920 0) p34920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h75 h105 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u55 := (R u119 Z2787 119)
  have u57 := (R u121 Z2893 121)
  have good : Claims4 f s34920 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3525,Z7131,(R u66 (R u65 Z62 65) 66)⟩,⟨Z1101,Z5002,Z1101,Z1101⟩,⟨Z1765,Z5497,Z1765,Z1765⟩,⟨(R u112 Z2483 112),(R Z6247 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3759,Z7292,(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1232 96),Z5120,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1948,Z5653,Z1948,Z1948⟩,⟨(R u119 Z2869 119),Z6464,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z622,Z4740,Z7503,Z622⟩,⟨(R u32 Z1424 32),Z5253,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2162,Z5759,Z2162,Z2162⟩,⟨Z3101,(R (R Z6644 u41 41) u105 105),Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4913,Z7699,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1559 96),Z5383,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),Z5951,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3322,(R (R Z6894 u41 41) u105 105),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3596,(R Z7177 u75 75),(R (R Z162 u2 2) u3 3)⟩,⟨Z1130,Z5024,Z1130,Z1130⟩,⟨Z1824,Z5567,Z1824,Z1824⟩,⟨Z2672,Z6315,Z2672,Z2672⟩⟩,⟨⟨Z403,Z3810,(R Z7333 u75 75),Z403⟩,⟨(R u121 Z1287 121),Z5145,(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨Z1976,Z5678,Z1976,Z1976⟩,⟨Z2965,Z6509,Z2965,Z2965⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4765,(R (R Z7539 u41 41) u105 105),(R (R Z670 u69 69) u73 73)⟩,⟨Z1475,Z5293,Z1475,Z1475⟩,⟨(R Z2211 u41 41),Z5797,(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨(R Z3131 u57 57),Z6723,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z989,Z4932,(R (R Z7741 u41 41) u105 105),Z989⟩,⟨(R u96 Z1601 96),Z5415,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),Z6044,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3380,Z6956,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z263,Z3645,Z7216,Z263⟩,⟨Z1154,Z5050,Z1154,Z1154⟩,⟨Z1863,Z5602,Z1863,Z1863⟩,⟨Z2748,Z6364,Z2748,Z2748⟩⟩,⟨⟨Z478,Z3855,(R Z7368 u75 75),Z478⟩,⟨Z1336,Z5177,Z1336,Z1336⟩,⟨(R u119 Z2020 119),Z5706,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3009,Z6560,Z3009,Z3009⟩⟩,⟨⟨Z724,Z4803,(R (R Z7612 u41 41) u105 105),Z724⟩,⟨Z1500,Z5323,Z1500,Z1500⟩,⟨(R u48 Z2255 48),Z5838,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3181,Z6792,Z3181,Z3181⟩⟩,⟨⟨Z1021,Z4958,Z7796,Z1021⟩,⟨(R u32 Z1636 32),Z5442,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2429 112),Z6080,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3439,(R (R Z7020 u41 41) u105 105),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z308,Z3677,Z7255,Z308⟩,⟨(R u119 Z1190 119),Z5081,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5625,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2786 u114 114),Z6404,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u9 Z524 9),Z3877,(R (R Z7427 u41 41) u105 105),(R u9 Z524 9)⟩,⟨Z1380,Z5209,Z1380,Z1380⟩,⟨(R u112 Z2058 112),Z5736,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3050 u115 115),(R (R Z6601 u41 41) u105 105),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z773 u75 75),Z4875,Z7654,(R Z773 u75 75)⟩,⟨(R u32 Z1521 32),Z5359,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2305,Z5863,Z2305,Z2305⟩,⟨(R Z3233 u55 55),Z6836,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z1046,Z4981,Z1046,Z1046⟩,⟨(R u96 Z1653 96),Z5467,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2465 48),Z6189,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3495,(R Z7062 u75 75),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3533,Z7139,(R u66 (R u65 Z66 65) 66)⟩,⟨Z1107,Z5007,Z1107,Z1107⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5503,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R Z6266 u41 41) u75 75) u105 105),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z357,Z3763,(R (R (R Z7300 u41 41) u75 75) u105 105),Z357⟩,⟨(R u96 Z1241 96),Z5126,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1957,Z5658,Z1957,Z1957⟩,⟨Z2892,Z6476,Z2892,Z2892⟩⟩,⟨⟨(R u9 Z630 9),Z4745,Z7511,(R u9 Z630 9)⟩,⟨(R u32 Z1431 32),Z5261,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2183 u105 105),Z5773,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3107,Z6656,Z3107,Z3107⟩⟩,⟨⟨(R u66 Z923 66),Z4917,Z7709,(R u66 Z923 66)⟩,⟨(R u32 Z1573 32),Z5389,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2359 48),Z5964,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3333,Z6909,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3616,(R (R (R Z7181 u41 41) u75 75) u105 105),(R u66 Z179 66)⟩,⟨Z1139,Z5030,Z1139,Z1139⟩,⟨Z1831,Z5579,Z1831,Z1831⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6322 u41 41) u105 105),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3823,(R Z7337 u75 75),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1312,Z5151,Z1312,Z1312⟩,⟨Z1988,Z5687,Z1988,Z1988⟩,⟨(R (R Z2971 u50 50) u57 57),Z6525,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z692,Z4771,(R (R Z7547 u41 41) u105 105),Z692⟩,⟨Z1480,Z5303,Z1480,Z1480⟩,⟨(R (R Z2237 u75 75) u105 105),Z5805,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨(R u121 Z3137 121),(R (R Z6741 u41 41) u105 105),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z993,Z4936,(R (R Z7749 u41 41) u105 105),Z993⟩,⟨(R u96 Z1605 96),Z5423,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2401,Z6056,Z2401,Z2401⟩,⟨Z3393,Z6984,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3653,Z7228,(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1170 u55 55),Z5058,(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨Z1868,Z5608,Z1868,Z1868⟩,⟨(R Z2755 u50 50),(R (R Z6373 u41 41) u105 105),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z501,Z3860,(R Z7376 u75 75),Z501⟩,⟨Z1351,Z5183,Z1351,Z1351⟩,⟨Z2025,Z5712,Z2025,Z2025⟩,⟨(R (R Z3023 u51 51) u57 57),Z6568,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z738,Z4809,(R (R Z7617 u41 41) u105 105),Z738⟩,⟨Z1507,Z5342,Z1507,Z1507⟩,⟨(R u112 Z2269 112),Z5846,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3193,Z6801,Z3193,Z3193⟩⟩,⟨⟨Z1025,Z4963,(R (R Z7801 u41 41) u105 105),Z1025⟩,⟨(R u32 Z1640 32),Z5448,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2433 112),Z6098,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3455,Z7041,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3708,Z7263,(R (R Z321 u3 3) u5 5)⟩,⟨Z1195,Z5090,Z1195,Z1195⟩,⟨Z1924,Z5632,Z1924,Z1924⟩,⟨(R u119 Z2833 119),(R (R Z6421 u41 41) u105 105),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z565,Z3881,Z7443,Z565⟩,⟨Z1395,Z5220,Z1395,Z1395⟩,⟨(R u112 Z2067 112),Z5742,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3075,Z6609,Z3075,Z3075⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4892,(R (R Z7668 u41 41) u105 105),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1531 32),Z5367,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2319,Z5867,Z2319,Z2319⟩,⟨Z3260,(R (R Z6849 u41 41) u105 105),Z3260,Z3260⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4986,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u96 Z1657 96),Z5471,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2471 48),(R (R Z6205 u41 41) u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3501,(R (R Z7100 u41 41) u105 105),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3568,(R (R Z7152 u41 41) u105 105),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1119,Z5014,Z1119,Z1119⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5508,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2647,(R Z6276 u75 75),Z2647,Z2647⟩⟩,⟨⟨Z377,Z3769,(R Z7312 u75 75),Z377⟩,⟨(R u96 Z1247 96),Z5131,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1967,Z5667,Z1967,Z1967⟩,⟨(R u121 (R u113 Z2930 113) 121),Z6496,(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩⟩,⟨⟨Z647,Z4749,Z7517,Z647⟩,⟨(R u96 Z1445 96),Z5266,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2187 u105 105),Z5779,(R Z2187 u105 105),(R Z2187 u105 105)⟩,⟨Z3114,Z6680,Z3114,Z3114⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4921,(R (R Z7715 u41 41) u105 105),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1577 32),Z5403,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),Z5996,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3341,(R Z6920 u75 75),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3620,Z7189,(R u66 Z183 66)⟩,⟨Z1143,Z5037,Z1143,Z1143⟩,⟨Z1843,Z5589,Z1843,Z1843⟩,⟨(R u49 Z2686 49),Z6340,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3830,(R Z7348 u75 75),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1322,Z5159,Z1322,Z1322⟩,⟨(R Z1998 u55 55),Z5695,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u121 Z2982 121),Z6536,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z697,Z4777,Z7560,Z697⟩,⟨Z1484,Z5308,Z1484,Z1484⟩,⟨(R (R Z2241 u75 75) u105 105),Z5814,(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨(R u121 Z3144 121),Z6753,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z1003,Z4943,(R (R Z7769 u41 41) u105 105),Z1003⟩,⟨Z1624,Z5434,Z1624,Z1624⟩,⟨(R u48 Z2405 48),Z6061,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3399,(R (R Z6994 u41 41) u105 105),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z287,Z3660,Z7237,Z287⟩,⟨(R u119 Z1178 119),Z5066,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1873,Z5614,Z1873,Z1873⟩,⟨Z2774,Z6381,Z2774,Z2774⟩⟩,⟨⟨(R u66 Z505 66),Z3864,(R (R (R Z7381 u41 41) u75 75) u105 105),(R u66 Z505 66)⟩,⟨Z1356,Z5188,Z1356,Z1356⟩,⟨(R u48 Z2038 48),Z5719,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z3029 121),(R (R Z6576 u41 41) u105 105),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z743,Z4831,Z7637,Z743⟩,⟨Z1512,Z5347,Z1512,Z1512⟩,⟨(R u112 Z2279 112),Z5855,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3204,(R (R Z6811 u41 41) u105 105),Z3204,Z3204⟩⟩,⟨⟨Z1036,Z4969,(R (R Z7821 u41 41) u105 105),Z1036⟩,⟨(R u96 Z1645 96),Z5455,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),(R (R Z6144 u41 41) u105 105),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3462,(R (R Z7046 u41 41) u105 105),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z334,Z3719,(R (R Z7272 u41 41) u105 105),Z334⟩,⟨(R u32 Z1210 32),Z5096,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1931,Z5638,Z1931,Z1931⟩,⟨(R u119 (R Z2838 u115 115) 119),Z6432,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z591,Z3885,(R (R Z7461 u41 41) u105 105),Z591⟩,⟨Z1408,Z5236,Z1408,Z1408⟩,⟨(R u112 Z2074 112),Z5746,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3081,Z6624,Z3081,Z3081⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4905,Z7676,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1535 32),Z5371,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2341,Z5871,Z2341,Z2341⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6862,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z4992,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5480,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2475 112),Z6209,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3509,Z7118,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3579,(R (R Z7157 u41 41) u105 105),Z158⟩,⟨Z1126,Z5020,Z1126,Z1126⟩,⟨Z1819,Z5535,Z1819,Z1819⟩,⟨(R (R Z2651 u50 50) u51 51),Z6296,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z385,Z3793,(R Z7324 u75 75),Z385⟩,⟨(R u9 Z1260 9),Z5140,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z1972,Z5671,Z1972,Z1972⟩,⟨Z2946,(R (R Z6505 u41 41) u105 105),Z2946,Z2946⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4757,Z7531,(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1456 96),Z5278,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2206,Z5785,Z2206,Z2206⟩,⟨Z3121,Z6701,Z3121,Z3121⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4927,Z7720,(R (R Z984 u81 81) u115 115)⟩,⟨(R u32 Z1581 32),Z5410,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),Z6012,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3359,Z6946,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z187,Z3639,Z7197,Z187⟩,⟨Z1147,Z5045,Z1147,Z1147⟩,⟨Z1850,Z5596,Z1850,Z1850⟩,⟨(R u49 Z2699 49),Z6357,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u9 Z469 9),Z3847,(R Z7361 u75 75),(R u9 Z469 9)⟩,⟨Z1329,Z5167,Z1329,Z1329⟩,⟨(R u119 Z2015 119),Z5700,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z2998 u114 114),(R (R Z6544 u41 41) u105 105),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z719,Z4784,Z7583,Z719⟩,⟨Z1490,Z5315,Z1490,Z1490⟩,⟨(R u48 Z2248 48),Z5822,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3164,(R Z6770 u75 75),Z3164,Z3164⟩⟩,⟨⟨Z1015,Z4953,(R (R Z7779 u41 41) u105 105),Z1015⟩,⟨(R u32 Z1631 32),Z5438,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2409 48),(R (R Z6074 u41 41) u105 105),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3433,(R (R Z7009 u41 41) u105 105),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3668,Z7242,(R u66 Z292 66)⟩,⟨Z1186,Z5073,Z1186,Z1186⟩,⟨(R (R Z1896 u5 5) u33 33),Z5619,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R Z2781 u114 114) u117 117),Z6396,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R u9 Z516 9),Z3873,(R (R Z7404 u41 41) u105 105),(R u9 Z516 9)⟩,⟨Z1374,Z5196,Z1374,Z1374⟩,⟨(R u48 Z2045 48),Z5725,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 Z3037 121),Z6592,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z764,Z4848,(R (R Z7645 u41 41) u105 105),Z764⟩,⟨Z1517,Z5353,Z1517,Z1517⟩,⟨(R u112 Z2286 112),Z5859,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3208,Z6829,Z3208,Z3208⟩⟩,⟨⟨Z1040,Z4974,(R (R Z7826 u41 41) u105 105),Z1040⟩,⟨(R u96 Z1649 96),Z5462,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2459 48),Z6165,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3467,(R Z7053 u75 75),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3739,(R (R Z7277 u41 41) u105 105),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1218 32),Z5115,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1940,Z5645,Z1940,Z1940⟩,⟨(R Z2864 u55 55),Z6448,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z617,Z4735,(R (R Z7472 u41 41) u105 105),Z617⟩,⟨(R u32 Z1414 32),Z5242,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2156,Z5751,Z2156,Z2156⟩,⟨Z3093,(R (R Z6632 u41 41) u105 105),Z3093,Z3093⟩⟩,⟨⟨Z883,Z4909,Z7691,Z883⟩,⟨(R u96 Z1549 96),Z5376,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2345,Z5914,Z2345,Z2345⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6867 u41 41) u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1095,Z4996,Z1095,Z1095⟩,⟨(R u66 Z1751 66),Z5489,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u112 Z2479 112),Z6228,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3517,Z7125,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3528,Z7135,(R u66 (R u65 Z63 65) 66)⟩,⟨Z1102,Z5003,Z1102,Z1102⟩,⟨Z1770,Z5498,Z1770,Z1770⟩,⟨(R u112 Z2484 112),(R Z6248 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z353,Z3760,(R Z7294 u75 75),Z353⟩,⟨(R u96 Z1235 96),Z5121,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1950,Z5654,Z1950,Z1950⟩,⟨(R u119 Z2870 119),(R (R Z6465 u41 41) u105 105),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R u9 Z624 9),Z4742,Z7504,(R u9 Z624 9)⟩,⟨(R u32 Z1425 32),Z5256,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2176,Z5760,Z2176,Z2176⟩,⟨Z3103,(R (R Z6648 u41 41) u105 105),Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4914,Z7704,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1560 96),Z5384,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),Z5955,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3326,Z6903,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3613,(R Z7178 u75 75),(R (R Z164 u2 2) u3 3)⟩,⟨Z1131,Z5027,Z1131,Z1131⟩,⟨Z1825,Z5570,Z1825,Z1825⟩,⟨Z2673,Z6316,Z2673,Z2673⟩⟩,⟨⟨Z404,Z3813,(R Z7334 u75 75),Z404⟩,⟨(R u121 Z1293 121),Z5146,(R u121 Z1293 121),(R u121 Z1293 121)⟩,⟨Z1977,Z5679,Z1977,Z1977⟩,⟨(R (R Z2967 u50 50) u57 57),Z6512,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z671,Z4768,Z7541,Z671⟩,⟨Z1476,Z5296,Z1476,Z1476⟩,⟨(R Z2212 u41 41),Z5800,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨(R u121 Z3132 121),(R (R Z6724 u41 41) u105 105),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z990,Z4933,Z7745,Z990⟩,⟨(R u96 Z1602 96),Z5416,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),Z6045,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3384,(R (R Z6964 u41 41) u105 105),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z267,Z3647,Z7219,Z267⟩,⟨Z1159,Z5053,Z1159,Z1159⟩,⟨Z1865,Z5603,Z1865,Z1865⟩,⟨Z2749,Z6365,Z2749,Z2749⟩⟩,⟨⟨Z497,Z3857,(R Z7369 u75 75),Z497⟩,⟨Z1338,Z5178,Z1338,Z1338⟩,⟨Z2021,Z5707,Z2021,Z2021⟩,⟨Z3018,Z6561,Z3018,Z3018⟩⟩,⟨⟨Z735,Z4806,(R (R Z7613 u41 41) u105 105),Z735⟩,⟨Z1501,Z5326,Z1501,Z1501⟩,⟨(R u48 Z2259 48),Z5841,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3182,Z6795,Z3182,Z3182⟩⟩,⟨⟨Z1022,Z4959,(R (R Z7797 u41 41) u105 105),Z1022⟩,⟨(R u32 Z1637 32),Z5444,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2430 112),Z6081,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3451,(R (R Z7021 u41 41) u105 105),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z309,Z3679,Z7256,Z309⟩,⟨Z1191,Z5082,Z1191,Z1191⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5626,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u119 Z2821 119),Z6408,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u9 Z525 9),Z3878,Z7433,(R u9 Z525 9)⟩,⟨Z1383,Z5211,Z1383,Z1383⟩,⟨(R u112 Z2061 112),Z5737,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3052,(R (R Z6603 u41 41) u105 105),Z3052,Z3052⟩⟩,⟨⟨Z774,Z4876,Z7659,Z774⟩,⟨(R u32 Z1522 32),Z5360,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2311,Z5864,Z2311,Z2311⟩,⟨Z3234,Z6838,Z3234,Z3234⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4982,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u96 Z1654 96),Z5468,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2466 48),Z6191,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3496,Z7071,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3536,Z7143,(R u66 (R u65 Z67 65) 66)⟩,⟨Z1112,Z5010,Z1112,Z1112⟩,⟨Z1796,Z5505,Z1796,Z1796⟩,⟨Z2628,(R (R (R Z6267 u41 41) u75 75) u105 105),Z2628,Z2628⟩⟩,⟨⟨Z365,Z3764,(R Z7307 u75 75),Z365⟩,⟨(R u96 Z1242 96),Z5127,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1958,Z5663,Z1958,Z1958⟩,⟨(R u121 (R u113 Z2921 113) 121),Z6484,(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩⟩,⟨⟨(R u9 Z631 9),Z4746,Z7512,(R u9 Z631 9)⟩,⟨(R u32 Z1432 32),Z5263,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2184 u105 105),Z5776,(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨Z3108,Z6664,Z3108,Z3108⟩⟩,⟨⟨(R u66 Z926 66),Z4918,Z7711,(R u66 Z926 66)⟩,⟨(R u32 Z1574 32),Z5397,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),Z5980,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3335,(R (R Z6910 u41 41) u105 105),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3617,(R Z7182 u75 75),(R u66 Z180 66)⟩,⟨Z1140,Z5034,Z1140,Z1140⟩,⟨Z1834,Z5586,Z1834,Z1834⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z6324 u41 41) u105 105),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z3827,(R Z7342 u75 75),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1315,Z5155,Z1315,Z1315⟩,⟨Z1990,Z5691,Z1990,Z1990⟩,⟨(R u121 Z2973 121),Z6528,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z693,Z4773,(R (R Z7549 u41 41) u105 105),Z693⟩,⟨Z1481,Z5304,Z1481,Z1481⟩,⟨(R (R Z2238 u75 75) u105 105),Z5809,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨(R u121 Z3138 121),Z6742,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z999,Z4937,(R (R Z7751 u41 41) u105 105),Z999⟩,⟨(R u96 Z1606 96),Z5431,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),Z6057,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3394,(R (R Z6985 u41 41) u105 105),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3654,Z7229,(R u66 Z284 66)⟩,⟨(R Z1173 u55 55),Z5060,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1869,Z5610,Z1869,Z1869⟩,⟨(R Z2756 u50 50),(R (R Z6376 u41 41) u105 105),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R u66 Z502 66),Z3861,(R (R (R Z7377 u41 41) u75 75) u105 105),(R u66 Z502 66)⟩,⟨Z1353,Z5184,Z1353,Z1353⟩,⟨Z2030,Z5715,Z2030,Z2030⟩,⟨(R (R Z3025 u51 51) u57 57),Z6569,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z739,Z4810,Z7626,Z739⟩,⟨Z1509,Z5343,Z1509,Z1509⟩,⟨(R u112 Z2273 112),Z5849,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3194,Z6803,Z3194,Z3194⟩⟩,⟨⟨Z1030,Z4964,(R (R Z7802 u41 41) u105 105),Z1030⟩,⟨(R u32 Z1642 32),Z5449,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),Z6100,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3456,Z7042,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3710,Z7264,(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1203 32),Z5092,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1927,Z5633,Z1927,Z1927⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R (R Z6423 u41 41) u105 105),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z567,Z3882,(R (R Z7446 u41 41) u105 105),Z567⟩,⟨Z1397,Z5230,Z1397,Z1397⟩,⟨(R u112 Z2070 112),Z5743,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3077,Z6612,Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4900,(R (R Z7670 u41 41) u105 105),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1532 32),Z5368,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2330,Z5868,Z2330,Z2330⟩,⟨Z3264,Z6855,Z3264,Z3264⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4989,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u96 Z1658 96),Z5472,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2472 112),(R (R Z6206 u41 41) u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3503,Z7107,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3569,(R (R Z7153 u41 41) u105 105),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1121,Z5015,Z1121,Z1121⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5515,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2648,(R Z6284 u75 75),Z2648,Z2648⟩⟩,⟨⟨Z378,Z3771,(R (R (R Z7313 u41 41) u75 75) u105 105),Z378⟩,⟨Z1254,Z5136,Z1254,Z1254⟩,⟨Z1969,Z5668,Z1969,Z1969⟩,⟨(R u121 (R u113 Z2934 113) 121),Z6500,(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩⟩,⟨⟨Z648,Z4750,Z7519,Z648⟩,⟨(R u96 Z1446 96),Z5267,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2188,Z5780,Z2188,Z2188⟩,⟨Z3115,Z6684,Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4922,(R (R Z7716 u41 41) u105 105),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1578 32),Z5407,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),Z6000,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3351,(R (R (R Z6925 u41 41) u75 75) u105 105),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z184,Z3632,Z7192,Z184⟩,⟨Z1144,Z5040,Z1144,Z1144⟩,⟨Z1844,Z5590,Z1844,Z1844⟩,⟨(R u49 Z2687 49),Z6348,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R u9 Z429 9) u41 41),Z3831,(R Z7352 u75 75),(R (R u9 Z429 9) u41 41)⟩,⟨Z1325,Z5160,Z1325,Z1325⟩,⟨(R Z2002 u55 55),Z5696,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2984,Z6540,Z2984,Z2984⟩⟩,⟨⟨Z702,Z4779,(R (R Z7571 u41 41) u105 105),Z702⟩,⟨Z1485,Z5309,Z1485,Z1485⟩,⟨Z2242,Z5815,Z2242,Z2242⟩,⟨(R Z3155 u117 117),(R (R Z6757 u41 41) u105 105),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z1005,Z4945,Z7775,Z1005⟩,⟨(R u32 Z1628 32),Z5435,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),Z6063,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3401,(R (R Z7002 u41 41) u105 105),Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z288,Z3661,Z7238,Z288⟩,⟨Z1180,Z5068,Z1180,Z1180⟩,⟨Z1874,Z5615,Z1874,Z1874⟩,⟨Z2775,Z6384,Z2775,Z2775⟩⟩,⟨⟨(R Z508 u73 73),Z3866,(R (R (R Z7382 u41 41) u75 75) u105 105),(R Z508 u73 73)⟩,⟨Z1359,Z5189,Z1359,Z1359⟩,⟨(R u48 Z2039 48),Z5720,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3031,Z6580,Z3031,Z3031⟩⟩,⟨⟨Z747,Z4833,Z7642,Z747⟩,⟨Z1514,Z5349,Z1514,Z1514⟩,⟨(R u112 Z2280 112),Z5856,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3205,Z6817,Z3205,Z3205⟩⟩,⟨⟨Z1037,Z4970,(R (R Z7822 u41 41) u105 105),Z1037⟩,⟨(R u96 Z1646 96),Z5458,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2456 48),Z6148,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3463,Z7047,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z335,Z3721,(R (R Z7273 u41 41) u105 105),Z335⟩,⟨(R u32 Z1212 32),Z5101,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1932,Z5641,Z1932,Z1932⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z6440,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z612 u75 75),Z3886,(R (R Z7468 u41 41) u105 105),(R Z612 u75 75)⟩,⟨(R Z1409 u75 75),Z5238,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u112 Z2076 112),Z5748,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3086,Z6625,Z3086,Z3086⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4906,Z7688,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1546 96),Z5372,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2342 u105 105),Z5872,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6863 u41 41) u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z4993,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5481,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),Z6212,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3510,Z7120,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3589,Z7161,Z159⟩,⟨Z1127,Z5021,Z1127,Z1127⟩,⟨Z1820,Z5537,Z1820,Z1820⟩,⟨(R (R Z2652 u50 50) u51 51),Z6304,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z391,Z3794,(R (R (R Z7325 u41 41) u75 75) u105 105),Z391⟩,⟨(R u9 Z1266 9),Z5141,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z1973,Z5672,Z1973,Z1973⟩,⟨Z2958,(R (R Z6506 u41 41) u105 105),Z2958,Z2958⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4758,(R (R Z7532 u41 41) u105 105),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1457 96),Z5280,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2208,Z5787,Z2208,Z2208⟩,⟨Z3125,Z6705,Z3125,Z3125⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4928,Z7731,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1582 32),Z5411,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),Z6020,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3372,Z6948,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z247,Z3641,Z7204,Z247⟩,⟨Z1148,Z5046,Z1148,Z1148⟩,⟨Z1854,Z5597,Z1854,Z1854⟩,⟨(R u49 Z2700 49),Z6359,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z471,Z3848,(R (R (R Z7363 u41 41) u75 75) u105 105),Z471⟩,⟨Z1330,Z5172,Z1330,Z1330⟩,⟨Z2016,Z5701,Z2016,Z2016⟩,⟨Z2999,Z6548,Z2999,Z2999⟩⟩,⟨⟨Z720,Z4792,(R (R Z7590 u41 41) u105 105),Z720⟩,⟨Z1497,Z5318,Z1497,Z1497⟩,⟨(R u48 Z2249 48),Z5826,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3165,(R Z6771 u75 75),Z3165,Z3165⟩⟩,⟨⟨Z1016,Z4954,(R (R Z7780 u41 41) u105 105),Z1016⟩,⟨(R u32 Z1632 32),Z5439,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2410 48),(R (R Z6075 u41 41) u105 105),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3434,(R (R Z7016 u41 41) u105 105),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z293,Z3670,Z7246,Z293⟩,⟨(R u119 Z1187 119),Z5075,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5620,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2782 u114 114) u117 117),Z6397,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z518,Z3874,Z7412,Z518⟩,⟨Z1375,Z5202,Z1375,Z1375⟩,⟨(R u48 Z2047 48),Z5727,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z3038 121),Z6596,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z765,Z4854,Z7651,Z765⟩,⟨Z1518,Z5354,Z1518,Z1518⟩,⟨(R u112 Z2287 112),Z5860,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3210,Z6830,Z3210,Z3210⟩⟩,⟨⟨Z1041,Z4977,(R (R Z7830 u41 41) u105 105),Z1041⟩,⟨(R u96 Z1650 96),Z5463,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2461 48),Z6175,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3488,(R Z7056 u75 75),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3741,Z7280,(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1219 32),Z5116,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1943,Z5646,Z1943,Z1943⟩,⟨(R Z2865 u55 55),Z6452,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z618,Z4736,(R (R Z7473 u41 41) u105 105),Z618⟩,⟨(R u32 Z1418 32),Z5249,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2157 u41 41),Z5752,(R Z2157 u41 41),(R Z2157 u41 41)⟩,⟨Z3098,(R (R Z6633 u41 41) u105 105),Z3098,Z3098⟩⟩,⟨⟨Z894,Z4910,Z7696,Z894⟩,⟨(R u96 Z1556 96),Z5377,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2346 u105 105),Z5922,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6868 u41 41) u105 105),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1096,Z4997,Z1096,Z1096⟩,⟨(R u66 Z1753 66),Z5492,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u112 Z2480 112),(R Z6237 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3519,Z7126,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3530,Z7136,(R u66 (R u65 Z64 65) 66)⟩,⟨Z1104,Z5005,Z1104,Z1104⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5499,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),(R Z6260 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z354,Z3761,(R Z7295 u75 75),Z354⟩,⟨(R u96 Z1236 96),Z5122,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1953,Z5656,Z1953,Z1953⟩,⟨(R u119 Z2872 119),(R (R Z6468 u41 41) u105 105),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u9 Z625 9),Z4743,(R (R Z7505 u41 41) u105 105),(R u9 Z625 9)⟩,⟨(R u32 Z1426 32),Z5257,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2179,Z5768,Z2179,Z2179⟩,⟨Z3104,(R (R Z6649 u41 41) u105 105),Z3104,Z3104⟩⟩,⟨⟨Z920,Z4915,(R (R Z7705 u41 41) u105 105),Z920⟩,⟨(R u96 Z1561 96),Z5385,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),Z5956,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3328,Z6906,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3614,(R Z7179 u75 75),(R (R Z165 u2 2) u3 3)⟩,⟨Z1134,Z5028,Z1134,Z1134⟩,⟨Z1828,Z5571,Z1828,Z1828⟩,⟨Z2674,Z6319,Z2674,Z2674⟩⟩,⟨⟨Z405,Z3816,(R Z7335 u75 75),Z405⟩,⟨(R (R Z1301 u73 73) u81 81),Z5147,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z1978,Z5680,Z1978,Z1978⟩,⟨(R (R Z2968 u50 50) u57 57),Z6516,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z676,Z4769,Z7545,Z676⟩,⟨Z1477,Z5298,Z1477,Z1477⟩,⟨Z2214,Z5801,Z2214,Z2214⟩,⟨Z3134,Z6730,Z3134,Z3134⟩⟩,⟨⟨Z991,Z4934,Z7747,Z991⟩,⟨(R u96 Z1603 96),Z5417,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),Z6046,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3385,(R (R Z6975 u41 41) u105 105),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3649,(R (R Z7220 u41 41) u105 105),(R (R Z269 u2 2) u5 5)⟩,⟨Z1160,Z5055,Z1160,Z1160⟩,⟨Z1866,Z5606,Z1866,Z1866⟩,⟨Z2750,Z6368,Z2750,Z2750⟩⟩,⟨⟨Z498,Z3858,(R (R (R Z7370 u41 41) u75 75) u105 105),Z498⟩,⟨Z1339,Z5181,Z1339,Z1339⟩,⟨(R u119 Z2022 119),Z5710,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6564,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z736,Z4807,(R (R Z7615 u41 41) u105 105),Z736⟩,⟨Z1503,Z5331,Z1503,Z1503⟩,⟨(R u48 Z2260 48),Z5842,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3184,Z6798,Z3184,Z3184⟩⟩,⟨⟨Z1023,Z4960,(R (R Z7798 u41 41) u105 105),Z1023⟩,⟨(R u32 Z1638 32),Z5445,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2431 112),Z6084,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3452,(R Z7037 u75 75),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z310,Z3680,(R (R Z7258 u41 41) u105 105),Z310⟩,⟨(R u119 Z1192 119),Z5087,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5630,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u119 Z2822 119),Z6412,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u9 Z528 9),Z3879,Z7434,(R u9 Z528 9)⟩,⟨Z1385,Z5214,Z1385,Z1385⟩,⟨(R u112 Z2064 112),Z5738,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3054,(R (R Z6604 u41 41) u105 105),Z3054,Z3054⟩⟩,⟨⟨(R Z775 u75 75),Z4883,(R (R Z7660 u41 41) u105 105),(R Z775 u75 75)⟩,⟨(R u32 Z1523 32),Z5362,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2315,Z5865,Z2315,Z2315⟩,⟨(R Z3235 u55 55),(R (R Z6841 u41 41) u105 105),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z1064 u17 17),Z4984,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R u96 Z1655 96),Z5469,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2467 48),Z6192,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3498,(R (R Z7075 u41 41) u105 105),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3564,Z7144,(R u66 (R u65 Z68 65) 66)⟩,⟨Z1114,Z5011,Z1114,Z1114⟩,⟨(R (R Z1812 u97 97) u115 115),Z5506,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2645,(R (R (R Z6268 u41 41) u75 75) u105 105),Z2645,Z2645⟩⟩,⟨⟨Z366,Z3765,(R Z7308 u75 75),Z366⟩,⟨(R u96 Z1244 96),Z5128,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1959,Z5665,Z1959,Z1959⟩,⟨(R u121 (R u113 Z2924 113) 121),Z6490,(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩⟩,⟨⟨Z634,Z4747,Z7514,Z634⟩,⟨(R u96 Z1440 96),Z5264,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2185 u105 105),Z5777,(R Z2185 u105 105),(R Z2185 u105 105)⟩,⟨Z3109,Z6672,Z3109,Z3109⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4919,(R (R Z7712 u41 41) u105 105),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1575 32),Z5398,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),Z5988,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3337,Z6914,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3618,(R Z7187 u75 75),(R u66 Z181 66)⟩,⟨Z1141,Z5035,Z1141,Z1141⟩,⟨Z1839,Z5587,Z1839,Z1839⟩,⟨(R (R Z2678 u114 114) u115 115),Z6328,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z3828,(R Z7345 u75 75),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1316,Z5156,Z1316,Z1316⟩,⟨Z1992,Z5692,Z1992,Z1992⟩,⟨(R u121 Z2975 121),Z6530,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z694,Z4774,(R (R Z7550 u41 41) u105 105),Z694⟩,⟨Z1482,Z5305,Z1482,Z1482⟩,⟨(R (R Z2239 u75 75) u105 105),Z5812,(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3141,Z6750,Z3141,Z3141⟩⟩,⟨⟨Z1001,Z4939,(R (R Z7752 u41 41) u105 105),Z1001⟩,⟨(R u96 Z1607 96),Z5432,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),Z6059,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3395,Z6986,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3656,Z7230,(R u66 Z285 66)⟩,⟨Z1175,Z5062,Z1175,Z1175⟩,⟨Z1870,Z5611,Z1870,Z1870⟩,⟨(R Z2757 u50 50),Z6377,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R u66 Z503 66),Z3862,(R (R (R Z7378 u41 41) u75 75) u105 105),(R u66 Z503 66)⟩,⟨Z1354,Z5185,Z1354,Z1354⟩,⟨(R u48 Z2032 48),Z5716,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z3026 121),Z6572,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z740,Z4811,Z7635,Z740⟩,⟨Z1510,Z5345,Z1510,Z1510⟩,⟨(R u112 Z2274 112),Z5852,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3202,Z6805,Z3202,Z3202⟩⟩,⟨⟨Z1031,Z4965,(R (R Z7818 u41 41) u105 105),Z1031⟩,⟨(R u96 Z1643 96),Z5453,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),Z6104,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3458,Z7043,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3715,(R (R Z7265 u41 41) u105 105),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1206 32),Z5093,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1929,Z5636,Z1929,Z1929⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R (R Z6424 u41 41) u105 105),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z588,Z3883,Z7452,Z588⟩,⟨Z1404,Z5233,Z1404,Z1404⟩,⟨(R u112 Z2071 112),Z5744,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3078,Z6617,Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4903,(R (R Z7671 u41 41) u105 105),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1533 32),Z5369,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2336,Z5869,Z2336,Z2336⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6856 u41 41) u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1070,Z4990,Z1070,Z1070⟩,⟨Z1712,Z5475,Z1712,Z1712⟩,⟨(R u112 Z2473 112),(R (R Z6207 u41 41) u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3505,Z7108,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3572,(R (R Z7155 u41 41) u105 105),(R u66 Z87 66)⟩,⟨Z1122,Z5016,Z1122,Z1122⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5516,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6288 u75 75),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z379,Z3773,(R Z7319 u75 75),Z379⟩,⟨Z1255,Z5137,Z1255,Z1255⟩,⟨Z1970,Z5669,Z1970,Z1970⟩,⟨(R u121 (R u113 Z2937 113) 121),Z6501,(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩⟩,⟨⟨Z654,Z4751,Z7521,Z654⟩,⟨(R u96 Z1450 96),Z5270,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,Z5782,Z2189,Z2189⟩,⟨Z3119,Z6685,Z3119,Z3119⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4924,(R (R Z7717 u41 41) u105 105),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1579 32),Z5408,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),(R (R Z6004 u41 41) u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3352,(R Z6931 u75 75),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z185,Z3633,Z7194,Z185⟩,⟨Z1145,Z5041,Z1145,Z1145⟩,⟨Z1847,Z5591,Z1847,Z1847⟩,⟨(R u49 Z2688 49),Z6352,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z459,Z3832,(R Z7353 u75 75),Z459⟩,⟨Z1327,Z5163,Z1327,Z1327⟩,⟨(R u119 Z2006 119),Z5697,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2985,(R (R Z6541 u41 41) u105 105),Z2985,Z2985⟩⟩,⟨⟨Z703,Z4780,Z7580,Z703⟩,⟨Z1486,Z5312,Z1486,Z1486⟩,⟨(R u48 Z2243 48),Z5816,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3158,Z6761,Z3158,Z3158⟩⟩,⟨⟨Z1010,Z4946,(R (R Z7776 u41 41) u105 105),Z1010⟩,⟨(R u32 Z1629 32),Z5436,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),Z6064,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3405,Z7007,Z3405,Z3405⟩⟩⟩,⟨⟨⟨Z289,Z3663,Z7240,Z289⟩,⟨(R u119 Z1181 119),Z5071,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5616,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2776,Z6392,Z2776,Z2776⟩⟩,⟨⟨(R u9 Z513 9),Z3868,(R Z7391 u75 75),(R u9 Z513 9)⟩,⟨Z1360,Z5191,Z1360,Z1360⟩,⟨(R u48 Z2041 48),Z5723,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3032,Z6584,Z3032,Z3032⟩⟩,⟨⟨Z748,Z4837,Z7643,Z748⟩,⟨Z1515,Z5351,Z1515,Z1515⟩,⟨(R u112 Z2281 112),Z5857,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3206,Z6820,Z3206,Z3206⟩⟩,⟨⟨Z1038,Z4972,(R (R Z7824 u41 41) u105 105),Z1038⟩,⟨(R u96 Z1647 96),Z5459,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),Z6152,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3464,Z7050,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z336,Z3733,(R (R Z7275 u41 41) u105 105),Z336⟩,⟨(R u32 Z1215 32),Z5103,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1934,Z5642,Z1934,Z1934⟩,⟨Z2840,Z6444,Z2840,Z2840⟩⟩,⟨⟨(R Z614 u75 75),Z4733,(R (R Z7469 u41 41) u105 105),(R Z614 u75 75)⟩,⟨(R Z1411 u75 75),Z5240,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2136,Z5749,Z2136,Z2136⟩,⟨Z3087,Z6628,Z3087,Z3087⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4907,Z7689,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1547 96),Z5373,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2343 u105 105),Z5874,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6864 u41 41) u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z4994,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5483,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z6216,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3512,(R (R Z7121 u41 41) u105 105),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3591,(R Z7175 u75 75),Z160⟩,⟨Z1128,Z5022,Z1128,Z1128⟩,⟨Z1821,Z5554,Z1821,Z1821⟩,⟨(R Z2653 u51 51),Z6308,(R Z2653 u51 51),(R Z2653 u51 51)⟩⟩,⟨⟨Z400,Z3799,(R Z7327 u75 75),Z400⟩,⟨Z1281,Z5143,Z1281,Z1281⟩,⟨Z1974,Z5673,Z1974,Z1974⟩,⟨Z2959,(R (R Z6507 u41 41) u105 105),Z2959,Z2959⟩⟩,⟨⟨(R Z667 u73 73),Z4761,Z7533,(R Z667 u73 73)⟩,⟨(R u96 Z1458 96),Z5287,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2209,Z5788,Z2209,Z2209⟩,⟨(R Z3126 u57 57),Z6717,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4930,(R (R Z7734 u41 41) u105 105),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1599 96),Z5413,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),Z6036,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3375,(R (R Z6952 u41 41) u105 105),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z261,Z3642,(R (R Z7208 u41 41) u105 105),Z261⟩,⟨Z1149,Z5047,Z1149,Z1149⟩,⟨Z1858,Z5598,Z1858,Z1858⟩,⟨Z2734,Z6360,Z2734,Z2734⟩⟩,⟨⟨Z472,Z3852,(R Z7364 u75 75),Z472⟩,⟨Z1333,Z5173,Z1333,Z1333⟩,⟨(R u119 Z2017 119),Z5702,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3005,Z6549,Z3005,Z3005⟩⟩,⟨⟨Z721,Z4800,(R (R Z7598 u41 41) u105 105),Z721⟩,⟨Z1498,Z5320,Z1498,Z1498⟩,⟨(R u48 Z2253 48),Z5834,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3166,(R (R (R Z6772 u41 41) u75 75) u105 105),Z3166,Z3166⟩⟩,⟨⟨Z1017,Z4956,(R (R Z7781 u41 41) u105 105),Z1017⟩,⟨(R u32 Z1633 32),Z5440,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2411 48),(R (R Z6076 u41 41) u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3436,(R (R Z7017 u41 41) u105 105),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3672,Z7247,(R Z297 u69 69)⟩,⟨Z1188,Z5078,Z1188,Z1188⟩,⟨Z1899,Z5623,Z1899,Z1899⟩,⟨(R (R Z2783 u114 114) u117 117),Z6400,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z519,Z3875,(R (R Z7416 u41 41) u105 105),Z519⟩,⟨Z1376,Z5203,Z1376,Z1376⟩,⟨(R u48 Z2048 48),Z5732,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u121 Z3041 121),Z6597,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z771 u75 75),Z4861,Z7652,(R Z771 u75 75)⟩,⟨Z1519,Z5356,Z1519,Z1519⟩,⟨Z2292,Z5861,Z2292,Z2292⟩,⟨Z3211,Z6831,Z3211,Z3211⟩⟩,⟨⟨Z1042,Z4979,(R (R Z7831 u41 41) u105 105),Z1042⟩,⟨(R u96 Z1651 96),Z5464,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2462 48),Z6177,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3489,(R Z7057 u75 75),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3756,Z7281,(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1221 32),Z5117,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1945,Z5649,Z1945,Z1945⟩,⟨Z2866,Z6456,Z2866,Z2866⟩⟩,⟨⟨(R u9 Z619 9),Z4737,(R (R Z7494 u41 41) u105 105),(R u9 Z619 9)⟩,⟨(R u32 Z1419 32),Z5251,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2158 u41 41),Z5757,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z3099,(R (R Z6636 u41 41) u105 105),Z3099,Z3099⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4911,Z7697,(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1557 96),Z5381,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2347 u105 105),Z5930,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3318,Z6873,Z3318,Z3318⟩⟩,⟨⟨Z1099,Z5000,Z1099,Z1099⟩,⟨(R u66 Z1756 66),Z5493,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u112 Z2481 112),(R Z6240 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3521,Z7128,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3531,(R (R Z7138 u41 41) u105 105),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1105,Z5006,Z1105,Z1105⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5501,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2487 112),(R (R (R Z6265 u41 41) u75 75) u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z356,Z3762,(R Z7297 u75 75),Z356⟩,⟨(R u96 Z1238 96),Z5125,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1956,Z5657,Z1956,Z1956⟩,⟨(R u119 Z2873 119),Z6472,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z628,Z4744,Z7507,Z628⟩,⟨(R u32 Z1430 32),Z5260,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2182,Z5772,Z2182,Z2182⟩,⟨Z3105,(R (R Z6652 u41 41) u105 105),Z3105,Z3105⟩⟩,⟨⟨(R u66 Z921 66),Z4916,Z7706,(R u66 Z921 66)⟩,⟨Z1572,Z5388,Z1572,Z1572⟩,⟨(R u48 Z2352 48),Z5963,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3331,Z6907,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3615,(R Z7180 u75 75),(R u66 Z178 66)⟩,⟨Z1137,Z5029,Z1137,Z1137⟩,⟨Z1830,Z5575,Z1830,Z1830⟩,⟨(R (R Z2675 u114 114) u115 115),Z6320,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z3817,(R (R (R Z7336 u41 41) u75 75) u105 105),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1307,Z5150,Z1307,Z1307⟩,⟨Z1984,Z5685,Z1984,Z1984⟩,⟨(R (R Z2970 u50 50) u57 57),Z6524,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z678,Z4770,(R (R Z7546 u41 41) u105 105),Z678⟩,⟨Z1479,Z5301,Z1479,Z1479⟩,⟨(R Z2236 u105 105),Z5802,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3135,Z6739,Z3135,Z3135⟩⟩,⟨⟨Z992,Z4935,(R (R Z7748 u41 41) u105 105),Z992⟩,⟨(R u96 Z1604 96),Z5418,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),Z6048,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3388,Z6982,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3651,Z7226,(R (R Z270 u2 2) u5 5)⟩,⟨Z1162,Z5056,Z1162,Z1162⟩,⟨Z1867,Z5607,Z1867,Z1867⟩,⟨Z2754,Z6372,Z2754,Z2754⟩⟩,⟨⟨(R u66 Z500 66),Z3859,(R Z7372 u75 75),(R u66 Z500 66)⟩,⟨Z1343,Z5182,Z1343,Z1343⟩,⟨(R u119 Z2023 119),Z5711,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6565,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z737,Z4808,(R (R Z7616 u41 41) u105 105),Z737⟩,⟨Z1506,Z5340,Z1506,Z1506⟩,⟨(R u48 Z2261 48),Z5845,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3191,(R (R Z6799 u41 41) u105 105),Z3191,Z3191⟩⟩,⟨⟨Z1024,Z4961,(R (R Z7800 u41 41) u105 105),Z1024⟩,⟨(R u32 Z1639 32),Z5447,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2432 112),Z6092,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3454,Z7038,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z320,Z3684,Z7259,Z320⟩,⟨(R u119 Z1193 119),Z5089,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5631,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u119 Z2823 119),Z6416,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z531,Z3880,(R (R Z7437 u41 41) u105 105),Z531⟩,⟨Z1388,Z5217,Z1388,Z1388⟩,⟨(R u112 Z2065 112),Z5741,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3073,Z6608,Z3073,Z3073⟩⟩,⟨⟨Z777,Z4887,(R (R Z7667 u41 41) u105 105),Z777⟩,⟨(R u32 Z1530 32),Z5363,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2318 u41 41),Z5866,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨(R Z3236 u55 55),Z6847,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4985,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u96 Z1656 96),Z5470,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2469 48),Z6197,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3500,(R (R Z7088 u41 41) u105 105),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3566,(R (R Z7145 u41 41) u105 105),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1117,Z5012,Z1117,Z1117⟩,⟨(R (R Z1813 u67 67) u97 97),Z5507,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2646,(R Z6272 u75 75),Z2646,Z2646⟩⟩,⟨⟨Z375,Z3767,(R Z7309 u75 75),Z375⟩,⟨(R u96 Z1245 96),Z5129,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1960,Z5666,Z1960,Z1960⟩,⟨(R u121 (R u113 Z2928 113) 121),Z6492,(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩⟩,⟨⟨(R u9 Z637 9),Z4748,(R (R Z7515 u41 41) u105 105),(R u9 Z637 9)⟩,⟨(R u96 Z1444 96),Z5265,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2186 u105 105),Z5778,(R Z2186 u105 105),(R Z2186 u105 105)⟩,⟨Z3113,Z6678,Z3113,Z3113⟩⟩,⟨⟨Z936,Z4920,(R (R Z7713 u41 41) u105 105),Z936⟩,⟨(R u32 Z1576 32),Z5402,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),Z5992,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3339,Z6916,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3619,Z7188,(R u66 Z182 66)⟩,⟨Z1142,Z5036,Z1142,Z1142⟩,⟨Z1840,Z5588,Z1840,Z1840⟩,⟨(R Z2680 u114 114),Z6332,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z3829,(R (R (R Z7346 u41 41) u75 75) u105 105),(R u9 (R u1 Z420 1) 9)⟩,⟨Z1317,Z5158,Z1317,Z1317⟩,⟨Z1995,Z5693,Z1995,Z1995⟩,⟨(R u121 Z2978 121),Z6532,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z695,Z4775,(R (R Z7551 u41 41) u105 105),Z695⟩,⟨Z1483,Z5306,Z1483,Z1483⟩,⟨(R Z2240 u75 75),Z5813,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u121 Z3143 121),Z6751,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z1002,Z4940,(R (R Z7753 u41 41) u105 105),Z1002⟩,⟨(R u96 Z1608 96),Z5433,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),Z6060,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3397,Z6989,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3658,(R (R Z7231 u41 41) u105 105),(R u66 Z286 66)⟩,⟨Z1177,Z5064,Z1177,Z1177⟩,⟨Z1871,Z5612,Z1871,Z1871⟩,⟨(R Z2759 u50 50),Z6380,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z504,Z3863,(R (R (R Z7380 u41 41) u75 75) u105 105),Z504⟩,⟨Z1355,Z5186,Z1355,Z1355⟩,⟨(R u48 Z2035 48),Z5718,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z3028 121),(R (R Z6573 u41 41) u105 105),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z742,Z4828,(R (R Z7636 u41 41) u105 105),Z742⟩,⟨Z1511,Z5346,Z1511,Z1511⟩,⟨(R u112 Z2275 112),Z5853,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3203,Z6807,Z3203,Z3203⟩⟩,⟨⟨Z1035,Z4966,(R (R Z7820 u41 41) u105 105),Z1035⟩,⟨(R u96 Z1644 96),Z5454,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),Z6113,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3460,Z7044,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3716,Z7271,(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1209 32),Z5095,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1930,Z5637,Z1930,Z1930⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z6428,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z590,Z3884,(R (R Z7454 u41 41) u105 105),Z590⟩,⟨(R Z1407 u75 75),Z5235,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u112 Z2073 112),Z5745,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3080,Z6620,Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4904,(R (R Z7672 u41 41) u105 105),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1534 32),Z5370,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2337,Z5870,Z2337,Z2337⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6858,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z4991,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1723,Z5478,Z1723,Z1723⟩,⟨(R u112 Z2474 112),(R (R Z6208 u41 41) u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3506,(R (R Z7111 u41 41) u105 105),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3575,(R (R Z7156 u41 41) u105 105),Z141⟩,⟨Z1125,Z5019,Z1125,Z1125⟩,⟨Z1818,Z5519,Z1818,Z1818⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6292 u75 75),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z380,Z3774,(R Z7321 u75 75),Z380⟩,⟨(R u9 Z1257 9),Z5138,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z1971,Z5670,Z1971,Z1971⟩,⟨(R u121 (R Z2942 u105 105) 121),Z6503,(R u121 (R Z2942 u105 105) 121),(R u121 (R Z2942 u105 105) 121)⟩⟩,⟨⟨Z660,Z4752,(R (R Z7524 u41 41) u105 105),Z660⟩,⟨(R u96 Z1452 96),Z5272,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2199,Z5784,Z2199,Z2199⟩,⟨Z3120,Z6688,Z3120,Z3120⟩⟩,⟨⟨Z967,Z4926,Z7718,Z967⟩,⟨(R u32 Z1580 32),Z5409,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),Z6008,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3357,(R (R Z6939 u41 41) u105 105),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z186,Z3635,(R (R Z7195 u41 41) u105 105),Z186⟩,⟨Z1146,Z5042,Z1146,Z1146⟩,⟨Z1848,Z5592,Z1848,Z1848⟩,⟨(R u49 Z2698 49),Z6356,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R u9 Z465 9),Z3842,(R (R (R Z7355 u41 41) u75 75) u105 105),(R u9 Z465 9)⟩,⟨Z1328,Z5164,Z1328,Z1328⟩,⟨(R u119 Z2009 119),Z5698,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2988,(R (R Z6543 u41 41) u105 105),Z2988,Z2988⟩⟩,⟨⟨Z718,Z4782,(R (R Z7581 u41 41) u105 105),Z718⟩,⟨Z1489,Z5314,Z1489,Z1489⟩,⟨(R u48 Z2247 48),Z5817,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3163,Z6763,Z3163,Z3163⟩⟩,⟨⟨Z1014,Z4951,(R (R Z7777 u41 41) u105 105),Z1014⟩,⟨(R u32 Z1630 32),Z5437,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2408 48),Z6068,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3432,Z7008,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3665,(R (R Z7241 u41 41) u105 105),(R u66 Z290 66)⟩,⟨Z1185,Z5072,Z1185,Z1185⟩,⟨(R (R Z1894 u5 5) u33 33),Z5618,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2780,Z6393,Z2780,Z2780⟩⟩,⟨⟨(R u9 Z515 9),Z3869,Z7400,(R u9 Z515 9)⟩,⟨Z1369,Z5192,Z1369,Z1369⟩,⟨(R u48 Z2044 48),Z5724,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3035,Z6589,Z3035,Z3035⟩⟩,⟨⟨Z749,Z4840,Z7644,Z749⟩,⟨Z1516,Z5352,Z1516,Z1516⟩,⟨(R u112 Z2285 112),Z5858,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3207,(R (R Z6822 u41 41) u105 105),Z3207,Z3207⟩⟩,⟨⟨Z1039,Z4973,(R (R Z7825 u41 41) u105 105),Z1039⟩,⟨(R u96 Z1648 96),Z5460,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2458 48),Z6160,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3465,Z7051,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z346,Z3735,(R (R Z7276 u41 41) u105 105),Z346⟩,⟨(R u32 Z1216 32),Z5104,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1937,Z5643,Z1937,Z1937⟩,⟨(R Z2861 u55 55),Z6445,(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨(R Z616 u75 75),Z4734,(R (R Z7471 u41 41) u105 105),(R Z616 u75 75)⟩,⟨Z1413,Z5241,Z1413,Z1413⟩,⟨Z2155,Z5750,Z2155,Z2155⟩,⟨Z3092,(R (R Z6629 u41 41) u105 105),Z3092,Z3092⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4908,(R (R Z7690 u41 41) u105 105),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1548 96),Z5375,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2344 u105 105),Z5879,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6866 u41 41) u105 105),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z4995,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z1749,Z5488,Z1749,Z1749⟩,⟨(R u112 Z2478 112),Z6224,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3515,Z7123,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3594,(R Z7176 u75 75),Z161⟩,⟨Z1129,Z5023,Z1129,Z1129⟩,⟨Z1822,Z5566,Z1822,Z1822⟩,⟨Z2671,Z6312,Z2671,Z2671⟩⟩,⟨⟨Z401,Z3800,(R Z7331 u75 75),Z401⟩,⟨(R u121 Z1284 121),Z5144,(R u121 Z1284 121),(R u121 Z1284 121)⟩,⟨Z1975,Z5674,Z1975,Z1975⟩,⟨Z2962,(R (R Z6508 u41 41) u105 105),Z2962,Z2962⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4763,Z7538,(R (R Z669 u69 69) u73 73)⟩,⟨Z1466,Z5292,Z1466,Z1466⟩,⟨(R Z2210 u41 41),Z5796,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨(R Z3130 u57 57),Z6720,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4931,Z7740,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1600 96),Z5414,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),(R Z6040 u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3378,Z6953,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z262,Z3644,Z7214,Z262⟩,⟨Z1151,Z5049,Z1151,Z1151⟩,⟨Z1860,Z5599,Z1860,Z1860⟩,⟨Z2736,Z6361,Z2736,Z2736⟩⟩,⟨⟨Z475,Z3854,(R Z7367 u75 75),Z475⟩,⟨Z1335,Z5176,Z1335,Z1335⟩,⟨(R u119 Z2019 119),Z5704,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3006,Z6552,Z3006,Z3006⟩⟩,⟨⟨Z723,Z4802,(R (R Z7605 u41 41) u105 105),Z723⟩,⟨Z1499,Z5321,Z1499,Z1499⟩,⟨(R u48 Z2254 48),Z5837,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3167,(R (R Z6786 u41 41) u105 105),Z3167,Z3167⟩⟩,⟨⟨Z1019,Z4957,Z7786,Z1019⟩,⟨(R u32 Z1634 32),Z5441,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2428 112),Z6077,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3437,(R (R Z7019 u41 41) u105 105),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z300,Z3675,(R (R Z7250 u41 41) u105 105),Z300⟩,⟨(R u119 Z1189 119),Z5079,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5624,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2785 u114 114) u117 117),Z6402,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z522,Z3876,Z7423,Z522⟩,⟨Z1378,Z5208,Z1378,Z1378⟩,⟨(R u48 Z2050 48),Z5733,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3044,Z6600,Z3044,Z3044⟩⟩,⟨⟨(R Z772 u75 75),Z4866,(R (R Z7653 u41 41) u105 105),(R Z772 u75 75)⟩,⟨(R u32 Z1520 32),Z5357,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,Z5862,Z2295,Z2295⟩,⟨Z3223,(R (R Z6832 u41 41) u105 105),Z3223,Z3223⟩⟩,⟨⟨Z1044,Z4980,(R (R Z7832 u41 41) u105 105),Z1044⟩,⟨(R u96 Z1652 96),Z5466,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2464 48),Z6180,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3491,(R (R (R Z7061 u41 41) u75 75) u105 105),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3758,Z7282,(R Z350 u69 69)⟩,⟨(R u96 Z1229 96),Z5118,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1946,Z5652,Z1946,Z1946⟩,⟨(R u119 Z2867 119),Z6460,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z621,Z4738,Z7501,Z621⟩,⟨(R u32 Z1420 32),Z5252,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2159 u41 41),Z5758,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3100,(R (R Z6641 u41 41) u105 105),Z3100,Z3100⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4912,(R (R Z7698 u41 41) u105 105),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1558 96),Z5382,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2348,Z5942,Z2348,Z2348⟩,⟨Z3320,Z6877,Z3320,Z3320⟩⟩,⟨⟨Z1100,Z5001,Z1100,Z1100⟩,⟨(R (R Z1759 u97 97) u114 114),Z5494,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2482 112),(R Z6244 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3524,(R (R Z7130 u41 41) u105 105),Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34920 ok34920)
