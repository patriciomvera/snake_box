import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def s26405 : Store4 := (node (node (node (node (node (node (lf 172045) (lf 6198817663272125448220) (lf 172045) (lf 172045)) (node (lf 9002857884217955877012) (lf 6272631656766815633428) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9003002018649834291348) (lf 16712097975)) (node (node (lf 1252047977422454807) (lf 8043618172535514284062) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094074909) (lf 90164651409444) (lf 4094074909) (lf 4094074909)) (lf 9224371956382669815962) (lf 14093889002893577273406)) (node (node (lf 270361) (lf 1125988426924900364) (lf 270361) (lf 270361)) (node (lf 116561924391109) (lf 8707773023381373927466) (lf 116561924391109) (lf 116561924391109)) (lf 2105553) (lf 3195179)) (node (node (lf 8707709976289488486540) (lf 882782497342078988) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 43435743043599) (lf 9298240007368016167116) (lf 3539297))) (node (node (node (lf 1155085) (lf 8043537106642709839900) (lf 1155085) (lf 1155085)) (node (lf 8120639513) (lf 7748515297854340235284) (lf 8120639513) (lf 8120639513)) (lf 8120901717) (lf 2040025)) (node (node (lf 50031738740763) (lf 6641611587432091074604) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 1098968476817080356) (lf 4228341807) (lf 4228341807)) (lf 14832804045) (lf 3318163)) (node (node (lf 3691372583) (lf 97867339808790) (lf 3691372583) (lf 3691372583)) (node (lf 14564270277) (lf 9002956971651933814852) (lf 14564270277) (lf 14564270277)) (lf 15369543845) (lf 3359031)) (node (node (lf 7583703081) (lf 801717702841647116) (lf 7583703081) (lf 7583703081)) (lf 14027448525) (lf 139654084772014) (lf 3408249))) (node (node (node (lf 25840603766799) (lf 7600896313666168111132) (lf 25840603766799) (lf 25840603766799)) (node (lf 32439015923739) (lf 134148203528214) (lf 32439015923739) (lf 32439015923739)) (lf 67626206978075) (lf 139105067229403)) (node (node (lf 33537051025421) (lf 9298122878036193493036) (lf 33537051025421) (lf 33537051025421)) (node (lf 516157) (lf 1125997771565187110) (lf 516157) (lf 516157)) (lf 8523603999) (lf 3375385)) (node (node (lf 102816082665643) (lf 90168611094564) (lf 102816082665643) (lf 102816082665643)) (lf 59928551710789) (lf 1941739) (lf 3490121)) (node (node (lf 102816619602099) (lf 1062926485121712140) (lf 102816619602099) (lf 102816619602099)) (lf 133605361361107) (lf 16443662515) (lf 3473789))) (node (node (node (lf 1946361877) (lf 8043537107742221467678) (lf 1946361877) (lf 1946361877)) (node (lf 138001528610971) (lf 945840589646381082) (lf 138001528610971) (lf 138001528610971)) (lf 121510733373595) (lf 114852675792889672658288700)) (node (node (lf 1302559) (lf 9371927876426256826426) (lf 1302559) (lf 1302559)) (node (lf 1548449) (lf 1062964968028782630) (lf 1548449) (lf 1548449)) (lf 761937) (lf 3522845)) (node (node (lf 97318390292621) (lf 1125993376136511530) (lf 97318390292621) (lf 97318390292621)) (lf 130305886871693) (lf 1639371844329504812) (lf 3342675)) (node (node (lf 101716973740181) (lf 134148203528206) (lf 101716973740181) (lf 101716973740181)) (lf 121510330785989) (lf 134706483601589) (lf 7895918111459421437968)))) (node (node (node (node (lf 565269) (lf 6862900449926877265948) (lf 565269) (lf 565269)) (node (lf 30239992635415) (lf 882786895388786708) (lf 30239992635415) (lf 30239992635415)) (lf 12617996333166656897094) (lf 17114751191)) (node (node (lf 48932092846101) (lf 9371783745845017919518) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107741) (lf 1098968476816818212) (lf 8389107741) (lf 8389107741)) (lf 8389369947) (lf 2089183)) (node (node (lf 1319065) (lf 134151224066062) (lf 1319065) (lf 1319065)) (node (lf 47834058006599) (lf 909824986230341682) (lf 47834058006599) (lf 47834058006599)) (lf 1990885) (lf 3326251)) (node (node (lf 26941189349415) (lf 666609715362562060) (lf 26941189349415) (lf 26941189349415)) (lf 122059751022794) (lf 9298226494919463764140) (lf 3285391))) (node (node (node (lf 42333143965709) (lf 9297933718055750565916) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622839) (lf 1098959680724058132) (lf 16711622839) (lf 16711622839)) (lf 8120901657) (lf 69827377979483)) (node (node (lf 1270064576834289691) (lf 7527082324569524437036) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228243487) (lf 93463186325542) (lf 4228243487) (lf 4228243487)) (lf 14832738461) (lf 3514795)) (node (node (lf 11879653541) (lf 137449758998550) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 1126010965704917062) (lf 1663051) (lf 1663051)) (lf 16711983305) (lf 3408193)) (node (node (lf 11879702673) (lf 945832893064986636) (lf 11879702673) (lf 11879702673)) (lf 14027432137) (lf 1974385) (lf 3506553))) (node (node (node (lf 1216014783430770703) (lf 8855274910680699322396) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 94905178124558541550665770) (lf 111055641034774) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 67626341195803) (lf 138005018534075)) (node (node (lf 85837127663781805736280076) (lf 9371783754641110941742) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499761) (lf 1062957271447273510) (lf 499761) (lf 499761)) (lf 14967070879) (lf 3490073)) (node (node (lf 128654538801323) (lf 93469293232166) (lf 128654538801323) (lf 128654538801323)) (lf 59928551661581) (lf 2056427) (lf 3244363)) (node (node (lf 1089973376620331187) (lf 81368558239758) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 133055538446547) (lf 16846315731) (lf 3383707))) (node (node (node (lf 46732801187861) (lf 9297933719155262193694) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001260044443) (lf 765696603746287642) (lf 138001260044443) (lf 138001260044443)) (lf 138003676356811) (lf 139105067245757)) (node (node (lf 34636696870927) (lf 134151224172660) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105529) (lf 1126029657402867750) (lf 2105529) (lf 2105529)) (lf 1827037) (lf 3473695)) (node (node (lf 103915460059277) (lf 107756837699617) (lf 103915460059277) (lf 103915460059277)) (lf 130306960629957) (lf 139104127639757) (lf 3424599)) (node (node (lf 134702322573477) (lf 107756837699598) (lf 134702322573477) (lf 134702322573477)) (lf 134704470319253) (lf 136905641074869) (lf 7896026197850478526480)))) (node (node (node (node (lf 1646737) (lf 7822131141761518780444) (lf 1646737) (lf 1646737)) (node (lf 104465954169010) (lf 1062930883167961108) (lf 104465954169010) (lf 104465954169010)) (lf 14967038163) (lf 139654621708470)) (node (node (lf 10330573028833030774804) (lf 8043735266125826129950) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16980091067) (lf 7453250307880231714852) (lf 16980091067) (lf 16980091067)) (lf 6241820701) (lf 1056889)) (node (node (lf 3557138469) (lf 738678859507204116) (lf 3557138469) (lf 3557138469)) (node (lf 1468220762757857351) (lf 1125997771565350962) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 2007269) (lf 3522861)) (node (node (lf 11879702699) (lf 76968364261388) (lf 11879702699) (lf 11879702699)) (lf 7583965263) (lf 16175161519) (lf 3482023))) (node (node (node (lf 95118293082253) (lf 6862999529118679597084) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416524441) (lf 90164651393046) (lf 12416524441) (lf 12416524441)) (lf 14564384921) (lf 1702429936701104218)) (node (node (lf 119857371906203) (lf 8043591158634331406380) (lf 119857371906203) (lf 119857371906203)) (node (lf 12819325103) (lf 1098971775351734310) (lf 12819325103) (lf 12819325103)) (lf 6376087631) (lf 3293455)) (node (node (lf 1384613) (lf 88521021374490) (lf 1384613) (lf 1384613)) (node (lf 181425459003467) (lf 1099008059235991622) (lf 181425459003467) (lf 181425459003467)) (lf 16712081577) (lf 3522881)) (node (node (lf 16174686381) (lf 765688907164893196) (lf 16174686381) (lf 16174686381)) (lf 14027399313) (lf 13577380161132188794928) (lf 3244411))) (node (node (node (lf 82209907429036952849072140) (lf 8043699236229295472668) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 103916399583387) (lf 137447141326870) (lf 103916399583387) (lf 103916399583387)) (lf 67626072629275) (lf 9372081034554964132026)) (node (node (lf 103914386186381) (lf 8043681238323460374586) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788214909369626001440) (lf 115454224416806) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 17114587343) (lf 3277083)) (node (node (lf 24741897609229) (lf 107760797122598) (lf 24741897609229) (lf 24741897609229)) (lf 114912724082885) (lf 16846250155) (lf 3457357)) (node (node (lf 1482805) (lf 90164651393038) (lf 1482805) (lf 1482805)) (lf 64327135158341) (lf 68727597867093) (lf 3506559))) (node (node (node (lf 116558702772373) (lf 8043591150937750011934) (lf 116558702772373) (lf 116558702772373)) (node (lf 9224227824150619963546) (lf 945840589646643226) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 120410684874907) (lf 139104664527037)) (node (node (lf 86441664369572614550798350) (lf 738678858970333196) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9445588753034933305504) (lf 7453367404769078444074) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1826977) (lf 3227941)) (node (node (lf 130304007577741) (lf 141301337702470) (lf 130304007577741) (lf 130304007577741)) (lf 8707854109071898132676) (lf 132507057823917) (lf 3490139)) (node (node (lf 134702591025301) (lf 137447141326862) (lf 134702591025301) (lf 134702591025301)) (lf 134705007206597) (lf 9298276040563618513108) (lf 7895909108658213191704)))) (node (node (node (node (lf 13490135185) (lf 9150296715071022415900) (lf 13490135185) (lf 13490135185)) (node (lf 8120639543) (lf 765693305211404308) (lf 8120639543) (lf 8120639543)) (lf 5973401673) (lf 2039929)) (node (node (lf 1269787) (lf 9298140884738121613342) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 882795691616272420) (lf 12684992669) (lf 12684992669)) (lf 14832853205) (lf 2105593)) (node (node (lf 98967590600869) (lf 88520618721300) (lf 98967590600869) (lf 98967590600869)) (node (lf 1477229061658452036) (lf 1062957271447289924) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 15906676933) (lf 3277107)) (node (node (lf 3288719377) (lf 738667307253137420) (lf 3288719377) (lf 3288719377)) (lf 5436448785) (lf 17114685647) (lf 3228021))) (node (node (node (lf 112160656195725) (lf 7896026204447548293148) (lf 112160656195725) (lf 112160656195725)) (node (lf 67624059232283) (lf 4697931798) (lf 67624059232283) (lf 67624059232283)) (lf 16711885001) (lf 1702429936633724986)) (node (node (lf 1286173) (lf 8043618180232095678508) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 909824986230177830) (lf 12819292319) (lf 12819292319)) (lf 8523604055) (lf 3490065)) (node (node (lf 32438747504683) (lf 141298250334244) (lf 32438747504683) (lf 32438747504683)) (lf 128656686547147) (lf 136355549839528) (lf 3211591)) (node (node (lf 32439284441139) (lf 7748515293456293724172) (lf 32439284441139) (lf 32439284441139)) (lf 185823237144659) (lf 1974449) (lf 3375485))) (node (node (node (lf 14026940557) (lf 9150566931048665137180) (lf 14026940557) (lf 14026940557)) (node (lf 105015911276699) (lf 801725399423041562) (lf 105015911276699) (lf 105015911276699)) (lf 121510733439179) (lf 68727732084845)) (node (node (lf 8117288054694580748428) (lf 8043744288718243676218) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564833) (lf 945866977925742630) (lf 1564833) (lf 1564833)) (lf 778329) (lf 3391773)) (node (node (lf 59926403915789) (lf 141304022384678) (lf 59926403915789) (lf 59926403915789)) (lf 130305886871749) (lf 68727060930605) (lf 3195219)) (node (node (lf 33538661720085) (lf 4697931790) (lf 33538661720085) (lf 33538661720085)) (lf 102762089264516544363790356) (lf 1675405039931916340) (lf 6715317483540607893520))) (node (node (node (lf 30238650343447) (lf 7527109338470707314718) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124085) (lf 9224470999834437779482) (lf 4094124085) (lf 4094124085)) (lf 8191345281055680184474) (lf 9445872513899808129212)) (node (node (lf 122058542678175) (lf 882782501436162060) (lf 122058542678175) (lf 122058542678175)) (node (lf 1459212463857270853) (lf 1062942977796128810) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1810593) (lf 3457321)) (node (node (lf 130304812884109) (lf 1099008062255956076) (lf 130304812884109) (lf 130304812884109)) (lf 8707854107422429315212) (lf 139104127590605) (lf 3440993)) (node (node (lf 134702322458773) (lf 81368558256148) (lf 134702322458773) (lf 134702322458773)) (lf 8117540287063797563540) (lf 9298262528114529304756) (lf 6641602569237720039448))))) (node (node (node (node (node (lf 303117) (lf 6346391615862070296604) (lf 303117) (lf 303117)) (node (lf 9002857885867424645268) (lf 738671707447132180) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1761367) (lf 17114800343)) (node (node (lf 1252047979033067543) (lf 8855274911780210950174) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8389107765) (lf 909817289648685092) (lf 8389107765) (lf 8389107765)) (lf 1810525) (lf 14093889002893577273406)) (node (node (lf 270353) (lf 88520618311694) (lf 270353) (lf 270353)) (node (lf 125358017413317) (lf 9002920928561263624234) (lf 125358017413317) (lf 125358017413317)) (lf 1712289) (lf 3244331)) (node (node (lf 8707709974640019669132) (lf 76970511679500) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 52232104534031) (lf 9298240007368016167084) (lf 3178861))) (node (node (node (lf 1946296333) (lf 6641602571436743295004) (lf 1946296333) (lf 1946296333)) (node (lf 12416639157) (lf 909808493555925012) (lf 12416639157) (lf 12416639157)) (lf 5973385241) (lf 2039993)) (node (node (lf 1270046982769180699) (lf 6715425585324827770924) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4228341791) (lf 1125990074983956516) (lf 4228341791) (lf 4228341791)) (lf 16980353237) (lf 3350935)) (node (node (lf 1324087980348211239) (lf 10805100566) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1646789) (lf 945866977925742662) (lf 1646789) (lf 1646789)) (lf 581671) (lf 3359035)) (node (node (lf 7583703057) (lf 882782497342275596) (lf 7583703057) (lf 7583703057)) (lf 14027448521) (lf 131957100495022) (lf 3424633))) (node (node (node (lf 43432789811215) (lf 7822257242551085383708) (lf 43432789811215) (lf 43432789811215)) (node (lf 67623924949035) (lf 137447141064726) (lf 67623924949035) (lf 67623924949035)) (lf 67626341195859) (lf 139105067163867)) (node (node (lf 51129237069837) (lf 9298140892434703007788) (lf 51129237069837) (lf 51129237069837)) (node (lf 516153) (lf 107756837699622) (lf 516153) (lf 516153)) (lf 14967070935) (lf 3408153)) (node (node (lf 129205167038635) (lf 141298250596388) (lf 129205167038635) (lf 129205167038635)) (lf 42336231399437) (lf 16846266603) (lf 3539273)) (node (node (lf 133602945179827) (lf 1098955282677547020) (lf 133602945179827) (lf 133602945179827)) (lf 119861130461395) (lf 2056435) (lf 3506557))) (node (node (node (lf 29139004497941) (lf 6641602572536254922782) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816351084699) (lf 1062934181702844442) (lf 102816351084699) (lf 102816351084699)) (lf 122610245066955) (lf 114852675792889672121417788)) (node (node (lf 17044242358287) (lf 9298140915524447191126) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105533) (lf 1098993765584617510) (lf 2105533) (lf 2105533)) (lf 1056857) (lf 3359007)) (node (node (lf 103915460059301) (lf 882803394304573490) (lf 103915460059301) (lf 103915460059301)) (lf 130306155323589) (lf 1639378441399271468) (lf 3391829)) (node (node (lf 103915996995749) (lf 137447141064718) (lf 103915996995749) (lf 103915996995749)) (lf 121510330785941) (lf 139104933028053) (lf 8043492064049366286352)))) (node (node (node (node (lf 565285) (lf 7379409283991684235292) (lf 565285) (lf 565285)) (node (lf 11437260579666835947542) (lf 81368558387220) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 12617996333166656897046) (lf 17114751159)) (node (node (lf 10330428900450345598996) (lf 8043681222930297585694) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12685107381) (lf 1125990074983694372) (lf 12685107381) (lf 12685107381)) (lf 6241869853) (lf 2089151)) (node (node (lf 1319057) (lf 137449758998542) (lf 1319057) (lf 1319057)) (node (lf 5302198343) (lf 945853783786176562) (lf 5302198343) (lf 5302198343)) (lf 1990891) (lf 3391789)) (node (node (lf 26941189349391) (lf 7453151215494289850380) (lf 26941189349391) (lf 26941189349391)) (lf 1712209) (lf 9298240007367613317292) (lf 3375473))) (node (node (node (lf 42334217707533) (lf 6715398554930970476572) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622761) (lf 1125981278890934292) (lf 12416622761) (lf 12416622761)) (lf 14564384981) (lf 69827377979451)) (node (node (lf 120409073885339) (lf 7600869300864496861228) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341871) (lf 909820588183601190) (lf 8523341871) (lf 8523341871)) (lf 16980353181) (lf 3547567)) (node (node (lf 11879653541) (lf 738678859909857306) (lf 11879653541) (lf 11879653541)) (node (lf 50033081294923) (lf 1062964968028782662) (lf 50033081294923) (lf 50033081294923)) (lf 16711983273) (lf 3440961)) (node (node (lf 16174686383) (lf 1062926485121449996) (lf 16174686383) (lf 16174686383)) (lf 16174948557) (lf 1657395039200706640) (lf 3539321))) (node (node (node (lf 1187857) (lf 9150422815860589019164) (lf 1187857) (lf 1187857)) (node (lf 103916399648939) (lf 115454224416790) (lf 103916399648939) (lf 103916399648939)) (lf 67626072694859) (lf 9372081034555501134042)) (node (node (lf 85837127663781805736230924) (lf 8043618184630142189620) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 466993) (lf 1098986069003108390) (lf 466993) (lf 466993)) (lf 14967038159) (lf 3522841)) (node (node (lf 128655344107691) (lf 141298653020198) (lf 128655344107691) (lf 128655344107691)) (lf 100344237589254090412032012) (lf 1925323) (lf 3260747)) (node (node (lf 133053122248883) (lf 2550317070) (lf 133053122248883) (lf 133053122248883)) (lf 1744981) (lf 16846315699) (lf 3408255))) (node (node (node (lf 117110136316053) (lf 6862972508620426952734) (lf 117110136316053) (lf 117110136316053)) (node (lf 7010609527555859234970) (lf 801725400765317146) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 122610245001371) (lf 139105067180221)) (node (node (lf 52228882915343) (lf 137449759055994) (lf 52228882915343) (lf 52228882915343)) (node (lf 1450145) (lf 1126034055449444390) (lf 1450145) (lf 1450145)) (lf 1827033) (lf 3490079)) (node (node (lf 130303739125901) (lf 107762944622660) (lf 130303739125901) (lf 130303739125901)) (lf 121509793800333) (lf 139104127639725) (lf 3539287)) (node (node (lf 134702322573461) (lf 111055641034766) (lf 134702322573461) (lf 134702322573461)) (lf 134704738771141) (lf 139104664461525) (lf 8043618164838932889616)))) (node (node (node (node (lf 1384601) (lf 7895918118056491204636) (lf 1384601) (lf 1384601)) (node (lf 3825655861) (lf 1098959680723795988) (lf 3825655861) (lf 3825655861)) (lf 122060287959250) (lf 136355683942582)) (node (node (lf 12416393365) (lf 8043744273325080887326) (lf 12416393365) (lf 12416393365)) (node (lf 12685058221) (lf 7231925407792333471780) (lf 12685058221) (lf 12685058221)) (lf 8389369933) (lf 1056881)) (node (node (lf 1315079681447624741) (lf 88520618459156) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1646665) (lf 9002920932959310135346) (lf 1646665) (lf 1646665)) (lf 1876165) (lf 3162419)) (node (node (lf 12819226795) (lf 76970511745036) (lf 12819226795) (lf 12819226795)) (lf 5436465169) (lf 17114734799) (lf 3506545))) (node (node (node (lf 112711552868493) (lf 8043591149838238384156) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622809) (lf 93461307244566) (lf 16711622809) (lf 16711622809)) (lf 14564368585) (lf 1702429936701104186)) (node (node (lf 981886983952629915) (lf 8855247897879028072492) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 1125993373518610470) (lf 12819325087) (lf 12819325087)) (lf 8523604059) (lf 3375377)) (node (node (lf 1450153) (lf 84671052955674) (lf 1450153) (lf 1450153)) (node (lf 181425459019851) (lf 1126029657402867782) (lf 181425459019851) (lf 181425459019851)) (lf 16174882985) (lf 3547567)) (node (node (lf 11879653521) (lf 801717704183922700) (lf 11879653521) (lf 11879653521)) (lf 16174948497) (lf 1974509) (lf 3277179))) (node (node (node (lf 10035389090458612408334) (lf 8043708243428550230044) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 138001394393259) (lf 738675003834531866) (lf 138001394393259) (lf 138001394393259)) (lf 104575551798932480008470554) (lf 9298289549712696230074)) (node (node (lf 121506572230797) (lf 8043699252721969889338) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564861) (lf 129749620408358) (lf 1564861) (lf 1564861)) (lf 14966972575) (lf 3293467)) (node (node (lf 59926403964965) (lf 141300398063654) (lf 59926403964965) (lf 59926403964965)) (lf 130306155323595) (lf 15772246187) (lf 3490125)) (node (node (lf 29140480991253) (lf 93461307244558) (lf 29140480991253) (lf 29140480991253)) (lf 46734814781461) (lf 68727597867061) (lf 3539327))) (node (node (node (lf 116560313385109) (lf 6863008537417445982238) (lf 116560313385109) (lf 116560313385109)) (node (lf 9224218816401005428890) (lf 1062934181703106586) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 138003407855771) (lf 9445872513900345131228)) (node (node (lf 86441664369572614550765582) (lf 88520081588236) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1613893) (lf 7748515309948968140842) (lf 1613893) (lf 1613893)) (lf 1810649) (lf 3211559)) (node (node (lf 103915460010125) (lf 141303619682374) (lf 103915460010125) (lf 103915460010125)) (lf 8117504253868195217548) (lf 139104396091597) (lf 3318163)) (node (node (lf 103915996881045) (lf 1062960569982205966) (lf 103915996881045) (lf 103915996881045)) (lf 121510330671253) (lf 9298276040563618513076) (lf 8043483061248158040088)))) (node (node (node (node (lf 13490266257) (lf 9297870667660967264284) (lf 13490266257) (lf 13490266257)) (node (lf 3825639449) (lf 7748398204264028389396) (lf 3825639449) (lf 3825639449)) (lf 8120901719) (lf 13872528070710125068344)) (node (node (lf 32437673631771) (lf 9371927861033094037534) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091053) (lf 909817289648947236) (lf 16980091053) (lf 16980091053)) (lf 14832853197) (lf 2105585)) (node (node (lf 125355869667493) (lf 1125988427461771284) (lf 125355869667493) (lf 125355869667493)) (node (lf 14027399365) (lf 1098986069003124804) (lf 14027399365) (lf 14027399365)) (lf 15906676901) (lf 3309875)) (node (node (lf 7583703087) (lf 6567779557548658819084) (lf 7583703087) (lf 7583703087)) (lf 7583965257) (lf 17114685615) (lf 3309941))) (node (node (node (lf 112161729937549) (lf 8043600157037493141532) (lf 112161729937549) (lf 112161729937549)) (node (lf 34638576050203) (lf 111055640772630) (lf 34638576050203) (lf 34638576050203)) (lf 14564270233) (lf 140204713140467)) (node (node (lf 15944730714125) (lf 8855274919476792344620) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325175) (lf 945853783786012710) (lf 17114325175) (lf 17114325175)) (lf 6376054815) (lf 3522833)) (node (node (lf 163830319906859) (lf 882795697723179044) (lf 163830319906859) (lf 163830319906859)) (lf 128657491853515) (lf 131956697792680) (lf 3408201)) (node (node (lf 168228903354419) (lf 9224254819355742208012) (lf 168228903354419) (lf 168228903354419)) (lf 185823505580115) (lf 2007283) (lf 3391869))) (node (node (node (lf 114910844559501) (lf 9298140883638609985564) (lf 114910844559501) (lf 114910844559501)) (node (lf 138001528610995) (lf 882790193923670042) (lf 138001528610995) (lf 138001528610995)) (lf 138003542139091) (lf 68727732084829)) (node (node (lf 8117414157133615939732) (lf 8855419042361449857082) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 2105535) (lf 1062960569982205990) (lf 2105535) (lf 2105535)) (lf 778321) (lf 3440925)) (node (node (lf 90673421238059478307651596) (lf 93469293461546) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 112713566560397) (lf 68726792233005) (lf 3227987)) (node (node (lf 64324987297813) (lf 111055640772622) (lf 64324987297813) (lf 64324987297813)) (lf 102762974726248130400518164) (lf 1675407238955171892) (lf 6862891436130552741904))) (node (node (node (lf 47830836387863) (lf 7600896314765679738910) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124077) (lf 765702099425345572) (lf 4094124077) (lf 4094124077)) (lf 9224371956933029675162) (lf 9445872510601273245884)) (node (node (lf 1318945) (lf 88520081850380) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 1098971775351963690) (lf 117111747322053) (lf 117111747322053)) (lf 1777873) (lf 3506473)) (node (node (lf 6936768500368374268044) (lf 1126029660020228204) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8707854109071898083468) (lf 139104127590573) (lf 3473761)) (node (node (lf 9002857885867424759972) (lf 693635709025861652) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9003002018649834406036) (lf 9298276040562678857908) (lf 7822194189957278826520))))) (node (node (node (node (node (lf 565261) (lf 6420178592157042720796) (lf 565261) (lf 565261)) (node (lf 1499191) (lf 765693303332323348) (lf 1499191) (lf 1499191)) (lf 48934106587159) (lf 17114800311)) (node (node (lf 1252047979033116695) (lf 9150422816960100646942) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094009373) (lf 945846087204519972) (lf 4094009373) (lf 4094009373)) (lf 6241869909) (lf 1720445434923302974)) (node (node (lf 1319071) (lf 90170758299662) (lf 1319071) (lf 1319071)) (node (lf 125358554284229) (lf 9224281857446180896810) (lf 125358554284229) (lf 125358554284229)) (lf 9445732885817342951584) (lf 3260715)) (node (node (lf 8707709976289488437388) (lf 5682263784414951669772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14027448523) (lf 8855504637150434525356) (lf 3244397))) (node (node (node (lf 5167521805) (lf 6862963500321660567580) (lf 5167521805) (lf 5167521805)) (node (lf 12416639145) (lf 945837291111759892) (lf 12416639145) (lf 12416639145)) (lf 8120901705) (lf 16712114393)) (node (node (lf 1270064574955225115) (lf 6862999537914772619308) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8523341883) (lf 801734195516096550) (lf 8523341883) (lf 8523341883)) (lf 14832803997) (lf 3449251)) (node (node (lf 1384489) (lf 129753177489430) (lf 1384489) (lf 1384489)) (node (lf 1712329) (lf 1062960569982206022) (lf 1712329) (lf 1712329)) (lf 16712081637) (lf 3350935)) (node (node (lf 11879702701) (lf 76970511876108) (lf 11879702701) (lf 11879702701)) (lf 16174948559) (lf 139654084542638) (lf 3449251))) (node (node (node (lf 43433863553039) (lf 7896044218846057807900) (lf 43433863553039) (lf 43433863553039)) (node (lf 67623924949019) (lf 93463186325526) (lf 67623924949019) (lf 67623924949019)) (lf 67626341195851) (lf 139105067032763)) (node (node (lf 85835946946058649289785356) (lf 8043618181331607306286) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516145) (lf 909834881834975270) (lf 516145) (lf 516145)) (lf 14967070927) (lf 3424537)) (node (node (lf 102266259734699) (lf 909817295487451172) (lf 102266259734699) (lf 102266259734699)) (lf 59929625469003) (lf 15906726091) (lf 3162443)) (node (node (lf 133603213615283) (lf 1125976880844423180) (lf 133603213615283) (lf 133603213615283)) (lf 133055269994707) (lf 1990867) (lf 3539325))) (node (node (node (lf 46731190542357) (lf 6862963501421172195358) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260109995) (lf 1098962979258679322) (lf 138001260109995) (lf 138001260109995)) (lf 138003676356819) (lf 114852675792886373586534460)) (node (node (lf 34636696870935) (lf 88520082333708) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515697) (lf 1126015363751493670) (lf 1515697) (lf 1515697)) (lf 1056849) (lf 3408159)) (node (node (lf 95119232770189) (lf 141299190120498) (lf 95119232770189) (lf 95119232770189)) (lf 114912724033677) (lf 139104396091627) (lf 3424597)) (node (node (lf 103915996995733) (lf 93463186325518) (lf 103915996995733) (lf 103915996995733)) (lf 134704470319301) (lf 139104933028021) (lf 6641602564839673528336)))) (node (node (node (node (lf 1253521) (lf 7526983236581629083676) (lf 1253521) (lf 1253521)) (node (lf 12416639155) (lf 909808493555662868) (lf 12416639155) (lf 12416639155)) (lf 12617996333166656798742) (lf 17114521783)) (node (node (lf 84628054252200188107210772) (lf 8043699237328807100446) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107373) (lf 7231889378995314442276) (lf 12685107373) (lf 12685107373)) (lf 6241820749) (lf 1056895)) (node (node (lf 1351717) (lf 88520618328084) (lf 1351717) (lf 1351717)) (node (lf 5839069255) (lf 1062947375842639922) (lf 5839069255) (lf 5839069255)) (lf 16242262244) (lf 3457325)) (node (node (lf 25841409253391) (lf 7748299120674179547148) (lf 25841409253391) (lf 25841409253391)) (lf 5436465229) (lf 17114734827) (lf 3408241))) (node (node (node (lf 5167620109) (lf 6862972507520915324956) (lf 5167620109) (lf 5167620109)) (node (lf 12416622745) (lf 84664945688598) (lf 12416622745) (lf 12416622745)) (lf 14564384969) (lf 68727731871803)) (node (node (lf 120409073901723) (lf 7822230229749414133804) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341855) (lf 945849385739436070) (lf 8523341855) (lf 8523341855)) (lf 1826911) (lf 3383707)) (node (node (lf 12416524453) (lf 88521021112346) (lf 12416524453) (lf 12416524453)) (node (lf 1486237360290627659) (lf 1098993765584617542) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 15369576617) (lf 3473729)) (node (node (lf 11879686313) (lf 1098955282677284876) (lf 11879686313) (lf 11879686313)) (lf 14027432081) (lf 13577380161132188794928) (lf 3187075))) (node (node (node (lf 26939175854093) (lf 9297996768450533867548) (lf 26939175854093) (lf 26939175854093)) (node (lf 103916399648923) (lf 129749620408342) (lf 103916399648923) (lf 103916399648923)) (lf 50033349713947) (lf 9372081034555501134010)) (node (node (lf 86322065875085) (lf 9298113875234985246772) (lf 86322065875085) (lf 86322065875085)) (node (lf 1056825) (lf 1126007667169984550) (lf 1056825) (lf 1056825)) (lf 17114587351) (lf 3195163)) (node (node (lf 128655344124075) (lf 141299189956646) (lf 128655344124075) (lf 128655344124075)) (lf 100344827939109294114947084) (lf 1925291) (lf 3293515)) (node (node (lf 133053390684339) (lf 84664945688590) (lf 133053390684339) (lf 133053390684339)) (lf 51132995625029) (lf 16309182643) (lf 3441023))) (node (node (node (lf 117110136348821) (lf 8043564129339985739806) (lf 117110136348821) (lf 117110136348821)) (node (lf 9224227824150620029098) (lf 882790194058133530) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 138003676356763) (lf 139105067049149)) (node (node (lf 52231030431771) (lf 725160913262510092) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105521) (lf 801734196858339370) (lf 2105521) (lf 2105521)) (lf 1827025) (lf 3522847)) (node (node (lf 97318390243469) (lf 107760797139012) (lf 97318390243469) (lf 97318390243469)) (lf 130305886822541) (lf 130307900154029) (lf 3359067)) (node (node (lf 101716973625493) (lf 115454224416782) (lf 101716973625493) (lf 101716973625493)) (lf 119311307415701) (lf 139104664461493) (lf 5829873772398985314328)))) (node (node (node (node (lf 1646745) (lf 8043492070646436053020) (lf 1646745) (lf 1646745)) (node (lf 3825655849) (lf 1125981278890672148) (lf 3825655849) (lf 3825655849)) (lf 1777753) (lf 139654621479094)) (node (node (lf 14563877013) (lf 8855419026968287068190) (lf 14563877013) (lf 14563877013)) (node (lf 12685058205) (lf 801730898323456036) (lf 12685058205) (lf 12685058205)) (lf 6241755165) (lf 2105599)) (node (node (lf 99517413531813) (lf 141297176592404) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101460473106039095364) (lf 909834881834991684) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1876133) (lf 3195187)) (node (node (lf 104465417232554) (lf 693631310979350540) (lf 104465417232554) (lf 104465417232554)) (lf 5436448841) (lf 17114734767) (lf 3539313))) (node (node (node (lf 112711552966797) (lf 6863008536317934354460) (lf 112711552966797) (lf 112711552966797)) (node (lf 1531963) (lf 97859890626582) (lf 1531963) (lf 1531963)) (lf 16711885013) (lf 13946306041455445753914)) (node (node (lf 119859250954395) (lf 9150395803058917769260) (lf 119859250954395) (lf 119859250954395)) (node (lf 17114325179) (lf 882803388063301670) (lf 17114325179) (lf 17114325179)) (lf 6376087583) (lf 3440913)) (node (node (lf 1515689) (lf 141297579507738) (lf 1515689) (lf 1515689)) (node (lf 120410416455883) (lf 1126034055449444422) (lf 120410416455883) (lf 120410416455883)) (lf 16711753897) (lf 3178821)) (node (node (lf 16174686353) (lf 882782497476739084) (lf 16174686353) (lf 16174686353)) (lf 1728595) (lf 16175177905) (lf 3309947))) (node (node (node (lf 10035389090458612408332) (lf 8043744272225569259548) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 138001394393243) (lf 738675005982015514) (lf 138001394393243) (lf 138001394393243)) (lf 104576584825608357357961242) (lf 9372076526007534436538)) (node (node (lf 103914386137229) (lf 8043708259921224646714) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564857) (lf 134148203790374) (lf 1564857) (lf 1564857)) (lf 17114587295) (lf 3326235)) (node (node (lf 59927477723179) (lf 141301337702438) (lf 59927477723179) (lf 59927477723179)) (lf 114912724082829) (lf 1941613) (lf 3539277)) (node (node (lf 64324987412517) (lf 97859890626574) (lf 64324987412517) (lf 64324987412517)) (lf 64327135158293) (lf 68727329169461) (lf 7895891089861657165840))) (node (node (node (lf 116560313417877) (lf 8043600158137004769310) (lf 116560313417877) (lf 116560313417877)) (node (lf 9224227823600260169882) (lf 1098962979258941466) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 138003407790235) (lf 9445872513900345131196)) (node (node (lf 104464343359642) (lf 765700456734605324) (lf 104464343359642) (lf 104464343359642)) (node (lf 46734412161093) (lf 909820588183830570) (lf 46734412161093) (lf 46734412161093)) (lf 1810641) (lf 3260711)) (node (node (lf 130304812884133) (lf 137449758998598) (lf 130304812884133) (lf 130304812884133)) (lf 8707800064226900869260) (lf 139104396091565) (lf 3375457)) (node (node (lf 134702859460773) (lf 1098989367538040846) (lf 134702859460773) (lf 134702859460773)) (lf 134704470204565) (lf 9298276040563618382004) (lf 6862900447727854010392)))) (node (node (node (node (lf 13490266265) (lf 9371657643955939688476) (lf 13490266265) (lf 13490266265)) (node (lf 3825541145) (lf 801722102230433812) (lf 3825541145) (lf 3825541145)) (lf 5973401625) (lf 1693423836756377656)) (node (node (lf 50029859676187) (lf 6641602578033813061672) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091037) (lf 945846087204782116) (lf 16980091037) (lf 16980091037)) (lf 16980353243) (lf 3187075)) (node (node (lf 125356406538405) (lf 10804838422) (lf 125356406538405) (lf 125356406538405)) (node (lf 14027399365) (lf 1126007667170000964) (lf 14027399365) (lf 14027399365)) (lf 16443547845) (lf 3326259)) (node (node (lf 3288702993) (lf 738667309400621068) (lf 3288702993) (lf 3288702993)) (lf 5436416017) (lf 17114456239) (lf 3252619))) (node (node (node (lf 112161730035853) (lf 7379535384781250838556) (lf 112161730035853) (lf 112161730035853)) (node (lf 67624193450027) (lf 115454224154646) (lf 67624193450027) (lf 67624193450027)) (lf 16711884953) (lf 140204713140459)) (node (node (lf 33537051025429) (lf 9298059827641410191404) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819226783) (lf 1062947375842476070) (lf 12819226783) (lf 12819226783)) (lf 8523604047) (lf 3211543)) (node (node (lf 163831125213227) (lf 90164651393057) (lf 163831125213227) (lf 163831125213227)) (lf 128657491869899) (lf 136354744303784) (lf 3424585)) (node (node (lf 168229171789875) (lf 909804095509413900) (lf 168229171789875) (lf 168229171789875)) (lf 185823505596499) (lf 16846332147) (lf 3416479))) (node (node (node (lf 936845490254913676) (lf 9371927859933582409756) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 105015911211163) (lf 84667093270554) (lf 105015911211163) (lf 105015911211163)) (lf 121510733439131) (lf 68727732019293)) (node (node (lf 8117414157133615939724) (lf 9150566947541339553850) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548473) (lf 1098989367538040870) (lf 1548473) (lf 1548473)) (lf 1056863) (lf 3473693)) (node (node (lf 90673421238059478307602444) (lf 141298653249578) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 130306960629963) (lf 1639378441600868428) (lf 3277139)) (node (node (lf 93091568025198314593222676) (lf 115454224154638) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 119311307530437) (lf 139104664576213) (lf 8043483056850111528976))) (node (node (node (lf 47832447000599) (lf 7822257243650597011486) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124061) (lf 801730896981180452) (lf 4094124061) (lf 4094124061)) (lf 9224371956933029609626) (lf 2089087)) (node (node (lf 270367) (lf 909815644810723340) (lf 270367) (lf 270367)) (node (lf 125908377247941) (lf 1125993373518839850) (lf 125908377247941) (lf 125908377247941)) (lf 2105561) (lf 3522857)) (node (node (lf 8707709976289488486564) (lf 76968364195852) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1695823) (lf 130307497500845) (lf 3490145)) (node (node (lf 9002857885867424759956) (lf 693635711173345300) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9002984002601856041108) (lf 17114800371) (lf 8043618169236979400728))))) (node (node (node (node (node (lf 303125) (lf 6641539521041959993372) (lf 303125) (lf 303125)) (node (lf 31339772796951) (lf 801722100888158228) (lf 31339772796951) (lf 31339772796951)) (lf 47834326425623) (lf 16711868599)) (node (node (lf 1253401) (lf 9297996769550045495326) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 1062939679260983332) (lf 8389107757) (lf 8389107757)) (lf 6241869901) (lf 2089211)) (node (node (lf 1319069) (lf 10804838414) (lf 1319069) (lf 1319069)) (node (lf 125358554316997) (lf 882803388197666866) (lf 125358554316997) (lf 125358554316997)) (lf 1925349) (lf 3309867)) (node (node (lf 1433647) (lf 666609713215078412) (lf 1433647) (lf 1433647)) (lf 14966972619) (lf 9298240007368015970476) (lf 3342701))) (node (node (node (lf 24740957921293) (lf 8043555121041219354652) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639129) (lf 1062930883168223252) (lf 12416639129) (lf 12416639129)) (lf 5973286937) (lf 2056315)) (node (node (lf 1270064576834273307) (lf 7379508371979579588652) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228309023) (lf 882798990016725030) (lf 4228309023) (lf 4228309023)) (lf 16980353229) (lf 3482023)) (node (node (lf 1333096279248805924) (lf 134151224066070) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 1777865) (lf 1098989367538040902) (lf 1777865) (lf 1777865)) (lf 16175112361) (lf 3375425)) (node (node (lf 11879702697) (lf 909804095509151756) (lf 11879702697) (lf 11879702697)) (lf 14027448465) (lf 139653681889454) (lf 3473785))) (node (node (node (lf 1216014783430656015) (lf 8043618171436002656284) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 67623924883483) (lf 107756837699606) (lf 67623924883483) (lf 67623924883483)) (lf 52232909840411) (lf 140204578660539)) (node (node (lf 85837127663781805736280084) (lf 9297996778346138517550) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499769) (lf 945863679390810150) (lf 499769) (lf 499769)) (lf 17114587355) (lf 3473689)) (node (node (lf 1053944579064430763) (lf 945846092506480676) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 59928551710733) (lf 15906726059) (lf 3195211)) (node (node (lf 102266796671155) (lf 81366410756110) (lf 102266796671155) (lf 102266796671155)) (lf 133055538430163) (lf 1990835) (lf 3359103))) (node (node (node (lf 3556974613) (lf 8043555122140730982430) (lf 3556974613) (lf 3556974613)) (node (lf 138001260109979) (lf 1125984577425555482) (lf 138001260109979) (lf 138001260109979)) (lf 122610245066907) (lf 139105067245805)) (node (node (lf 52228882915351) (lf 10805583886) (lf 52228882915351) (lf 52228882915351)) (node (lf 1515681) (lf 1099008059235991590) (lf 1515681) (lf 1515681)) (lf 106390194915959185433296928) (lf 3440927)) (node (node (lf 130303739125925) (lf 1125997774183022642) (lf 130303739125925) (lf 130303739125925)) (lf 130306155323533) (lf 132507057873069) (lf 3359063)) (node (node (lf 99517816152213) (lf 97861232902158) (lf 99517816152213) (lf 99517816152213)) (lf 117112149942421) (lf 136905641205941) (lf 7527091316375616405520)))) (node (node (node (node (lf 1384593) (lf 7600770212876601507868) (lf 1384593) (lf 1384593)) (node (lf 12819292339) (lf 945837291111497748) (lf 12819292339) (lf 12819292339)) (lf 14564384979) (lf 139654621708502)) (node (node (lf 10330573028833030774806) (lf 8043708244528061857822) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685107357) (lf 765702101304426532) (lf 12685107357) (lf 12685107357)) (lf 8389369941) (lf 1056893)) (node (node (lf 3020234789) (lf 725164212334313492) (lf 3020234789) (lf 3020234789)) (node (lf 5839118407) (lf 1098976173398474802) (lf 5839118407) (lf 5839118407)) (lf 1941733) (lf 3506477)) (node (node (lf 34637770743823) (lf 9224038646573628030988) (lf 34637770743823) (lf 34637770743823)) (lf 5436465225) (lf 16175161551) (lf 3457393))) (node (node (node (lf 5167751181) (lf 8043564128240474112028) (lf 5167751181) (lf 5167751181)) (node (lf 16711622837) (lf 90162503909398) (lf 16711622837) (lf 16711622837)) (lf 16711885015) (lf 69827243499579)) (node (node (lf 102265185861787) (lf 7896017206044386557996) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819325111) (lf 1062942977795899430) (lf 12819325111) (lf 12819325111)) (lf 6376087639) (lf 3211535)) (node (node (lf 12416524453) (lf 141297579245594) (lf 12416524453) (lf 12416524453)) (node (lf 181424653697099) (lf 1126015363751493702) (lf 181424653697099) (lf 181424653697099)) (lf 16712081609) (lf 3506497)) (node (node (lf 11879686289) (lf 1125976880844161036) (lf 11879686289) (lf 11879686289)) (lf 16174948553) (lf 1657395039200477232) (lf 3219847))) (node (node (node (lf 10035389081661512728588) (lf 9371783744745506291740) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 138001394393267) (lf 134148203790358) (lf 138001394393267) (lf 138001394393267)) (lf 67626072694811) (lf 9372081034555501002938)) (node (node (lf 103914386186389) (lf 8043618185729653817398) (lf 103914386186389) (lf 103914386186389)) (node (lf 1056817) (lf 111055641034790) (lf 1056817) (lf 1056817)) (lf 14967038111) (lf 3244315)) (node (node (lf 1417261) (lf 107762944606246) (lf 1417261) (lf 1417261)) (lf 100344827939109294114897932) (lf 16846250187) (lf 3342667)) (node (node (lf 133053390700723) (lf 90162503909390) (lf 133053390700723) (lf 133053390700723)) (lf 64327672045651) (lf 2007157) (lf 3473791))) (node (node (node (lf 98966516727957) (lf 6862999530218191224862) (lf 98966516727957) (lf 98966516727957)) (node (lf 9224227824150620029082) (lf 909811792090808346) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 138003407855819) (lf 139104664527069)) (node (node (lf 86441664369572614550798358) (lf 666609719321985036) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105505) (lf 882798990151155754) (lf 2105505) (lf 2105505)) (lf 2105567) (lf 3178789)) (node (node (lf 130304007577765) (lf 141300398080068) (lf 130304007577765) (lf 130304007577765)) (lf 130306960629901) (lf 139104396091621) (lf 3391835)) (node (node (lf 134702591025317) (lf 134148203790350) (lf 134702591025317) (lf 134702591025317)) (lf 134704738771093) (lf 139104664330421) (lf 6862891440528599253016)))) (node (node (node (node (lf 11342651537) (lf 8855148809891132719132) (lf 11342651537) (lf 11342651537)) (node (lf 3825655833) (lf 7231889370199221420052) (lf 3825655833) (lf 3825655833)) (lf 5973401685) (lf 139654218825910)) (node (node (lf 972878685320454292) (lf 9150566932148176764958) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16980091061) (lf 7453286336677250744356) (lf 16980091061) (lf 16980091061)) (lf 8389369885) (lf 2105597)) (node (node (lf 125906229502117) (lf 882794047583322132) (lf 125906229502117) (lf 125906229502117)) (node (lf 1477229061658452038) (lf 945863679390826564) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 16443613413) (lf 3227955)) (node (node (lf 3288719401) (lf 693631313126834188) (lf 3288719401) (lf 3288719401)) (lf 7583965261) (lf 16174932143) (lf 3178869))) (node (node (node (lf 94568470151309) (lf 7527091322972686172188) (lf 94568470151309) (lf 94568470151309)) (node (lf 33539064422427) (lf 107756703236118) (lf 33539064422427) (lf 33539064422427)) (lf 14564368537) (lf 1702428837122097210)) (node (node (lf 119859250970779) (lf 9371756731943835041836) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819292335) (lf 97861232902182) (lf 12819292335) (lf 12819292335)) (lf 6376054863) (lf 3457297)) (node (node (lf 1400875) (lf 90170758316068) (lf 1400875) (lf 1400875)) (lf 129207314784459) (lf 136355549839560) (lf 3293509)) (node (node (lf 1466419) (lf 7453367388276404027404) (lf 1466419) (lf 1466419)) (lf 50033618231379) (lf 1974481) (lf 3342715))) (node (node (node (lf 11879456909) (lf 8855419025868775440412) (lf 11879456909) (lf 11879456909)) (node (lf 105015911276715) (lf 765696601867206682) (lf 105015911276715) (lf 105015911276715)) (lf 104576584825608357357895706) (lf 2072701)) (node (node (lf 121506572181645) (lf 8043735281518988918842) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564849) (lf 137447141326886) (lf 1564849) (lf 1564849)) (lf 778333) (lf 3375389)) (node (node (lf 59926403964941) (lf 141303619682342) (lf 59926403964941) (lf 59926403964941)) (lf 121509793849541) (lf 68727060930637) (lf 3162451)) (node (node (lf 64324987412501) (lf 107756703236110) (lf 64324987412501) (lf 64324987412501)) (lf 64327135043605) (lf 1675407239156768852) (lf 5829873768000938803216))) (node (node (node (lf 954862087519273109) (lf 7379535385880762466334) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1548349) (lf 1125984577425817626) (lf 1548349) (lf 1548349)) (lf 9224371956933029675210) (lf 9445872513900345000124)) (node (node (lf 999903581619609754) (lf 882794047046451212) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 5704884293) (lf 945849385739665450) (lf 5704884293) (lf 5704884293)) (lf 2105565) (lf 3424553)) (node (node (lf 130303739076749) (lf 141304022384710) (lf 130303739076749) (lf 130303739076749)) (lf 8707854109071898132620) (lf 132507057627309) (lf 3408225)) (node (node (lf 134702859460757) (lf 81366410772500) (lf 134702859460757) (lf 134702859460757)) (lf 9003002018649834406084) (lf 9150688575524852891828) (lf 8043492068447412797464)))) (node (node (node (node (lf 109962438312080) (lf 6862945485923151052828) (lf 109962438312080) (lf 109962438312080)) (node (lf 8120639529) (lf 882786895523250196) (lf 8120639529) (lf 8120639529)) (lf 5973385289) (lf 2040053)) (node (node (lf 50031738724379) (lf 8043618178033072422952) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341815) (lf 1062939679261245476) (lf 4228341815) (lf 4228341815)) (lf 14832853149) (lf 3285391)) (node (node (lf 125356406571173) (lf 93469293232150) (lf 125356406571173) (lf 125356406571173)) (node (lf 14564270277) (lf 8707809066472044118084) (lf 14564270277) (lf 14564270277)) (lf 16443547813) (lf 3424565)) (node (node (lf 3288670225) (lf 765688905285812236) (lf 3288670225) (lf 3288670225)) (lf 7583965201) (lf 139654084772046) (lf 3375481))) (node (node (node (lf 918828892453732493) (lf 7527109337371195686940) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 67624193450011) (lf 129749620146198) (lf 67624193450011) (lf 67624193450011)) (lf 1794139) (lf 140204713140443)) (node (node (lf 51129237069845) (lf 9298086849239174463532) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325151) (lf 1098976173398310950) (lf 17114325151) (lf 17114325151)) (lf 6375989279) (lf 3277079)) (node (node (lf 163831125229611) (lf 90170758578212) (lf 163831125229611) (lf 163831125229611)) (lf 1679437) (lf 136355549610152) (lf 3457353)) (node (node (lf 168229171806259) (lf 945832893065248780) (lf 168229171806259) (lf 168229171806259)) (lf 120410953392339) (lf 16443662547) (lf 3441021))) (node (node (node (lf 1220629) (lf 6862945487022662680606) (lf 1220629) (lf 1220629)) (node (lf 138001528610987) (lf 909811792090546202) (lf 138001528610987) (lf 138001528610987)) (lf 138003542139083) (lf 68727329366077)) (node (node (lf 8117414157133615890572) (lf 9298140900131284402234) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1548465) (lf 1126010965704917030) (lf 1548465) (lf 1548465)) (lf 761945) (lf 3490077)) (node (node (lf 97318390292645) (lf 1062942981353209898) (lf 97318390292645) (lf 97318390292645)) (lf 121509793849485) (lf 1639378441600868396) (lf 3293523)) (node (node (lf 101716973740197) (lf 129749620146190) (lf 101716973740197) (lf 101716973740197)) (lf 119311307530389) (lf 139104664576181) (lf 6862900443329807499280))) (node (node (node (lf 47832447049751) (lf 7896044219945569435678) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107771) (lf 882795691481808932) (lf 8389107771) (lf 8389107771)) (lf 9224362949183415074970) (lf 1720445434923532350)) (node (node (lf 270365) (lf 1098966829160628236) (lf 270365) (lf 270365)) (node (lf 1026937276964864197) (lf 7748542331546732412970) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1777825) (lf 3162411)) (node (node (lf 8707655931444491223180) (lf 801717702841450508) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 44535523139599) (lf 139104127393965) (lf 3514795)) (node (node (lf 9002839869819446395028) (lf 738671705299648532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9003002017000365523092) (lf 16712098007) (lf 9298086838244058185752))))))
set_option maxRecDepth 524288 in
private def p26405 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ac0a542ef8d361a5428084ef0a9a167c1c484f705de2ce427e42ef85de0b6c5b085c508e2098c63944fd8d321a5427e84ef05d20b6c10884130c2913de2a684ef0d321a5c27b82e305b6250c5b08c41126a2534497895512ae2d1c2e1826f12b211ec4a949358d321a5c27b84ef16ba300c23d852312ee259449a897312e2254e122844f11ba2d4c46f49438a9a2ce42e6850d1273145428989431272002c4a949438a46250c005896e8d631dcc3584b398d321a5427e84ef0b8e2ce2642c6590bad320e238833c8f671e243d94c8188a20cca63fc63916e20ef263ec043008a21b263dc1e700e9024607f8065043a024263cc5dd0bd6143263bc1af00b931d6049807298e702dc1e484cf01f131c614e867897d30e845f44c6f8752126c28245af8d2616ba636c10901f131ae2f784a30ced037e08380de98d3171c1e44c678512198a632c5190605318e27484ed06ed318621684cb0746141262fc5410b4d317617a8395069d316e07f827d013e031a62cc4f909d20acc07c4c578afe307262ac41d00f60232629c103005212540654c5181fe0a1401380ca891f1a3c24785d50cc9313e2df83e9078d1ade110842909ce1adc0464c4d8862025a625c21f024d31261ad80388d731dfc35c4c4783460e7c028434b890e0d2a622c4710675310e1fa8304988316ec61fc5110a1930f628084ef07112d8e28f8b629873125c61086650f861b7e3bf86de91c316ec286485d8b821432427c51d0a192076470885d109e028440e48e19872222404e88e08ddb0bec1bd46ab8d561bb261dc5170b0530e604f809b113530de123813c986703fc6194c35884203fc11080651867024436c80c6986314841834c2f8a420c12616c101092e018c61046f98f221be260dc10118351cae168808f0e561b163d286c498571cac1684c298202024402a8c278d8a1e9435a47218f921c82612c7a90d931dfc3644c238a82167a610c289019530262e98c08983f139c35bc6c50f4a1de2353c6a70d6d1b8e3e486e2983b14641834c1b81221b640654b4987722d240dd4c198a3e047260bc1f90a3e30560378c13802604725e9c3f517a51e3e00880388e7f144c19183028d771aac35d46d98db21ef4361458b8d4e1e3a2c3c58b0a0e161a2fdc7910e7d17d62fd85090be930461798c0f80be100237ec6ab0df93036098811a9817040404845b183460e7c2d84c09850619923ddc7bd0f751cde3b98736980f173428646cb8d561b2a602c5cd039d300e17182db16ba09ba600c5cb04ce073a5ffc267015d2ff6381875a97f7112c1dd48298d2a13442824287850e09fc13d8828850f2094143884c97f30b4430e86a50e552f5e5eb80ca8ec7139c3b183da97df1a34242862f0d03139c5f7868097ef139c5c08bef8f5e1dd23e3c107093e2fba356c6ad0f8e2e025fac2b717c12fce28a811c97e3172c0e54bef898a14125f2c43307f50cd61d184c517d62f94282833508660c1a5f6c2fb09420dca5f5c49909360c1a5f4c33507111ca639482d097cf05cc08f4be587460e225e6c681179a0b425f1c22f0c292f861088bdf8b8e07325eec5c30c1d2f6e12181be97b3106c5eb47a38d561e02352c6a50f452f5e27386d90f7a1dda5eacbaf01891c2e3de870a97a71444183477d820e12a401a80dc8ec71ddc3de87628d531aa43be84e697a3114434f455b850e124c2ad815d069e1c3c3a9c77f0ea52f3e1688b81179b1c9c3d7c7c90f8d1b3636686bd8f5e1af25e5c3bb179302a43ad86cf8f3a1b3a5e3c51306092f1612f814c9787148408f4bc1851a07325dfc36d02f91c7e3d2871e977b170c2864bbb822a2ee614981fa976f150c5dac50f0a192ece14981ad05e12ec628d852106e12ebe36f82d10d521cba48ac913122a0bc24a5c4a70cf525264a4894b05e12d5e1de8b570d792eb63688bab8f121c125d4c1e700dd2e9e1978b3f967e04f25d2c5cb0a1903d608282b301e92e8e32c8b9a97430eec5cfc331173b1d243ad4b9b815218dc3698b998ee61ed25cbc5510a192e262e18b88972b154c2864b7f85122dfa5c9c54d0a192e462a9833c971f172c5c347238f921c8a5c6c54b06792e2e2a6826502992e262908b878a9214325c2c6870c2d0d2e195834a97071a1c2a4859e8d0b1a3425e868497031a343424b7f8d1e125c16880cb0e522df63de86d896f71a4c2d78b7985a21e3c3c8872c96ef0f9c1e34b758b8a0f2234fc0a90da21a7c5b9c74b06652dc63ad87b18f3a1ec25b7c165006d2db628f850c96d7171c2864b6983d61e6e2e381ca8ecf1f243b3475f87761a863af85db0d421e6a5b3c6ff0f071eb43c1469d8dfe1a743c1856296cb14840f3811e96c707e408f46bf8f121afa5b0c5c5168d2d7634d86970d2a0bb416d854916ba172c3268265032a1682384c18d027d1a8e351870896bf0ccc59f813e96bb170c5a34b5b81c602a402486cd0d5f1ebc3574b598b9214325abc7af0eb11d263ce874896ab0d6c18346ef8dde1bfa5a9c5d30ba22d460de8b4f96920eea5a6c7730ebd1d763c4875c96970ef40df8b498ebe1dcc38d4b478d321a5417482db04221842377c7ad0ddd2d160ea81bc96870f9c03a4b418f121c6259fc707167b1dcc3a64b3b86820cc239ac7ad0e691ce63d787388e071e743814b398826183a379c7af0de52cde1cd81a10b5d) (q (ReplayFast.packedGroup 6 0x19ea36cc6d90119177e2ef82970a1a152433c4d3d88de0cea687c36d0605335e0a482b10295324e2d985a2990f126c25083c698df16cc2c242db85b6335a5eac2db17a9318616d8c86989b0b6c649446585b611923e3c2db18991dc616d8c6e8a0b0b6c630433585b60cd2178c2db0f8d0bbe16d877084eb0b6c282427385b60bc2100c27305a609d20ffc20105ba07fa16dc2db0a160bbc6874d3b9a56226249cc09d10990b6e16d89391193152c28648c7918e232431488c49a731c740de4d3786b61cfa69ac157027534ce26082ad0d0134c615686828fe3204c03c87f0972f170c5cb4d2f8f5e1a0a696c851111a026c469486788e602c2432c157174d200e4018867013e21924a4c55104d2052a3a6c6a70db91a5611084290c3a16bc2c587a685db17340e642e9969a0eea171c247027d0b6e17682e905c60b6c34a874d05de25223a6c6950a461d3261ec20903751a6e1f383068d2b04dc17682db032a1a6c34a8c3d0b492e1e2e18b8699f7154467d4d2b91be026c42d4d29840a1842693c7830e89349622683ba9a471a943bb4b3f967e0cc2690c0cd0079347e19f803c8d9b038c05486cd0109343e34d86951a1d347643f887300fa1fd2444c6291111346e1ad83389a1f343c2d04d1982ca046a68bc0ef0d56139a68ac5411a1316ec6844d1384d213ba688c5410a193236646832e99eb33d42d64d0f85da0b6c0ca4d0d81c60122685c7b30e09342628b850c9a0f08d43264d058a8e05ac0a44d038a361432680c7bb0ee925c64b8870699ff0cfc1974cfd88960ef267dc269029933e6131814c969f2d3c0dd4cf78a46252267ac58b0f9d33ce2a28361067133c62a283388207040c3bc87770d4e1b1402982cb1815036606c80dd052a01ca677c49908f933862e58ce099db0a640c04ceb8236053c3984ce98b9211cc1e34ce782360474672c14f03a232da671c7bb0e5133860f381cc99bf100c1e583c499bb14542864cdb88e6329a66cc1ad0301335e14981a505e1335632a864d093a32e2669c5bd0bde194a668c3d10bb5333e1e88a12999b0d1c1a089a298bb172c0f18c5c9997047408d81d1029e06ec27e813a999310dc04b4cc782620472662c14f0235330e3a48330986b053c61a41ef825e07bc60c4cc1875a254a65fc7070e362eaa646cc8d0e9d32f612085009977195432582910cf532e614b867a8de31bc4381813c996f04f427e81bc996b0f8c1e34cb38a3a0f941834cb18b9232be2a48c7688cb116c2328504995b001c5044cab8a3a0c0a654c3e50789329e2e483c897ab033459c80b100e201d412a8261020a2f52652cb9f0779328e2a48c90994307440dd4c9f84ce2ce264ec33319372e741dd4c998a92213a64bc6570abd325650f82351671324e058810701a61412648c5bd187d2fbe2268bee8d631ac43834c8f86462f1a646c6a30275194611087268c9f1944285864e99171bac1684c898b9631da643c513178e0c0c21584a10a091bbe377813a98ef144c2864c7383aa06ea638c18d027531b62268331077631ae19f83cb1861319e0dd871d0f0d317612781cc98b7162c2d74c4d84aa313262ac7790bf60c5a626c26105e1311e0f9811e987318ec2864c35846a04f2610c7a10f761982604c1bb0bb2300e3bd871286d70dac1834bf5857203e25f7c333173a25ca5f6c34116a52fa614d867a97af061c09d4bd5845a0bc25ddc2410e612ece3c08562909f16f44274bab848206f409e81d1029e047a5a3c549168d2e66146818096ff1aa43e84b6d83d22d725b0c157068e158a5aec5cb04ce07325a9c44d173e25ca5a3c5bd16d92ce606680b4966f0d1c19749778e3a1d3a4b9c44d077925c659e833292df033403a49658b5a162c3bc495d81fe2f5a3e4c0ff17a91ef61528bee8d6f040435b47ad81fe30e23d2c22517e91e762488c348f2f03fc5bf4091884602423c8c10118a91e262468c5c8f0b1a3c633477f8d2230223b9c0ff18411dc61158bb28e670894108461d8d221872064c0ff0191031e07f80c6818b03fc06240cb81fe032a341c68d0d0519fe346867e809f040c027461b8d22186a02ac10300a9014608180508b571a4c2d5408d82020232045c1010115023e080808e8cc31a3c33046658d1e1992331c68f0cc516b634985ac8e231ccc38846e18e661b823a0c77f0ee11c963bf87408dd71dfc375471d8e4a1c7236ac7250da91b4e3b986d28ea31e443a8470d8f221c323b4c7a50ed11d963d287648e7b1e9439e476f8f7a1dba3b6c7c90ed91b463c486d08f031e743c2477b8f5a1e5a273c78109cd1de63bd84e68eef1de427347758eee139a397c77509cd0b4639782d08e5b1cb416840ef81fa03ba078c0fd01e1014e081805281e703f40794959899e31b24abc4c517d11a5e34b8c6a92ab1a5c6384953821631da247c10918990a0e141848e929b040c623494b8916316a2d8c6930b61250e1d48bec926b1a5c4a5492f84562eea06dc10701b50176085805c81b3041c06c40dd820e037207cc10501f11e8e3498b36812f042404b467b8d2e19ea07bc10501ed19e634b86788cef1a5c33b46758d2e19d2339c6970ce51df614c877c8e9b0bbc4ae46f78f4a1bda398c1bf09fa04f2393c2d109ce1e8c39847198e4e0b4234cc2d10e661cc2280c1bf027e13f65d5871889ef2e643a644ef8a8e) (ReplayFast.packedGroup 6 0x41c081885b081713e41708d3e839318f46204103820a041c40a82a30fee09fc0818859044210a4347810702161f74027810501f618743cf87ab0f5e1a640cc81a3105e215c2ca867f1039040e32b81030c9e013c0838105102a242c07189288207041408388150fee013c302883b00fb01e43438928809f041c17084f90c4e19e402781030bfa1814301840b0882091412387f700fa026c6958855107601fc0e4407d820a13e417086270cf2226443a889300fa07264928921123e19640e4854d0bce249a220c10509f20b8431386791102237c46c88cf00fe249432c861f124d102e31384f905c219e408280fb0212110422784490cba1c84415868f0ed602743f78d1d10fe10743bb876908151dae0828107101220d44228079042e1074205876b0d96023a32ec105020e25e2081c04f09f20b843138679020a041c081865d12f3028404f862d103519760858107127219743f7809d0fb60e7c1c988490b26210232ec65d0e41257e08581050fbe068c4414939820a041c442809d109520ae082810712711fbe08581050fbe0e7c1c988830b2621ea390c105020e04243f7809d0fe91976224844101f6231a11cc94d01760232105c10b01f6041c084884710b621643ee87f310ae08e411f868f044210a40d1839f0d321eac3ca861b0cb216b2081c627009e13e41708679020a041c0818245047208fc32e820b0977216404d889684171fdc08580fb020e1a4411084290c3a1e7c3d387ab0e42162c34c895f118e25e404d84bf0976039c3ee885310aa082c0cc859d0c1a20aa4bcc10b020a1f8c6d88199112a1654436495f821604144af809b0fc636c41c988950b26223a4afc10b020e1f746d8839310ae164c429465d848e13e417086270cf204140838d2310b6196c32e897912be37e62a68c409a47026c24b88988fef041408381090fee026c3f948c78d2208842148d230c39040e085810501f6041c08488810fd6237c42387fd11ba1a3c24b8221085218743d387a90b1636c446d859311aa12fc1c986a8809f13e417086270cf2042c08280fb020e042440e868d1bee37d444087eb11be211c3fe84c1092e37e40d1819f0332236c44f88c70a6214cc2cb88dd11a22354214839d00861de408186a70176013a6fcc107108e13e417086270cf2237c24b8289020a220426082ad0d1a03ec5e781051102130408487fd02161fac34680fb043a088444f88dd0a62236c1cf85350b5e23443c984270d51322e02986a70e5903ce03c8217191603ca6fbc105020e18bc3158d3a9beb04140838629127324e444345e78bce14326f9c1a50309127e24f80da9be309340e64def849607321a7c00300160d3a6f6c419096e139a6f5c553067137a601a8d7e87e310dc1fb43eb87d60fc413a4de786b20cea6f2c29b1bc706940bd4de18b86150c32a4bc98faa113c5e44ddf86760e8419e495992b210c416a80968d37148434d4d5f84c6079c0e381cd0a16142467c814b023a069415b81631abd377638b875b037a0eec0e883cb00e9320e64184710a160f226edc1cd0446073a6ecc14f046a052a6ebc5470a36360a6b4c54f1975354e157811f1ad23062653c3a10b92321c2e48ca71aa60f1a6eac3dd178d096e12d820f039d374e1dd8b7196e218da6e8ccf1098a0cea6e7c50309f20dc44984dcd85c20bac0be8dc49b9719643af4dc98a0613e463b850d0a1e0dea6e3c65907ae076c2ed4dc58216041c01b49318216041c01c492d925a148c4984dc38c3e17ca6dbc5c50a1923ce6db88f299ef171463b495b99ee256a6e0c6c518551b6616082c30db2032a6dfc4c1055a03c26dec2890cc136ee288861f0a7936e60858109024a007a6dbc52311f536d60bb811e9b67079c5f947d5889e0ef206fc0af093e037a0c1c7e100f21f520bfc17f05be060a6d8c1a3073e16ba613c2210852023c61380529b5f135407c40f58b9a36bc07a81ce9b5f173415c8d6701ee13241e44175889e0eea0b7c17502de09ca6d6c16d02e609ca34bc2970d2d36ae333864c9b53153c5de4c5798ae17d26d3c407077136961b081770075368e24e86789b3b05946ce4229845209ca6d0c515172d367e28f88e09b3b05240a58cd71b0136562538d949b3705940b3837a9b33154c15b82af0299365e32786550b7a19ea6cacd430cf2364e148814a9b230ce42908c3106760c0c21984c509320e8c13a4d6f898635ba6c0c1651a3235dc6c0811e9b1f19642ed4c9d889632726c6c44d1939362e68086609b07052c0a4811b023e35ec1458d829b030a2c6c04d898a9a05226c3c269016936162a98d630292360e1588d81834e09ca6bfc4a901bd35f625280de9af7047c115811a9af304b408e4d7782ca3464115811e8dab1b543a74d75894209d21bcc11b052604721bac37909ea0dd26b9c44b1ad935c62a6814a9adf10b43b84d6d86662e741de4d6b84a6052a6b4c2251ac1359e15c8d65899e03e26b1c553029535860d6828d04e5357e11282729753041c0848ba89abb041c08480709ab707040574d598b9a0f126abc5830b0a0a5c6aac4a70ced354e2158d51899609d26a7c6870c1d35362e581cc9a970acc26480ad01ed35262a7833a9a8f18045db4d45892e1eec5be870b0cc60324123815a99e30d646784d43853615fc33c4d41887a025a296c52d0a1934fe33c85491922))) (q (q (ReplayFast.packedGroup 6 0x8e408184af096621fc301881c8e33041403e804f020e0b8427c868d0d1e23ac40e8719110d08e6082807d017a1c84211842710fa21dc3b9852f12be0414441876b02161f7c02a86b904711dce082810b0fbe041c404850309f2008401486ed10f11dae082810b0fbe0a9e1cf839d110614bc43b4103817a0414083807d1012122c08587df0e4203ec354877509ce1f0c37d8b7d0d761b2c08188830a6214bc42f8877033e08743f74103817a0414083807d1012122c08587df0e42013c170850309f216a40d181030b9e19ec41587850aae156443c8803054e21f437c886f043630b43f780210dda21da37cc10502161f7c37c802100a91be6170850309f20bac0c2837b0a2a045417d853a854f0414083880905c20bac03285d50ee621bc0108185021a045442f821d024d040e082810710120b8427c8dbd110e19ec2f185e510fa21bc10d884480fb042c08380bd013a1f6c1538849073e068c082807d103a040c25a804f0def1a0c62d87ce854f0414083807d103a1a34081810b017a027425a8721009e042420586831056193c3e687d10fa612244bd86a5054e24e435bc5310cbf14bc00f42a78216041c3ed80fb044210a430d86a90cbe0e4c34c88410332165c416407d8216041c05e809d0fb6013c03e88490b2a20b40208687121501f608380bd013a1c8402782a71272181403e8834854f042c083809d0fb60e7c0d18693096a1c8407d8429054e041c17084f90912213433c863d020e0b8427c8489090a21344218c790cf50a9e35482398f2616ba081c10b020e02f404e87db0e42041416282ad01d2039415482a7103a20b441a85950c0a212449c839f184d02f608281070206220405e88db0472092615682a9103a16544624239820e040c4238105110202f446d840b1a560a2424b81090ffa092446e842904421bdc08587eb009e03ec11c881d09821a0c3e887d30d521a641c98199050323542cb88c48473042c3f58105110203ec2ca8593118a23540cc84bf07261c9a0e4c4c11a61030e610861a817b042408187fd0492237421482210dee041c423810b0fd6041444080fb05c213e40d1839f017634ac33c867b018602fc05e80c11851030e0828881020e0ab40e4881c817f08e41cf81a30e4e0b4405f80c30d721b244a680e3011908e60d182388177068c2148221051202ec11cc0ed01d6039c16886b90d9208e205dc289092e0e7c0d1842904421c9c27380e901ca1aec4a680bb0d6d092637b810302121ff4083884702161fac0828881009e03ec17084f90502092410e82170436227c46788cb0a62181446d881d073e130437c867b0a6a34ac4688497084e34ca37cc1090ffa041c4238105110203ec2e785e90bca235c69584910846362a37bc103020a2204027810705c213e4346868f11d6207438c8d2a8493040c2968281049204243fe8107108e042c3f581051102013c07d82e109f20bac168872918561ae436487230f761bdc468876b113e024446b86f90cf634ac29784970f0a049c46d810d073e156402a88b9004206123b5c1030a5a0a04124876a8a5b04144408107055a0a9c40e8605119d0a060838103108e041444082e109f20a0414488cb0a5a34aa3b5c1090ffa041c423810b0fd603ec16887230a6a2342391c6c90d72109c3f746f98b9e178c69584970cc1092608587eb033e068c44f853111b5040e027810b020a03ec08387f70206026c13e87e304921364271841d084e10a4449888b112e1644301881d0bce182c34c819f0346218429988948c17041410e853510c1179e3e986828b230414083829f054a21d4220c6051039092608281030136042c3f1827d0fee013c17380fb020e0b841248861033e08742c8881d0bce2254349839f08820a7c43a8605112e182c614805500be018c35a88710d4a1bdc30d8c4b0b9e0434101460b843a067c082810705c20bac01080270176200c60581850d8e043437c8c4a888308740cf82d108821ae43b545e7821604143f180fb0b261654447886d072631f415088e7191516463fb821d0216041404d87e3033e09f407d868d054a110434c82d101761f4c35c805509b61a0a124c1050206026c08587e30fee013c07d810705c213e42f382490586085c110821b10ea225c4388531112a0e7c302881d0c0e224c25c86830fa21aa4691852d8bca19ea124c1030136179c08287f7020e092416282a1053e0a944368875103a165444a87230b36348c2c8888b0c1614b2391c2e109f219e438cc1c90cf5164608581050fc6167444785910d8e17be2c58db08b23042c08287e3073a03ec3f786bb1bda183444942498206026c2f3810b020a1f8c02780fb020e0b8427c82490332068c43688950b2214cc2cb85951116223c40e8d97073a12f433c86831a462dfa124c1030136179c08581050fc609f43fb80fb18560b4436286b90fde222c1248535112d0926081809b020a216443887f702161f8c07d85e704fa30ac36282d10d721fbc4458533112a1c6439186990f8a0b8427c82490cf617bc422889090b303ec081809b0bce09f461586c50fee018c605484580ca302a124c10304fa026c0278105020e0b841758d2311321e1433085d30ab2173c4388803125e04540db817d026e09223f7c39d0f57302c3b5c0bb00a9179e08286930d22225429888968883067c6e08c0a8207) (ReplayFast.packedGroup 6 0x3b605d808d0182042c3f581090e3201142aa80fb0a5a155c47486510d6e236a05dc08d0182042c3f581090ffa04144408719008a155407d8107059a085c110821b0d4212ec4658605103a130405d85e50bd21eac46b84970846019433287ad0f86009c01486a9117234b41cf857711b502ee08487fd044212ec10b86a1043a227c165804505c213e42988d4711b619dc05d87aa811b04243fe804505c213e42e780ed11be19dc046821704421a846a384ba811b011417084f90b9e03b446f86770a8604243fe84ff011a017c03288d708020fec28c8b58811b042c3f5808d1172067406081090ffa1c6407d85d109c6137c2148c5109761b7c29682d08ba3042c3f5808d1172009c0ce81090ffa17442708c288ba3042c3f581090ffa023445c80270182306a076c10b0fd6023445c8027033a04243fe810511021c6424b87ef097610a411080ed00be1e5c07286d881db1fbc25d85d111ae174c46581090ffa0884076810b0fd6023445c8027033a173c0608719008a155427f82e705c213e41018401021a0bec0ae88d10e461c3a3f7c10b0fd6023445c819d0176236c34780c102121ff438c80fb0a5a14c4297889f11a2087439182d081db042c3f5808d1172067405d88db11a603b425d85310a5e36e444f40ed82161fac1cc808d1172009c0ce85cf018204243fe810511021c6427f82e705c213e42e985d10852088446588d701da017c1018401021a0bcc2ad40ed892e1a3c3cb80ed12b902362e780c102161fac08487fd020a220438c804505ce0b8442287ab0d1e125c14082cb033e068c44f88db0a6215dc25d88d30ba610a41cc802911960454101805f0196257436d80e70d8a0232140c8450f56042c3f581051102011405d88db0aee234c1cc80290fde1a9c028804100860a023f7c10b0fd6011442287ab0176236c2bb88d30052159c2b880c102121ff427f82e705c213e436e8c53185a017c03288cb03fa235c60383fa8177125c34780c102161fac08487fd020a220438c80450aaa03ec08380bb073e12ec29685b10f261e542c586b90d321fbc10b889f0d4214d430288d1103a109c2608778908b030408587eb02121ff402282e109f215d42b5857f0cee15ec46d88d30052125442286dd0196017c42680631195213617382e1174a07f2422c10b0fd60e7c0d180450aaa210e2c585ac81831c6402282c9050a030414488b911be15d446d810b0fd60e7c022855500aa1ae43c985ac906b041c08587dd108e1c64022819d0346209c2ba8807820a041c42b809b11291fbe10e805501821a6225dc719097623723d5c719020a041c69d47a9854a1a0a25dc105020e12ea350c719020a041c4678873013a20d21dcc1d50d420ee23b9c50f0b6614da3b5c6870ca915e62a1857918711d3628785430b662ed437c863b0b011c660828107016624b237dc54717691be62a085b30b4119862e38bb48ca3068c1cf8b790c3518f62d980448c5b15045da461b834616b22efc1a3073e25922acc4290ca1155e2dd80450a67145c688440b8a8a0d8419d423981921d3402a41038b86194a061c5110c3e14da022c105020e02cc022892c817b08842148bf880fb01f4316862b113501f64448880809f017c063404582160414083804f017a0114050809f0fae01f440b81a3073e030c081881d054a1bda081c0c3020e02f402280a10216041404f87d700fa205c1cf869301f60b8427c81031b621e4c3548489090a206c40886790cf618f463c4103820e041408487ed083a10a440986031031030e08380bd008a027c050810505c213e4061827f04f2206c403867b0bda177a061c045017a028404f8105020e12cc40e84b1101e167440282a102121fb425788130c062064110810b0fae01f440b839f034603ec5bd407d817a011404f80a1020a041c03e84b3096220742c9880e80fb02f402280a1013e030c03e8105020e102c40d827f09121a3c0858109009e03ec35484e70eee1f0c37d86cb0e7a1984081880b06320bcc11c88190a62007a11cc5cf020a042408387ed09fe13e411085d11816303c40841038b9e030c08281070816206c08587d702121fb417382e10a5e14cc40c88010442174c0cf8c4b100e302c086805f0405030e0828109020e1fb42138429101614bc40c407d808a041405e80a1013e041c205881b04fe1a3c08587d702121fb402780fb09b60e4c1ce880f1016164c2cb852f103a201440c82a5033208845e64045817a013c085810501f6041c17084f90e4201f440487df0e32040c49c8221008a136c1cf8393110621ec2c985971a7e2074435882b055606641448bcc808b02f43908103127210a41108719020a041c03e88090916042c3ef804f01f6011440e84b30d52139c3e88683058a155a022c719017a1c84081893908520414083807d1012122c07d823909ce1b2c35d86a90f52088408587df018621ec2ac8595081621ac30d882b033201142e887ef00a221f43b988768ab3041403e8719017a1c8408189390852041c404848b01f608e435487931106257c2d745578d961aec3d5423980fa041405e84b110f6030e2c9807d12be041444180bd0e42040c49c84290442041c404848b02161f7c027840b1b6220ac3c9878d05121ae43dd80c30f0a17442e985570ab221f443788790df2200a081c719020a01f405e81070ed6)) (q (ReplayFast.packedGroup 6 0x41c38c805101421fb408587d7033e08740228555073e16c43c987950d721bf402a8003024d02ee31787a880f31c64028808d008a155403c85350182042c08387210fb6212405d883c8183014438c80450aaa042c0828107021202843eb87ed102e202c05dc1a3073e16c421387930d721c9402a80050631023608281071272028440c4079820e01e4298884a80f3014438c8105020e0284298881880a31c64085810700a2211c3ee80c1033e068c41088070176011402880c10e32041c423810b0fba068c40388350f560674413857710a2124c1cc85710ace067c41082cb059e041440a81090fe6155407d82d908520234047807901ce20ec35487330f861dfc0e18832811b014406088350f56041c08587dd033a209c0228719108e068c403857710a2124c1cc82c9059e041440a855501f61b0c36287bb0eee198c25f808d10a503ae07180eb183e023a060c105020e014440a81090fe6042c3ee88470e3203cc07680e30082010c41788530b3a057416382791066030425d8429011e041c02880ed020a205408587dd008220bc02188530b3a211c38c881d039203ac1518d2f0d81057608281070e32014407980ed102a042c3ee8041105e010c429859d103a1a340e480eb01c6211c15181090fe603ec10584bb02ba2f32105c42904421caa0e4c0f305c213e40e440ed81e60b8427c80ed0393189c2ab86768387070c28640ed820e042c02887dd01da014c35987af0d72211c0828815054604243f98719039212ec613807900f6039c41d88550d06183440e41c981e6041c0288847020a2054151804501f605740e482d104f609e441388330ad615ec06085fd0a1907260838051108e1c6402281050d261a344758807103a150c31d856f0a190576084810700a21fcc10b821b107620cc30280c081e703b40838051108e1c6408288150546042c3ee815d09ae082c079881d0392014c69786b2839301440838105102a042c3ee804310a60104417871901e620740ae820b01da211c02285550b2e072467a880681e7041c0828051102a042c3ee823f10a603cc020859d105d03ce02881070f56057408284d7108e09fc34780ed102a0a8c08487f302161f7407d80f2847f041c02887ab02ba041426b884704fe1a3c0768815054604243f9810b0fba03ec02180f381e620ec30284bb0442322a105c7ab020a041c028881502161f74022865b011a214c02185411a1224220aec10700a2211c3d5827f0d1e03b40828815054604243f9810b0fba1c6407d815d0c5620740468853008612fc07985591076181425d408d820a041c38c87ab00a2211c315881d008a02342cc820b0bfa2ed20aec10700a2211c13f868f020a205415181090fe61c64022855501f6198c3dc87c50f5e1a6410b8221107612ec302881d09821a0a076c10700a2211c0828815054604243f9810b0fba1c64022855501f613942708399073e0e4c696880710a615dc2b987ab050e023433187c50d3208741108821017714c425d408d8e320414083862b00c3164c40e40518e3201142aa8105011a1fdc04d80ed02ba02ec161823f0b2212ec21480510f56348c3c287bf0d8a018460540518e3202343fb809b01da057405d8591097610a40828107054a2074150886d0476042c3f1827d008a155407d8595100e0e7c12488030afe22340148495069e1e4c35c87530d5201441a683830b3a223a1a7c10b020a16c43f14249873e009c0ad870b0f1a16b20aec10b020a1c64046809b0fc6011408386930d1e201c44c85730aea223401f802911c903b608581050e32023404d87e30332068c43688070b2a042c0828719011a026c3f181a3100e0114083819d100615dc44680290aea348c3d585710ace09f43fb855505ce0b84327807d0f0a24043e184ef02ee1b7c4b08c53185a0904286805f10e2259c2e082028177041438c808d013609f43fb80fb020e0b8427c80bb09b210742118429084e224c44884bb1116180c305881d0d32179c3138df70bc619da05dc1050e32023404d87f7008a155408380bb042e088410d8875097621c4302881d01821eac6918df70f0a1f0c07684b90c0e224a076c10b020a1c64046809b0fc603ec354839f0c7a201a060c04505c213e42f280bf9bc219da05dc10b020a1c64046809b0fc609f4022855501f6041c39686990e521c343a8858b0f8a02ec05f80c10e4e348c24a8d2d0ae6194440340c18e32023404d810502161f8c13e80450aaa135c2d6880701821eac331807d0b26165463e888e8183042c0828719011a026c3f1827d008a155408385750ae6200c4468027069e057205fc0fb011a09f439480bb0e5a162c353810b020a1c6404d87e3008a15540838051004e00a44018d2d0aee186c40340bb8216041438c808d01361f8c13e80450aaa041c1cc839f1a5a201c2b985770f56200c0138d44811b011468a81090ffa03b425d84290d2202ec060810b0fd60414440871901f6023446d81a3073e02fc07480e5184d023608288810e32041c124808c8503170c5db408d81da12ec34880bb011a030408587eb008a155407d81070a5a1a6414087c51172009c47f803f0ae61eac24b86648a5b04243fe80ed097610a4348808d0182042c3f5810511021c64022855501f6041c0ce81991172231442285770b2a1eac469881d092e19941cc84c11a01) (ReplayFast.packedGroup 6 0x70e14c8de8833b146c6da415d857e36ba0adc5191a1d049e1198d4081f7129c6a140f38aa60532076c521060503ae255895481d30a6c060c4a30cf102fe2d98538814315446b5409d890213a423f408d884a1872045c49d0ced01f60d2819480f305dc08d4061833616ba028c1a7008b0adc0ca402b84421872013c105020e01142aa871900a2018404f80a100fa207404e807909ae136c258880f004e206c13f86630f82162c083810b020a1f5c2c9861b102d009e08281070e3201f440e805100c2028404f8045013a01e422384db09ae009c08487ed0442042c3eb86910aaa03ec04585430c7615e4286880d0af6200c01f802b11fa0d346b1875511ea08ec046408b85c213e4045409d85c213e4313865d0117345433b4079820a041c38c807d103a009c0288061013e042405087ed0852042c3eb8691008a155407d808b05820a8440280bf00f2206c33187c30d520e7c2ca881680f3011401386910e320144030809f0142041408481070fda10a404582c100fa207405f80c10e2208ec162810b0fae155407d80790ef2162c074880d01d6027440140eb8056056a074c0790aaa041408380e8817f041408382e109f2122424384851036203440885690af231e433b408b820a041c38c802700a2018404f810901421fb4214810b0fae1a44022855501161e5405f880304f6067406084e10912121c40d880d01d315cc2d6881681831f142aa810501f6041c273866300f2206a05fc107021604143eb80fb017e139c1cc839f101a15dc40b40bf820a041c05f408b804e1c640288061013e0414084810701421fb4110810b0fae1a4402280fb011a200c04580bf8912121c40d857f1019022e38c8107020a014403080a101f6009c348809f02161f5c08487ed044202344018429008a1554045881b013b15d42ef8816811b09ec0ce86988117009c38c805100c2027c0828109020e02843f682210852042c3eb8691008a155407d827f0cc61a643e181a3033a1aa440b8803073215dc406407d804e1c640288061013e0414084810701421fb4110842902161f5c34880450aaa03ec31784b3054a01f440d848904fe198c3e187c50d521a641cc839f033a203440b8577100501f603082a500a212cc31780270e32027c0828109020e02843f6822102161f5c348804501f601f4243880d0ae615fc40b8803034609ec5e6407d808a1c640288061013e028403c82a5096618bc01381050212041c3f684290d2203ec3404079820e042c08287d707320e7c4068573102d01860228d15008a1c640288079013a041c08587db00c221241cf81a3004e1c8411084290aaa01f4071808f10861b1a03ec10b020e1f6c1cf81a300a61ae43c985b080c3042c08380510e3201e404e87db096a009c390822108521a44022810501f602fc030881f00fa139c35486bb0d961f0c0608825033a023441f8573011620ac14386290e4e207415485951059030605f81070e420884214855505ce0b842ba882b0efe20c408a820300be302a046c10b020e1f6c0ce802b00a9022e05f8555020e15dc2b982870cc620aa03ec0510e3201e404e810702161f6c013872104421a44022810507320e4c41f88410aee20942c9819d103a0ab403e808a80c3011438c8051013a02fc08581070fb612d40138721044210a4348810501f602341cc8393107e21042b9882b018218a403040c1813a041c08587db01f61c8425a80bf011a0e6441f8573105615dc143819f0aaa022c33180e50f7e1b1404740bf820e1224243882b0ae620fa046c19f01d6139c35d80528117042c08387db0aaa03ec2708399107e15dc2b9828710561a643e2866280f3041408587df0e320114083807912be06740cc880310d615dc43c83990b2a022a03cc051020a041c404848b02161f7c01387190e42088434880450aaa03ec03c881d00fa022c1cc839f072621e4441887b0aee15cc2cb8803105621ac14286630556338a045c71900a20414083881d00fa12cc404848b004e1c842148691008a155407d82e109f21aa43e18785017e20aa03ec2e109f2189c33b8df480f3014408281071012122c08587df004e1c6439084290d2201142aa80fb00f216cc2ef888280f31c640288045020a136c2aa80790b5a16cc4414079820a12c443d8449020e2024245855505c213e43c687bb0f0a20ac33b85790b3a1d32013c0510e3201142aa810b020a03ec083810900f20274245809f0fbe1fd444280270a6a14c443b82a71106257c21386930b621e4c39186a9042e12cc22086a0804f014438c8079013a041404f885f0aae1c640288079013e0424082809d02161f7c0cf8885008a155408382a70116015401080270052200c43c857f0ada372441585fd0c0217fc2e1807d1a3a24a2045c10502161f7c27f82a702121fd40cf821d09f21ad435c86c50e7a1e4c04885ad10fa220c2978877084e0c646088c0a80f3014438c80450aaa042c083808d0aae01e406087210fb6022c074839f073a2124297883c81d3042c08387db103e067c07680528117042c08387db103e067c10e810510120b9c2aa80fb05c2038c07485b310921a4c2d886510f261e5436486fd0116049c02f810d03b2080c41840ed8216041c3ed881f033e042435c87930b5a197c42440c180a21c640228105020e028440080c10b66205a060c1050212)))) (q (q (ReplayFast.packedGroup 6 0x8241208005037e267438d8b4d077610fc19d864b0caa102c14889348c0b195c3af45f58bea181428a86348c0b17d43028b288e6f07e4386c13117e518162a58c41166a0f4456b854b0c0a08d41208afd000a052c4e281650c6b002c5514605841225d42a58005037e271438d84970e6e2d341dd843f06762e3419f835f070e0be4005827506262a8c31081310a7917d630285150a22223428785110a2a1424122844f036e226444581750faa08241e88403037e17d43f18717107a1ec431c87dd0cfa185c386860e8c0b091422786051122225c2b8c61f0b7609142278175069e1d6c3b081d10f621c7443f81bf0cae08142b88634912f0f2c4424891848a2c9c1e881750ec21c740df8209159d18162a588e10c09107612281750fde1d8438e81bf0412273c20e89e08c0b091422783b51122225c44c817507a22b5410481bf000a1c5c4e18703102e2bec384860491331d6c3b087b10e3a06fc10487f50ca22b5244bc89507a2001442f89c2912b09140ba834f0ec2074438e819d037e0824449c00513492246122888b041206fc38d8b4d02ea0f44447c00b1541223654d841d164d222e540841d15a9222607182090e651fbe122844f0fdd22162dd85f710c2074432b8883837a1b6636c863691032b5c5518489166921fe2dd8dc290fb154440c487b8a4629ea43cc1f9130d1fde2a787f68e43153c39048778a9a2aaa43ac44b06822cfa439c1f9198d21c62a588e090df1514620486d8e6204c466248618b76187c2f847f58fea2932142c5bb1725039e002899c81cb171c5ca40cb889e091c3ea8bc918fe1d6c07280e70d9e1c0c5c080a7027a00143e5828516fa032a42fc13100f1216e2a0858890b3113c59448538a8e214a42bc17716c521562d9853a90a705ac1b0858490a316f45db484d830e08fa425c3431355212623c80268d9b08243664847893a1602054c0e3015121162268c9b0a59210e19d802706ba09d2220c44b04862d7a20ec3d1083909be16c84f905c209bc2204841889a2b7a41fc54916b120f60a98bba9077241c6ce897c906b08142b8483382c6311a418c54915bd20be2dd85f78c3e17da416c125030e048a415c175102b1d6c40a8760903b05945b14817902e2072413c165023d20962dd861f0c1d17ce228833081d3187c08f85f701d217ca410c54f1749207e0eb8d8e903b15346ce481b894e0dea40ccd9d102f05946e248158e061c745d54811848e374a407c50f15f11f8e28a87e2901b1444544480b851607f2051c0b901452026276837086df2d9c2b0436786ce0dba403c153027517d62878511166107de0fb85f4900b11d420546d586621b5405447338e6606fa400c2d702f91ff60a78bd68fef11d419d47f584122b4a2f6c5ed0c991fce14d864c8fdf038c5e547ed975e314a3f5c24515f91f8e2888aa08fbf054c38747dd8a222bea3edc18716b51f5e2268b3a8f8b0f541dd47c386821eb23e0c52314650c3e4b9830f06651ef620389728f77054c120870f09fb13f45a247b9848604fa3dbc6a500551eb62268b9f0f570f4469247a98a462a0a3cbc15702791e5628989b88f1b14442898b208f0b0d5c6b4477f87a2369a3a9c29902951d361ea8da68e7b2abc0ac899e8e6702a4369871a8e5b054c570472b8a4629f2394c00b001227fa391c52315091c8623a833c8e33090469c412d825a07b408c47118cb23342387c24102791c363118d9904211c2e122844f168a1b6432846fd87da1b1a36fcb4109111b6638e87b68d93196446646c786420c02361c26502951b062038bee8d770f441e98a288d7314246f746b7806e00ec25480da86df0dbc13a46b5819a01c2359c3f71ab91a86284850704ae073c15b814c8d1f092c149814a8ccb0cf419c84c3093611ea331c29302f9197e05c80a6880310ac200465d8896372a32dc3ad06e1194632c86368aaf14242ab464f856e0b6a31ec68719a918ae29189ee8c53148c4f6461b8a462742305c0d502d200da302c9ef07a227b2223c355088d180632282910ced179e19e8ddf1aa1179627484eb0801177e27a84fb0801174e343864a8ba30af407c45b18212041c0374591881e09d22bfc49d0ce515e6057847c8aeb13b423e417982f205c413945718cfa18422b5c6590376159e60185da8ab311341208b508aaf1a1c308452d889a0cc2272c4bb07ed136e6128c0a89b31a1c1a544c1846a113c32c8dd2897f10dc03744bb8932128419d432d86820cb225ac44d0665125e1c283550671124e13282ec846711bc1198ca7067908a610e80a10452085a244c1d518790ffe13181cc87fb0ffc27983fc890f053c69044858cb2158a240c6210a7d11fe28485070b3e149430844498296335c137434b88161424283834b067502860b480a0888f0d7c13a444188f6009a20ec1d5069f09142278b50869b015c01c434b86be35a2168c5b917050b26164852300162742165c44f16e205d2164c00b139d0b1e0b0819102910b160808558817b040405e42c389661ef2160c101118d0ab61c78dec8557147c6a942a985623602153c5bf19510a1e1ac8dd084ff0e341a5402b885200aa13ec5451bcd09ee28e8c4284f30c7c6ea424982ce375a11fc541192508ee11380968467153c69e421d8b862e1210bc5c31a9d082e13180b683b30adc39941c98aa60cea03cc51b00f1) (q (ReplayFast.packedGroup 6 0xf04286494d89fe041c27c81090b6201c40fc83f6927314546db457d89fe13c408282e10a060b6419b854f129915e62bc82e105d605f41b089388af30bcc28184f906520dc41b9816b0ada15f4286832912a613c4082810705c213e416c895512be1724136857892bf13c4082810709f211e423b8649015d255627f84f1020a0b8428182d9004e3134135495389fe13c408282e10a0613e416c85cb0b9a11dc4a6c027128b31341384937926e148c49f493980162512496c3ed07e609d2494c4a107f5249e289853c924314544904925920e025a490cbf31ac2047a48fc43f189d242e33a867b08b6128c4424909845a2252483c431086e0f12467c437119d240628a8c0c91ff10ac251827491fb12f434681a3179d23d61fc8cab07f5093e1278d4c90b323d45378859164523d64758b2f08a229c2475c44d089629da3dfc1a90b491c7e195845683bb1efc38f81dc91d3148408d4031853200c447484f501b923a6018895285570ecc15548e782ca0512472c15f11bb04a408d48db835a33b2327c1c1110a01b405a464b8446192c3278b8a8d73141c34786b8841b08340f081ca86df0dbc09d48d98a220fa441748d780de01cc25280dc91ab17040e648d38932131c13a48d184123022467c06b012d06460c98190919b14240e6484190822b94530845115b12106420844f0896297a420c84114cd22162e683c6897712ec44248cb8aa60522463c1df041a2252462c5cb0c7a353244fcb5701091d4e3a980ae91370f4c5638acb07aa28221e9c3d3199e283a1e9c3d707a62b8a44cc0af0572073a44bc16303c6052c283811e912b17340e544ab8956037206dc4a501b522462e38b92855706d402e41e98b8207a40e582ab0399223e2df83c50a3a2172446c50f0b6616142c0829b094619da445c513170d221621585e68ba715242e94881893210ac261827490bb2174182487f856609b243cc44b0c6121d61368873856602c2436c0cd016121866b783570a0a0cf242ec3071ade0f1a426c305060610ac6ba456b8a22217226dc1311b6506ee2a581ba883b090c5a841bb883a0824002852303760024015883b09b615ac367c515170d15ae291856b031a14540988cca8ad727c428a8131048633aa26dca1914d2136c28a813107a22e1c367807915fa07442b58af8837714540988d9f170e04744e189c503a20f440dd87130ef617642ed86190cb202fc4e0483b8a2a205a20ec523083a00240058005041200ac547899d14aa280c41d8501031a274241dc23504862ce423a8aa2883b148c004800b000a082401583b505e6267452a893f14060b1c20e80cd046a094412e81bf04e61c6c0498b4d00de01c40f883cb09760eec1fb843f09d61ef607c80b08e3307e460c46cf819a3052119c54f04651b0e288887e8d831444430464b8aa21b0a2b8c39100c102fe28780be850f151414344978a96125a25fc0cd097e25ba26dcc4115f5107606680f3167202bc0c9846b01f10f3606680ae869708b40fd420788ea2ce20ecc18d0a0106460c882728197199c32540a386862692040c3810d8100ae1a580090a4600ac04080a30a2a04c408e80cb03f2283450288150f79032e002811d023607440a780cb037309040de87170e061c3a065c99f15622aac03c87c3155d028e291800b080e2a0c53d87bd17da09043ad8bef150e1c0c1be884d027d020604080878a963102040c02b0696148c0048407010214540988da9023a074404383d1079a2ac40658aea810f369c1a787610e322aca040c0090016101c5448a7b13fe1dfc12087590eb61d8435e86cf0e3a06fc0de808101c6273a040c081010e028a015c34b0a4600240058005005606e428881d90262346443c811c83b3187c2dd8511036e2a0c4cc87bd0ae21d6c54587490fae2a1c3438d05017e076430841b98a46002c00281b90a2a04c408d8d1902ce269c4d687c3135506e654186c10702273a015c34b000a002c2918553188221b43bf87570ef61d6c36787590d7a0f440048407083a14544e789ff01c602140408207010e028c2ec802b0852136a051c1d10372028c037441d972e107441d88190fde26ba20ec41d151521b64d68a89107b145440c47f5902a1eaa2fbc515172517d628a88c8869717d41a5800b00121fd42fb820915021cdc50545f78a22170c226883d0cce21b41a087d7108a1d2c1e58b41194217da436c511153e21cc513483d8a22218443f83cb03a22d3a3fac00b000a0d2c41e87f515aa269454087c3026201e4569483d8a2a143c3f187c3153d1fd6104800b000a17d41a587f50f861eac3b0871d037606fc0e88241172e26c457c819d151d1fd64e18aa10262046c68c814f17762bea2b8c511089a15c22fac34b0016113400487f50a2220f42b8c571079617d241ec511145621cc55147f5800a1fd43f1883c8feb0f443e187ab0ec21c743fa81bf037609140e88881166606744e247f584121fd456b8895150120f60028aa113862cd412281311a32046c03c8afb029e21d459845f58a220914442434b8bea0d2c41e851500162a6a41ec5f50696002c54d8acf041220f4120886c907b2e5c57a434b8a9e32441a54635870e2e321a5cda90a1e145434385c3107a0f4431a83d10a9e002c4e880e3000a2674050834b087e117c5e5867b1a0d20f628a888e8c6b153c0058a81151e) (ReplayFast.packedGroup 6 0xdee07f87cb0fa22df435480c907260084032407f85360a4414b88a505460a74411809b04ee0b7c26184c7115e22dc34287cb0fa22df437580f101de010c03f807b0fca228c3fc805d0476008402f80c4855712b4268821f898a22dc45881278c5e1a0a07bc09b013e218c45884c901ed03f613b86e516fa032401086ab05360a5c03483cb00c60064453841f01fa139c34982ab116503f614d829707160e541cd88a9116601362538573191e0dea020c8a50546026c16e827705be03bc0788097024e123c27d8415087622d445788a700fe228c02087e5002e017444e8021043e032436d86a50c39010634888a50546026c07e827700820e74450877516fa03240268727043e1e9444e47fb872a1dd45be80c9004200a4032c05d0fc9018e03187f900ca22b2031c06900c61fea0ccc0410332014a48cc2b301f1245e25083a904e9040608084290d5123b63f38499077e0eac19c8476873f0e7c4764913922e244c57c81591361245e54f899d02ae2a3a489c15302a22702047c07b011d24462e284110791241614582b104e523fe5a0875d0f6606f41dd85d50c6d23ee2d98c2284df33c428c827d066a09ba47bc3dd04e915b62a5835b0ad923ce1ee843b120e142418247f187ca1fc242ac50f10a923c631c813f0cfa061c62f48bb88720e8c13a45f9877e17e245cc1531919200e1ef83c48d971c1c36980a689fb05444d542cd89fa04f210dc4150202086c0318065116222b445388b3095e10d43498777116a1a94110808c843710540808803095e086c2738693059a22ec04f8c3284371b84365894b1816086c4524803882a13ac45c88b1043630cc04c809b01ee200a476c1a300a5234e16f82e503f923261f38838911f11cc600864f16b9220626484cf18d121ae13181ce8ea709443a9476b8b8615243b548618742217618d83028a0b144c18183650a0921361c08d72907320e41e2445f87460ebc5c141e9892e117c13a4023804607a241cc02310b906460118190906f008c4264829804624b2409c02311fd12ee01184ba8bcf008c2f347f18046223a325c0230c951fa601188d28fcf008c44047e1804621823e3c02312410d9e01183668467008c11944478046111a114c023045105e6011817887d7008c1f547718046357a359c0231b5905be011816e8493008c12445b18046329a2c8c0231b0915f60118d608af3008c6c142a980460aa22b6c0231b210b6e01182da8a0b008c630446580461192281c0230f8d13fe011877089f3008c282433580460cd2278c02310510bbe01182ee84eb008c13a4273804609ca1b9c3d117410b9e53d82e18a462a3a0c1c0230b8a0cf46ef83c9070e1642076c8e90a2a03b42bb853a82f717145c9410b87020cba084c1d11785041e2e38c76820b0d642a28580804f112c19840258b8a2322011c373126e008c00389191225008e011817b1b8a0dcc01281070216312427882e705c213e40848955020a11e401381430b6201c41fa81fb038a31da0bdc37300460094498836d1b99041601289550ad9008e012891b09fe13c41738105020e0b841b988f30002000c4888955191e251c47d841307ea05ec20385b1120a060c07181fb0046356c4954373804a042c084832310d5008e08581071072008c3f441839236042c0828107021201fc3f88023030505ee48d84ff09e2101c209817a84d7152c5b5417b8216041408387e10046204a012c7e706e605ec13584f90a0600941bd895b0af2342435945798afa15e2135c373004a140c27c854f0a8a154c19b894506f505ee012857902f6140c27c826b1b8a0dea135c373004a0d8428785451b922dac2e2826a8fcf25ac2bc4373804a15e427c850312d60dca3ecc5cd07d207ac2fc42d9925e007a016c5cb0c5900960168973005a00940008003122e2ea449d402d800a009408581070012002c01c88ed175223c2012c025005a25ac479402d800a009648d82e70216041c16c89630422253c104803911ee00943f38023106d00960858107005a00943ec4973926223da4b8c51d11c125ae498817b1b89256e238895a923b11bc1ac8d489237246c48e48c584ca172c2a8856b176e231249fc265180923ee47d8003127d259e2a68c7692cb14545c749618a9631da4afc5190b11256e082810701612556083810907ce01c2137c35918c909ae1378b971b5209aa4a9c20508062d22359c4ff09f21aca137c4f104dd25362e18842924711dc058491b8a46248a48ac33f167d15e62bc894e921f1c043798122921b172442149038a822daa424c5411a0509ae27882e109f20b6413548438a86340a2e9c971027515e6291896a8adb13c4082810709f202c4057826908ed09ae135884882f7002c179850309f205ec6cd893685d7170c2e9417b8af20b8417581810ada05ec17984f90a060dcc68185c70b8a170c27f84f1020a041c170850309f20b641368843015e11ea435c131003d15f6004800511d915e6179810705b204242bc81771b9e15f403e8955129a21ac2d8895300e121ae1798dcf08e211bc16c82e104e20b9c175895b00120b9c08282e105d60b64481891512362434487818d048e038c435494d85e60b9c17082eb05b2253400489151233148c48c495582ee25144aa85cb05c213e4651867b0ba5251601384ff09e20414170850305b225124a9c1170783))) (q (q (ReplayFast.packedGroup 6 0x1a6428681970a4e227202ec0ff013e12cc3fd405385360a5c00d88a7008222d4212801d053a208c07f8291114a017413a84a709461274029405d8cfa010400e801b052e0174288882f0b76204c307405d89e60a6c1488297114a0a9433e88b50ee619cc3138bdd0cfe10c43e687b70ff10106292829b052e010445b805d0a1a15942c78549115612f414d8291052e2294152801d053a208c310861f0d0a09d42bf87cb094e22c43b788a9013e18bc38f405d85360a5c00e8041116e006c453829d104603fc14888a50c4217fc13a88af094e128c24e841900a722a445688b1072a0b0a026c29705361a4c3468691116622dc45a80418b1a17f4292850c803b0a5c14d8291114a0a74411809109d612b4274801b114e03fc00e87e50082218c151804d0fa6014c02e84e7071e03f202ec29705360a44452829d1046024427584e9114e1a3445b84f1098e133445580b3115e0c244994053895a0a6c1488297114a106445784c3024d013613b82df0dc20324010805c808312b407f84c909aa134c26788b1116e22ac457862f0d1a0a941c780ee803b0a5c14d8291114a0a744118091095a006c45380ff073a00743fc84270082218c26a84d3099e22dc45588af0d1a010e1848c54808313ac25684e90546010402188ab09e2132c45b88af0d1a01ec68b404181e21ba437186a70e5e0b3c029401d84ee0a7414d829710460a4445280910036229c00e80c700be0e7425680ff01ee218c020804d0dd2019435388b5073e014c459819f0a62227207bc4ad0992135426788b1116e22bc317868d054a03be20c8680809b0e7427584ad09d203fc021804111561b8c27884cb116e22bc34684190e5d00761ce88a5104613ac25684e901fe1b5c370801d0f5e03dc4318043115613c426588b7115e1a3420c84e6803709dc14b829b0522229414e8823003600443f280ef04ea024410f80c9005222a41c884ad009a22dc26a84f110c622ac15180f107261ba4353839f033222cc2ca88a0809b09dc14b829b0522229414e8823003600443f280ef04ea024410f80c9005222a41c884ad055613242628863115636fc02686e9116a1a9c1cf852f11650aae13b829705360a44452829d1046006c00887e501de09d4048821f018e032401488a9004212b4458862f062e115422b82ab065222bc6318943099e19c433588ad01660f5453c431785360a4414b88a5054a0c5a1c8c02104ea12b41cc88630992135426788b1116e22bc1528390873309d425682a3008622ac27c84f1098a22bc45b88b1072318bc15583178e821f4434142ab88aa115c1db8329128622b210fc8a504ea12b436b87af003a03dc43182a3008603f645584f1043d03de25680f6803b1b5c37187af114a208c04884ad003a218c07bc4c909aa22c405dc0bb116d03be14b829b053a208c14888a504ee0b4c2758439085a10ec07788b5115e1fe4110809b018e1b6c362879101f2218a04dc09901ed024604d809f10c6132445840778eda115200ec2a301e1006e14e829b052e208c14888a504ee129c33684a3093a22a4458809f01fa1b6c36e8b7d0d8a1a9c00e8019104622b43fc801b0122227200ec82311520aac45288b1013e22b407f803f0fca00a41cc801d00ee1fe44c2898f11de108c3ba8443088a26344c5854b1889007600e8055033e2272155c063003a006444e87e500520e640cf805481fb0324063802900c600643f24065811e0a6c14b807f009a22ac14888a505460a74411809b01fe09dc37286eb16fa1f4406480c70556019445380ef04ea129c25188a9115a00a407e87e481df10cc21d806280cb09dc047829b05220a5c452829d1046026c3728b7d01920084355807f0d2203fc16f842509ce0e74032408f85360a5c03f804d11560a4445282a3053a208c04d848309be124424588ad116213143f38275115e10dc3fc807b044203bc37386c5011d01fe14d8291052e2294151829d1046026c03f849511520eb41d583a10fca22cc455804301e217bc374407f87160a6c1488297114a0a74411809b0d2203fc16e827700fe1b943718b7d0e5e031c20d842900be031618b88ae80ff0e2c27a88a50546026c34880ff01e201fc5be8775084a106c45388af09f20ec445580430fc901fe452809b04ee032400080c6809b0a6c1488297114a0a8c14e882301361a4407f8277009a22bc03f80c50dae2df43d786e301e2010c3f28391115a10843ce87750ff20e3c00c88a687230a6c1488297114a0a8c3f38813024f22c42668127116d01fe14b829b009a22bc14e8823092201fc21588ac818b0a5c14d804d115e0a44452829d1046026c16e8277018e017c062837b891e018a062c29705360134457869105ba1f9c40988b1099a22dc0628429062f123c3fc40c585360a4414b88a50c5e0a8c14e8823013609dc16f837b0d05013614d8291052e2294151829d1046026c34880ff05ba09dc16f841b018a1b9437186ab16fa0c5c06482ad0e5e00844538391071a22cc454804d0ae6129c376431785be09dc16e829705360a744118291114a026c15180c50dce1da420d8491115a01fc21b84330ff2229c03d8309081901fe14d8297053a208c24588b1090601fc13a40c588361a4407f80f101de010c03d87e50ff201740108019114e0e3c18483170e7617ec5be8779018a124402f8cc91159) (ReplayFast.packedGroup 6 0x10614d8291052e229414e8823003622c4020894b00be005c00e83a1115612c41d687e509161a4c27d838b09ea03fc16e82770bc6180c1fd85ff116e0a9449288fd17ee02243fc404185360a5c00d88b1002e00741d088ab09620ea4453829d1046122c349838b01fe0a4445286d716fa1ebc3ba8425116a180c05d401d85360a4414b88a5053a208c00d88b1013e122c00b838b04ee22a400e84b111560e9c3f28029034608e200ec29b052e22a414888a5053a208c00d88b1013e122c3498017071603fc13b8041116a01fc431804d003a1f94014804f01922f64457401d852e0a6c14888a5053a208c00b838b09f61a4c00d88b1009a007445b809f091613d407f83b1074e229c455842506561aa439787930eda15c422988a1076a166c63c83fa809f1a4c07f802901922df43ba895908521fe2026c48b01fe017c4a58b7d0eea109421488a7002a1fe2020c29b052e22a400e88b70522229414e8823003622c42458693002e13ec1c584f501fe178c30185fd115e010402f894b16fa1dd420c88a706360f241fb404189f613d41e483fa803b0a6c1488297114a0a74411801b1162027c245801709f613d4152862f0966007445a85e30d061f2c5be876f1296115402f83b507f50076259829b05220a5c452862f054a0a74411848b0d26005c1c580ff05ba09dc00e805f0d061f4435481010836031200ec4b30c5e0a94027401b8d26005c27d84f5053a0a6c14b88230522229400d88b5003a189c334863f116e0a9402688a9092a010445783bf07ee0fec02f8053097a22ac1d185130605014e14d8291052e22941528017053a208c13b804f8d0612541c580ff0f961f445be86a918a610943f283b1114d01361c583ad07421f9445581a3097a1bda00ec29b052e006c45a801709da0e2c27a801d075a0ea41d087e5114e22ac0d18425009a19cc2aa83530b5a11dc3c583b5077e1d9c4578309096e1022026c29b002e00741d684ed09ea0a74338804d08ee0f9401b8374809b007419b8c78803b0a6c14b801b002e13b427a829d104622a424a801d0bba17ac02683bf10e211da026c29b052e22d4349801709f613b41c584f5053a208c07f8291114a09dc457841b008222dc30988e10a9616642cd847d1156228404c84b70542066c27382c50dc21fe4027823a8083106c349801707160a7414d8297104603fc148805d1149007614d85a9002e13d4339850f0081006e34985a9002e13d414d85e3003619cc287801d008315042c2401d89da13d41a98569078211da00dc01709f6178c1c584f5053a0a6c14b882301fe0a4445286270c7e190c3208bbd116e31dc29482a507ee229c1da83bf115e106425c86830f9a1f443b486a90812125418488a9074222aa00bc29705360a744118291114a005c26b84e10922125424588ad115222c400d88b7054a007445a85e3008222cc5c087cf0b1616ac2d78555034215fc44e86430a562ef2020c5730a4a2e1c2bf401d85360a4414b801b116e0a744118017091622c424888ad09ae120c0478863099209d421984370ff2088445388a5054a0234356879e80370a6c14b829d1046005c24588b1092a22a424888ad0fd210cc21a8437114e22d43fc801b116615cc2c680ee8037088414d8297053a208c24588b10c7e124445684e1011a1a543d3819b0b1622842d5859b0aaa31e42bf401785360a5c00d88a7008222cc1cd801d009a005c24e827500c21fe403b805300ca22dc4568813086a22bc45a84b9058101de310877280cb0a5c14d801b003a01340208017093a09d403087f9082a229c459839b053a208c07f8291114a09dc1698053116e0a940328625085e19cc457862709721a02032c8b501361e72030c41505360a5c45388b307360a7441180ff0522229421e84310ee622bc02988b700bb0a9425c8bf6802f005c020801b05360a5c148829d04ee0b4c458805d00ca01dc048843d0ee5017614d82970036229c02088b307360074026829d10460a44452827705be09d425384a3115222b417a841f00ba22dc2ce88a100c21e4c392831880ef0a6c1488297114a0a7441188b1013e006c453804111660e6c02680ff04ee0b4c279841500ca22b4048843d086214dc4578511076e12bc339872f0c4e01da048c8ad114a208c458809f114e22cc1cd87f9043622bc217879d1169019614d82970036229c02088b30736007414e8823052209dc16988130165005e14d82970036229c02088b307360074026829d10460a44452827705a622ac04880651162005c251881304ea02ce457843704361fe2032c49d00ca09d2048c8fb0c5a17f43b94065893a014c2cf85070a9214dc312867280a7127431f80c30ce5005e456841f073603fc25886a909ce1e4c37087a31b62252c44e87e5002e018a020c04d05360a5c00d88a7053a208c07f8291114a0b7402088b5084a014c45b858d0b2a164c0a388ab071e019404880b3115e03bc45884b109ce1b844a5805f06f503be24e863f188219ca059c38f061212dc62a409185360a5c45688ab114e0a44452866b0ae615bc45482ff0a1a2dac17a8609115e0c24583807b963a090c577406585360a5c00d88a700a622dc00e8041116a0134251881304ea22bc21b87f90442128c14e829b052e208c07f8291114a09dc2c685950b2608fc63c88a1115619cc15082ad0c76)) (q (ReplayFast.packedGroup 6 0x169a044c42b011110961d285a6817b1a4405e44238412076216dc2b105b510860d48272883f27344ea89cb0056275a20ec5670379106e1f385cd107110661918c8f0e1a04c4035801e882b173430b44138a9a088c0e0868f03220532206c93f0c96124a02ec26319f201740a540cf819e0934057440988e633a45ae82670a92334a1fdc997138626cc4e089b10f762672143c51906b233c414383a287f330dc12386ca87470c1c18183a310510fae39f8c8f06462404386813100660f6e00f83d9845a233a1e1c14f12010f0603c800f1b490ec613986b3025304a408c42a98a3613bc1548d04875f0ec41d78a3e8763002c5178901001227dc0058a2f0762079c51a81f9148207b40e880051322053c0b68165146608640dc8a43145a140c59c8207087e11cc51d8a3d07670d041b943b180161c3451743af800a002c4c8885f145d0e7e3948cad14fd0e762e3826301b103b6098832301d90e6e06680368733199c61d43958b8a34421c9c26919f602dc15e8d64871f12e41c743918bc6128c1fb438f8d1a2fda15cc2b904e50e2e25385690cf10dee27684fb08250d2628a883e866f0d4413a432b99c2079c0cf8bf0819716f42a180ca863f144c464431983ca093a037c0cd00dd0c5e1f0827483b70f540ed875e862b14840f3819f03950c3e2df86450bf10c2616a82dd03c209b2061c30501860eac1f541a18a26068217ac5c911910b3e2678918858b14241e242c388ce2442160c35110510ab61ad833a8357128413a40458a922e0c2d381ab00890aae0c6890f0e110a960f38bde8547082465e42a18896107214fc44d167a2d34187429d81c62f42141c5b700a509fe19884f70ca109de1a086d484732ec408d4221898611f210fc2af057202ba10dc905057a02ba10cc243196d085613986b311b907760ef82da824f172c09340ab851e02ac25541a3898a0e8413a40698baa0a0c03481dc8343132c41b419f855e047c08e82250af9066e2a7884e83330db439f41978a36047c2c481d10c0906562018d6c83070b4c16f8194828f0d240ab8562824f099406cc1cd01b2073a080cd0510a6165c67940ff8b8a0f1c1e28459081e09d2078c3e716ee142c284833b01e20c1207ec0e3080e2f2207bc4cf09a6320a078c2fb078e0f0c28587e081df09ec00a807281b3088c0798d631b320b6a064cd7b018f06446c440c58162246405a40bb8af61932059c4751b0d027e54e81d51659026e23a87f70d0e1e12046c50908e202341e4409188ba32d2047c0d900e10236284850708e212ec1e34089886201c203fc46f078d01de2848507038217b2032cc6909762212031c54b00c30cec2e28c87030501760e68ddb05b501562e58c010c960ffa029c6870a921682027c6750536364a021c3e100860c1a026c5811bca1612021c3e10a120f1a020c2af0af900fe6f98cfb02fd00a62df83e9078900760da87be80370c7c5e3401785360a5c14e82dd1046005c27d801b00820a6c14b801700521f941d888a7003622b41d688a905ea0ecc4598693074e09dc16e8291114a0a74411801d092213b41c584f501fe00fc27387770dc21d94063894b07b2026445883b508f211ec3218338807f0a6c14b801700521f941d388ab0762229c14e8823003622b42488291114a09dc16984bd096e22dc45786030c1a22d44518219011a1e845be804c8053006c00b829705360a744118291114a0b7413b82d3008600fc26e804f114e0ea41d183af115222ac4598029097a12dc0d188b7115e180c30688b51146086404d829f0f91013e1698277053a0a5c14d8291114a005c00d8043104622b4248838b0136031c36e858b009e22cc0d185ae809f09dc14e829b052e208c00d88ad09220a4400b804305a6229404d80c70dba1d4436d876505ba00fc00e83a5075622ac45484bd096200a417a88b711621e241ed863f0aaa173c2bf403f904600744568491071603fc027804b104622b4248838b075e0eac45388a9007e0bd4014895d060223e2027c8b30d26139c370804d8136031a021c2dd104613ec020c05f012e018a00ec8ad083e108c20b88a70ff222bc1d483b1075e22a43f288b3003a314c02f848e803b17bc36e401b802e0a7414d8297104603fc14888a505ba09dc00d88b3075e0ecc1d588a70fca22a400e84e3084a106421388b5115e1fe430385311992228c44e805f053e067c10a87ec803b0a7414d82971046005c00d88b3075622a424a83a511560ecc3f283af114e13b41c580ff04ee007402f8c530dba1b84353804109ce0ab425e84b1115e22dc458863f0b1a23b2020c29d05360a5c4118017003622cc1d588a907661f94014838b059e015200ec29d05360a5c4118017003622cc1d588a9092a0ecc3f28029074a22ac1d788a709f60e2c27a8291114a09dc169801d0eaa01043a182f3062a09fc18488b1115e0efc47a404185a609dc14b829b0522229414e8823002e0e2c00d88b307661f941d588a90052125427d83af114e00741d288ab09ea03fc2ef83f90bc622d434884e7055a12c445783bf11610076370809b0191006e00b838b053a0a6c14b882301fe1a4c00d88b1091600741d483a1114e22ac2588041115e1064021404185360a5c00d88b1002e00741d088ab09620ea445383ad0fca0a74411848b0d260e2c07f8041116a109435487931b61) (ReplayFast.packedGroup 6 0x26c18e854f06690c76291821d001629b204dc5230c42179c3fb835706b21c8419e838707f60c7413d809a8c430cf44ce833d000a2a622f3c21d067a29522abca4503762bb2268c4750a9e2ef428785f105d50cf6291833c816f11d4390854f016d0cf619e84818016191205bc5cb04ce02dc2688654816f30041338bf5016d10be00189968847120454c421d8a46108a0f4c54f170e08742ab842f03d20cec1af85e68847222c0938a990846049c240c02b1461108e2918127152a188409384230b96049c2a78009174a14445018319041a096c26c827303d204cc2dc83270901188629181270846049c07344238a9e2a546448a9887f726740008a02876f001c50b433787960edc19b425b8b96096a093c523024d0e8e0c688068337144c1d141278016000c0cd83fb1a6e049c2a789e9160e291c071842319222c6a211c20909121c5435e8085080608a46cc821c87f726d419ec5131b51066e005819b0a9e0cd457789e9148e0cf4583824108450cf62a7833513d22bbc0c68821005a2c64258837d067a07a431085570d0e01120cdc003001602644da819b0a9e322439f835907f50cd61ad8d1b0676144c19a83028c8b000c4da42918412291a110c7d9189e15a411082911b4508863ec8c4f005219bc11044e78b86154463b44658b8631da22dc5c307ce0f145bb8411081e116c232831d09cd190e203884c8c4b116c65a46078b7e30fa29cc33f09ad005e2fc86250c86191432983b5013a294c52e864b14ce197c5318a650a26112c00b8a5903aa19740edc3cb191d005e5328a6714c619640ed89fb0b8e08344488a5702a619a411a8bdf039e07440f28a2d041e005c1398407118616e40d688e30c0e14e2334c13d0ccf342c328465f800606644ca464b8716192c52946538c8a18945298a610b8a0c7c325c00713f519163128a530016296a321c6250c8618940058a528c87222c52d46258c4a190c29185f9111623ac53b8597991e165c39f438b98822f4c1fa844507161b02321c6250a4629c4289858f14aa001c4fe46418b8a18b231fc2c70d721a84139463b8b8a1bea312c61d00161892317c511177a0fa462786430d8118962918a6c8c3b148c52a4617880e33f2306c5191a21042e1a0810a8c13148c53846058c321dca089c1d10225180e0fc8b6307ea315a2fcc5f914bd18061e5861911a116be34486f881df07e407743158b8e0c5415243d98e1a323c1ec81310e7e0c8c07683eb18c616bc1d6801e8bff079c0cf45fd8b8a259a2fdc1eb11b117962f28cee8bf3148c537419f912a067c176432183da35e218ec321063917c619d8ddf103506ae1d081aa8bdf188419385368bdb148c58345eb8a462c222f1c5231439177e47f8b728b2f0cfc1e58331173a2fea259c1d50965161e0bb84d68b03059c22143e18ce615fc1f0888489f315144af42ff8b2e161a07fc5c501fe118c1e3427185ae09c2060c29101810a9e28e83e5054e13e417f42c5848a06f2082c2c507ce13e4180408b8a321514082827d0116161214dc5850b02022e14d808a858b0f9c1628306885b10cc2168d5888b3075c20e404388b2010a2eecdeb066a07222eac3dd0d8d0e162a5833906760e141ae45af894223da2d6cc691ab2119c47b42978b9a036207dc0fb0cf20a5c5e1459b8b362bb43f58a688b3716b42cd8247162116b6535824314ed16ae4698293030116765e18d7b1015166e122824115f90c5e21583168afb06b45cc42258b9a0364112824b04ae15f42c8459984ea144c2cac3e106d50cde32f8074863b0c7413a42e386ae0cda11dc24705c62eb405440978476242404b459387aa075c3af458f8b8a23222c6c5090a79124e28a826a86bb118c249435386ba0d4c13a458b8486108a2bdc9ff0006261a2b9c8dd04e5044e0a986ef022507d60fa82728ae30d042b1456f949e0f44525456983d6235214cc30512520c0a01fc299006a00fc3be4567823604740a781d1043101de28385cb180a01dc66a412982be04a2089c153022515960a986f1022514c611a80a88a57172c2a48652849f242c14b824e8a5307ac077452783ca37c2292c08d04d513de0718407010913c60ea84ac80bb142428386a100b9139e1b2830089c708ac48244e182d235c226fc03319810896112822b1129137611f84d706fa33fa26bc5410a1e31ba266c509044e08b40e544cb806e00e40a78914897b14542878a9e8977095c1068272897314242838cba896f377c19d835d04e912ce122865908a2220a00bc0170ce912c640386b11a1912be1ad87f6895b054c10c44ab848202a224ac33f1089061617282dd030a1122249c45904e912462dc853886eb0dd41bb84a1191d123e0d281a90d6d10761218659083911f60e6819f0f3501060f382a51b661e6c020811e872707c463a409b8b86026a10dc2d704350a26239839280d30a2403444698a822232114c2c70451110e2218bc2834311f40d040ef87ea03ba0f4c46903d1122e12c8898872310d41c8448388e203c203fc5c900fd11f62898860820b146408244798496225a22bc511105d010611280408347126c0d144558866245a229c49d0c010b1e2a682c6888b187c2dd85110be20a5c41744438a42307434b885a887b09cc359812b11d10dee1bd87e68877154c68d44318a462bba214c2410d9604fa213c4cb099a))))) (q (q (q (ReplayFast.packedGroup 6 0x25ba378c00714391bbe00389c88ddb0fd413d80150d69121e19f84868d0b090c34246eb8a96181a07bc0cd016203dc06246d98db22d12272c1d100de25bc21b84e48dd3002c58e4517866e1f52080c1010a2e0bfa373c00b0dc51b960038a188dc7001c50f46e188ea1c8405884d301891b7e0058b148dbb0a24119801689f3114427c46db82a6158a2b7c56f148d1b5e0018007131105d60ba8bfd186d13e627c88f08b0b101c44f416f8a3605bc2c240db81b6221233cc44f0475111628e836b0d82111433c464f8b9a098c43583ff0c9e0f342338bf48d9b19ec53f420384c60ffc6ed82028d9710fc03042c3858609d2363c5530c7116662e2883907ba0c5c5ba84670b3214161b2885c862f104418b85048c7311c403041bf8a161c6c3da81bf106a18e2362c4f309d611da35ccdeb172211ac17146b1846a0762356c52314fd1aae01a80b714a51a9e6908c3516711a962a28660862f0c6c18b45df8896177a34cc241089a2d7a34bc3cb08b116fe28e85bf11911a561f38c1c8d270f5440f46918a462a2a153c35900860a9a17fc2ff09dd114e2e6890707be078403942ff99e60d84682840b02d6114c17f45d58baa0e12347c35d0d1b0f7c07f42a7854e33c2110c02904411a160a88cb68c7b082431e467b801600144cc4675999a212a2c1c67503a619ea026c04d1aaa160a341cc8704e91a0615885a48cff14542ff45e598d217946ac466d93f6002452d43b78cda0eda33dc1d7151119d64ff81d5142519c6504800113450ede1db8a8c8cdf29fc00189a28cdb002c0048a008cd7273c32fc00b13ad19561d78a368ca7348432d839a8c9b114411d464b8b162a3231ec0e3048a114439942f58a420bd22fbc11d11b6047a2eec5c50bed16760f68bf28a571734627862f0a4e368a168c3e912dd082e32c857081bf098c3b8820b08f2037a127c5cd05a2210c1274401819a1002070c0e10799042638d8707048604f40de814f0211093e5b6847304ce093c29544f986fa320225dc5210b390dd61d5837481d316ec07442218a220882253c5dd0605022e1ac808a891f092c25d42df85be123a23ec5c708f9086e16a821a87c3093c1f040fb894e03ea25bc545096d0efe1ac84f880870d5c02140658aa601921ccc54307310dee1df837a8c5f14443ec44e3834e138a106c5c7041900b6086802c81d3145407440c38a26030a101c203052635c2314c54d0c4b0174286462189d2034c22e80c4843b172c10e461d84d2005a307c00b160d0ba61e582e8847f08fc3fe84d68277053c09d46098a462892022c523144500b6016888b00161802016c523111600b40228b87001614442878b1b16320e8c52386df0e0901160038003001600d4022801715de26d42128a1e8c03148c4f445e78a462c8a167c0cd08e6336c43382cf167111fe2918af485130a2466d442f8a462c52016c02d111610ba22dc15b06da1e3a212c26919f62ce421283cc885f002c2f6442588da1742204c3cd08da2fd2187c5490b861a1c3f9849c805b00b42e58549006a011400b8267085e2d72168c47308122d746008267111e14ac11182030cd6093a022c523008a0b440038003001627244f4845b130500a662780290a2215a40f5830e878b1a1c2128052808b0b44022847f0a46002c2e4831f0bce291c38a80e3041218bc35e8b1b010a1a1c0ea84030c1e18041e245e78b920c7c52384890c5e2c6a23fc0070016011416885230b9211fc0c682a313f111fe50c8967143d011629182d10016000c0038045081a2c1c4d9845b14390116003800b05a217242f3831f15de291c0c6883f0c5a2c64258837d0d0e011423f45e79962287a03bc07705d912562e4862485a30b443148523092916c60b5836d02b6004401d449585a200d400589e9024e27aa168c49505a2139c0058523162d125629182d1092a002c57b818d048204fc3828b41168a1e345c344d1864609ec59644958a460b44232854919122c2a232c00b162d0b4629184d1092a0b44232450183222f1413944658a92119428041278e7e049c6474501889a000c00589b5160e02841408b190a02127411a825f0452291c20186cc893b1a1c2e185490ed6193424e867a8a031a1c2e1844d0a92187c4128611080608141de8d6d16961d6c1be82350f022e0c0a5864d0b52053c64b44d1892a0b442a48007001611942268aef143e2c1c0c68429848210a438480b90e06377224ac00b006a15242328b1485a300d4462800b092a113401685cb0a9231dc003800b16322bbc50f818d02a60c64106825b0ba609cc1be82d0892b15242e58c77162910be651863c863b144c5c7421d99aa0732093c3cb0929026e5018009153100d6119809b006a148c54e40358466026c314809b024e087430487210fee201423a803506fa0d6c0058b1f15e6054c0c6813b0e021abc024800701c221b4510421d8136087418e84750e421fdc2d8854f00061e545de431d824e148c217421d8a46087417984d0843b026c093823314e1026e291831d013608743fb835b15320c742808557837628c2280c31d043a02dc54a431d8a46026c10e87f706b611d405b831d001627a45838a47031a0824280800719290c7604d821d006a1fdc1ad8aef043a02dc04d80350aad02ce0058aee806b1fdc05980351291087618e821d0c390cf610281e8863b) (q (ReplayFast.packedGroup 6 0x1dc2918a7b14fe2a2c5448243073e1b34517802b0efe294c3ad87610e061c7409e81bd029e074409fc39b012f0034037408b808e1c8c04280770116148c53d8a8b15122a0c12183810bbd022e04280770a4629ec0458d371331022e545824315162a24033873f150e0cfc32c879702ae1a72042c077008e1534042808b0a4629fc5458a85151219ec17f8a87145e1964015877f14a61d5c3bd869319a213944ff408b810a011c03b852315162a142898d3713320c8c64783cb145e1fbc0008a5313fe022c1f68096817b13ac04bc3870d71022e25382c10609021602380850a4629fc5458a8504762a22042c0970a462a2c541838103b63272041c51906da13bc0b58307007a1624252828f0ced01de023807701161c8c042872b0b8e1a942918a7b14fe2a2c5448a8707a2196451784071b4e1d643ad87570d7a1c0c3bd8cd10bae07440e681cb046a081409f813d0106063c0c581550179021629186ad010a2a2c11dca8307a206fe1c08c9c8117025c0df854b011506fe2918a8b150604e61c08743145d025e023872280ef011c2a68077012e1c8c0df852314fe29f45458a89150e0f442e381390cb203645298235059506fe391854d0d5a02142918a7d15062a1c09c87c314a504e62e38624812f1534045c523020e29f2042c523151101de03b808505fe1a94549800513350216023872300ee1ab404283810a462a2c54483d1193902162a68661152d01de28c88910e55012e1c385b30a1e152c05f8855087222ec1a98847096d01261a88357003720a400d8274808f011c658804b1502011c5518077009202140d58a8e810b011c39980768093152c0248a9480ef012c5518a9b00ee2a3c0258047150217140c68a310c9a295418f8a03000216644ce40778b8a259c0234065870e2e42025c04b0a960192033c5b30115019667b80468097011c2fe80470096171465787a90a460e042e2860d14f62a1c54582430ed22664289831f00ca2a242c18777083901961f284448097148c02385c50c1a2a0c53e8a870702144c18f8caf13fe2a2c00089990fe209e441c8a8907c2025c1e583170cb231a421f83330e8a1dec39f85db12ae019c3ff40498b9a31da023c049008e2a04547804b00ca1b1c52a8035154609142a98061087e22245184065808e012c0248a8f0d8e295454080351546154c54a8065052e18ec6208a31087e08d454f8aa101c62e8a025c049008e2a3c540807700962a541448a550aa22a6404d8005092a267416380a114620824071808d05aa024c11484030822103c04282750d7e117c02c86f5003e20b41e2408d8aa2140203bc04715362a8c0258a95008e2a645408049151e18ec54f83410b8a15345c9809b000a2674518863d14aa033403b843f06621d143a587e30f061ecc3288dd9041501de48880c48097011c0248a8f1532026c10685c5172618fc0734047808e08cc35687a9008e2e1c02586dd0a920e0403b8c91094610fc199874b0da2148c33d80a1093a14c451740778502011e3568691008e190403b85c50a961434030843f011a148c5438a53101a091432c80e1145d01de2e280470a961434320804b00c210fc291808d1516203453e8a8714a6196414b8a2f046a0382025c04910f5011e320804910f61ea42e28b930a9a0e042918a8b101a2a1c32c810b0e8e1d1433d839f0d5e1e0c2b88a2f029e05240c38d0d008e012c5294063841a18fa024c04915022a640c6813900c62a5404d8005133a0b3c52a82a31461018e0248a990c822a7c5408139006a2a6c1a08b870d0e093c03b8a3114aa08d404d80e30442018c36a413980922a045518139152a06ae2c58a30827301245518641150206342e28a3102722a6c2a5852514aa1b2c11d41399546063409b83290c9a295404d852b01222a840d5813918e106ae0488329153e2a6437f8783041604e60a786531225012632080490a922e1c09c807f0a4629fc5438a7d1506324408584a30e9610fc23986d114a612ac517407f970e1524237807f094631e41754139809215243438b870c82093c03b82350a4629fc5438a2f14a6324407184a3087e11bc13b8a8280c710fc25140498a462a2c0248a830b8a152c286808d14a6091c3208a87101a1964517806301c3038c5cd40498c82148c5438a7f151617141c0810b0e8e1d143a5874f167a1abc3c187b30d46012453e82430ed226640708a890ca210fc228840114a50386620861f073e247c0df404994fe19045438341145e1de454486590012082c5b0855d13fe26642d48139027e1934024823501c2294a09cc14f0cb2061c09c86510c6610fc228867d18d222144888a530b4a103c0d58d208ef317ec1cf4777879620e23bac0570735161607185848ee3152c083476f899203e23b6c62d1631128e34385c909460f1a2f8c4750a92170c5de84d905d62edc2f84769868e21923b3c4070fa91d9612a876a8eab0e0459b446986da11a23a8c15d07991d0e2038d728c17147414244b98c3e1dca025c04b0735128e17584a309711666289859888d311a460e40198032182a200c91116ea0f1c3108401018918d623586348e83091c334473b848e113c334468f8d1e0182399c55319ed1cbe2a58cf68e53152c61f47278a9625c2392c5c5063d1c7e283850b11911bee0ea82c480c710fc03146f790e62ce21a5c6b50696) (ReplayFast.packedGroup 6 0x13d402c847b019a312213cc4c50dfa20a4178830104cf00540384183808e01340c18035191e01241e58387172210fc1dd87610e3a148c00189b3138612244c940498a2601242534183809a011c09ac553020d049612e806f012609ca026c38b0a460132076c279003501360268047006a0c8c64784d107962cbc52581571616027c24488d10e2618643bd87730bb61964595404d808e00d4026852302ae2c245938b2903aa292424487130646323c3bd83cb0bb2176c30c86590ee62c92026c523008e055c09380170316011c64783cb064600d45888b3514a2075446886190006249c4e2813504ce02140fd4047809a03b4023404d808e09e4060801b009a044e1fa8c8e809b16cc2a0851908d216bc0c18de30099011e10e8113006a011c2918d3700a1044e02380350a460494599838b0a2634dc1358b311382044c58641258716144c01a80470ee2148c191873f1a6e0cfc1448153031a0e8c1b787010b521bcc29d81250006048c4d9820913250a3e32c86da822707543424047806a011c0898323191e09ec1e5852315f22bf457b8af515da2bec0ea865c8227011c01a852302262ccc592818b1655044e0898b0b165e13c42684113864609ec147873f067e044c14483a30e0e2cf4001802713890a3e5848b2909e22c9a144c9ef13ce13c44f84051800626c2023c529008e148c57c8af500a22792023c51305120c8c39f8c8f18c60f2c1f9801b0756148c29b8619006a0a3c01a82970746011c37f8b29164e1dec64242978006260a147c00313810a2601a85230512044c599818b1649044e39f833f02a6044c4f58b29164e0e8c32c869c8227049c00b8113031a062c4f8411382a61cfc19f83230a260dbc2d4853b024a044c133428996562c8c02389ec84f30d8c18d8c6484ef09ec38c85350c05022e121844b11fe1c140454267802601ba132cb3d169a0cc46358bfa824304845ed424f843a00d2064c1910a9a03240a6823f82be08ee12e8272843b1cfc48084df083107a60e8870c83b7148c59740bb8a9202ea0c7c2f30ce9051e33d866e82731b5c1fd412f8f8e039e097859c80a3011c57e818b15ed011e01a818d0746000c38386ff167a1e0c028804700ef0cfc39f4051806a054c1948513138a0c8c39f8c8f06ca0cfc25083ed04ea22e4198836f0d120df421f85a90b4a14ec02888591672138c3cd40478db60cc432c844b09a100d601a861b139d00d601a804700ee2a7201ac03500ee2a0206cc24701c1030628c8146806b01dc06c80350182326404d40c19bf22a8c0608a9b0a9615ac54a8971027103060c5809a806b01dc06c80c1006a2a6c0738a8f19322a64002899d01420b1c0468093072607c41e5806f14aa34943ad87490fae214454f40e780ee03640608035153616f40738a9503b6295464c8a99000a2674343861f104a18446b382050d620f32073c035153615a40f5823504ce1c2452a8707089a0ba422b40c180be030454a8df9154624f44a085cf151e063412187090e0e2cf45a680e715361c9c09c40e7889611041988bfb19fa0e0c1bf848d082e0bdc3b140c18b8215a40608a8f0a522a6424782c701cd03065b482050ad208d40f582ab024a187c22b86c3017e030209dc2650ad1036606c813b00ee231454a818f153200144ce81ab084629520d5c0a104d2344c24e415b82b60db4066878e827701dc0d58a8f01b2011c09d888b013504ee5508a95006a2a6c0c681db14aa222c54c8005133a170c343813b087e1d943b582eb069608d41c88d2903b104ee1e8837307760cfc3ad8d210e0604ea0edc18d089a10a20d5c0d90b9601dc0d58caf013506ae03b8aa101b2172c2a4803515360c6463b825b041a2a6413983d1000a16e44ce8b8306fa06546c68a548177170c3438b8701760c3a0cac2671802102464f418f9116036603b80d915422a8c225818f15320f44002899d06e62fec64e833f06821d6c1be8a9f0e0608fc26b816b151d063e06c80771546062e225859682ab199c384406380c622420a3c36907e60c1a041c5470105036603b8155031603645508aa315362a3c54c8a95031a09ac2e384bd0cb2051c4ce8a31013608340c7867914a9063e29380cd091609cc02b839b0072053c19f869d18e1051e69a8b67028d062e03b815515361dc454a40d983162a845518a9b15322a541e88891073a171c25e8a55098203620c5ca9502af144c4484139954604e4518415582aa01dc54d80770aae2a620aac15500ee2a3c03b81ab1545055603b8a9b00ee2a8455180671a6e144c54f899d0cb2000450184a7146201242758387171a1ae421f8a55048a038209cc1bb0c9501de02380770e45022e0c687b880ef01dc65185231516022c29181388117148c03b80871505021612884e080ef011c391808500ee15242918a7f02aa1a1c0458a7d05022a24543821d0f86099c529408b8a4601dc0428155070229fc0458a7b0d0e0ca402381b7073e1b340ab850f0b661be447d85ef030e060c34c8a5306960fdc27484f50711055e5448a870682042c3e183730e9e294c21f86a30eca0bac49a86a68117055436680a1058e023416a83810652022c0ca822882ab29fc541815514fa1aac5c78005133207a426c8a2f040a10fc2c2415594fe17c4529802b145d022e21f844d0c3a1daa042c88b00ef011c391808b010a))) (q (q (ReplayFast.packedGroup 6 0x21ac4738145056e09ca06dc19307d601b401185cd005e0a240dd816503c6103435b80db0bca016401e840f08221a0a144c289005e10c429180091431064e463819305d71734174c20f0581067e28a819f03be085206dc49f01b50a2628a819f03c6077c14485cd107210f418b820f0d161052144c5150b9a14342a58515107e14540cf81df0a4617341448b15163a291c48089e90d660634326820f14da0b0612c81ce851314542918023005e00245158a291446240448189c9029e289c6388b67041509fe0c08989001226d20c0c0050002287a06ec13112021c34191873f191e137c1ed40d7807602fe09889010e1a0de42d581fd045e02fa01dc1311202187c1bc8491017e0602017c02f0cfe00bc36780470a4600ec5838b1d0a2a240438685c51726053c0e8821915dd00ee28a85230d9e00bc157803b162205ec587893905820e54480854b161a053c584820b06821e1c17486a314d6001463880d712fd00ee29186cf005e0abc02380dd007609fc09889010e1a01e40a781d10512035c2cd818281af04c416d862105e2035c23385c50b6e09d420788028513148c57a8afd15f6291457c820918ce082a06ec28901b90b2e2a98db683072404672870c81bb148c367802f026224043868379029e07440c180d70b3632dc06e4183836216cc0c040d78a760c9419385c501220b0a036c54b127100ee0b2812d05520a5c4198d19104e20642c8800f0306142c5b7803b01ae01b41b88575078d0abe1f481f90e32004c03942a3892e1a3a144c17b005d09fe012802e834f0eac2d240dd8a460b2a017c4db0a2a148c02380dd162e03740178523107600144df40dd81ba148c0238b070a461b3c0238b1d148e27a40d38a6d048a113c44441a784fe00ba0afc63d14d905160af811b034e05120ddc515104d06460b182511ae1060e12e80cd0436239a06ec5150e1a00bc13f8321052e20cc0e881f90a9a205c0c8868b030616841d2837d005e1b3c291854d0492053411a81bb10b20e2427480dd05d60a8c6ee8b510e920f441968b268377148c0028993037626ca13fc83301ce032211fc191029a08fc0a4402f89b600bc2918b0b0a462bdc3678b2f13da162c525402f8a4600bc367804715de2c1c58e81898a2a04c42b3402f805e1cdc29186cf03122bb44f38b0f16221c3448081d1029e31c400286ff13661dec1e087111619062629186cf008e06ec522818907822934527856f14a2076e0f4841c8313148c0dd80051325048628f8870805f1cdc28a802e8117079c28481cb039a0abc293806f099a0ec2017c041024200bc2918b2c805f04840178523161500be017818905fe076c090828904fe06740bb86cf011509fe291824305b61b3c17b8a7105e210fc595834104fd0bde2918cbf08a22cf4198834116550a262f3812183b60bfc0178189060a04841448523161d0a2622582430a460a2453a80cd1bba1c0c3a4813d090e009a144c289197e0bdc59e80268243112c18781770a460484690833f06e504860bb83d1024229ac29c87ac861f0f44090844b0766148c586430583120bfc0ed802f061e06740e883051626090c0de87170e061c244fa4305833a074436783d10bd60b6c121882b060a2d42187c523164e148c584818907a20bfc0ed802f05b61b3c121882b0bf20bc421f88ff1ba61c1432c870913e5076e18786cf03b50c3e17f8189005e1b3c18783330a462c4459a81771af601e416d87f514ee0334690839b067e06cc1b98273087e1bda199c02f03120c3c3678523166a0b6c29186cf16661b3c1d9843f05e2148c42c430f8d9e148c59442ff85fe148c57b42ff85fe0624017847f061e05dc0ce81d10a462bec22583d106e61d7c19f865710b50c3e225852315f60ecc57c43058bf210fc17842ff8d9e148c57e42f1819a21d459c42db83e62f9a0c4c04105b6148c17f8305005e011c58b8523008e008408682f103a2062458342f18a46011c08f814f160e112c2918243027a1c141788b1a85b7148c16d41898896090c0de8cb70e361c5c59e87030f62009c19987b90c6e0e340c4855a860b011c218430182ee022c0ce42ff808e10ba017c515005d0bc612188fe805f010401742e9848e114459f402f8a460ba401782eb800a26ca174c02f0a460ba400289c285d300bc29182cb05d226fc002802e85d31b3c1e882e9000a2714090c24308962fec47f87610e0a1c7409087b885d300144de42cb800a26c2045c5410b66355a017c0470a462c1c29180471636148c3678047059600bc4db89b91376022c4c0402f808e2c5c02382db04862c5422588ff0e961c14013802f02790b6e02386cf16390b2e0238aee8583148c26d8aec85571acc08d42a3949a00ac53942979066239419082728513205469241f78d0e170c2a48cd5061e047a097c0e70a2a0ac409784e305b6046a0c9c6b31201011e4458046830b0db42c341838322169a05ec69b0a42047c3be8b42813f14842c7404d8be625dc16240498a26106a023c725043a044c023804d030604d4023804d00920a1c64783cb0aa60cd41c380bd172219940c284c70b4e064c10886150c32148c585809f165a23445254183809a011c0c180490aa60a1c5e98d950a3a0fd45aa852904f60e1c05e8b91030a131c2d3859f032214bc0fb4183808e01342a9818306b610ec19d84c504f2) (ReplayFast.packedGroup 6 0x152c2e382f319ba19aa064c28304be27744ea82f313b2272c20f808706c61dfc3b0871d001600d438685150262039c1bc80c903a22e1c4e981bd0486278a164c2c913d10da6017825e86c718ac4f0435d85b60bc20a2c52101ae35dc41388c9028a07f21a9c00512f90c5e00289d684bf097c18b8353006a24040a7870d03a20d744e989d713c600244e384db043227521aec35306af177401a43538cbe0c5e18b835181ba00d218bc5c5000e0c7c4e3425f84a6097c4e38cb10012275a12fc2530b92097c18f89d684bf0bcc12f42838012271a12fc253069219aa129c02f005a00d2112c3171551052e2e68225085a241c00f40bb8176052a10bc14d00a616e434385a70506094c12f82730c460e242138216869b143c0124335836e009a132cbe919722f0a084c10908960992199c02f153200b458e432d801600d218bc02f151e00b457e430f970e147c25142eb94ae28cc0158aa681ff03fc34683e304ea0d7448842df8cb20ee2168c245089e1b6215bc1d303aa28342df8adc8557091436c42a3821a001c2bd4299800e282a13fc9670dbd095e2918257044209fc0ab80630dcd09fe291822104ae055c240425784ae0884059c0270a4602ca061c5130e7e323c1918c630942030c14c837684af011c11080270a461b92013c027047b002c110c02f006903de23880f683df05540668d210072015c0c940ab8ad207ac31783e9189e02ac03a418d83d60b441104155831a0784049806e804f009c2f68523004e00bc01a80470de1009e0178035004e07bc300852304ae2c5c2e386a50a961ca458c8b1b02a600b458e865907461bfc3c1855f0db60e5c19f87050f661c1c5a689690676291c21f8155077a0eec318823d080a0f3c1c74257805e00d40038a1f01d212020f7c771004d01de1ad85d4804f01dc217802f006a180429181ef162e171c00380270ed9063629380cd091609cc0bc8774804f00b458e844b12d225b40c681530746174c383870507060dfc59e8b4d0f66009c1a2844b077a2fec20b86a90ec61f4432c866910f208f45c041ef805e00d401686010a462c740c685cd148e193400b862d05d62c641d186ff0f061b8c10685fb0a4e09cc58d865916c21b6c4da833f03d303341a64077808e00bc01a852303d201dc0038a2280ef00bc01a81ef008e00b412b8a251456171c63b8541144e0e8c3838b3d00ee009a0f7c02f006a00b44f589f1031627b20f4c047005e00d401685cd03d206340f78257144628ac289850513f2165441c864d062e16b400b4257805e07d6003803483df00bc01a80470dad07a6023802f0dde00d20c9c17d0cc62f020c0c4cd04e503a62a582a2817f19cc2bf8cb4805f00bc09080be805f095c01740458c3e16ec0958ca30d1603a422288250c2207441e58952805f06040228193017e147c017852303d2205c50c41e9805e02fc480870d029e074410c8ca3145506060f48193005e148c0c0898883d307a405f4045808a00bc2f18193817e064c28f8523149207bc5c38b2883df09fc05f804503262c2428f881715ea162c4f5412b83de147c35982ab023e04ac0fa419385be09fc05f851f102e037429182b712021c340a781d10326002458e41938432064a15bc0450a462c441878b0b03160ada187c523008a02fc3f882b685bf328c05f42579a2a02fa0f4c1310e1a1cfc64783230bd20dd429f40bf8a2a09fc40b80be83bb19645d9879880cb118c03241db8a42209c6bb808503f9035e2858509103102fe05f802f01ae05be2918a1881af02fc0b7852303ba15b40c940bf82de02fc1e08256817f1454017816f03d20b7c29180bf01ae289c5148a251b521aec0ed8a2a81af002405fc5150a4605bc022802f01ae287c2b680be81af0b7c29181e902de035c2a5856d16322c6c58b8bbd03ae0f5420e8b1c85bf01b40b741e98a4605bc022802f03ba287400480450a4615b458341dd808a14540ee416f82de00bc2918a190a460cd40c9816f82de0cd4199833502de1b3c1a88523008a00bc19682df03d228a45128a1f061e28aa1a8c2df0692148c0178351139228ac2c589f886a3148c0f4c1e91202053c65b800900f50cd61f5816e866700bc291804516122c9c5118b150a2a0f5c0eb8b870a2a2c9c5948301083a2c92192c23503ed0b7e2918045005e287415bc009160d0a26007803681af011401780d684af146c02281dd805e02fa0b7c045005e145406b40e584e616d40b7404592ca011206fc51501c9017602e80df1032142c0a240df91ca098c06f84790572142c67c814b057a07746bc8272839f059423c81cf0a0e0174350814903760b7c14441cf88f2059440c8d771a32142c0a286b7036609cc12b88e7056e073a15cc26310d6376c15c431b84c602d214cc4fb06360a62183ccd90afa0b4c16e830397c2071a06dc30317ca0c1a022c4930046036c06e802f04fe0c94022800901ba036c13f842f064b00bc19280090a4628a4515844b0766289c196c51b06010c96017832d064a0f542918b1d0a2a0c0458c81e90cb909fe06e827e865b148c50f43258a462c6a06dc0dd01b600bc30480db0a46002458b4305848e1c0c3a487b109f10bfe29085f7052a35f46bf830685ef078c6f840db81b617344b083d88513077c13940db81b609fe017852304fd064e0048aee828b017413184791aee)) (q (ReplayFast.packedGroup 6 0x126c16b81e106e205e400e839a832b126c23b81c11801055602d806b03ca07840d7808b019a17343278907110a0244245843f08ce09cc13a80f903d204641b283cd067e00d40a78235167e06ea02dc1e503c2033435a81550b9a0f7c245827303d2016c1b3888108ce02c202dc1e503c203340aa85cd091609cc0f486b507c60f9c194837100b60ea415341558d6a07940f083290116033402a8283032a088c0e2825903de0554139823700ae0bec153c037035a007a141c05503ca078404580cd07e612841148d2103d2122c0bc817c846f07ac0f281e1019a08a41fb848b09f609cc1b881e883bb00f40f4817c835f0ca4066804703ba08a4293848b035e07840f5827303d208dc35a84a107ee13ec21a843306e205e41cd81b3836606d429f4237865207740d782370231097e27984eb08ee031211bc0470452149c066848b03c209cc0f481710382300411b84e909361ef211bc0cd008e08a4245837109da11dc3de41c183822ce41e684c917e906be06680470452122c29381cb00de089c1398237007206bc6904237819a011c02a8229045a02c45ae896f093211dc118c4ed02aa0dc2116c1cb039a022c62c81ef02aa20245fa42298b96170411181c504b225bc037843707ee13a427a849901f23132111c0cd16720f3426484770423126424d81f78d6a003401c4055819a0154131831b079a132423b849909361ad44b78d21045a07940b082b904e6142c10d8cf883bb011c0db80270c9e10c4045864f036e009c00582e0839f0f9c53d81bb80162a9a0dcc51506b9019e48e8066835707743884119801a0e6a06ac0d505ba0b4c35981f3051204620c6c34b019a25bc169828b015d044e066821f0422089c111806e8153001c54040a5969a2cf4369844d096a14b405480e3077a34941bf8383068a08dc052841712b902ae4a681f6811b023457380fb159602ac544800510be26b2046c113157e023455880ab151215540c48aeb0a2a04c41928ce6822703ec56580ab1512002426d8a1281f702ac06e8a88815702ac0058003159606644d640ab95aa02ac2a580070016000c5098acb135a030e24b8d1b06b609e419d40ab811a2ac45738153003202ac53280c3157e171c07d8ae300160a7c5658707195e30dc57540fb8b8e044c0c640c38156299400c808d15622b9c0a9810d0e1e06e43838583053e2b8c2e28112815700640558aeb0b8632bc07d40ab811a2ac4573810d01862afc2568003001626b456581bb0155030e0468ab115ce054c061813d0e0e29042e38b4d000e284c089861715c5044e005831f1595030e0468ab104862afc2e3800b1596001c2898a13119202ae0c58ae2811b0234571854d1b6e14242a6851518ee044a046c08d01560374046c231135a073c575808d05aa021c0618019035608a4532840317de0e0456a423180062a220e7cad501860064043884d080e29020ddc1d10b060f9c4b7418d800e284a099c1cf03ce06ea061c0c3151204cc69b8003135904ce0618113951203ee0058aca81870374055cacb107600144d64067854e019a022c73d02a613f200cc01915b217140204019803201060618aab008a2b740558a8300822ae412f8ac5195e18b40998ade8187097c4b38ac48033010455c80191475011612f80451589010612f8ac5008a097c0208ac4815703740554045808a1fc407d8a8301de030a022c0fb15061fc40c28ad90046011455c40c3864612e406140fb822603ea099c4f115b5041e32c88de80332b3c00c80ab84be2b1200cc0dd0156101c54185bb0b86006400189a680332a0c56e81d515be06dc2348adb095a196455583b905a20f2c2fc8bc70696006435a40ab959e28342dd85c315ba2b7c0eb874d0eae1d843bd871d0d2606f456d8243155609241414041820e144c43b88311206010456d4049831a02aa020cadd0cb2189c0248ad9026614840208a0d07aa08c42fc8841102108c656e81330a42010450681df0002269a099ca830b8e01242898007141a083411881c70a4e09cc19181330b7214ea118c62715b221041184283800e2a0a118c6590bf2091c3348dd3029e054c1e88a8316ca2b120efc515038e11f40ef86b308fa077c2e382f70ae6071e2e382e8811703340f3808b023a01bc08f82310d66096410f81c684bf00144d3800b00122a0c506825f15721454386890110762e1c0e8814f1556086456f425f8016136c541404981ba2a0c02480fb800e2832024c04911162b7c55c85c501f62a0c15b84ad12ce2aaa07dc5c51572222c56f85210b1e283407d8add0a1a21dc3bb845881f7155444583e5196603ec36042578c3e184c15d8824815f02d43b780ae811b0284163808c842b2d4458340c9836e095a043c08713c60a040644087810e275c141808713ae0d4c0648087042a0d8c42b866a842b03242878627010e275c2e7830106590326064836f010e275c0048737138d03264ef836d062e097c4ee808713ae03244ed83630f860ecc4e6843f0896278c1b78009138e1d943b5832104c208521b7c0870cd50db604385150cd50c5e4be8087062d032604389d706da03220acc0cd12de01bc21b83f709d2118406240878e7e0cfc64783cb13b2144c12f89dd1396037401a836f13b60d6469b89df12fa05646d489e31b4e1d6c0438781090a0d8a1b7c25f13ba222c0c589e286db) (ReplayFast.packedGroup 6 0x9b4129823500fa053c00c804b087e02c406284d3008205540d880108083033400e8013002a053c0578235051a09b41298057067e0064025843f018a13ac27480b109aa01041b8817101960fdc5ea40578026003c00e80cd015e0a3400a826d022600e40f4817d04e6003422d86b500de024c11781f107ee13ac04480c50c8e1852020c013003a0334057828d002a09b41298235029e13b4062843f0c9211d4020804b067e016401c404b86622cfc3a48aa51bba2ab201bc0150026007423b82f0802315242d1400f802a004c00e80cd043a003c0088037007205dc0b982f10936012c1b8846b182e111c0d58095022a033c35a404b893613b41aa8476807b046435a40118022137c4804011802a00740078d2102e60bc410e8013019a305c006804b02261ad404983f7086a0dec30a82b50ea1003e066803d0072003c008403d819a00f4274849b018900f601e816d02ee033460b821d002606ac0f686b30a06086c59c83cd040e255c0ae81a706e1004601e80cd182e0874009800d00221ad4037809307ee10d408b853c807b03341cd8d2100aa0464096800f00ae1ad408d85030126081c5d84015810a02441e6825d015a021400a83f5003a004c04883cd04d20334058843f046a0f2c0ad8047011600d400c80fb007a0cfc19887450e961d243bd87b300d607546ee85db15c21964572406b957a1944560403d819a0244058808b010a00541f98013079a09a423b84c7098a01ac01e4091810a022c00984250446097404880ad8a420a5a048c08b0026021421282231232134c267825102ba00541fa801d022601ac04881fb027d0246009808b044609441728be3024901ae009808b084a088c0a1806a802b021400e86b5002a04643768c2f02d20d2a042c425012201bc35a808b00260334042822304ba024c12f83f703e209cc0b08774812713a424c80c48123022c00981190126109404280910445022e066808b167202c45c882b309a603e2045c55308d6022c05685d10299022e1e6825d0aa61d4c05b88cb02c209cc0b28035046a11ac21f8013003a0334092809303a20bbc35a83cb019e37ac01c805904f2022a067c4df08aa007a05bc3cd04ba08d42a9875308d610fc009801d02820e6c69081a906b6111c1398095024a04b435a81d1006a0f2c045c08b0016148c10a8b168117002c02dcac716a22ad2009c0f700260f7c1f180cd00b600e402c82c280d705042d3405b816e016c167801307be0f8c1f384df019e01ac0ae808b02d60dc41d081a681170b3c00e808b051a21fa045c0cd167202bc23382d305ae0d9c0be406b87d20f7c00e80cd079a02c4146846709fe0d9c0458161024a01ac16c40cf803a033c1e6828d0562050413640cf8ba20af4276807d02d60dc205bc01307be0f8c02a82c2816708bc29e405b80260f8c066805b1a420154144823880b70354167801307be0f8c00e80cd02ca06e4025846704ea016401c8957075602cc1e685d100b502ce15a86808123058411d408b851a2004136405587360eb46904013803a01540c686b5002600546dd405580aa25bc066816516de2d8c0f980d7055234840a280910cb5015635a811919d200744b7829305e2117423386b5019a003404a803904ea255c1d5804b0436016c1e682b50b49012e13680ae803b06dc00e804b0c9e015400c802708fd015607b804b819a012c131831b00aa0f3426485d101e5012e00e808b036e02cc06780b70166033467983610072003c02540cf808e0a1c00c40b3816605e416982dd03ca093418140b3803a022c0db80b3016f00640138a9100162bc2059c08b006a06dc05980b70346022c0668195079a033c058823504b211ac01a81ad02b202340e881e104e607a419f81a5029e1dd20d2c1a500162b243348acc835b03340f5896f012e0fbc2238038835725bc1f8806e832b06ac0ac80cd0ad2025c0568195006d06ae0f081e503d606bc35a81ab073634841af83f709d610d42198bf5035a09cc160800f0b1906b60d5839b035e1ad40f58d2106be0fdc2198435036506ae0d786b503d60794045817d032a07a40d681b108c213240d583f6835f022c0f280cd023205f40ca82d71a9602ba0d1c43f1672093412c81a30736025c0f0805704e506ae22a84350a7d068e21f8b39049a05e406680b1193e007404581b7029e05f40f4833f034600641148027045a2c045828af115fe07440f581ab1605068e21f80c9032b2ce4126808b02fa07a419f814f02f208d406680b1193e00d40ca81a303a207ac04681a5027a1bfc3c1800b15920a3c56641a5955a2acc55781ab154d068e0e5863517e906562e081c502b105e600e808b019a011c00c835b03b900762e3801c82ab00dc5df8038803b055400e806f019a149c24581cb044e09ca0aac01d12de01bc0d78329011603340aa85cd0c9e0f9c176822d046a0034058843f0996073a0aac5c7003a073411a832900aa07a419f806f16ba06bc066800d006e053c0d281b1010e05542658ba7087e0df402d80b082ab2ab45598aa90c8628ca02dc15d0b49007619480cd03c207940aa805b091609cc00e81e880b7172c0e28222803b0b5c0aa8329019a007427580f909d613cc5ff8922803b016c0358329003a05e406680b11672031462c823082f300545e3401d80b601ac647832902aa065426384ed0346)))) (q (q (q (ReplayFast.packedGroup 6 0x2160428055159a101c1de87610e3a153c5648ab50b86310466e808d14fe1eec5a28aa7046a02ea042c54506c2102c437850f0b660a0414d408194fe2ad40408093154e028c3528ac881032b0c00c808700eb020451b4055956a091404380fd146d00a6122844f0242023432887b5169a1d9c51b400f8aaa003c0118147073e00a40068569158e296c11a8087010a2a9c09d8acd146e03f4561400f80aa2b1c03a8aa7001e02140a3400f80ea155404c8a5b014a079c28a800e814b01340ef89a2801f047408f800f060d026603a8aa700aa2b1c0468965159a1964123844f1ba6226c0f38659048e113c3288dd30f6a1b4c5a68516810b29fc1cf80a3001a296a03ac055158e01d4099839f001a28dc52d808715860204049801880eb051c4d1804d00ba079c094808504962334419405580ea136c51b8075011a01344d18099159a015411a82ed180a078c107819e8133268c62e825b033d015604385cd0cb2026452d82f700a902662e680e1087e114444283c9122200642158097888e0e1203aca7f028e0e7c0068a5b00ea2a9c029c053146d01d604b814680a7028c5638ac30132054c2aa810d073e021c07a80e3005201d4119831900320e04258825b041a061c13985b900a501d604685cd0132155409b8acd017e091c32c8869110e064c1468270805300a41f4862f03d603ac03a40a3814a023405380a3146d029e052808d156a1f7c3838b4d146e2b0c3b38ca3159902963dd8ab5146e02941238acd0b9628dc0528247159a08d43dd8ab5000e28242e78555039a079424e40a5800e04340a38087000625440a9813d0e021c1c35e8b4d014a2b0c00c876709ee0cf456640a382a604341cf856916d2021c11a8205027a1c0435e84f71585024e13585150126025e031839e812709ac045c515028d02160f388d718261a840c0406994ba019c569807d159e358c09788ca80cf092428d8a5d0c4e2aa4123808b156e32fc6738b3d00d207440fc892f058a023438b87b100ce18dc32b8085159e0efc0498ac315a20f444154085810a17ca049c1f90a3615146ab8589075603fa033c451089e2b3c56883c100ce02444d2406994ba01a4227864115a101a65548a5d048e146c08f814f027a1c143d9808b156e32dc3988213033a269465f86d30aaa0434053863700d220ac56880bd01230014561408b8bfe079c568811f089e053c1fc817501720f2c63d408580fa2b4c313833f010a2aa42c082a901462b0a042c33f00fa2b4c123808515860d0c4d2819d03a2079c55b81bd060a1c5a042c62708861a54618814f15a20f2c0ba407d810a2b540458235048a01f2045c08515aa0abc56880890e0e2d8c0a781f90a2a114409e8aa9104e26941a385f3108a32943a586d1066d022659e8b4d0fae31b4561408588a2021432887b5167a2d34198833f06822b0c34d8c6d15a1021612284db156d01f62b48ab680df0664561803d00d7345400c800d14ba113403784ef15520664561808d0f561d6c3b087030e3a01ac540851b033a2eac0f38ab680df00640cc8ac30a8201bc68a808d06e601ac19f8a810a3605dc6bd82db01c901be0cc800d14ba2b0c15a82b118be0df425a874b0eba1eac68a8ad480d7002c0cc8ac280b704cc5408a39081a27640358ad70b9a043403e8a5d08a2023402d806e80fb0034101406f93b2103456b8a5d01c208d42098c0480d702342068ad70b9a07341ff823514ba114451c80e100b7002c32c8ac301062b4a02cc0591502012c392829880b3035c0b2805900b62b0c2908bc310fa35dc46481d115ae07f401c82951a3d016e0b280091416035409680c680b3003450581db00af00245614055838e067a026c001000a2822025c00b1585010611a84bb029e32da01ec009141500e655b804d14b900de00c802715e900ce0038a0e802b055c00a8ac6803b000c4d4401580c6004e00289a88023009c55b400d802204fc0088119003a00cc008800d1a4200dc02a849b04ea005426483cd001e0c2414581fb0d6a11ac1fa83710bc214ca006c0330022348400984f309d612fc01b86c506b600341e680390d6a0fbc02080f88073004408c400d8066004425f839b001e005400e8309051607ec1f7800d0d6900de0198015003a2ce414582f08067004402a803308da003c00e803710521bb40c6403780223484009800f006611d4129843f006a015424d846d04ea12fc0e8801d019a0dc4428818d00820f2c005805b046a02ba019c037167209540088033007a003c0088d21006e00741fa82fd05f607ec11580b2806f004409f4033802200f459c826104aa0334058801100aa34841cd800f003a1284019827303f606d41f7839904ea0dc426987208067004469084a1002607c41fb84eb01f1004600a801d00220b4c0198b3904c20bc2019c00f002a004416982d702fa00cc26484c5098e0f3415880370aee169201bc0110066130c263800f019a087c16a801d007200dc04b8bb90bd2185201bc0cd03ed00ce06682110066003c00a801105a60b5c0be803704c2150c1e682bf02b601042de8daa80830b54169800f002600740fd81aa8067003c00a801105a60b5c0be82d5003a0334205836119e611842358039074e003413a86b500de0fbc5dc4011802a007406680af051a09b4370805700660cfc009800f003a0334057828d002a) (ReplayFast.packedGroup 6 0x2a1201ec039003e033c009c039003e0374563883b002500e601e803500ba00f404680dd0a2a205c01c8a5b000a265201cc8170a9a005400c844d00720f443d68005067e010c0cb818e8073205c01c8249159100e600a8019007233345a984070ca9017602e8065011a00f401a85210492018401c8015003215342bc814f02c602f40348087068e14843aa87450f06158c32c806e80d30c845084065810a018402e800501862822030c00100bb00f404680150032017403289990012268c0308521135601a4037cb87011d01a61ea844b0cb219742c981d108fa2682032c08d00ba0f5401e8039002a006401a81651292023c0df808680c3092414080831331017603080850096017409885151a3203144d0406189ce023c00a803f8316006201ec039002a00640868003000e0184042803d010e101c1c0884d1ada023c21f8281129209a405a803f0e7d0186005808d021a005400b8061011e00e400a810d002e006414f871b0df60192030c039002a00640308bef080e002c4458a3680cb049c0654061802a006401c8381010d012e504800d134500f64fb800d132100e602580390c162b0a01cc03d00722b0c0258005134a20740058a808073012c00a827b17a60fd41d48061007200341bb84a904cd00e600f8ad1009614a455b8bd3067e005400c8a5d193221145a9852d011e1d2c01c82450da2074419b4061803e2b44025801500d609dc02dc9a500062a02025c04b134a00140308ac28097023400f8ad1002a012c561805914ba003401e405980321f0c0378ad2809702340258a810532007c5688015003200340938a5c80970664569801f15a2005400c852102ca209c43e81d1011e19741ea8a0b001a01a200fc0150032007c02587f100ca269402d805880cb012c00f806180060374540404b803e012c027c0571415012e00f8ac31126007c00a8019009e0164025881d1501012e00f804a809f007c00a80190092016a021c01500320d04021899902ce063a021c16502d62a1a019c7831202053c10540298416023a00fc01f0bfa005400c854d00522ad430385c50c762e4c49c808d159202140a38035002e12cc32a8087011e0e04050849d0946085c11a843f0fb500a60058356803f17342fe8b930a2a007c0318146803f17345c985150bfa0e7a00ec31f140d005600a872f0aa6005400f8c41011a08cc047801d01262b2455a89390cb218e40308a7f14b610fc155401f803e0bcc00a80290b9a2e5428a839e8053007c01480318012281a014c015006200540148471087e007c119808f003a154c00489fb1422091432c89390db227fa018c6eb011900a600a855300c1007e00f80150aa6010c0458db6803f00543758033002a08cc006855300520f7c0388073052a007c0a48cd70892052c2298420803f00a400a8031029624bc193801e805300a400a4033802a0254014c065012d0056014804f1576005401480c71352013c55d813300662a12027c029018e02fc027802901aa2b1a027c029019a283c00e8ae1036e031c4d4855310322a140e98b950b860a14047804f011a226c1fe81ff0d91033601480c71352154c0668ac701aa206406740d580521454067c00b1509033601480c71352154c68d835b039213140cd40c78052031c0018a84818f00a406380290002087450740c7800a2b1a00ec2490052031c54281010039031e28782ca8053031c01a800b005204d4049402980522ad401480c7006a144c253835b00062682065c08114b5031e06f8553107a00a406e80b1956a00144d040298162031c06e8028818f02c42a9883d016203160028991005600244ca898701870644061402981622b0c1248ac90aa63684047802914b614542bc8163103219c4061c0e7017902c601a80c301620212061c0c30163000c05840c38016051c01080b114b62b0c02ac055146d02c62a980b104de34dc4d58991080e25c40468513177a323c04783cb05bd02fe3978d37135102c614c85530006030c4d240a593520034507408f811e00640538ad701662b340588a8b015a26bc1a185c5120221240a78ae9014a021a056c0b1151602cc566808f015a0062058c0b30161029e05380b3811e02ca053c0a7142a002456640a7959a2b940058a8b014e003406240b180162b32047c0bf135e023c0008a14811f02c457280bf0196010e02180f10e3e0f9c2418463011e23cc1718105067102c606380b11599032e0638acc817f02fc56680b100ee2b9205fc0bf15ca032c00680091429032e062800b151502fe17983b501d202fc1cf40c780162a2c05f80c50012285400680a6818b299c0048a15148600ac26d8ac0817f01b4572403b8a3e00ea05ec54d047d026e373809a8177076401340b98b76095a05bc58b004d02ce00c80b3016e2854194800707b22a2a05bc72501672b94058c0b7016226bc69b8019000e285400680b2816f037454540b3824e299a058c0dd00062a2a057c595058502b6056833f0682161c57440ad90762acc56b85151202217c0a78ae9010e042c1c08b3d174e002411a8a15054a00345608cbf14cd029e00289ae814b0e0419787450f0615842d487350e8e1ce42e2800b15161454098853b06260c4466f82f881470f5422c4099953a00bc5684085828e00341cf40558132021402a843f159a153c6d48c9109b102660db84930101)) (q (ReplayFast.packedGroup 6 0x6c414836a805315b400a80130402006404e8841005200c452b8aaf048a041a018c0150486042446f865915c100a600a8841013a004c5528013040201a446f86591579009602f8329004a00a45028a17005e002c5004029804a032455384db001629ea012c01d004a0c7402380190316023a012c16f1409007600a8a1b008e2ab200ac0150a46012403880c9002b00540148641004a00c4046802900160072018c0310071007601880150052043403b801d002a00a432087bb007900c600e8015005219042a58607011a18e403f808f006213c40198a5b007b00f455a4033801600a2018c64100520054012c00b159100760428028802b00a400a8513003a163c0038a04803b144c0128513107e023c3f8808d005200c4019805309e2171400e40538a2619040454033800e00a2018c029000e144c20d80190fe2023441f808f0052021c0868641142219644fb800300da014c4c380170a0a02ba014c035005e00c42e68093006200d401783510c8200a40078ac8805300d401780310c82259404783290072023402b8029010e0024508810b00661d12018c035005e0d440188083156900c601a802f005200c40338034812717d400c4057805200d40178a0b06a2015a014c035013e00a203eca5d001a2692034c243048e2962014c02f0c8201f401484db00d22af2014c4db009200a2025c04b14b5020e034807c805300bc157808d010e02c455a8ab701d2006408587450f0614544808b87029e00a203ec02f002a01f402484db154901f60178015140a002406e8aa680db103c1ee8d5880cb35ec0fe4061805e2af202ec02714b1014e22880d88093014c00a806100ba01b41108065044a012400a820900fa1f744388afa80fb0054639871301d21cbc0128a190ef62bbc6e3880e80cb014c02e806500db148c02ec06100da019c1a6803500ba01f400189ab09e202343f8814680fb00544cf854b000a33dc553406d80c203a403080670e5e0e7a033c06d00c3018404180931502019c039c9a5000a0374561406780c2020c0498a8100fa01cc0c28ac30012282c033890d15ad01f6030808301262a040068a0b00120f64561407380c2020c0498a8100e62974120807d1416002456187f1011a075c1e18cb680fb01cc030808314ba0904569809315020064029807d15ae0bd45618341010e038c36a843f061d024e041807300c20434196800700062b0c50589a50fe20664006808d15a61eec52e408380e601840298065844200b4104802f065a001c0328047139202dc5154065802a01ec0324049805e0cb409c804709020122039c061002a2aa4112802f151e014400a802f151e2bd42e280390c5a2bec57c84b3002e00343724061802a020c2918019012601840398087012a023c1ec890110be00e4553814f155e02341058d2702150256041809306920182039c0150106148c4cf80830126018400a85230002001403940938106148c042c0150016001c55387251409020e2918019007201a40418513011a20fc0478243010a1c6c38b8b3d0e061ee409e8187029e137401a800709e2022e2c78a10810b06f42e288c90b05020e046832d14fe17143168ac90f7601de042801680d3145441f806880e72a9c04f8a0480bb08cc047405380a600bc1d78053005e28dc3f8808d0a4201743208a3f107e17142c78a4310721a5c4fb405d80a600bc00a8a3280a7017400a87c100a501760298523075e014c291807300ba28bc0e98641147e20fc2568a4280e701740298523146e163c4fb405d80ba144c51b405d8a46014e51c802f146208f4003801e80932a040238a988073014c02481b70fe20054011803880a70174157802f0fe201cc02e802f00a62d1c034c189011d017602e87f100d20cb404d8a99001a1202034c7f10a460212029c053055e00bc00a8a05005e1fc400a8009154d017602e8069005e01dc1578a0a80ef00bc3f8805680bb01a401787f1002a017455382af0012281202ec069005e01dc1b48019055e0e0401787f10106090432a829d00ba023a041c7f10cd901de034802f055e008c3f8807380622ad2034c7f1002e00d4034805300e6009c1cf800b00922ad2039c52304821fc4043801907020e7c32a8c4f01c610fc34f4053806a1fc4005805280d3005c00a806913ca2aa457a8225148a18f40648aec80d3005400b87f100d20044024803880e30054037c01115d901a600a806913ca2aa457a82250c7a2912034c7f100d20cb41488ac280d309043f8832d00cb2b0c05d89e880c30054173405d8a2220fa029c01508622a9a01ec1b7004e014c5644039876e009c1cf401f93f2011c523401582f6004c00a8523005e144c1644015803e00541948013005e00d4291863b0bfa1534303800b16360ccc58c84b30006005c4da800d0135007e2e289670c76007c009802f006a148c2a686070072002c58c4039802600bc00a83290b8a18a400b8b93006a148c0058a4716360ccc32c845101c208d46ed863f0c89007e009802f006a148c0bd85130c1d0056009802f006a148c00a85c504fd0056009802f006a004c291802f002a011c03b8138802b148c017848101d2026a009cdf90072007c01e8ac700ba017c0468013150a005400c8003135202942d88a6115c2055c55d854d0a2612cc5de808e80bb00e400f8a0f0072007c0098043800e) (ReplayFast.packedGroup 5 0x141108011000a148c012801b005a005c0a7801d000601bc005833315de01ec58d815102a62d140ea89b516321c6c006850f0b6615043698b4d14da355c3ea8337069d000e0028523004a006c3078005005a148c00d86e9000a000c01580208007002c291801b13d2000c02f89b5001a057c00f402b802e053c00e80050a46006c02f88cb1ac6061c11a800b16362d1438a86f3021e048c104801e8043148c00d86de803b005c00280251bf2006c01685230016043c0888b0715de01ec68a85651631005e00280110a46009400d800b160e0074291801b162a0ccc017805f0902003400b89e90c7a007a00ecb07066600b42a58c4116360074577807b059900765838003136a00340808a6d0e162c62008c015000a148c00d84650131001600880210036051c008801b004a00140108013156a2a9c00a8515002600c2008c0150022009400e802b1576268428a800d00ba04c4480885f170e1c640a78061011e1cec046402b802200ac00e4031807604c40c18567046a02ac053402b8a2a2e1c0988567011d007600a8013004a006c5568aa5133e00341754011803600740a380150032004400d800d002e0cb40438075158d007600a801b003a0cb4563401d8036051c008801b001a0cb402a8a5a80230054009802500362b0c5688aa9002200744d2800d14ba00ac51c4029802a003452e801315522b4400c802900d60234569851f011232fa014c01515862b4400289a5001a016452e402383ce1454011832b023e0234047814f000a0f440ba807c804b009401780350006009419a8523003608f45778063136900960db801b00be009426d80350016005456380810095009600184db00690076048801b849e007400d80470006269200ec0dd006a011c009801b003a0114191827b191e0fcc289817f005200c45c3808d03aa004c02280b3004a1a144d540318a26004c5578b87004900a600a80470026006c00e8045191e0fcc191827b0a2605fc5c380b3004a2b8455e826b007d009604680b30ce6196445e830b061a22fc0d088c0803b00a406e85190036011c39f832306b209ec00c808d006a0754012801d1206268200ec047064609ec046873f06b2006419f802903a215540ea8151010e0e045d38c8d046a061c5ef801c8053011c191827b011a1cfc1ac8019191e0f2c19f8323010e0e0419787450ef618142ec4025808e004c0128aa4803b011c55e80c10b5e03b200dc0150036011c289800d00be2e1c69b80ad071621042348019002e02340938015002600745708741002a004c00e872d1509006e290801b09d20614006804701de02341328b89015a0c54014401b8a0a))) (q (q (ReplayFast.packedGroup 4 0x62c001802f000a026a006c22100030004002800b8006013a000c015000a000c006808d14162b440eb83d500160064007843f002229741a780a70a9e000415689a480230054007843f001600640028ad1001a02340018a0b00262aa413e8ad30146029c25780011349003e00a800b00320014568800d011a000c50583d503ae004c554859316a2195c11a82430482029c52e854f08ea040a005c015000a2b44006808d0006282c0548521001610fc5f587c501b61d6c19f8cc28017005400681b7000a004c5548003011a282c0eb8ad107aa0a84053855914ba0a0405480410016005429080b501a6034406d81c300ca2f0a006c0050006282c00a800d000a003c00a8ad10a3a21c400c81090151003e00980051551003664c80a680170bfc05a40058a46004c001800b140a00240028aa68017005429180030016283c0068009158d003600a80dd0085002e29180870006002c1798009001a01344c3400d802a148c00680a70a92170c66e832c801b000c291800905e6003400c854b073e14540988b6b0ace281a006c01507020bcc64e8d7307a60e7c20180b90255002e29180030016282428980dd170e27fc50a82a31a6e00fa005c0030a4600141cf86710a2a2404098870d00f22e1c0a781d11592023c10c800f1569001606e81f48007) (ReplayFast.packedGroup 2 0x3e0068001006e34dc06e8035001e009c028400f81ba34dc02d400d80020044009800d008e003c37840118442004a007c157001b000c009802f013500060028003000200bc006800f0022288c3738d370271003e00a80050006003c5128011800e0032007c001001a00b40028003001e001c515400f8002)) (q (ReplayFast.packedGroup 1 0x2600a800d001600bc06e8ad115860024505802300522ada006c02f001a2aa2005c3290015000e0018a0a80170004007800a8003000400680c900dd) (ReplayFast.packedGroup 0 0x500120004540800700050026004802f00e5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26405 : (runProg 6 (evenMask 217) (s26405,get4 s26405 0) p26405).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h68 h116 h119 h123
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u99 := (R u68 (R u67 (R u65 Z118 65) 67) 68)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s26405 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5057,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1358,Z7203,Z1358,Z1358⟩,Z2188,(R u123 Z3029 123)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5263,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),(R (R Z7492 u83 83) u99 99),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2347,(R Z3234 u59 59)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6098,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1760 u66 66) u97 97),Z7662,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u112 Z2484 112),Z3519⟩,⟨⟨Z1145,(R Z6891 u71 71),Z1145,Z1145⟩,Z1990,Z2781,Z3764⟩⟩,⟨⟨⟨Z247,Z5083,Z247,Z247⟩,⟨(R u32 Z1432 32),Z7250,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2254 48),(R u123 (R u116 Z3086 116) 123)⟩,⟨⟨Z634,Z5418,Z634,Z634⟩,⟨(R u32 Z1574 32),(R Z7536 u99 99),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2385 112),Z3326⟩,⟨⟨(R u51 Z954 51),(R Z6250 u75 75),(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u68 Z1859 68),Z7751,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u113 Z2558 113),Z3572⟩,⟨⟨(R u32 Z1219 32),(R Z6960 u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2058 112),(R u119 (R Z2835 u115 115) 119),Z3859⟩⟩,⟨⟨⟨Z308,Z5140,Z308,Z308⟩,⟨Z1483,(R (R Z7329 u75 75) u83 83),Z1483,Z1483⟩,Z2305,Z3137⟩,⟨⟨Z679,Z5497,Z679,Z679⟩,⟨(R u32 Z1627 32),(R Z7587 u83 83),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u48 Z2411 48),Z3432⟩,⟨⟨Z1070,(R Z6367 u99 99),Z1070,Z1070⟩,Z1930,(R u119 (R u113 Z2708 113) 119),Z3658⟩,⟨⟨Z1281,(R Z7004 u99 99),Z1281,Z1281⟩,Z2115,(R u113 Z2928 113),Z3877⟩⟩,⟨⟨⟨(R u2 Z470 2),Z5203,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨Z1508,(R Z7416 u83 83),Z1508,Z1508⟩,Z2330,Z3181⟩,⟨⟨Z724,Z5746,Z724,Z724⟩,⟨(R u96 Z1650 96),(R Z7613 u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u48 Z2462 48),Z3458⟩,⟨⟨Z1124,Z6490,Z1124,Z1124⟩,Z1960,(R (R Z2757 u50 50) u53 53),Z3706⟩,⟨⟨Z1336,(R (R Z7104 u71 71) u83 83),Z1336,Z1336⟩,Z2167,Z2982,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z5062,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1374,(R Z7217 u83 83),Z1374,Z1374⟩,(R Z2210 u59 59),(R u123 Z3037 123)⟩,⟨⟨Z581,Z5267,Z581,Z581⟩,⟨(R u32 Z1535 32),(R Z7498 u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2351 48),(R u123 (R u119 Z3254 119) 123)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6158 u71 71),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1770,(R Z7697 u99 99),Z1770,Z1770⟩,(R u113 Z2508 113),Z3525⟩,⟨⟨Z1149,(R Z6908 u99 99),Z1149,Z1149⟩,(R (R Z2025 u71 71) u99 99),Z2785,Z3823⟩⟩,⟨⟨⟨Z262,Z5100,Z262,Z262⟩,⟨(R u96 Z1446 96),(R Z7262 u99 99),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2261 48),Z3108⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5434,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1580 32),(R (R Z7569 u83 83) u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2389 112),Z3337⟩,⟨⟨(R u68 Z1027 68),(R Z6290 u75 75),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1871,(R Z7775 u99 99),Z1871,Z1871⟩,(R u116 Z2668 116),Z3615⟩,⟨⟨(R u96 Z1235 96),(R Z6964 u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2067 112),Z2840,Z3863⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5144,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1488,(R (R Z7362 u75 75) u99 99),Z1488,Z1488⟩,Z2311,Z3150⟩,⟨⟨Z695,Z5541,Z695,Z695⟩,⟨(R u32 Z1633 32),(R Z7592 u83 83),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u112 Z2431 112),Z3437⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z6402 u83 83),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,Z1943,(R u119 (R u113 Z2718 113) 119),Z3665⟩,⟨⟨(R Z1302 u81 81),(R (R Z7044 u71 71) u99 99),(R Z1302 u81 81),(R Z1302 u81 81)⟩,(R (R Z2135 u73 73) u97 97),(R u113 Z2936 113),Z3881⟩⟩,⟨⟨⟨Z478,Z5220,Z478,Z478⟩,⟨Z1512,(R Z7425 u99 99),Z1512,Z1512⟩,Z2335,Z3191⟩,⟨⟨Z738,Z5943,Z738,Z738⟩,⟨(R u96 Z1654 96),(R Z7626 u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2472 112),Z3464⟩,⟨⟨Z1129,(R Z6533 u99 99),Z1129,Z1129⟩,Z1967,Z2768,Z3719⟩,⟨⟨Z1342,(R (R Z7128 u71 71) u99 99),Z1342,Z1342⟩,Z2172,Z2988,Z4843⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z174 67) 68),Z5066,(R u68 (R u67 Z174 67) 68),(R u68 (R u67 Z174 67) 68)⟩,⟨(R (R Z1407 u75 75) u83 83),(R Z7222 u83 83),(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,(R u123 Z2227 123),(R u123 (R Z3047 u115 115) 123)⟩,⟨⟨(R Z591 u4 4),Z5293,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1549 96),Z7504,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2361 48),(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u2 Z900 2),Z6178,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7704 u99 99),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u116 (R u113 Z2550 113) 116),Z3534⟩,⟨⟨(R u119 Z1178 119),(R (R Z6919 u75 75) u83 83),(R u119 Z1178 119),(R u119 Z1178 119)⟩,(R u48 Z2038 48),(R u119 Z2817 119),Z3830⟩⟩,⟨⟨⟨Z287,Z5116,Z287,Z287⟩,⟨(R u96 Z1456 96),(R (R Z7311 u75 75) u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2275 112),(R (R Z3126 u53 53) u57 57)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5438,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1600 96),(R Z7575 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2403 48),Z3388⟩,⟨⟨(R u116 (R u68 Z1031 68) 116),(R Z6314 u99 99),(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7788 u99 99),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u116 Z2672 116),Z3619⟩,⟨⟨(R u96 Z1242 96),(R Z6973 u99 99),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2074 112),(R Z2866 u52 52),Z3869⟩⟩,⟨⟨⟨Z377,Z5160,Z377,Z377⟩,⟨Z1500,(R (R Z7369 u75 75) u99 99),Z1500,Z1500⟩,Z2315,Z3155⟩,⟨⟨Z705,Z5712,Z705,Z705⟩,⟨(R u32 Z1642 32),(R (R Z7598 u83 83) u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2435 112),Z3446⟩,⟨⟨Z1101,(R Z6411 u83 83),Z1101,Z1101⟩,Z1951,(R u113 Z2725 113),Z3675⟩,⟨⟨Z1307,(R (R Z7086 u71 71) u99 99),Z1307,Z1307⟩,Z2144,Z2958,Z3885⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),Z5242,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1516,(R Z7454 u99 99),Z1516,Z1516⟩,Z2339,Z3202⟩,⟨⟨Z748,Z6046,Z748,Z748⟩,⟨(R u96 Z1658 96),Z7644,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2476 112),Z3491⟩,⟨⟨Z1137,(R Z6576 u99 99),Z1137,Z1137⟩,Z1971,Z2773,Z3739⟩,⟨⟨Z1349,(R (R Z7144 u71 71) u99 99),Z1349,Z1349⟩,Z2179,Z2993,Z4915⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5070,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1420 32),(R Z7229 u99 99),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2247 48),Z3052⟩,⟨⟨Z618,Z5305,Z618,Z618⟩,⟨(R u96 Z1559 96),(R Z7522 u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2375 112),(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z6198 u99 99),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1844 u4 4) u52 52),(R Z7736 u99 99),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,(R u113 Z2554 113),Z3559⟩,⟨⟨(R u32 Z1209 32),(R Z6946 u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2045 48),(R u119 Z2827 119),Z3845⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5132,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1476,(R (R (R Z7323 u75 75) u83 83) u99 99),Z1476,Z1476⟩,(R u112 Z2285 112),(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z671,Z5459,Z671,Z671⟩,⟨(R u96 Z1604 96),(R Z7580 u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2407 48),Z3397⟩,⟨⟨Z1044,(R Z6352 u83 83),Z1044,Z1044⟩,(R (R Z1920 u69 69) u97 97),(R u116 (R Z2676 u115 115) 116),Z3644⟩,⟨⟨Z1255,Z6994,Z1255,Z1255⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),(R u119 (R u116 Z2873 116) 119),Z3873⟩⟩,⟨⟨⟨(R u68 Z392 68),Z5184,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1504,(R Z7412 u83 83),Z1504,Z1504⟩,Z2326,Z3163⟩,⟨⟨Z719,Z5738,Z719,Z719⟩,⟨(R u96 Z1646 96),(R Z7605 u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 Z2457 48),Z3452⟩,⟨⟨Z1114,(R Z6448 u83 83),Z1114,Z1114⟩,Z1956,Z2749,Z3699⟩,⟨⟨Z1324,(R (R (R Z7098 u71 71) u83 83) u99 99),Z1324,Z1324⟩,Z2158,(R (R Z2970 u50 50) u57 57),Z4756⟩⟩,⟨⟨⟨Z518,Z5259,Z518,Z518⟩,⟨(R u32 Z1520 32),Z7487,(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2343,Z3208⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z6063,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7655 u99 99),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u112 Z2480 112),Z3512⟩,⟨⟨Z1141,Z6678,Z1141,Z1141⟩,Z1975,Z2777,Z3760⟩,⟨⟨Z1353,(R (R Z7179 u75 75) u99 99),Z1353,Z1353⟩,Z2184,Z2997,Z4953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5058,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1359,(R Z7206 u99 99),Z1359,Z1359⟩,Z2189,(R u123 Z3031 123)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5264,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),(R Z7493 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2348,(R Z3235 u55 55)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6102 u71 71),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1761 u66 66) u97 97),Z7664,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u112 Z2485 112),Z3521⟩,⟨⟨Z1146,(R (R Z6892 u71 71) u99 99),Z1146,Z1146⟩,Z1992,Z2782,Z3810⟩⟩,⟨⟨⟨(R u2 Z258 2),Z5089,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u96 Z1440 96),(R Z7257 u99 99),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2255 48),(R u123 (R u116 Z3087 116) 123)⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5431,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),(R Z7538 u99 99),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2386 112),Z3328⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z6258 u75 75) u99 99),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z7769 u99 99),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,(R u51 (R u49 Z2591 49) 51),Z3589⟩,⟨⟨(R u32 Z1221 32),(R Z6961 u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2061 112),(R u119 (R Z2836 u115 115) 119),Z3860⟩⟩,⟨⟨⟨Z309,Z5141,Z309,Z309⟩,⟨Z1484,(R (R Z7331 u75 75) u83 83),Z1484,Z1484⟩,Z2307,Z3139⟩,⟨⟨Z680,Z5501,Z680,Z680⟩,⟨(R u32 Z1628 32),(R (R Z7588 u83 83) u99 99),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2428 112),Z3433⟩,⟨⟨Z1077,(R Z6368 u99 99),Z1077,Z1077⟩,Z1931,(R u113 Z2712 113),Z3660⟩,⟨⟨Z1284,(R Z7006 u99 99),Z1284,Z1284⟩,(R (R Z2131 u73 73) u97 97),(R u123 (R u113 Z2930 113) 123),Z3878⟩⟩,⟨⟨⟨Z471,Z5209,Z471,Z471⟩,⟨Z1509,(R Z7418 u83 83),Z1509,Z1509⟩,Z2332,Z3182⟩,⟨⟨Z735,Z5855,Z735,Z735⟩,⟨(R u96 Z1651 96),(R Z7615 u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u48 Z2466 48),Z3460⟩,⟨⟨Z1126,Z6494,Z1126,Z1126⟩,Z1962,(R (R Z2759 u50 50) u53 53),Z3708⟩,⟨⟨Z1338,(R (R Z7106 u71 71) u83 83),Z1338,Z1338⟩,Z2169,Z2984,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z5063,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R Z1383 u59 59),(R (R Z7218 u83 83) u99 99),(R Z1383 u59 59),(R Z1383 u59 59)⟩,(R Z2212 u59 59),(R u123 Z3038 123)⟩,⟨⟨(R Z586 u4 4),Z5272,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u96 Z1546 96),(R Z7500 u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2352 48),(R u123 (R u119 Z3255 119) 123)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6166 u71 71),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u51 Z1771 51),(R Z7698 u99 99),(R u51 Z1771 51),(R u51 Z1771 51)⟩,(R u113 Z2515 113),Z3528⟩,⟨⟨Z1151,Z6909,Z1151,Z1151⟩,Z2030,Z2786,Z3826⟩⟩,⟨⟨⟨Z263,Z5103,Z263,Z263⟩,⟨(R u96 Z1450 96),(R Z7264 u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2269 112),Z3109⟩,⟨⟨Z654,Z5435,Z654,Z654⟩,⟨(R u32 Z1581 32),(R Z7570 u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2390 112),Z3339⟩,⟨⟨(R u116 Z1028 116),Z6294,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1873,(R Z7777 u99 99),Z1873,Z1873⟩,(R u116 Z2669 116),Z3616⟩,⟨⟨(R u96 Z1236 96),(R Z6966 u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2070 112),(R (R Z2861 u52 52) u55 55),Z3864⟩⟩,⟨⟨⟨Z353,Z5145,Z353,Z353⟩,⟨Z1497,(R (R Z7363 u75 75) u99 99),Z1497,Z1497⟩,Z2312,Z3152⟩,⟨⟨Z697,Z5603,Z697,Z697⟩,⟨(R u32 Z1636 32),(R Z7594 u83 83),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2432 112),Z3439⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z6404 u83 83),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,Z1946,(R u119 (R u113 Z2719 113) 119),Z3666⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R (R Z7055 u71 71) u75 75) u83 83),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2136,(R u113 Z2937 113),Z3882⟩⟩,⟨⟨⟨Z501,Z5224,Z501,Z501⟩,⟨Z1513,(R Z7435 u99 99),Z1513,Z1513⟩,Z2336,Z3193⟩,⟨⟨Z739,Z5951,Z739,Z739⟩,⟨(R u96 Z1655 96),(R Z7631 u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2473 112),Z3465⟩,⟨⟨Z1131,(R Z6534 u99 99),Z1131,Z1131⟩,Z1968,Z2769,Z3724⟩,⟨⟨Z1343,(R (R Z7137 u71 71) u99 99),Z1343,Z1343⟩,Z2176,Z2989,Z4854⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z175 67) 68),Z5067,(R u68 (R u67 Z175 67) 68),(R u68 (R u67 Z175 67) 68)⟩,⟨(R u32 Z1414 32),(R Z7224 u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R (R Z2237 u75 75) u99 99),(R u123 (R Z3049 u115 115) 123)⟩,⟨⟨(R u68 Z605 68),Z5298,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1556 96),Z7512,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2362 48),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6182 u83 83),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1818,Z7709,Z1818,Z1818⟩,(R u116 (R u113 Z2551 113) 116),Z3553⟩,⟨⟨(R u119 Z1189 119),(R (R Z6923 u75 75) u99 99),(R u119 Z1189 119),(R u119 Z1189 119)⟩,(R u48 Z2039 48),(R u119 Z2821 119),Z3831⟩⟩,⟨⟨⟨Z289,Z5122,Z289,Z289⟩,⟨(R u96 Z1458 96),(R (R Z7320 u75 75) u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2279 112),(R (R Z3127 u53 53) u57 57)⟩,⟨⟨(R Z668 u69 69),Z5439,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1601 96),(R Z7577 u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2404 48),Z3392⟩,⟨⟨(R u116 (R u68 Z1034 68) 116),(R Z6315 u99 99),(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7790 u99 99),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u116 Z2673 116),Z3620⟩,⟨⟨(R u96 Z1244 96),(R Z6983 u99 99),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2076 112),(R u119 (R u116 Z2867 116) 119),Z3870⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5167,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1501,(R Z7398 u83 83),Z1501,Z1501⟩,Z2317,Z3156⟩,⟨⟨Z706,Z5720,Z706,Z706⟩,⟨(R u96 Z1643 96),(R (R Z7600 u83 83) u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2436 112),Z3447⟩,⟨⟨Z1102,(R Z6412 u83 83),Z1102,Z1102⟩,Z1953,(R u113 Z2726 113),Z3677⟩,⟨⟨Z1315,(R (R Z7095 u71 71) u83 83),Z1315,Z1315⟩,Z2145,Z2959,Z3886⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z5247,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1517,(R Z7456 u99 99),Z1517,Z1517⟩,Z2340,Z3205⟩,⟨⟨Z749,(R Z6050 u83 83),Z749,Z749⟩,⟨Z1712,Z7645,Z1712,Z1712⟩,(R u112 Z2477 112),Z3500⟩,⟨⟨Z1138,(R Z6592 u99 99),Z1138,Z1138⟩,Z1972,Z2774,Z3756⟩,⟨⟨Z1350,(R Z7147 u71 71),Z1350,Z1350⟩,Z2180,Z2994,Z4916⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5071,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1425 32),Z7231,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2248 48),(R Z3075 u59 59)⟩,⟨⟨Z621,Z5306,Z621,Z621⟩,⟨(R u96 Z1560 96),(R Z7531 u99 99),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2376 112),(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6230,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u116 Z1856 116),(R Z7738 u99 99),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u113 Z2555 113),Z3560⟩,⟨⟨(R u32 Z1210 32),Z6948,(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2047 48),(R u119 Z2828 119),Z3848⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5133,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1480,(R (R Z7324 u75 75) u83 83),Z1480,Z1480⟩,(R u112 Z2286 112),Z3132⟩,⟨⟨Z676,Z5460,Z676,Z676⟩,⟨(R u96 Z1605 96),(R Z7581 u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2408 48),Z3399⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z6362,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,(R (R Z1922 u69 69) u97 97),(R u116 (R Z2677 u115 115) 116),Z3653⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7000,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),(R u123 (R u113 Z2921 113) 123),Z3874⟩⟩,⟨⟨⟨Z395,Z5185,Z395,Z395⟩,⟨Z1505,(R Z7413 u83 83),Z1505,Z1505⟩,Z2327,Z3164⟩,⟨⟨Z720,Z5743,Z720,Z720⟩,⟨(R u96 Z1647 96),(R Z7607 u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u48 Z2458 48),Z3454⟩,⟨⟨Z1119,(R Z6458 u99 99),Z1119,Z1119⟩,Z1957,Z2754,Z3701⟩,⟨⟨Z1327,(R (R Z7099 u71 71) u83 83),Z1327,Z1327⟩,Z2162,(R (R Z2971 u50 50) u57 57),Z4757⟩⟩,⟨⟨⟨Z519,Z5260,Z519,Z519⟩,⟨(R u32 Z1521 32),(R Z7489 u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2344,Z3210⟩,⟨⟨Z777,(R Z6066 u99 99),Z777,Z777⟩,⟨Z1749,(R Z7657 u99 99),Z1749,Z1749⟩,(R u112 Z2481 112),Z3514⟩,⟨⟨Z1142,Z6686,Z1142,Z1142⟩,Z1976,Z2778,Z3761⟩,⟨⟨Z1355,(R Z7189 u83 83),Z1355,Z1355⟩,Z2185,Z2998,Z4959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z5059,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1360,(R Z7215 u83 83),Z1360,Z1360⟩,Z2193,(R u123 Z3032 123)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5265,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),(R Z7494 u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2349 48),(R (R Z3236 u55 55) u59 59)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6114 u71 71),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1762 u66 66) u97 97),Z7666,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u112 Z2487 112),Z3522⟩,⟨⟨Z1147,Z6902,Z1147,Z1147⟩,(R u119 Z2006 119),Z2783,Z3813⟩⟩,⟨⟨⟨(R u2 Z260 2),Z5091,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨(R u96 Z1444 96),(R Z7258 u99 99),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2259 48),(R u116 Z3092 116)⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5432,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1576 32),(R Z7567 u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2387 112),Z3333⟩,⟨⟨Z989,(R Z6274 u75 75),Z989,Z989⟩,⟨(R u116 (R u68 Z1863 68) 116),(R Z7771 u99 99),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,(R u116 Z2665 116),Z3613⟩,⟨⟨(R u96 Z1229 96),(R (R Z6962 u83 83) u99 99),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2064 112),(R u119 (R Z2838 u115 115) 119),Z3861⟩⟩,⟨⟨⟨Z310,Z5142,Z310,Z310⟩,⟨Z1485,(R (R Z7334 u75 75) u99 99),Z1485,Z1485⟩,Z2309,Z3141⟩,⟨⟨Z692,Z5537,Z692,Z692⟩,⟨(R u32 Z1629 32),(R Z7589 u83 83),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2429 112),Z3434⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z6370,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,Z1932,(R u113 Z2713 113),Z3661⟩,⟨⟨Z1287,(R Z7008 u99 99),Z1287,Z1287⟩,(R (R Z2133 u73 73) u97 97),(R u123 (R u113 Z2933 113) 123),Z3879⟩⟩,⟨⟨⟨Z472,Z5211,Z472,Z472⟩,⟨Z1510,(R Z7420 u83 83),Z1510,Z1510⟩,Z2333,Z3184⟩,⟨⟨Z736,Z5879,Z736,Z736⟩,⟨(R u96 Z1652 96),(R Z7617 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u48 Z2468 48),Z3462⟩,⟨⟨Z1127,(R Z6500 u99 99),Z1127,Z1127⟩,Z1963,Z2762,Z3710⟩,⟨⟨Z1339,(R (R Z7109 u71 71) u99 99),Z1339,Z1339⟩,Z2170,Z2985,Z4800⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z172 67) 68),Z5064,(R u68 (R u67 Z172 67) 68),(R u68 (R u67 Z172 67) 68)⟩,⟨(R u123 Z1390 123),(R Z7219 u83 83),(R u123 Z1390 123),(R u123 Z1390 123)⟩,(R Z2214 u59 59),(R u123 Z3044 123)⟩,⟨⟨Z588,Z5280,Z588,Z588⟩,⟨(R u96 Z1547 96),Z7502,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2359 48),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z883,(R Z6170 u75 75),Z883,Z883⟩,⟨(R u51 Z1773 51),(R Z7700 u99 99),(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3531⟩,⟨⟨Z1160,Z6910,Z1160,Z1160⟩,(R u48 Z2032 48),(R u119 Z2815 119),Z3827⟩⟩,⟨⟨⟨(R u2 Z265 2),Z5104,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R u96 Z1451 96),(R (R Z7294 u75 75) u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2273 112),Z3115⟩,⟨⟨Z660,Z5436,Z660,Z660⟩,⟨(R u32 Z1582 32),(R Z7571 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2401,Z3341⟩,⟨⟨(R u68 Z1029 68),(R Z6298 u83 83),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7779 u99 99),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u116 Z2670 116),Z3617⟩,⟨⟨(R u96 Z1238 96),(R Z6968 u83 83),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2071 112),(R Z2864 u55 55),Z3866⟩⟩,⟨⟨⟨Z356,Z5146,Z356,Z356⟩,⟨Z1498,(R (R Z7365 u75 75) u99 99),Z1498,Z1498⟩,Z2313,Z3153⟩,⟨⟨Z702,Z5636,Z702,Z702⟩,⟨(R u32 Z1638 32),(R Z7596 u83 83),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u112 Z2433 112),Z3443⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z6408 u83 83),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,Z1948,(R u119 (R u113 Z2720 113) 119),Z3668⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R Z7069 u71 71) u83 83),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2141,(R u113 Z2939 113),Z3883⟩⟩,⟨⟨⟨Z504,Z5230,Z504,Z504⟩,⟨Z1514,(R Z7444 u99 99),Z1514,Z1514⟩,Z2337,Z3194⟩,⟨⟨Z740,Z6034,Z740,Z740⟩,⟨(R u96 Z1656 96),(R Z7634 u99 99),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2474 112),Z3467⟩,⟨⟨Z1133,(R Z6535 u99 99),Z1133,Z1133⟩,Z1969,Z2770,Z3733⟩,⟨⟨Z1347,(R (R Z7138 u71 71) u99 99),Z1347,Z1347⟩,Z2177,Z2990,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z176 67) 68),Z5068,(R u68 (R u67 Z176 67) 68),(R u68 (R u67 Z176 67) 68)⟩,⟨(R u32 Z1418 32),(R Z7226 u83 83),(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2242,(R u123 (R Z3050 u115 115) 123)⟩,⟨⟨(R u68 Z606 68),Z5303,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1557 96),(R Z7513 u99 99),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2363 48),(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z920,(R Z6184 u83 83),Z920,Z920⟩,⟨(R Z1840 u4 4),(R Z7733 u99 99),(R Z1840 u4 4),(R Z1840 u4 4)⟩,(R u116 (R u113 Z2552 113) 116),Z3555⟩,⟨⟨(R (R Z1195 u71 71) u83 83),(R Z6933 u83 83),(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,(R u48 Z2041 48),(R u119 Z2822 119),Z3832⟩⟩,⟨⟨⟨Z293,Z5127,Z293,Z293⟩,⟨Z1466,(R (R Z7321 u75 75) u83 83),Z1466,Z1466⟩,(R u112 Z2280 112),(R Z3128 u57 57)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5440,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1602 96),(R Z7578 u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2405 48),Z3394⟩,⟨⟨(R u116 (R u68 Z1035 68) 116),(R Z6316 u99 99),(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨Z1899,(R Z7795 u99 99),Z1899,Z1899⟩,(R u116 Z2674 116),Z3632⟩,⟨⟨(R u96 Z1247 96),(R Z6992 u99 99),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2083,(R u119 Z2870 119),Z3871⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5178,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1502,(R Z7402 u99 99),Z1502,Z1502⟩,Z2318,Z3157⟩,⟨⟨Z714,Z5727,Z714,Z714⟩,⟨(R u96 Z1644 96),(R (R Z7602 u83 83) u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2437 112),Z3449⟩,⟨⟨Z1104,(R Z6424 u83 83),Z1104,Z1104⟩,Z1954,Z2734,Z3679⟩,⟨⟨Z1316,(R (R Z7096 u71 71) u83 83),Z1316,Z1316⟩,Z2146,Z2965,Z4745⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z5253,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1518,(R Z7458 u99 99),Z1518,Z1518⟩,Z2341,Z3206⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z6054,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨Z1723,(R Z7652 u99 99),Z1723,Z1723⟩,(R u112 Z2478 112),Z3503⟩,⟨⟨Z1139,(R Z6598 u99 99),Z1139,Z1139⟩,Z1973,Z2775,Z3758⟩,⟨⟨Z1351,(R Z7149 u71 71),Z1351,Z1351⟩,Z2182,Z2995,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5072,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1430 32),(R Z7239 u99 99),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2249 48),(R (R Z3077 u52 52) u59 59)⟩,⟨⟨Z622,Z5314,Z622,Z622⟩,⟨(R u96 Z1561 96),(R Z7532 u99 99),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2377 112),Z3318⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R Z6242 u75 75) u83 83),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u68 Z1857 68),(R Z7740 u99 99),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u113 Z2556 113),Z3561⟩,⟨⟨(R u32 Z1215 32),(R Z6950 u99 99),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2048 48),(R u119 Z2833 119),Z3854⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5138,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1481,(R (R Z7325 u75 75) u83 83),Z1481,Z1481⟩,(R u112 Z2287 112),Z3133⟩,⟨⟨Z677,Z5471,Z677,Z677⟩,⟨(R u96 Z1606 96),(R Z7583 u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2409 48),Z3424⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6365 u99 99),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,(R (R Z1923 u69 69) u97 97),(R u116 (R Z2678 u115 115) 116),Z3654⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7001 u99 99),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),(R u113 Z2924 113),Z3875⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5186,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1506,(R (R Z7414 u83 83) u99 99),Z1506,Z1506⟩,Z2328,Z3166⟩,⟨⟨Z721,Z5744,Z721,Z721⟩,⟨(R u96 Z1648 96),(R Z7609 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 Z2459 48),Z3455⟩,⟨⟨Z1121,(R Z6460 u99 99),Z1121,Z1121⟩,Z1958,(R (R Z2755 u50 50) u53 53),Z3703⟩,⟨⟨Z1333,(R (R Z7100 u71 71) u83 83),Z1333,Z1333⟩,Z2164,Z2978,Z4763⟩⟩,⟨⟨⟨Z522,Z5261,Z522,Z522⟩,⟨(R u32 Z1522 32),(R Z7490 u83 83),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2345,Z3211⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6070,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1755,(R Z7659 u99 99),Z1755,Z1755⟩,(R u112 Z2482 112),Z3515⟩,⟨⟨Z1143,(R (R Z6888 u71 71) u83 83),Z1143,Z1143⟩,Z1977,Z2779,Z3762⟩,⟨⟨Z1356,(R Z7193 u99 99),Z1356,Z1356⟩,Z2186,(R u123 Z3026 123),Z5007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z5060,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1363,(R Z7216 u83 83),Z1363,Z1363⟩,Z2204,(R u123 Z3035 123)⟩,⟨⟨Z565,Z5266,Z565,Z565⟩,⟨(R u32 Z1534 32),(R Z7496 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2350 48),(R u123 (R u119 Z3248 119) 123)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6118 u71 71) u83 83),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z7688 u99 99),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u113 Z2507 113),Z3524⟩,⟨⟨Z1148,(R Z6904 u83 83),Z1148,Z1148⟩,(R u119 Z2017 119),Z2784,Z3817⟩⟩,⟨⟨⟨Z261,Z5097,Z261,Z261⟩,⟨(R u96 Z1445 96),(R Z7260 u99 99),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2260 48),Z3105⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5433,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1578 32),(R Z7568 u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2388 112),Z3335⟩,⟨⟨(R (R Z1015 u4 4) u52 52),(R Z6282 u75 75),(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R u116 (R u68 Z1864 68) 116),(R Z7773 u99 99),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,(R u116 Z2667 116),Z3614⟩,⟨⟨(R u96 Z1232 96),(R Z6963 u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2065 112),(R u119 (R Z2839 u115 115) 119),Z3862⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5143,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1486,(R (R Z7353 u75 75) u99 99),Z1486,Z1486⟩,Z2310,Z3147⟩,⟨⟨Z694,Z5540,Z694,Z694⟩,⟨(R u32 Z1632 32),(R Z7590 u83 83),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u112 Z2430 112),Z3436⟩,⟨⟨(R Z1090 u81 81),Z6374,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1934,(R u113 Z2714 113),Z3663⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z7040 u71 71) u83 83),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,(R (R Z2134 u73 73) u97 97),(R u123 (R u113 Z2934 113) 123),Z3880⟩⟩,⟨⟨⟨(R u2 Z473 2),Z5217,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨Z1511,(R Z7422 u83 83),Z1511,Z1511⟩,Z2334,Z3189⟩,⟨⟨Z737,(R Z5883 u71 71),Z737,Z737⟩,⟨(R u96 Z1653 96),(R Z7624 u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u48 Z2471 48),Z3463⟩,⟨⟨Z1128,Z6530,Z1128,Z1128⟩,Z1966,Z2764,Z3716⟩,⟨⟨Z1341,(R (R Z7119 u71 71) u99 99),Z1341,Z1341⟩,Z2171,Z2987,Z4840⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z173 67) 68),Z5065,(R u68 (R u67 Z173 67) 68),(R u68 (R u67 Z173 67) 68)⟩,⟨(R u123 Z1399 123),(R Z7220 u83 83),(R u123 Z1399 123),(R u123 Z1399 123)⟩,(R u123 Z2218 123),(R u123 (R Z3046 u115 115) 123)⟩,⟨⟨(R Z590 u4 4),Z5287,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1548 96),(R Z7503 u99 99),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2360 48),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u2 Z895 2),Z6174,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u51 Z1782 51),(R Z7702 u99 99),(R u51 Z1782 51),(R u51 Z1782 51)⟩,(R u116 (R u113 Z2549 113) 116),Z3533⟩,⟨⟨Z1162,Z6916,Z1162,Z1162⟩,(R u48 Z2035 48),(R u119 Z2816 119),Z3829⟩⟩,⟨⟨⟨(R u2 Z266 2),Z5110,(R u2 Z266 2),(R u2 Z266 2)⟩,⟨(R u96 Z1452 96),(R (R Z7307 u75 75) u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2274 112),Z3121⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5437,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1599 96),(R Z7573 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2402 48),Z3384⟩,⟨⟨(R u116 Z1030 116),(R Z6300 u83 83),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7781 u99 99),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u116 Z2671 116),Z3618⟩,⟨⟨(R u96 Z1241 96),(R Z6970 u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2073 112),(R (R Z2865 u52 52) u55 55),Z3868⟩⟩,⟨⟨⟨(R Z375 u4 4),Z5147,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1499,(R (R Z7367 u75 75) u99 99),Z1499,Z1499⟩,Z2314,Z3154⟩,⟨⟨Z703,Z5658,Z703,Z703⟩,⟨(R u32 Z1640 32),(R (R Z7597 u83 83) u99 99),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u112 Z2434 112),Z3445⟩,⟨⟨Z1095,(R Z6410 u83 83),Z1095,Z1095⟩,Z1950,(R u113 Z2724 113),Z3670⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R (R Z7082 u71 71) u83 83),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2142,Z2946,Z3884⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z5236,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1515,(R Z7453 u99 99),Z1515,Z1515⟩,Z2338,Z3201⟩,⟨⟨Z747,Z6035,Z747,Z747⟩,⟨(R u96 Z1657 96),(R Z7643 u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2475 112),Z3488⟩,⟨⟨Z1134,(R Z6536 u99 99),Z1134,Z1134⟩,Z1970,Z2771,Z3735⟩,⟨⟨Z1348,(R (R Z7142 u71 71) u99 99),Z1348,Z1348⟩,Z2178,Z2991,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z5069,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u32 Z1419 32),Z7228,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2243 48),(R u123 (R Z3051 u115 115) 123)⟩,⟨⟨(R Z614 u75 75),Z5304,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1558 96),Z7514,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2364 48),(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z927,Z6194,Z927,Z927⟩,⟨(R (R Z1843 u4 4) u52 52),(R Z7734 u99 99),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,(R u113 Z2553 113),Z3557⟩,⟨⟨(R u32 Z1206 32),(R Z6937 u99 99),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2044 48),(R u119 Z2823 119),Z3842⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5129,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1474,(R (R Z7322 u75 75) u83 83),Z1474,Z1474⟩,(R u112 Z2281 112),(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5442,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1603 96),(R (R Z7579 u83 83) u99 99),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2406 48),Z3395⟩,⟨⟨Z1042,(R Z6350 u83 83),Z1042,Z1042⟩,Z1905,(R u116 (R Z2675 u115 115) 116),Z3639⟩,⟨⟨Z1254,Z6993,Z1254,Z1254⟩,Z2084,(R u119 (R u116 Z2872 116) 119),Z3872⟩⟩,⟨⟨⟨(R u68 Z391 68),Z5183,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1503,(R Z7411 u83 83),Z1503,Z1503⟩,Z2319,Z3158⟩,⟨⟨Z715,Z5733,Z715,Z715⟩,⟨(R u96 Z1645 96),(R (R Z7604 u83 83) u99 99),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2456 48),Z3451⟩,⟨⟨Z1105,(R Z6440 u83 83),Z1105,Z1105⟩,Z1955,Z2748,Z3697⟩,⟨⟨Z1317,(R (R Z7097 u71 71) u83 83),Z1317,Z1317⟩,Z2156,(R (R Z2967 u50 50) u57 57),Z4751⟩⟩,⟨⟨⟨(R Z511 u66 66),Z5258,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1519,(R Z7460 u99 99),Z1519,Z1519⟩,Z2342,Z3207⟩,⟨⟨(R Z774 u71 71),Z6062,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u2 Z1730 2),(R Z7653 u99 99),(R u2 Z1730 2),(R u2 Z1730 2)⟩,(R u112 Z2479 112),Z3510⟩,⟨⟨Z1140,(R Z6600 u99 99),Z1140,Z1140⟩,Z1974,Z2776,Z3759⟩,⟨⟨Z1352,(R (R Z7175 u75 75) u83 83),Z1352,Z1352⟩,Z2183,Z2996,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z5077,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u32 Z1431 32),(R Z7248 u99 99),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2253 48),(R u123 (R u116 Z3080 116) 123)⟩,⟨⟨Z628,Z5368,Z628,Z628⟩,⟨(R u32 Z1573 32),(R Z7534 u99 99),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2378 112),Z3324⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z6246 u75 75),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u116 Z1858 116),Z7749,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u113 Z2557 113),Z3566⟩,⟨⟨(R u32 Z1218 32),(R Z6959 u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2050 48),(R u119 (R Z2834 u115 115) 119),Z3858⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5139,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1482,(R (R Z7327 u75 75) u83 83),Z1482,Z1482⟩,Z2295,Z3134⟩,⟨⟨Z678,Z5486,Z678,Z678⟩,⟨(R u96 Z1608 96),(R Z7585 u83 83),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u48 Z2410 48),Z3427⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z6366 u99 99),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z1924,(R u116 (R Z2679 u115 115) 116),Z3656⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7002 u99 99),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2110,(R u113 Z2927 113),Z3876⟩⟩,⟨⟨⟨Z459,Z5197,Z459,Z459⟩,⟨Z1507,(R Z7415 u83 83),Z1507,Z1507⟩,Z2329,Z3176⟩,⟨⟨Z723,Z5745,Z723,Z723⟩,⟨(R u96 Z1649 96),(R Z7611 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u48 Z2461 48),Z3456⟩,⟨⟨Z1122,Z6474,Z1122,Z1122⟩,Z1959,(R (R Z2756 u50 50) u53 53),Z3704⟩,⟨⟨Z1335,(R (R Z7102 u71 71) u83 83),Z1335,Z1335⟩,Z2166,Z2979,Z4773⟩⟩,⟨⟨⟨Z531,Z5262,Z531,Z531⟩,⟨(R u32 Z1523 32),(R Z7491 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2346,(R (R Z3233 u55 55) u59 59)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6090,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1759 u97 97),Z7660,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u112 Z2483 112),Z3517⟩,⟨⟨Z1144,(R Z6890 u71 71),Z1144,Z1144⟩,Z1981,Z2780,Z3763⟩,⟨⟨Z1357,(R Z7202 u83 83),Z1357,Z1357⟩,Z2187,(R u123 Z3028 123),Z5034⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26405 ok26405)
