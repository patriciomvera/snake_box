import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s37053 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3490073) (lf 909801896485994504) (lf 1155209)) (node (lf 8560118005452542083208) (lf 7896107267041817853976) (lf 909811792090644506) (lf 8560118005452542083208)) (node (lf 1663051) (lf 8855355984270085161004) (lf 1663051) (lf 1663051)) (node (lf 1810593) (lf 738678859104550926) (lf 1810593) (lf 1810593))) (node (node (lf 25840603766799) (lf 3539273) (lf 7453223273088327909388) (lf 25840603766799)) (node (lf 3959857203) (lf 6863008536317934354460) (lf 891803990382493734) (lf 3959857203)) (node (lf 131406606491847) (lf 9371864822732938641460) (lf 131406606491847) (lf 131406606491847)) (node (lf 68726792233005) (lf 1157533966220705818) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963870386419859607) (lf 3473789) (lf 9224119712466432475150) (lf 963870386419859607)) (node (lf 137451705688218) (lf 7600842271570151194654) (lf 130849803452466) (lf 137451705688218)) (node (lf 65426781003799) (lf 9371873840927309676616) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507057856689) (lf 1157536168062566468) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 105014031999119) (lf 8043681215233716191248) (lf 1125981278891327508) (lf 105014031999119)) (node (lf 1515681) (lf 7822239234749645635624) (lf 1515681) (lf 1515681)) (node (lf 8191345281055680184474) (lf 1157502079175065608) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1135045110511911098) (lf 7231754255613330292744) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 319503) (lf 3522847) (lf 8707754990291166740488) (lf 319503)) (node (lf 130303739076749) (lf 9371909843336049639448) (lf 8781596019677272358938) (lf 130303739076749)) (node (lf 42336231399437) (lf 9372080991117006307372) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676933) (lf 1157554856136638478) (lf 15906676933) (lf 15906676933))) (node (node (lf 26939175854089) (lf 3473749) (lf 1071933684510507020) (lf 26939175854089)) (node (lf 65424633258007) (lf 9371783744745506291740) (lf 891803993603883046) (lf 65424633258007)) (node (lf 5436448785) (lf 8855364996966898057270) (lf 5436448785) (lf 5436448785)) (node (lf 130307497500845) (lf 909817295487451172) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 50029859676187) (lf 7600743184681767469072) (lf 8781541969884674048014) (lf 50029859676187)) (node (lf 12685058221) (lf 7527109338470707314718) (lf 1062957272118689860) (lf 12685058221)) (node (lf 1777753) (lf 7896134317226884448332) (lf 1777753) (lf 1777753)) (node (lf 16711852213) (lf 1044943976006484038) (lf 16711852213) (lf 16711852213))) (node (node (lf 1319057) (lf 5829873772398985314328) (lf 747680004871340054) (lf 1319057)) (node (lf 14295834821) (lf 9371846801737359360040) (lf 14295834821) (lf 14295834821)) (node (lf 14832804045) (lf 1157533965012746248) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186097745982) (lf 8781289765007005958152) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 10268844169) (lf 3309867) (lf 1071931486024613896) (lf 10268844169)) (node (lf 91277957943850287122137102) (lf 8043492070646436053020) (lf 891802890870865956) (lf 91277957943850287122137102)) (node (lf 130306155323589) (lf 7600959373956556062766) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500509225) (lf 1157540562887917588) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 29139004497941) (lf 3211625) (lf 945832895481266188) (lf 29139004497941)) (node (lf 3825639449) (lf 8043735265026314502172) (lf 909834881834975282) (lf 3825639449)) (node (lf 6107603027) (lf 7896107285733515526202) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735783) (lf 891803996489564198) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 51129237069845) (lf 6346391609265000529936) (lf 6124994653782087483412) (lf 51129237069845)) (node (lf 8523341855) (lf 9371873817837565493278) (lf 8781713137456840015942) (lf 8523341855)) (node (lf 16711885013) (lf 8855401038958056620110) (lf 16711885013) (lf 16711885013)) (node (lf 8523800663) (lf 111061479899210) (lf 8523800663) (lf 8523800663))) (node (node (lf 3154452519) (lf 7822131139562495524888) (lf 8707745990788493377558) (lf 3154452519)) (node (lf 127008023109831) (lf 9298122875837170237480) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523603999) (lf 725160913262510092) (lf 8523603999) (lf 8523603999)) (node (lf 2105593) (lf 675614714251886600) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1207006484530069517) (lf 3408193) (lf 6124994649384040972300) (lf 1207006484530069517)) (node (lf 3288702993) (lf 7895981168451274506268) (lf 891802894092255268) (lf 3288702993)) (node (lf 61028197523471) (lf 9150548926545760272430) (lf 61028197523471) (lf 61028197523471)) (node (lf 9150666052579048063144) (lf 909815645481811990) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14295670933) (lf 3539313) (lf 7453160223793056235534) (lf 14295670933)) (node (lf 1531963) (lf 6715371534432717832222) (lf 1062960569982206002) (lf 1531963)) (node (lf 14832804051) (lf 9298140900131284402234) (lf 14832804051) (lf 14832804051)) (node (lf 9372026984762365821102) (lf 141300532297778) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 8117414157133615890572) (lf 8855211853688846254096) (lf 81371779710996) (lf 8117414157133615890572)) (node (lf 499761) (lf 6862963506918730334248) (lf 8781695129655400267858) (lf 499761)) (node (lf 104576584816600607743361050) (lf 9298239994716249522262) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 69827377979483) (lf 1157562558757945448) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 89464347790445215167578120) (lf 9371720692151699734552) (lf 1044917584841736214) (lf 89464347790445215167578120)) (node (lf 114912455614661) (lf 7527091331768779194412) (lf 114912455614661) (lf 114912455614661)) (node (lf 761945) (lf 945844441829752844) (lf 761945) (lf 761945)) (node (lf 3260685) (lf 6125057697579801018376) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1220749) (lf 3293467) (lf 1071931485487251464) (lf 1220749)) (node (lf 19998818348) (lf 9371846792941266337816) (lf 1071941381091901466) (lf 19998818348)) (node (lf 181425459019851) (lf 8855364991469339918380) (lf 181425459019851) (lf 181425459019851)) (node (lf 2105553) (lf 88520215904270) (lf 2105553) (lf 2105553))) (node (node (lf 43433863667727) (lf 3293515) (lf 747674507313201164) (lf 43433863667727)) (node (lf 29140480991253) (lf 8043600157037493141532) (lf 1062940778772709414) (lf 29140480991253)) (node (lf 8781650092566125297862) (lf 7896044233139708969014) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1639378441399271468) (lf 1157554856941944858) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 84628054252200188107210772) (lf 3383707) (lf 945833992576712718) (lf 84628054252200188107210772)) (node (lf 4094124061) (lf 6862999530218191224862) (lf 7748524331441874059332) (lf 4094124061)) (node (lf 103367511432038939215052822) (lf 8855401035659521736776) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445818464107209818288) (lf 1062957275004371012) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 8191075032088930599054) (lf 9371846788543219826704) (lf 7305604289999667413014) (lf 8191075032088930599054)) (node (lf 2105505) (lf 9297978760649094119464) (lf 2105505) (lf 2105505)) (node (lf 6241869901) (lf 725162012505718792) (lf 6241869901) (lf 6241869901)) (node (lf 14020102025499227553852) (lf 5460875831733246869512) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 581671) (lf 3260709) (lf 8707773004689676255240) (lf 581671)) (node (lf 1062946280693858444) (lf 9372080980121890029592) (lf 1062934182374506522) (lf 1062946280693858444)) (node (lf 100344237589254090412032012) (lf 7822239238048180518958) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15369543845) (lf 141296774594574) (lf 15369543845) (lf 15369543845))) (node (node (lf 82208726765350394861289480) (lf 3359067) (lf 7748515293456293724172) (lf 82208726765350394861289480)) (node (lf 105015642742935) (lf 8043681221830785957916) (lf 8781559997477323096102) (lf 105015642742935)) (node (lf 14027448525) (lf 8855392018564662329398) (lf 14027448525) (lf 14027448525)) (node (lf 9298240007368015970476) (lf 1062939682818326564) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1270064576834273307) (lf 5829873768000938803216) (lf 9224281842053018107918) (lf 1270064576834273307)) (node (lf 16980091053) (lf 8043618172535514284062) (lf 7748542346939895201862) (lf 16980091053)) (node (lf 5973401625) (lf 9298113888429124780108) (lf 5973401625) (lf 5973401625)) (node (lf 15369674933) (lf 1157555959406379078) (lf 15369674933) (lf 15369674933))) (node (node (lf 160531650773029) (lf 7379400274593406222360) (lf 7748380190965030502422) (lf 160531650773029)) (node (lf 15369609413) (lf 7822347321140702724136) (lf 15369609413) (lf 15369609413)) (node (lf 14832738461) (lf 1044923633363648520) (lf 14832738461) (lf 14832738461)) (node (lf 140204578693311) (lf 6124985639985762959368) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 13490135177) (lf 3506477) (lf 6124958620587021942796) (lf 13490135177)) (node (lf 105015105872015) (lf 9371657643955939688476) (lf 1062939679261081636) (lf 105015105872015)) (node (lf 130306960629901) (lf 9298059828740921819182) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803303) (lf 88520619114516) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1243022086335823893) (lf 3309933) (lf 9224434963340837355532) (lf 1243022086335823893)) (node (lf 8120639513) (lf 8855401011470265925660) (lf 1071964470836232242) (lf 8120639513)) (node (lf 119861130461395) (lf 9298059835337991585850) (lf 119861130461395) (lf 119861130461395)) (node (lf 140203907735727) (lf 1157540564095877158) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85837127537679366701088780) (lf 7600770206279531741200) (lf 693635714394570772) (lf 85837127537679366701088780)) (node (lf 17114325179) (lf 9298113863140357341214) (lf 1126008766682021958) (lf 17114325179)) (node (lf 16711884953) (lf 9150666037728258162766) (lf 16711884953) (lf 16711884953)) (node (lf 2039929) (lf 1157552661676752978) (lf 2039929) (lf 2039929))) (node (node (lf 127005338443943) (lf 9371657641756916432920) (lf 7748524306153106620438) (lf 127005338443943)) (node (lf 126458200129735) (lf 9150666016837537234984) (lf 126458200129735) (lf 126458200129735)) (node (lf 17114587355) (lf 725164211797442572) (lf 17114587355) (lf 17114587355)) (node (lf 3252619) (lf 7748308125674411048968) (lf 3252619) (lf 3252619)))) (node (node (node (lf 95118293082253) (lf 3522881) (lf 8559964867118130970636) (lf 95118293082253)) (node (lf 7583703057) (lf 9371720694350722990108) (lf 909817292601770020) (lf 7583703057)) (node (lf 100949364644900102929432590) (lf 9371927869829187059758) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052578913616040) (lf 1071945232067444758) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 30238650343447) (lf 3408249) (lf 9224047654872394416142) (lf 30238650343447)) (node (lf 3959840795) (lf 7822176178857304195102) (lf 1044950569250865202) (lf 3959840795)) (node (lf 14564368533) (lf 9372026955618059157562) (lf 14564368533) (lf 14564368533)) (node (lf 62129856946281) (lf 127550328553505) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 52228882915351) (lf 7600842263873569800208) (lf 882786898744475668) (lf 52228882915351)) (node (lf 1056817) (lf 8855211866882985787432) (lf 1071972167954841682) (lf 1056817)) (node (lf 138003542139083) (lf 9150666044325327929434) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727731871803) (lf 1157562559026380908) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 101716168335525) (lf 7379517368183718068248) (lf 1071939182606008342) (lf 101716168335525)) (node (lf 128107132035271) (lf 7527109346167288709164) (lf 128107132035271) (lf 128107132035271)) (node (lf 729121) (lf 1062938032141598732) (lf 729121) (lf 729121)) (node (lf 3408145) (lf 7453223270889304653832) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1613973) (lf 3440925) (lf 8560172030501967134728) (lf 1613973)) (node (lf 3020201997) (lf 7822347312344609701912) (lf 7748515301152875118618) (lf 3020201997)) (node (lf 1053962173398221003) (lf 9371900847131911159852) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1925349) (lf 891801246435426318) (lf 1925349) (lf 1925349))) (node (node (lf 95668115996815) (lf 3490125) (lf 8707610877302113878028) (lf 95668115996815)) (node (lf 12685058197) (lf 7379535384781250838556) (lf 7305793449980110340134) (lf 12685058197)) (node (lf 8781650092566125265038) (lf 8855337975369133785142) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639725) (lf 84671053348890) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 101715094462601) (lf 3506559) (lf 78073244827662) (lf 101715094462601)) (node (lf 8389107765) (lf 7600878300367170224158) (lf 9224263857341322543172) (lf 8389107765)) (node (lf 122609976631495) (lf 8855419050058031251528) (lf 122609976631495) (lf 122609976631495)) (node (lf 974931) (lf 107762945015876) (lf 974931) (lf 974931))) (node (node (lf 1318945) (lf 7896134284241535614992) (lf 738672805616582678) (lf 1318945)) (node (lf 1459212463857270853) (lf 8855274917277769089064) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241820701) (lf 747686057956655112) (lf 6241820701) (lf 6241820701)) (node (lf 16980599021) (lf 6124958618387998687240) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 2751602697) (lf 3408169) (lf 8781596009781667708936) (lf 2751602697)) (node (lf 1433647) (lf 6641539521041959993372) (lf 747687701452734500) (lf 1433647)) (node (lf 130306155323595) (lf 9371765740242601426990) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911047) (lf 725164212334313492) (lf 16040911047) (lf 16040911047))) (node (node (lf 79724190736521) (lf 3342687) (lf 8560181039900245147660) (lf 79724190736521)) (node (lf 101167352037526) (lf 9371846795140289593372) (lf 8707908129171172032550) (lf 101167352037526)) (node (lf 14027432137) (lf 9150548930943806783542) (lf 14027432137) (lf 14027432137)) (node (lf 69826572574799) (lf 90170758971428) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 102265185861787) (lf 7600761199080276983824) (lf 945833994992893966) (lf 102265185861787)) (node (lf 4228341807) (lf 9371783745845017919518) (lf 909835984299442246) (lf 4228341807)) (node (lf 8120901705) (lf 9150666036628746534988) (lf 8120901705) (lf 8120901705)) (node (lf 136354744402100) (lf 1157562556476244038) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 11611218085) (lf 8043483061248158040088) (lf 909809593067388950) (lf 11611218085)) (node (lf 47834058006599) (lf 9298086847040151207976) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376087631) (lf 1071945231127920648) (lf 6376087631) (lf 6376087631)) (node (lf 1153061708313116862) (lf 7453151213295266594824) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 110512261177481) (lf 3309875) (lf 8707502790911056789516) (lf 110512261177481)) (node (lf 1071961176731410598) (lf 7600815248872875294748) (lf 7305793448880598712356) (lf 1071961176731410598)) (node (lf 8707854109071898132620) (lf 8855364992568851546158) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 128108608430249) (lf 738678859641421846) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 99516339658901) (lf 3309935) (lf 8781316789903305113614) (lf 99516339658901)) (node (lf 12416639129) (lf 9150566931048665137180) (lf 945864778902454322) (lf 12416639129)) (node (lf 1744981) (lf 9298077849736501100602) (lf 1744981) (lf 1744981)) (node (lf 131407411798191) (lf 1071947981584711718) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 103914386186389) (lf 6862945479326081286160) (lf 7305658332095684329492) (lf 103914386186389)) (node (lf 12819226783) (lf 9371909846634584522782) (lf 945866980341727306) (lf 12819226783)) (node (lf 51133398212635) (lf 8855401042256591503444) (lf 51133398212635) (lf 51133398212635)) (node (lf 113643749955258445145505848) (lf 141301337997394) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 126455515512999) (lf 7379454317788934766616) (lf 891795197510860822) (lf 126455515512999)) (node (lf 48933166964805) (lf 9372062974519473537064) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967038111) (lf 747686058225090572) (lf 14967038111) (lf 14967038111)) (node (lf 3449251) (lf 9224047651573859532808) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13758603405) (lf 3227973) (lf 693631311784656908) (lf 13758603405)) (node (lf 16174686383) (lf 7822203199355556839452) (lf 9224317882944665042980) (lf 16174686383)) (node (lf 131405666967751) (lf 9298276001523035996206) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846282987) (lf 1125988427595989014) (lf 16846282987) (lf 16846282987))) (node (node (lf 47832447049751) (lf 3506553) (lf 8781388847497343172622) (lf 47832447049751)) (node (lf 94905178124558541550665754) (lf 9297915704756752678942) (lf 1126015363751493682) (lf 94905178124558541550665754)) (node (lf 8117540287063797563540) (lf 8855355999663247949896) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 111225898279995991999184944) (lf 141303216980018) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 86440483642843358226989070) (lf 9297978747454954586128) (lf 7748542319452104507412) (lf 86440483642843358226989070)) (node (lf 1564849) (lf 7822203205952626606120) (lf 9224444021117626990696) (lf 1564849)) (node (lf 122610245066907) (lf 9372081028500401651824) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204713140459) (lf 1157562559160598638) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 128104984289447) (lf 9150404799263056248856) (lf 738675009203240986) (lf 128104984289447)) (node (lf 128106595147913) (lf 9150422824656682041388) (lf 128106595147913) (lf 128106595147913)) (node (lf 1827037) (lf 88520082243596) (lf 1827037) (lf 1827037)) (node (lf 3522833) (lf 7453232278088559411208) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 188425) (lf 3359007) (lf 9224254817156718952456) (lf 188425)) (node (lf 90673421238059478307602444) (lf 8855392002071987912728) (lf 9224263834251578359834) (lf 90673421238059478307602444)) (node (lf 128657491869899) (lf 9298239971626505338924) (lf 128657491869899) (lf 128657491869899)) (node (lf 1908965) (lf 1157540562485264398) (lf 1908965) (lf 1908965))) (node (node (lf 113261375897743) (lf 3227987) (lf 909804095509250060) (lf 113261375897743)) (node (lf 31339772796967) (lf 8043618171436002656284) (lf 882796794349125670) (lf 31339772796967)) (node (lf 7583965263) (lf 9298077847537477845046) (lf 7583965263) (lf 7583965263)) (node (lf 139104396091565) (lf 1157516374705487908) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7969822190145161576584) (lf 6346364587667236257808) (lf 882783600209592334) (lf 7969822190145161576584)) (node (lf 12685107381) (lf 9150404802561591132190) (lf 945863681806843972) (lf 12685107381)) (node (lf 999917878962176198) (lf 9372026963314640552008) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 679987) (lf 909835987185123398) (lf 679987) (lf 679987))) (node (node (lf 270353) (lf 9298122862643030704144) (lf 8560027923010472411158) (lf 270353)) (node (lf 178126521466949) (lf 7896107275837910876200) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832853205) (lf 74775448141832) (lf 14832853205) (lf 14832853205)) (node (lf 69827243729007) (lf 7453124191697502322696) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 22541666230281) (lf 3162411) (lf 8781695088973470040072) (lf 22541666230281)) (node (lf 7449600047) (lf 7526983236581629083676) (lf 7748380198661611896868) (lf 7449600047)) (node (lf 112713566560397) (lf 8855274920576303972398) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908841) (lf 891801246838079508) (lf 1908841) (lf 1908841))) (node (node (lf 7674638256168252850316) (lf 3473761) (lf 7748542315054057996300) (lf 7674638256168252850316)) (node (lf 3825655849) (lf 7896134290838605381660) (lf 1062940779444273190) (lf 3825655849)) (node (lf 14027399313) (lf 9372026953419035902006) (lf 14027399313) (lf 14027399313)) (node (lf 1648386740367253582) (lf 91270270042150) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 119859250970779) (lf 8855139796094808195088) (lf 1062927585304739854) (lf 119859250970779)) (node (lf 4228309023) (lf 8855337962174994251806) (lf 8781596043866528170054) (lf 4228309023)) (node (lf 14564384969) (lf 9372062994310682837068) (lf 14564384969) (lf 14564384969)) (node (lf 8121147447) (lf 1062960573539254346) (lf 8121147447) (lf 8121147447))) (node (node (lf 15369347237) (lf 6420178589958019465240) (lf 82471291338774) (lf 15369347237)) (node (lf 1468220762757857351) (lf 9298113868637915480104) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523604055) (lf 1125988426656464904) (lf 8523604055) (lf 8523604055)) (node (lf 1056889) (lf 666607519560531976) (lf 1056889) (lf 1056889)))) (node (node (node (lf 24740957921293) (lf 3227961) (lf 7748299120674179547148) (lf 24740957921293)) (node (lf 3288719405) (lf 9297915703657241051164) (lf 7453376408669798318116) (lf 3288719405)) (node (lf 44535523106831) (lf 7896161322331974303790) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905372803241) (lf 141297310908438) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 117110136316053) (lf 3441009) (lf 6124994650483552600078) (lf 117110136316053)) (node (lf 12416524441) (lf 9372026939125384740892) (lf 108859570569266) (lf 12416524441)) (node (lf 12544200349672429617172) (lf 9371873833230728282170) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 140203773255855) (lf 1157562554328760358) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 6936696433977169445004) (lf 8855193839290336739344) (lf 909808493555761172) (lf 6936696433977169445004)) (node (lf 516153) (lf 9371927861033094037534) (lf 1071967769908330570) (lf 516153)) (node (lf 50033349713947) (lf 9372026969911710318676) (lf 50033349713947) (lf 50033349713947)) (node (lf 16711884985) (lf 1157555961688080488) (lf 16711884985) (lf 16711884985))) (node (node (lf 22542605918217) (lf 6862963498122637312024) (lf 9224281846451064619030) (lf 22542605918217)) (node (lf 57729259970569) (lf 8855220876281263800364) (lf 57729259970569) (lf 57729259970569)) (node (lf 778333) (lf 1157532865769537548) (lf 778333) (lf 778333)) (node (lf 3358983) (lf 7305604282303086018568) (lf 3358983) (lf 3358983)))) (node (node (node (lf 1171471) (lf 3375433) (lf 6125057699778824273932) (lf 1171471)) (node (lf 11879653521) (lf 9371729701549977747484) (lf 9224434976534976888868) (lf 11879653521)) (node (lf 131405532717255) (lf 7379535397975390371892) (lf 131405532717255) (lf 131405532717255)) (node (lf 1941613) (lf 88521021210650) (lf 1941613) (lf 1941613))) (node (node (lf 118209782210711) (lf 3375485) (lf 7231871352502177021966) (lf 118209782210711)) (node (lf 137451705696443) (lf 9371720695450234617886) (lf 1126027458379579442) (lf 137451705696443)) (node (lf 52232641470535) (lf 7822347338732888768584) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507192107241) (lf 141304022384690) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86441664369572614550765582) (lf 9371783738148436525072) (lf 8781596016378737475604) (lf 86441664369572614550765582)) (node (lf 1548465) (lf 9297942731852075089960) (lf 1126030756914577518) (lf 1548465)) (node (lf 120410684874907) (lf 88520216551438) (lf 120410684874907) (lf 120410684874907)) (node (lf 138004481663163) (lf 5460866824533992112136) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 128104447385737) (lf 8043618169236979400728) (lf 8707610884998695272474) (lf 128104447385737)) (node (lf 8560262142083443769540) (lf 9150485875051465343020) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1826977) (lf 725162012908371982) (lf 1826977) (lf 1826977)) (node (lf 3375385) (lf 747672312853348360) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 1220745) (lf 3522841) (lf 945830694041829384) (lf 1220745)) (node (lf 8560118009301034123400) (lf 8043681219631762702360) (lf 945840589646479386) (lf 8560118009301034123400)) (node (lf 1486237360290627659) (lf 9150503889449974857772) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1777873) (lf 1157515273717448718) (lf 1777873) (lf 1777873))) (node (node (lf 43432789811215) (lf 3162443) (lf 7748371178268217606156) (lf 43432789811215)) (node (lf 3959873587) (lf 7379517370382741323804) (lf 909818389160411174) (lf 3959873587)) (node (lf 122609439662223) (lf 7896134304032744914996) (lf 122609439662223) (lf 122609439662223)) (node (lf 1639378441600868428) (lf 1157536165243994138) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 117659959279767) (lf 3506557) (lf 882783596854001678) (lf 117659959279767)) (node (lf 1548349) (lf 7895990176750040891422) (lf 1126030756914511922) (lf 1548349)) (node (lf 52232641372183) (lf 7896161336625625464904) (lf 52232641372183) (lf 52232641372183)) (node (lf 132506789224625) (lf 945863684692525124) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 122606218043535) (lf 8855337954478412857360) (lf 6125012669280108625942) (lf 122606218043535)) (node (lf 2105529) (lf 7896026211044618059816) (lf 2105529) (lf 2105529)) (node (lf 9224371956933029675162) (lf 725157614459142152) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1144052309766652090) (lf 7305541231908302716936) (lf 1144052309766652090) (lf 1144052309766652090)))) (node (node (node (lf 581647) (lf 3178789) (lf 891787500929466376) (lf 581647)) (node (lf 130304812884109) (lf 9298239960631389061144) (lf 945840592062660634) (lf 130304812884109)) (node (lf 59928551710733) (lf 7379508373079091216430) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676901) (lf 1071945231530573838) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361898505) (lf 3490133) (lf 76973733199884) (lf 44531361898505)) (node (lf 65424633159703) (lf 7600959364060951412764) (lf 9224263840848648126502) (lf 65424633159703)) (node (lf 7583965257) (lf 9298086854736732602422) (lf 7583965257) (lf 7583965257)) (node (lf 139104127393965) (lf 1157536165915082788) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 50031738724379) (lf 7822104113566684741648) (lf 891790799464349710) (lf 50031738724379)) (node (lf 12685058205) (lf 7600896314765679738910) (lf 9224434994127162933316) (lf 12685058205)) (node (lf 5973401685) (lf 8855365009061525962828) (lf 5973401685) (lf 5973401685)) (node (lf 16980418773) (lf 1157552660871446598) (lf 16980418773) (lf 16980418773))) (node (node (lf 1351717) (lf 6346382606463792283672) (lf 7231871356900223533078) (lf 1351717)) (node (lf 15369576645) (lf 8855355982071061905448) (lf 15369576645) (lf 15369576645)) (node (lf 16980353237) (lf 909815644542287880) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711701987074490430) (lf 639585921796259848) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 11342585993) (lf 3326251) (lf 1125974681821560840) (lf 11342585993)) (node (lf 97318524477583) (lf 8855148809891132719132) (lf 909817289648783396) (lf 97318524477583)) (node (lf 130306155323533) (lf 7822320302841473335342) (lf 130306155323533) (lf 130306155323533)) (node (lf 1621361844068098120) (lf 1044923634168954900) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 46731190542357) (lf 3178861) (lf 8707908114877520871436) (lf 46731190542357)) (node (lf 8120639541) (lf 8855392004271011168284) (lf 945863679390810162) (lf 8120639541)) (node (lf 1522266157846528083) (lf 8043681238323460374586) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 132507192058063) (lf 1157533967026012198) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 33537051025421) (lf 6862900443329807499280) (lf 7305586274501646270484) (lf 33537051025421)) (node (lf 12819325111) (lf 7896161313535881281566) (lf 1062958371630317638) (lf 12819325111)) (node (lf 14564368537) (lf 9150548944137946316878) (lf 14564368537) (lf 14564368537)) (node (lf 8523800631) (lf 141300801126474) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691372583) (lf 8043492068447412797464) (lf 882787998256103446) (lf 3691372583)) (node (lf 1035945575865450695) (lf 9371909852132142661672) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 105785658223678075989245982) (lf 1157506477490077708) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 2105585) (lf 7231799291609604079624) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1207006484530167821) (lf 3440961) (lf 675616913275142156) (lf 1207006484530167821)) (node (lf 7583703085) (lf 8043555121041219354652) (lf 9224263839749136498724) (lf 7583703085)) (node (lf 61029271330831) (lf 9298122879135705120814) (lf 61029271330831) (lf 61029271330831)) (node (lf 8855486620552901755048) (lf 1044923634303172630) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 954862087519273109) (lf 3211639) (lf 8707538820807587446798) (lf 954862087519273109)) (node (lf 33539064487963) (lf 6862945487022662680606) (lf 1071967769371164722) (lf 33539064487963)) (node (lf 14295916741) (lf 9371927876426256826426) (lf 14295916741) (lf 14295916741)) (node (lf 9372026984762097385646) (lf 141300800766002) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1302559) (lf 9371720687753653223440) (lf 1125981278890770452) (lf 1302559)) (node (lf 466993) (lf 7379472340983537303592) (lf 1044950570190569554) (lf 466993)) (node (lf 121510733439179) (lf 9372026971011221946454) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827377979451) (lf 1157555961956515948) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 89464347826477860678582280) (lf 7600842268271616311320) (lf 9224416954439885979670) (lf 89464347826477860678582280)) (node (lf 119310502125765) (lf 8855256905078282829868) (lf 119310502125765) (lf 119310502125765)) (node (lf 761937) (lf 1157540562351046668) (lf 761937) (lf 761937)) (node (lf 3293453) (lf 738665109035188232) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1351821) (lf 3326235) (lf 74774709944328) (lf 1351821)) (node (lf 19998916652) (lf 7822338305145354944536) (lf 84670314594330) (lf 19998916652)) (node (lf 120410416455883) (lf 9298086849239174463532) (lf 120410416455883) (lf 120410416455883)) (node (lf 1712289) (lf 141296774037518) (lf 1712289) (lf 1712289))) (node (node (lf 96217938927759) (lf 3342667) (lf 7231871351402665394188) (lf 96217938927759)) (node (lf 11363464596172608667668) (lf 8855256896282189807644) (lf 1071947978161668134) (lf 11363464596172608667668)) (node (lf 8191291231262545068174) (lf 8043618185729653817398) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873101) (lf 1157555956453589018) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 84628054252200188107210760) (lf 3408255) (lf 1044913185855258638) (lf 84628054252200188107210760)) (node (lf 8389107771) (lf 7379508364282998194206) (lf 8560181070686570725444) (lf 8389107771)) (node (lf 119311441748167) (lf 9150548940839411433544) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445818464106941382832) (lf 1157554859760517188) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 8191210140627843104918) (lf 8855355968876922372112) (lf 8707556839604143472662) (lf 8191210140627843104918)) (node (lf 9445588753034933305504) (lf 9371765736944066543656) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369947) (lf 725164211529007112) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025499227422780) (lf 5534662808028219293704) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 9666409167489918418952) (lf 3309861) (lf 909801899438981128) (lf 9666409167489918418952)) (node (lf 1062952877965025420) (lf 6198817663272125448220) (lf 9224434971037418749978) (lf 1062952877965025420)) (node (lf 100344827939109294114947084) (lf 7896026214343152943150) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040927463) (lf 1125988427059118094) (lf 16040927463) (lf 16040927463))) (node (node (lf 82209907429036952849072140) (lf 3162463) (lf 882782500697964556) (lf 82209907429036952849072140)) (node (lf 855785096552431766) (lf 8855337961075482624028) (lf 909818392113397798) (lf 855785096552431766)) (node (lf 14027448521) (lf 9298113876334496874550) (lf 14027448521) (lf 14027448521)) (node (lf 9298226494919463764140) (lf 1157554857613033508) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1270064576834289691) (lf 6198808649475800924176) (lf 8560235084195285319694) (lf 1270064576834289691)) (node (lf 16980091037) (lf 8855274911780210950174) (lf 8560199086184591867974) (lf 16980091037)) (node (lf 5973385289) (lf 9298122895628379537484) (lf 5973385289) (lf 5973385289)) (node (lf 138555109966036) (lf 108862456643654) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 160532187643941) (lf 7526974227183351070744) (lf 747680009434742806) (lf 160532187643941)) (node (lf 15369674949) (lf 7896134297435675148328) (lf 15369674949) (lf 15369674949)) (node (lf 16980353181) (lf 1157552656710696968) (lf 16980353181) (lf 16980353181)) (node (lf 1153061709118554302) (lf 666607514997129224) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 13490266249) (lf 3359023) (lf 639588116256112652) (lf 13490266249)) (node (lf 131404458746023) (lf 6715371533333206204444) (lf 1071946878650040356) (lf 131404458746023)) (node (lf 8707854109071898132676) (lf 9298077843139431333934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789404873) (lf 1125988427461771284) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1243039678521868309) (lf 3342701) (lf 1071933685047869452) (lf 1243039678521868309)) (node (lf 94300641405253634983526424) (lf 9298122869240100470812) (lf 107760058925106) (lf 94300641405253634983526424)) (node (lf 14363033811) (lf 9371846811632964010042) (lf 14363033811) (lf 14363033811)) (node (lf 132507191861423) (lf 1044926383820439590) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 85837127663781805736280084) (lf 7822131135164449013776) (lf 7305649324896429572116) (lf 85837127663781805736280084)) (node (lf 12819292335) (lf 8043744273325080887326) (lf 8560235117180634153034) (lf 12819292335)) (node (lf 1794139) (lf 9298239990318203011150) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417176) (lf 1157554860700041298) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 127005875314855) (lf 6420223625954293252120) (lf 8560181045397803286550) (lf 127005875314855)) (node (lf 126458200178887) (lf 9298239969427482083368) (lf 126458200178887) (lf 126458200178887)) (node (lf 14967070879) (lf 1157509776025010188) (lf 14967070879) (lf 14967070879)) (node (lf 3318163) (lf 8559964864919107715080) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112710479126669) (lf 3547567) (lf 675616917838544908) (lf 112710479126669)) (node (lf 11879702701) (lf 6862972507520915324956) (lf 8560235096289913225252) (lf 11879702701)) (node (lf 114912858300615) (lf 9150666020136072118318) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040960235) (lf 1157555956185153558) (lf 16040960235) (lf 16040960235))) (node (node (lf 47830836387863) (lf 3424633) (lf 738668407570071566) (lf 47830836387863)) (node (lf 8254873651) (lf 7895963155152276619294) (lf 1062964968028782642) (lf 8254873651)) (node (lf 14832804037) (lf 9372062984415078187066) (lf 14832804037) (lf 14832804037)) (node (lf 62129856946257) (lf 127554154201138) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 34636696870927) (lf 8855220860888101011472) (lf 7748524305053594992660) (lf 34636696870927)) (node (lf 96718788214909369626001440) (lf 6715398561528040243240) (lf 1126015363751788626) (lf 96718788214909369626001440)) (node (lf 138003542139035) (lf 9372026973210245202010) (lf 138003542139035) (lf 138003542139035)) (node (lf 8523833435) (lf 130852689199214) (lf 8523833435) (lf 8523833435))) (node (node (lf 92919941079177) (lf 7600878297068635340824) (lf 1125982378402955286) (lf 92919941079177)) (node (lf 114912455614601) (lf 7896044227642150830124) (lf 114912455614601) (lf 114912455614601)) (node (lf 1056849) (lf 1157554856002420748) (lf 1056849) (lf 1056849)) (node (lf 3440913) (lf 738665113598590984) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1613989) (lf 3473693) (lf 8707745983091911983112) (lf 1613989)) (node (lf 7315234853) (lf 7896134288639582126104) (lf 882790197279359002) (lf 7315234853)) (node (lf 119860593524939) (lf 9298122878036193493036) (lf 119860593524939) (lf 119860593524939)) (node (lf 1925351) (lf 1157533965415399438) (lf 1925351) (lf 1925351))) (node (node (lf 113260302041231) (lf 3539277) (lf 747674511876603916) (lf 113260302041231)) (node (lf 12148056213) (lf 7527109337371195686940) (lf 7748515307749944885286) (lf 12148056213)) (node (lf 8781650092016033906830) (lf 9150485880549023481910) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307900154029) (lf 1125988427864424474) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 119307280507017) (lf 3539327) (lf 1125977980355887118) (lf 119307280507017)) (node (lf 4094009373) (lf 7822239229252087496734) (lf 909834884787814468) (lf 4094009373)) (node (lf 122609976631447) (lf 9150566955237920948296) (lf 122609976631447) (lf 122609976631447)) (node (lf 974899) (lf 141300398473284) (lf 974899) (lf 974899))) (node (node (lf 270367) (lf 9298086833846011674640) (lf 7231862349700968775702) (lf 270367)) (node (lf 1459212463857270853) (lf 9150422822457658785832) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369933) (lf 1157516372826439688) (lf 8389369933) (lf 8389369933)) (node (lf 16980598973) (lf 639585917232857096) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 4899086345) (lf 3424553) (lf 945830696458010632) (lf 4899086345)) (node (lf 7449485359) (lf 6715326497336932417564) (lf 7231871364596804927524) (lf 7449485359)) (node (lf 114912724082829) (lf 7527109347266800336942) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911015) (lf 747686058761961492) (lf 16040911015) (lf 16040911015))) (node (node (lf 97316511015053) (lf 3375457) (lf 8707754992490189996044) (lf 97316511015053)) (node (lf 855785096552431766) (lf 8043699236229295472668) (lf 8781695105466144456742) (lf 855785096552431766)) (node (lf 16174948557) (lf 9371909859828724056118) (lf 16174948557) (lf 16174948557)) (node (lf 69826572574767) (lf 141298250989604) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 119857371906203) (lf 7822122127965194256400) (lf 8707908115977032499214) (lf 119857371906203)) (node (lf 4228341791) (lf 7600959365160463040542) (lf 9224281872839343685702) (lf 4228341791)) (node (lf 5973286937) (lf 9298239989218691383372) (lf 5973286937) (lf 5973286937)) (node (lf 138553767657652) (lf 1157540566511796298) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 125905692598437) (lf 8855139800492854706200) (lf 1044917583901769750) (lf 125905692598437)) (node (lf 5302198343) (lf 9371873823335123632168) (lf 5302198343) (lf 5302198343)) (node (lf 8523604059) (lf 1157555955245629448) (lf 8523604059) (lf 8523604059)) (node (lf 2105473) (lf 7748299118475156291592) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110512261243017) (lf 3424565) (lf 639588120819515404) (lf 110512261243017)) (node (lf 1071961176731410574) (lf 7822176177757792567324) (lf 7748515306650433257508) (lf 1071961176731410574)) (node (lf 8707854107422429315212) (lf 9150512897748741242926) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789388489) (lf 747686058896179222) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117108525703317) (lf 3342703) (lf 666610818095415310) (lf 117108525703317)) (node (lf 16711622839) (lf 9298140883638609985564) (lf 1044943972181000242) (lf 16711622839)) (node (lf 46734814781461) (lf 9371864826031473524794) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203773452495) (lf 1157555957258895398) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 121506572230805) (lf 7379454313390888255504) (lf 747678909923115028) (lf 121506572230805)) (node (lf 17114325167) (lf 8855419026968287068190) (lf 8707908148962381332554) (lf 17114325167)) (node (lf 52232909905947) (lf 9298122900026426048596) (lf 52232909905947) (lf 52232909905947)) (node (lf 13872528070709319761976) (lf 1157562557281550418) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 126456052383911) (lf 7895963151853741735960) (lf 9224263832052555104278) (lf 126456052383911)) (node (lf 57729259987013) (lf 9372080988917983051816) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114587343) (lf 1157516373094875148) (lf 17114587343) (lf 17114587343)) (node (lf 3482023) (lf 6125012661583527231496) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13758734477) (lf 3293509) (lf 7748326142271943819276) (lf 13758734477)) (node (lf 11879686313) (lf 7895990175650529263644) (lf 8707908128071660404772) (lf 11879686313)) (node (lf 114912858267791) (lf 9372062977818008420398) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943819) (lf 1157562553255018518) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615985504407) (lf 3539321) (lf 738668412133474318) (lf 100615985504407)) (node (lf 138001394393243) (lf 6862963501421172195358) (lf 1062977062656868402) (lf 138001394393243)) (node (lf 1761367) (lf 9150503904843137646664) (lf 1761367) (lf 1761367)) (node (lf 111225898279995991998988336) (lf 10805493810) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 86441664234464075638292494) (lf 9371765723749927010320) (lf 909808496508747796) (lf 86441664234464075638292494)) (node (lf 1564833) (lf 7895990182247599030312) (lf 1126027458379694184) (lf 1564833)) (node (lf 138003676356811) (lf 9372081032898448162936) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067163867) (lf 137449758998646) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 101716168335497) (lf 9297978751853001097240) (lf 747682203894595610) (lf 101716168335497)) (node (lf 128107132035269) (lf 9371783753541599313964) (lf 128107132035269) (lf 128107132035269)) (node (lf 1827033) (lf 1125988426924900364) (lf 1827033) (lf 1827033)) (node (lf 3178773) (lf 7748380183268449107976) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 319497) (lf 3408159) (lf 7453376393276635529224) (lf 319497)) (node (lf 130304007577765) (lf 9298113859841822457880) (lf 909811795043631130) (lf 130304007577765)) (node (lf 1679437) (lf 9372026947921477763116) (lf 1679437) (lf 1679437)) (node (lf 15638241477) (lf 1044923633766301710) (lf 15638241477) (lf 15638241477))) (node (node (lf 9346855575561) (lf 3375445) (lf 945832893065084940) (lf 9346855575561)) (node (lf 34638307680295) (lf 8855274910680699322396) (lf 7748524314949199642662) (lf 34638307680295)) (node (lf 5436465169) (lf 9371864823832450269238) (lf 5436465169) (lf 5436465169)) (node (lf 132507057627309) (lf 1157532867380150308) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7969822190145161560200) (lf 6420151563962208682000) (lf 7453376396575170412558) (lf 7969822190145161560200)) (node (lf 12685107373) (lf 9297978755151535980574) (lf 8707908145663846449220) (lf 12685107373)) (node (lf 8191327264458147414166) (lf 9298276015816687157320) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980582613) (lf 1157536168196784198) (lf 16980582613) (lf 16980582613))) (node (node (lf 1319071) (lf 9298239956233342550032) (lf 8707601875600417259542) (lf 1319071)) (node (lf 117111747322053) (lf 8043681228427855724584) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853197) (lf 882794046778015752) (lf 14832853197) (lf 14832853197)) (node (lf 69826975227999) (lf 7748272096877392019464) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 40133852274697) (lf 3195179) (lf 1044909888260341768) (lf 40133852274697)) (node (lf 7449468943) (lf 7600770212876601507868) (lf 8781397866791225835556) (lf 7449468943)) (node (lf 130306960629963) (lf 9150422825756193669166) (lf 130306960629963) (lf 130306960629963)) (node (lf 66528037642313) (lf 1157533965818052628) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7674638256168252850312) (lf 3490145) (lf 909804098462236684) (lf 7674638256168252850312)) (node (lf 3825655833) (lf 8043708243428550230044) (lf 1071947978699030566) (lf 3825655833)) (node (lf 16174948497) (lf 9372062982216054931510) (lf 16174948497) (lf 16174948497)) (node (lf 1648379043718479918) (lf 141298384650278) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1286173) (lf 9297861653864642740240) (lf 1071934784559497230) (lf 1286173)) (node (lf 8523341879) (lf 7822338308443889827870) (lf 945864781318471750) (lf 8523341879)) (node (lf 16711885015) (lf 9372081008709192351820) (lf 16711885015) (lf 16711885015)) (node (lf 69827109511255) (lf 1157554860163170378) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1026919682631073957) (lf 6862900447727854010392) (lf 1125982378402398230) (lf 1026919682631073957)) (node (lf 118211393167559) (lf 9371900844932887904296) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376054815) (lf 1157562552315494408) (lf 6376054815) (lf 6376054815)) (node (lf 1056881) (lf 5682272789415183171592) (lf 1056881) (lf 1056881)))) (node (node (node (lf 42333143965709) (lf 3359035) (lf 8559955859918876213260) (lf 42333143965709)) (node (lf 3288719401) (lf 9371702679952213475356) (lf 7748524313849688014884) (lf 3288719401)) (node (lf 61028197556295) (lf 9298113871936450363438) (lf 61028197556295) (lf 61028197556295)) (node (lf 132506789159081) (lf 882794047717539862) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12147990677) (lf 3457393) (lf 675618012786769934) (lf 12147990677)) (node (lf 16711622825) (lf 9372062967922403770396) (lf 1126008766681628722) (lf 16711622825)) (node (lf 119311307530437) (lf 8043735281518988918842) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372026984762366017742) (lf 107762944606258) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 8117288054694580748428) (lf 9297915697060171284496) (lf 1044916484390141972) (lf 8117288054694580748428)) (node (lf 516145) (lf 9298239963929923944478) (lf 9224444004624952574026) (lf 516145)) (node (lf 67626072694811) (lf 9372062998708729348180) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153058409375531192) (lf 127554154315880) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 57727112241189) (lf 7527046284777389129752) (lf 8560235088593331830806) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 9371729710346070769708) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 778329) (lf 891801246301208588) (lf 778329) (lf 778329)) (node (lf 3383707) (lf 7748326140072920563720) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2080514063) (lf 3424585) (lf 738667308058443788) (lf 2080514063)) (node (lf 16174686377) (lf 6862999529118679597084) (lf 1071946879187402788) (lf 16174686377)) (node (lf 113813078204559) (lf 8043618184630142189620) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930637) (lf 141297579343898) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 100066162573463) (lf 3391869) (lf 7453232281387094294542) (lf 100066162573463)) (node (lf 1126004373065261210) (lf 6715398556030482104350) (lf 1071986461069115442) (lf 1126004373065261210)) (node (lf 65427317907539) (lf 8855365006862502707272) (lf 65427317907539) (lf 65427317907539)) (node (lf 132507192107217) (lf 891820489163980868) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 87421577519247) (lf 7600959357463881646096) (lf 945837293527777300) (lf 87421577519247)) (node (lf 1548449) (lf 9371729708147047514152) (lf 1548449) (lf 1548449)) (node (lf 138003407855771) (lf 88520619204628) (lf 138003407855771) (lf 138003407855771)) (node (lf 1144052860663447770) (lf 5534653800828964536328) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 6789194545579406164104) (lf 9371783742546483036184) (lf 747682208457998362) (lf 6789194545579406164104)) (node (lf 7969930299079227113608) (lf 9298059827641410191404) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1810649) (lf 1157507577135939598) (lf 1810649) (lf 1810649)) (node (lf 3408153) (lf 9224119709167897591816) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 1351817) (lf 3162395) (lf 1044909887320375304) (lf 1351817)) (node (lf 8560118009301034107016) (lf 8855337958876459368472) (lf 1044919782925025306) (lf 8560118009301034107016)) (node (lf 181424653697099) (lf 9298077842039919706156) (lf 181424653697099) (lf 181424653697099)) (node (lf 2105561) (lf 747686058359308302) (lf 2105561) (lf 2105561))) (node (node (lf 43433863553039) (lf 3195211) (lf 8707601870102859120652) (lf 43433863553039)) (node (lf 1378133375436881971) (lf 7822239228152575868956) (lf 945847186716246054) (lf 1378133375436881971)) (node (lf 131405532684431) (lf 9372026952319524274228) (lf 131405532684431) (lf 131405532684431)) (node (lf 1639378441600868396) (lf 1157540563290570778) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 1253401) (lf 3539325) (lf 891790796242960398) (lf 1253401)) (node (lf 4094124085) (lf 8043564129339985739806) (lf 137447141720114) (lf 4094124085)) (node (lf 65427317907479) (lf 8855392028460266979400) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445818464107210014928) (lf 1044942876494856260) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 122608365592719) (lf 9150485859658302554128) (lf 693636809342795798) (lf 122608365592719)) (node (lf 1450145) (lf 8855256902879259574312) (lf 1450145) (lf 1450145)) (node (lf 9224371956933029609626) (lf 725160912994074632) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 8707493781512778776584) (lf 2072701) (lf 2072701)))) (node (node (node (lf 319511) (lf 3195173) (lf 9224263824355973709832) (lf 319511)) (node (lf 846773498580074636) (lf 9372026936926361485336) (lf 8707908122574102265882) (lf 846773498580074636)) (node (lf 44535388872717) (lf 6863008546213539004462) (lf 44535388872717) (lf 44535388872717)) (node (lf 1876165) (lf 1157555955648282638) (lf 1876165) (lf 1876165))) (node (node (lf 26939175837705) (lf 3539285) (lf 1125976880844259340) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 7822320292945868685340) (lf 8560199068592405823526) (lf 93696104730989123407757334)) (node (lf 5436416017) (lf 9371873831031705026614) (lf 5436416017) (lf 5436416017)) (node (lf 9298240007368016167116) (lf 1044925284308811812) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 50031738740763) (lf 7895891089861657165840) (lf 7748542316153569624078) (lf 50031738740763)) (node (lf 16980091061) (lf 7822257243650597011486) (lf 1071964471373447236) (lf 16980091061)) (node (lf 5973401673) (lf 9298086866831360507980) (lf 5973401673) (lf 5973401673)) (node (lf 16980418741) (lf 1157554859894734918) (lf 16980418741) (lf 16980418741))) (node (node (lf 29140078370853) (lf 6715317487938654404632) (lf 7305658333195195957270) (lf 29140078370853)) (node (lf 125908377247941) (lf 9298077839840896450600) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832803997) (lf 1157536164036034568) (lf 14832803997) (lf 14832803997)) (node (lf 140204578824415) (lf 9224011622776840503304) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13490069641) (lf 3391789) (lf 5534662810227242549260) (lf 13490069641)) (node (lf 131403519221927) (lf 9150296715071022415900) (lf 945846087204618276) (lf 131403519221927)) (node (lf 130306960629957) (lf 8855337970971087274030) (lf 130306960629957) (lf 130306960629957)) (node (lf 1621361844068098088) (lf 1157552657516003348) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 46732801155093) (lf 3195245) (lf 1044912087283597324) (lf 46732801155093)) (node (lf 3825541145) (lf 9371900838335818137628) (lf 1044942872669356082) (lf 3825541145)) (node (lf 120410953392339) (lf 8855337977568157040698) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192058031) (lf 909818394999078950) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 51129237069837) (lf 7379409277394614468624) (lf 7748308132271480815636) (lf 51129237069837)) (node (lf 12819325103) (lf 8043735266125826129950) (lf 9224434995226674561094) (lf 12819325103)) (node (lf 16711885001) (lf 9298122896727891165262) (lf 16711885001) (lf 16711885001)) (node (lf 69826975031351) (lf 1157562556744679498) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1324087980348211239) (lf 8855148807692109463576) (lf 9224254824853300346902) (lf 1324087980348211239)) (node (lf 117661570236615) (lf 8855419032465845207080) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967070935) (lf 725162012774154252) (lf 14967070935) (lf 14967070935)) (node (lf 3187075) (lf 7305586267904576503816) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10537279629) (lf 3473729) (lf 7231799293808627335180) (lf 10537279629)) (node (lf 3288670225) (lf 8855211860285916020764) (lf 7748542328248197529636) (lf 3288670225)) (node (lf 100948774286038799349235726) (lf 9371909855430677545006) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150634525732254580904) (lf 1157552657650221078) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1237015) (lf 3252619) (lf 8781325797102559870990) (lf 1237015)) (node (lf 4094124059) (lf 7379454321087469649950) (lf 111058593857586) (lf 4094124059)) (node (lf 14295916693) (lf 9150666026733141884986) (lf 14295916693) (lf 14295916693)) (node (lf 9372022478413690945710) (lf 115459526115378) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 17044242358287) (lf 6715398548333900709904) (lf 7748515297854340235284) (lf 17044242358287)) (node (lf 1056825) (lf 7527046293573482151976) (lf 8781713144053909782610) (lf 1056825)) (node (lf 138003542139091) (lf 9372062999808240975958) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 141303082827884) (lf 8389615707) (lf 8389615707))) (node (node (lf 89464347826477860678565896) (lf 7895990173451506008088) (lf 1062931983351250966) (lf 89464347826477860678565896)) (node (lf 128106595147973) (lf 9371765739143089799212) (lf 128106595147973) (lf 128106595147973)) (node (lf 729169) (lf 1044923633632083980) (lf 729169) (lf 729169)) (node (lf 3326221) (lf 7231862342004387381256) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1613965) (lf 3375389) (lf 1125974681821003784) (lf 1613965)) (node (lf 19998916654) (lf 8855355973274968883224) (lf 1125984577425653786) (lf 19998916654)) (node (lf 129206509478091) (lf 9371873825534146887724) (lf 129206509478091) (lf 129206509478091)) (node (lf 9445732885817342951584) (lf 882794047180668942) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113811198713999) (lf 3391821) (lf 7305658327697637818380) (lf 113811198713999)) (node (lf 12416622757) (lf 9297978754052024352796) (lf 91267384360998) (lf 12416622757)) (node (lf 8781587041621250719886) (lf 9371783759039157452854) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057873069) (lf 84670314455066) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 84628054252200188107194376) (lf 3441023) (lf 1062927584633176078) (lf 84628054252200188107194376)) (node (lf 4094074925) (lf 8043591150937750011934) (lf 8707755023276515573828) (lf 4094074925)) (node (lf 119311441748119) (lf 9298122893429356281928) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445818463007429755056) (lf 1071964474259128388) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 8191210140627843104910) (lf 9298077826646756917264) (lf 693636813906198550) (lf 8191210140627843104910)) (node (lf 1613893) (lf 7379535391378320605224) (lf 1613893) (lf 1613893)) (node (lf 6241869853) (lf 738678858701897736) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672121417788) (lf 5682236760618164142088) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1122313) (lf 3326245) (lf 8560235080896750436360) (lf 1122313)) (node (lf 1062952877763625100) (lf 6346391615862070296604) (lf 1071941381629263898) (lf 1062952877763625100)) (node (lf 100344827939109294114897932) (lf 8855256906177794457646) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257863) (lf 1157562552718147598) (lf 15638257863) (lf 15638257863))) (node (node (lf 82209907429036952849072136) (lf 3293535) (lf 7453376395475658784780) (lf 82209907429036952849072136)) (node (lf 104465954168998) (lf 9150485866255372320796) (lf 8560235097389424853030) (lf 104465954168998)) (node (lf 16174948559) (lf 9371900852629469298742) (lf 16174948559) (lf 16174948559)) (node (lf 9298240007367613317292) (lf 1071946882073083940) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 120409073885339) (lf 6862891436130552741904) (lf 8707809036785230168078) (lf 120409073885339)) (node (lf 1564735) (lf 9150422816960100646942) (lf 8707773038774536716358) (lf 1564735)) (node (lf 8120901717) (lf 9371909871923351961676) (lf 8120901717) (lf 8120901717)) (node (lf 138555109966004) (lf 141300532691014) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 160532187676709) (lf 7822122132363240767512) (lf 882787994900512790) (lf 160532187676709)) (node (lf 1026937276964864197) (lf 8855364989270316662824) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1826911) (lf 1062938031873163272) (lf 1826911) (lf 1826911)) (node (lf 1153061709118423230) (lf 7231790284410349322248) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 92919001391241) (lf 3162419) (lf 7305550241306580729868) (lf 92919001391241)) (node (lf 131403384938639) (lf 6862945485923151052828) (lf 90167872733220) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 9371864819434403758126) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835915977) (lf 725164212468531222) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1243039680132481045) (lf 3211631) (lf 1125976880844816396) (lf 1243039680132481045)) (node (lf 12416639157) (lf 9371909845535072895004) (lf 1126007667169984562) (lf 12416639157)) (node (lf 14631469267) (lf 8043699252721969889338) (lf 14631469267) (lf 14631469267)) (node (lf 140203773485263) (lf 1157552658723962918) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 85837127663781805736280076) (lf 8043492064049366286352) (lf 747678905359712276) (lf 85837127663781805736280076)) (node (lf 12819292319) (lf 8855401012569777553438) (lf 8707809069770579001418) (lf 12819292319)) (node (lf 51133398278219) (lf 9372026966613175435342) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259417144) (lf 1157555960211685458) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 127005875364007) (lf 6715371531134182948888) (lf 8707754997987748134934) (lf 127005875364007)) (node (lf 1646665) (lf 9372026945722454507560) (lf 1646665) (lf 1646665)) (node (lf 14967038159) (lf 738678858970333196) (lf 14967038159) (lf 14967038159)) (node (lf 3350935) (lf 8707538817509052563464) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112711552868493) (lf 3178821) (lf 6051225687487578062860) (lf 112711552868493)) (node (lf 11879702697) (lf 7379481341585722294300) (lf 8707809048879858073636) (lf 11879702697)) (node (lf 131405666967755) (lf 9298239972726016966702) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846266603) (lf 88520753332246) (lf 16846266603) (lf 16846266603))) (node (node (lf 47832447000599) (lf 3449251) (lf 7748371179367729233934) (lf 47832447000599)) (node (lf 67623924949019) (lf 8043537107742221467678) (lf 1071972167417741362) (lf 67623924949019)) (node (lf 14832803989) (lf 9372080998813587701818) (lf 14832803989) (lf 14832803989)) (node (lf 62129722695761) (lf 141302814277682) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 52228882915343) (lf 9297942718657935556624) (lf 8560181044298291658772) (lf 52228882915343)) (node (lf 1564861) (lf 7379481348182792060968) (lf 1062977063327989864) (lf 1564861)) (node (lf 122610245066955) (lf 9298276037806919712880) (lf 122610245066955) (lf 122610245066955)) (node (lf 8523833403) (lf 141303217045614) (lf 8523833403) (lf 8523833403))) (node (node (lf 128104447402149) (lf 7896026202248525037592) (lf 738675004639838234) (lf 128104447402149)) (node (lf 128107668906183) (lf 8043618180232095678508) (lf 128107668906183) (lf 128107668906183)) (node (lf 663585) (lf 1071945231396356108) (lf 663585) (lf 663585)) (node (lf 3457297) (lf 747672308289945608) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 882795696851353736) (lf 3490077) (lf 8781532959386884407304) (lf 882795696851353736)) (node (lf 7315234829) (lf 8855364980474223640600) (lf 8707755000186771390490) (lf 7315234829)) (node (lf 128656686547147) (lf 9371909854331165917228) (lf 128656686547147) (lf 128656686547147)) (node (lf 15705358564) (lf 909815644944941070) (lf 15705358564) (lf 15705358564))) (node (node (lf 113261375783055) (lf 3359055) (lf 882782497342373900) (lf 113261375783055)) (node (lf 846777897163456660) (lf 7600896313666168111132) (lf 8560172046994641551398) (lf 846777897163456660)) (node (lf 1712209) (lf 9371846809433940754486) (lf 1712209) (lf 1712209)) (node (lf 132507057823917) (lf 1157562553523453978) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7969714099905612644488) (lf 5756068777307456864272) (lf 7305793436785970806798) (lf 7969714099905612644488)) (node (lf 8389107757) (lf 8043600158137004769310) (lf 8707809066472044118084) (lf 8389107757)) (node (lf 118211661586583) (lf 9150666034429723279432) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007699) (lf 1126007669787672644) (lf 1007699) (lf 1007699))) (node (node (lf 270365) (lf 8855391997673941401616) (lf 7305649325995941199894) (lf 270365)) (node (lf 178125984563269) (lf 9371783751342576058408) (lf 178125984563269) (lf 178125984563269)) (node (lf 6241755165) (lf 74770146402312) (lf 6241755165) (lf 6241755165)) (node (lf 16980484285) (lf 7231763262812585050120) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 4899151881) (lf 3457321) (lf 9224317867551502254088) (lf 4899151881)) (node (lf 3154436111) (lf 6862900449926877265948) (lf 7305658340891777351716) (lf 3154436111)) (node (lf 121509793849541) (lf 7600896323561772761134) (lf 121509793849541) (lf 121509793849541)) (node (lf 15503777959) (lf 1157516373631746068) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059469) (lf 3408225) (lf 891789699952721932) (lf 114908697059469)) (node (lf 104465886920854) (lf 9371864809538799108124) (lf 1044926380934758438) (lf 104465886920854)) (node (lf 14027432081) (lf 9150666024534118629430) (lf 14027432081) (lf 14027432081)) (node (lf 62129856700463) (lf 1125990077601628196) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 981886983952629915) (lf 7895909104260166680592) (lf 1044913186795225102) (lf 981886983952629915)) (node (lf 8523341883) (lf 7822320294045380313118) (lf 8560235114981610897478) (lf 8523341883)) (node (lf 8120901657) (lf 9372026965513663807564) (lf 8120901657) (lf 8120901657)) (node (lf 1135043460841767092) (lf 1044946175029739594) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 12148088997) (lf 9371648634557661675544) (lf 1062931982679687190) (lf 12148088997)) (node (lf 5839069255) (lf 7896161319033439420456) (lf 5839069255) (lf 5839069255)) (node (lf 6376087583) (lf 88519813808136) (lf 6376087583) (lf 6376087583)) (node (lf 1056895) (lf 8559955857719852957704) (lf 1056895) (lf 1056895)))) (node (node (node (lf 900812294652559497) (lf 3359031) (lf 666609714020384780) (lf 900812294652559497)) (node (lf 8781505959783715618958) (lf 7895963154052764991516) (lf 8707745998485074772004) (lf 8781505959783715618958)) (node (lf 8707854109071898083468) (lf 9298086850338686091310) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 128108474212521) (lf 1157516373765963798) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12147957909) (lf 3375473) (lf 5682272792713718054926) (lf 12147957909)) (node (lf 12416622761) (lf 9371927859933582409756) (lf 1062958370958917682) (lf 12416622761)) (node (lf 48933972254741) (lf 8043708259921224646714) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203773452463) (lf 141298385207334) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 103914386186381) (lf 7600815242275805528080) (lf 882786895388885012) (lf 103914386186381)) (node (lf 17114325151) (lf 9150566932148176764958) (lf 1044946172144058442) (lf 17114325151)) (node (lf 52232909840411) (lf 9371909876321398472788) (lf 52232909840411) (lf 52232909840411)) (node (lf 16712016089) (lf 1157554862176436328) (lf 16712016089) (lf 16712016089))) (node (node (lf 126456052433063) (lf 8855193843688383250456) (lf 8707773012386257649686) (lf 126456052433063)) (node (lf 40136939708425) (lf 7527055302971760164908) (lf 40136939708425) (lf 40136939708425)) (node (lf 14966972575) (lf 88520081686540) (lf 14966972575) (lf 14966972575)) (node (lf 3514795) (lf 693629112761401352) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112711552966797) (lf 3342661) (lf 8707556834106585333772) (lf 112711552966797)) (node (lf 11879686289) (lf 8043564128240474112028) (lf 1044925281423130660) (lf 11879686289)) (node (lf 131405666967695) (lf 9372080992216517935150) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250187) (lf 738678859909857306) (lf 16846250187) (lf 16846250187))) (node (node (lf 118208171548823) (lf 3187075) (lf 9224110705267177717774) (lf 118208171548823)) (node (lf 138001528610971) (lf 7527046288075924013086) (lf 1071984262045827122) (lf 138001528610971)) (node (lf 48934106587207) (lf 9298077857433082495048) (lf 48934106587207) (lf 48934106587207)) (node (lf 111225898279995991730552880) (lf 17247944754) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 86441664369572614550798358) (lf 7379535378184181071888) (lf 8560235087493820203028) (lf 86441664369572614550798358)) (node (lf 2105535) (lf 8855220874082240544808) (lf 1071986461606002796) (lf 2105535)) (node (lf 138003676356763) (lf 88519813898248) (lf 138003676356763) (lf 138003676356763)) (node (lf 139105067032763) (lf 141304022384758) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 128105521160359) (lf 9371765728147973521432) (lf 7231871359099246788634) (lf 128105521160359)) (node (lf 128107668906181) (lf 7527172396562072010796) (lf 128107668906181) (lf 128107668906181)) (node (lf 1827025) (lf 1157562552583929868) (lf 1827025) (lf 1827025)) (node (lf 3277077) (lf 8707610875103090622472) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 581641) (lf 3440927) (lf 7748524298456525225992) (lf 581641)) (node (lf 130304007577741) (lf 8855401009271242670104) (lf 8560235090792355086362) (lf 130304007577741)) (node (lf 59928820162635) (lf 9298276000423524368428) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638241445) (lf 1157552657113350158) (lf 15638241445) (lf 15638241445))) (node (node (lf 26939175854093) (lf 3391829) (lf 1044912086343630860) (lf 26939175854093)) (node (lf 30239992635415) (lf 9150422815860589019164) (lf 8707755006783841157158) (lf 30239992635415)) (node (lf 5436448841) (lf 7822347328837284118582) (lf 5436448841) (lf 5436448841)) (node (lf 139104127590605) (lf 891802896977936420) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269787) (lf 7379382255796850196496) (lf 8560181040999756775438) (lf 1269787)) (node (lf 12685107357) (lf 9371765731446508404766) (lf 1044942873609175108) (lf 12685107357)) (node (lf 999917878962176150) (lf 9372062992111659581512) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16980582581) (lf 945864784204152902) (lf 16980582581) (lf 16980582581))) (node (node (lf 1319069) (lf 9372026932528314974224) (lf 738672810179985430) (lf 1319069)) (node (lf 125907840344261) (lf 8855337967672552390696) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353243) (lf 1157532865501102088) (lf 16980353243) (lf 16980353243)) (node (lf 69826975227967) (lf 8559928836122088685576) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 40134926016521) (lf 3244331) (lf 1062924286769856520) (lf 40134926016521)) (node (lf 61026049777679) (lf 7822131141761518780444) (lf 747687706016137252) (lf 61026049777679)) (node (lf 121509793849485) (lf 9297996778346138517550) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528037642281) (lf 909815645347594260) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7674638256168252833928) (lf 3514795) (lf 8707809035685718540300) (lf 7674638256168252833928)) (node (lf 8120639543) (lf 8855364982673246896156) (lf 1125991174495977510) (lf 8120639543)) (node (lf 8855378520966094717072) (lf 9372080996614564446262) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1648386740299874350) (lf 882796797234806822) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 15944730714125) (lf 9371648630159615164432) (lf 1125977980356444174) (lf 15944730714125)) (node (lf 4228243487) (lf 8043699237328807100446) (lf 8707908146763358076998) (lf 4228243487)) (node (lf 14564384921) (lf 7896161339924160348238) (lf 14564384921) (lf 14564384921)) (node (lf 69827109511223) (lf 1071967772794011722) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1368103) (lf 7379409281792660979736) (lf 7305793441184017317910) (lf 1368103)) (node (lf 127007486189767) (lf 8855401018067335692328) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523604047) (lf 725157614727577612) (lf 8523604047) (lf 8523604047)) (node (lf 2105599) (lf 6051207670890045292552) (lf 2105599) (lf 2105599)))) (node (node (node (lf 42334217707533) (lf 3350935) (lf 666609718583787532) (lf 42334217707533)) (node (lf 3288719377) (lf 6862963500321660567580) (lf 8707755005684329529380) (lf 3288719377)) (node (lf 43435743043599) (lf 9371900848231422787630) (lf 43435743043599) (lf 43435743043599)) (node (lf 136904835670185) (lf 891801246972297238) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14295474325) (lf 3482023) (lf 7231799294908138962958) (lf 14295474325)) (node (lf 16711622809) (lf 9372080982320913285148) (lf 945866977925742642) (lf 16711622809)) (node (lf 14564368595) (lf 8855419042361449857082) (lf 14564368595) (lf 14564368595)) (node (lf 9372026984762366017710) (lf 141300398063666) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8117414157133615939732) (lf 6862963493724590800912) (lf 1062930883168059412) (lf 8117414157133615939732)) (node (lf 516129) (lf 9372026940224896368670) (lf 1126010965705277514) (lf 516129)) (node (lf 67626072629275) (lf 9372081013107238862932) (lf 67626072629275) (lf 67626072629275)) (node (lf 2056315) (lf 141302814392424) (lf 2056315) (lf 2056315))) (node (node (lf 57727112241161) (lf 7895981166252251250712) (lf 945838393039405078) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 6862999537914772619308) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 778321) (lf 909815644810723340) (lf 778321) (lf 778321)) (node (lf 3178765) (lf 8707556831907562078216) (lf 3178765) (lf 3178765)))) (node (node (node (lf 3154255887) (lf 3457353) (lf 7231862344203410636812) (lf 3154255887)) (node (lf 16174686353) (lf 7379508363183486566428) (lf 1125990074984349732) (lf 16174686353)) (node (lf 122609439694991) (lf 7600959377255090946100) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727060930605) (lf 882794047985975322) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117658348617879) (lf 3416479) (lf 8781397854696597929998) (lf 117658348617879)) (node (lf 1126004373065261210) (lf 6862972508620426952734) (lf 129750291808306) (lf 1126004373065261210)) (node (lf 52232641470487) (lf 9150512912042392404040) (lf 52232641470487) (lf 52232641470487)) (node (lf 132507192107185) (lf 1157533969039278148) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 105014032031887) (lf 7822320286348798918672) (lf 8707908119275567382548) (lf 105014032031887)) (node (lf 2105533) (lf 7379508369780556333096) (lf 2105533) (lf 2105533)) (node (lf 138003407790235) (lf 137449759055994) (lf 138003407790235) (lf 138003407790235)) (node (lf 1144052860663447738) (lf 6124949611188743929864) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 8560118009301034123428) (lf 7600959361861928157208) (lf 882790193923768346) (lf 8560118009301034123428)) (node (lf 8560262142083443769480) (lf 9371846803936382615596) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1810641) (lf 725164211931660302) (lf 1810641) (lf 1810641)) (node (lf 3424537) (lf 882780298319118344) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 1613961) (lf 3277083) (lf 1062924286098292744) (lf 1613961)) (node (lf 163831125229612) (lf 9298059816646293913624) (lf 1062934181702942746) (lf 163831125229612)) (node (lf 181425459003467) (lf 9371864818334892130348) (lf 181425459003467) (lf 181425459003467)) (node (lf 1777825) (lf 1157516373229092878) (lf 1777825) (lf 1777825))) (node (node (lf 5301985295) (lf 3244363) (lf 738667312621846540) (lf 5301985295)) (node (lf 1482805) (lf 7896026204447548293148) (lf 1044926379994791974) (lf 1482805)) (node (lf 131406606491791) (lf 9372080995515052818484) (lf 131406606491791) (lf 131406606491791)) (node (lf 1639371844329504812) (lf 1157552657918656538) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 13745439023113) (lf 3359103) (lf 909805195020877838) (lf 13745439023113)) (node (lf 4094124077) (lf 8855220868584682405918) (lf 7453376426261984362564) (lf 4094124077)) (node (lf 65426780905495) (lf 9298113886230101524552) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445818464107210014896) (lf 1157552660737228868) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7010483411371519295630) (lf 9298059812248247402512) (lf 7231817313704694988822) (lf 7010483411371519295630)) (node (lf 2105521) (lf 9150404808059149271080) (lf 2105521) (lf 2105521)) (node (lf 6241869909) (lf 1157506477221642248) (lf 6241869909) (lf 6241869909)) (node (lf 14020102025499227553884) (lf 630578722541502472) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 581655) (lf 3227941) (lf 7748542312855034740744) (lf 581655)) (node (lf 1062952877965025444) (lf 9372062965723380514840) (lf 1044919783864991770) (lf 1062952877965025444)) (node (lf 59928551661581) (lf 7600878309163263246382) (lf 59928551661581) (lf 59928551661581)) (node (lf 1876133) (lf 88520216461326) (lf 1876133) (lf 1876133))) (node (node (lf 44531361882121) (lf 3359063) (lf 7305793435686459179020) (lf 44531361882121)) (node (lf 101717107859607) (lf 7896107269240841109532) (lf 8707773021182350671910) (lf 101717107859607)) (node (lf 7583965201) (lf 7896161326730020814902) (lf 7583965201) (lf 7583965201)) (node (lf 9298240007368016167084) (lf 1157552658589745188) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1270064574955225115) (lf 9297843639466133225488) (lf 909805197973864462) (lf 1270064574955225115)) (node (lf 12684992669) (lf 7896044219945569435678) (lf 1126007667170394180) (lf 12684992669)) (node (lf 8120901719) (lf 8855392030659290234956) (lf 8120901719) (lf 8120901719)) (node (lf 16980287669) (lf 1071965573770756166) (lf 16980287669) (lf 16980287669))) (node (node (lf 1315079681447624741) (lf 6862891440528599253016) (lf 7453232285785140805654) (lf 1315079681447624741)) (node (lf 14295867589) (lf 9371864816135868874792) (lf 14295867589) (lf 14295867589)) (node (lf 16980353229) (lf 1157540562082611208) (lf 16980353229) (lf 16980353229)) (node (lf 140204578824383) (lf 5534689829625983565832) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11342651529) (lf 3457325) (lf 6051171644292049518604) (lf 11342651529)) (node (lf 131403519221903) (lf 9297870667660967264284) (lf 1044925280483164196) (lf 131403519221903)) (node (lf 130305886822541) (lf 9150485876150976970798) (lf 130305886822541) (lf 130305886822541)) (node (lf 1621357445551554600) (lf 1157554856539291668) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 46732801187861) (lf 3244397) (lf 1062926485793112076) (lf 46732801187861)) (node (lf 8120639529) (lf 8043744272225569259548) (lf 1062957271447273522) (lf 8120639529)) (node (lf 119861130461395) (lf 9150485882748046737466) (lf 119861130461395) (lf 119861130461395)) (node (lf 140203907735759) (lf 1157536166049300518) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 51129237020685) (lf 7526983229984559317008) (lf 675621315885056020) (lf 51129237020685)) (node (lf 12819325087) (lf 8855392005370522796062) (lf 1071965570885075014) (lf 12819325087)) (node (lf 14564270233) (lf 9371909873022863589454) (lf 14564270233) (lf 14564270233)) (node (lf 13798732086666477617206) (lf 1044950573076250706) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 100617059377319) (lf 9297870665461944008728) (lf 7453376400973216923670) (lf 100617059377319)) (node (lf 126457663258823) (lf 9150566937645734903848) (lf 126457663258823) (lf 126457663258823)) (node (lf 14967070927) (lf 1157507577001721868) (lf 14967070927) (lf 14967070927)) (node (lf 3219847) (lf 7453160220494521352200) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13758505101) (lf 3506497) (lf 7305586270103599759372) (lf 13758505101)) (node (lf 7583703081) (lf 9297933718055750565916) (lf 8781559996377811468324) (lf 7583703081)) (node (lf 100949364644900102929465358) (lf 8855419035764380090414) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579047833768) (lf 1157554856673509398) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 2080579607) (lf 3342711) (lf 675618017350172686) (lf 2080579607)) (node (lf 4228341787) (lf 7600815249972386922526) (lf 1126010965704917042) (lf 4228341787)) (node (lf 14564368581) (lf 9298239979323086733370) (lf 14564368581) (lf 14564368581)) (node (lf 1974385) (lf 141301337702450) (lf 1974385) (lf 1974385))) (node (node (lf 34636696870935) (lf 7379481334988652527632) (lf 8560172037099036901396) (lf 34636696870935)) (node (lf 401441) (lf 7822194198753371848744) (lf 1062964968700084306) (lf 401441)) (node (lf 121510733439131) (lf 9372081014206750490710) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 1126029660020228204) (lf 8389615675) (lf 8389615675))) (node (node (lf 97318121824421) (lf 7379508360984463310872) (lf 9224434968838395494422) (lf 97318121824421)) (node (lf 110514274869385) (lf 7379535393577343860780) (lf 110514274869385) (lf 110514274869385)) (node (lf 1056857) (lf 1157552656979132428) (lf 1056857) (lf 1056857)) (node (lf 3375377) (lf 7305649318299359805448) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1351829) (lf 3391773) (lf 7305793433487435923464) (lf 1351829)) (node (lf 1417261) (lf 9371864807339775852568) (lf 7305793443383040573466) (lf 1417261)) (node (lf 129207314784459) (lf 7896161321232462676012) (lf 129207314784459) (lf 129207314784459)) (node (lf 1892581) (lf 1157532865903755278) (lf 1892581) (lf 1892581))) (node (node (lf 113811198828687) (lf 3457357) (lf 7748380185467472363532) (lf 113811198828687)) (node (lf 12685058213) (lf 9371765730346996776988) (lf 1125991174495420454) (lf 12685058213)) (node (lf 8781650092566125297806) (lf 7600959378354602573878) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127639757) (lf 88521021767706) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84122774184073) (lf 3473791) (lf 1071934784022134798) (lf 84122774184073)) (node (lf 4094074909) (lf 7379517371482252951582) (lf 891820486278299716) (lf 4094074909)) (node (lf 119311441649815) (lf 9371909869724328706120) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007735) (lf 1157555959272161348) (lf 1007735) (lf 1007735))) (node (node (lf 8191210140627843072142) (lf 9371864802941729341456) (lf 6125057705276382412822) (lf 8191210140627843072142)) (node (lf 46734412161093) (lf 8043618178033072422952) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369941) (lf 1157515273314795528) (lf 8389369941) (lf 8389369941)) (node (lf 14020102025498287898684) (lf 6051171642093026263048) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 1677860873) (lf 3211559) (lf 8707809033486695284744) (lf 1677860873)) (node (lf 8707709976289488437388) (lf 6420178592157042720796) (lf 1125984577426210842) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 9150404811357684154414) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257831) (lf 725162013311025172) (lf 15638257831) (lf 15638257831))) (node (node (lf 82209907429036952849055752) (lf 3318163) (lf 7748524300655548481548) (lf 82209907429036952849055752)) (node (lf 104465954168982) (lf 9298059818845317169180) (lf 945847189132427302) (lf 104465954168982)) (node (lf 14027448465) (lf 8855401025763917086774) (lf 14027448465) (lf 14027448465)) (node (lf 1957999) (lf 1157555957124677668) (lf 1957999) (lf 1957999))) (node (node (lf 120409073901723) (lf 7379400270195359711248) (lf 8781596013080202592270) (lf 120409073901723)) (node (lf 4228341815) (lf 9297996769550045495326) (lf 8781560015069509140550) (lf 4228341815)) (node (lf 5973385241) (lf 9371927886321861476428) (lf 5973385241) (lf 5973385241)) (node (lf 138555109834932) (lf 1126008769299300422) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 99517413531813) (lf 7895909108658213191704) (lf 891795194289471510) (lf 99517413531813)) (node (lf 1630279) (lf 9150512894450206359592) (lf 1630279) (lf 1630279)) (node (lf 6376087639) (lf 1157554855733985288) (lf 6376087639) (lf 6376087639)) (node (lf 9445881521099197104318) (lf 7305577260705321746440) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 110511187435657) (lf 3277107) (lf 7748272099076415275020) (lf 110511187435657)) (node (lf 855780697969049742) (lf 7379454319987958022172) (lf 1125990074983792676) (lf 855780697969049742)) (node (lf 8707800064226900869260) (lf 7896134300734210031662) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835915945) (lf 1157509776696098838) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1243039680132513813) (lf 3285391) (lf 666610813532012558) (lf 1243039680132513813)) (node (lf 12416639145) (lf 8855419025868775440412) (lf 909835981346619442) (lf 12416639145)) (node (lf 14631485651) (lf 8855355991966666555450) (lf 14631485651) (lf 14631485651)) (node (lf 140203773485231) (lf 1157554857747251238) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 85837127663781805736230924) (lf 6420223621556246741008) (lf 7231871355800711905300) (lf 85837127663781805736230924)) (node (lf 17114325175) (lf 9298122870339612098590) (lf 8781596046065551425610) (lf 17114325175)) (node (lf 51133398278171) (lf 9372081009808703979598) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872528070710259286072) (lf 115459526410322) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 100067236446375) (lf 6862945483724127797272) (lf 8781541974282720559126) (lf 100067236446375)) (node (lf 44535120453701) (lf 9298275998224501112872) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114587351) (lf 1157515273583230988) (lf 17114587351) (lf 17114587351)) (node (lf 3416479) (lf 675614718815289352) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11611119757) (lf 3195205) (lf 6125012663782550487052) (lf 11611119757)) (node (lf 11879702673) (lf 7600842270470639566876) (lf 945846089620799524) (lf 11879702673)) (node (lf 114912858300559) (lf 9372026949020989390894) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726091) (lf 141297311465494) (lf 15906726091) (lf 15906726091))) (node (node (lf 5838725143) (lf 3473785) (lf 8707601871202370748430) (lf 5838725143)) (node (lf 8254873627) (lf 8855193846986918133790) (lf 115456640434226) (lf 8254873627)) (node (lf 14295802005) (lf 7600977402648716738632) (lf 14295802005) (lf 14295802005)) (node (lf 62129722695729) (lf 141303082745906) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 52231030431771) (lf 7379508356586416799760) (lf 891794097999233044) (lf 52231030431771)) (node (lf 1564857) (lf 7600842277067709333544) (lf 9224435013918372233320) (lf 1564857)) (node (lf 138003676356819) (lf 9372063014101892137072) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827243499579) (lf 1126030759531855982) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 97318121824393) (lf 8855256894083166552088) (lf 8707601877799440515098) (lf 97318121824393)) (node (lf 119310502125705) (lf 8855274919476792344620) (lf 119310502125705) (lf 119310502125705)) (node (lf 106390194915959185433296928) (lf 1157555955514064908) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490065) (lf 7231871349203642138632) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 122889) (lf 3522845) (lf 882780301674709000) (lf 122889)) (node (lf 59926403915789) (lf 7896161310237346398232) (lf 891797396534116378) (lf 59926403915789)) (node (lf 128657491853515) (lf 9371927868729675431980) (lf 128657491853515) (lf 128657491853515)) (node (lf 15906709733) (lf 945844441963970574) (lf 15906709733) (lf 15906709733))) (node (node (lf 927837191354318991) (lf 3457359) (lf 891789696731332620) (lf 927837191354318991)) (node (lf 1499191) (lf 7822257242551085383708) (lf 8707745999584586399782) (lf 1499191)) (node (lf 5436465225) (lf 8855355989767643299894) (lf 5436465225) (lf 5436465225)) (node (lf 139104396091597) (lf 747687708901818404) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7969822190145161576596) (lf 5829855753602429288464) (lf 7748515294555805351950) (lf 7969822190145161576596)) (node (lf 8389107741) (lf 8855256897381701435422) (lf 8781596042767016542276) (lf 8389107741)) (node (lf 122609976533143) (lf 9298239987019668127816) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007667) (lf 1157562556342026308) (lf 1007667) (lf 1007667))) (node (node (lf 270361) (lf 9298113855443775946768) (lf 7453223278585886048278) (lf 270361)) (node (lf 178126521434181) (lf 7600959370658021179432) (lf 178126521434181) (lf 178126521434181)) (node (lf 8389369885) (lf 88519813251080) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513899808129212) (lf 7305550239107557474312) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4899282953) (lf 3522857) (lf 8707908112678497615880) (lf 4899282953)) (node (lf 7449468967) (lf 7379409283991684235292) (lf 7453232293481722200100) (lf 7449468967)) (node (lf 130305886871749) (lf 8043618181331607306286) (lf 130305886871749) (lf 130305886871749)) (node (lf 1071984270166769830) (lf 1157532866306408468) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 114908697059465) (lf 3440993) (lf 9224263826554996965388) (lf 114908697059465)) (node (lf 3825655861) (lf 7822347314543632957468) (lf 9224416963235979001894) (lf 3825655861)) (node (lf 16174948553) (lf 9298239977124063477814) (lf 16174948553) (lf 16174948553)) (node (lf 69826438094895) (lf 1157562554194542628) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 119859250954395) (lf 8043483056850111528976) (lf 9224416950041839468558) (lf 119859250954395)) (node (lf 4228309039) (lf 8043681222930297585694) (lf 8707809067571555745862) (lf 4228309039)) (node (lf 14564384981) (lf 9298276018015710412876) (lf 14564384981) (lf 14564384981)) (node (lf 8523817079) (lf 1157552661139882058) (lf 8523817079) (lf 8523817079))) (node (node (lf 12148121765) (lf 6198817661073102192664) (lf 1071939182068645910) (lf 12148121765)) (node (lf 5839118407) (lf 8855392010868080934952) (lf 5839118407) (lf 5839118407)) (node (lf 6376054863) (lf 141296371941384) (lf 6376054863) (lf 6376054863)) (node (lf 1056893) (lf 8781316786604770230280) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1155085) (lf 3424567) (lf 7231790286609372577804) (lf 1155085)) (node (lf 1450033) (lf 8043537106642709839900) (lf 882795694837497892) (lf 1450033)) (node (lf 1695823) (lf 9371873826633658515502) (lf 1695823) (lf 1695823)) (node (lf 136905372803273) (lf 88520752775190) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14295441557) (lf 3408241) (lf 6051207674188580175886) (lf 14295441557)) (node (lf 16711622837) (lf 9298239962830412316700) (lf 1071965570347876402) (lf 16711622837)) (node (lf 12544200349672429731860) (lf 8855364999165921312826) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 131407143362735) (lf 1125991177113255974) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 121506572230797) (lf 7895963147455695224848) (lf 891794094777843732) (lf 121506572230797)) (node (lf 516157) (lf 9298140884738121613342) (lf 1062960570653573194) (lf 516157)) (node (lf 67626072694859) (lf 9298239993616737894484) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712016057) (lf 1071984265468428392) (lf 16712016057) (lf 16712016057))) (node (node (lf 1384489) (lf 9297915701458217795608) (lf 909809596020375574) (lf 1384489)) (node (lf 57729259986953) (lf 7600842279266732589100) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114587295) (lf 882794047046451212) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 7231817306008113594376) (lf 3547567) (lf 3547567)))) (node (node (node (lf 918828892453732493) (lf 3211591) (lf 693631316348059660) (lf 918828892453732493)) (node (lf 16174686381) (lf 9297942725255005323292) (lf 1062939679932645412) (lf 16174686381)) (node (lf 122609439695047) (lf 9371765743541136310324) (lf 122609439695047) (lf 122609439695047)) (node (lf 1126030764565946570) (lf 747686059164614682) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 118209782161559) (lf 3219847) (lf 747675606824828942) (lf 118209782161559)) (node (lf 104466222637210) (lf 8043555122140730982430) (lf 127551268519986) (lf 104466222637210)) (node (lf 48934106587159) (lf 9371864833728054919240) (lf 48934106587159) (lf 48934106587159)) (node (lf 111225898279994892218925104) (lf 137449758998578) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 86441664369572614550798350) (lf 8043618164838932889616) (lf 8707809040083765051412) (lf 86441664369572614550798350)) (node (lf 1548473) (lf 9150368779262130241576) (lf 1126029657402949740) (lf 1548473)) (node (lf 138003407855819) (lf 88520082333708) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578660539) (lf 5239505895649074839560) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 128104447402121) (lf 7379535382582227583000) (lf 7305658335394219212826) (lf 128104447402121)) (node (lf 128106595131529) (lf 8855337969871575646252) (lf 128106595131529) (lf 128106595131529)) (node (lf 2105567) (lf 725160913396727822) (lf 2105567) (lf 2105567)) (node (lf 3293461) (lf 8781397851398063046664) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 188431) (lf 3490079) (lf 8560181037701221892104) (lf 188431)) (node (lf 130304812884133) (lf 9298122867041077215256) (lf 8707809043382299934746) (lf 130304812884133)) (node (lf 59928551710789) (lf 9372062976718496792620) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941733) (lf 1062938032275816462) (lf 1941733) (lf 1941733))) (node (node (lf 44531361898509) (lf 3424597) (lf 1062926485121548300) (lf 44531361898509)) (node (lf 65424633258023) (lf 9297996768450533867548) (lf 8781541983078813581350) (lf 65424633258023)) (node (lf 7583965261) (lf 7896134305132256542774) (lf 7583965261) (lf 7583965261)) (node (lf 139104127590573) (lf 1157533966891794468) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 32437673631771) (lf 7526956208386795044880) (lf 8707754993589701623822) (lf 32437673631771)) (node (lf 16980091067) (lf 7379535385880762466334) (lf 9224416979728653418564) (lf 16980091067)) (node (lf 999917878962077846) (lf 9372081006510169096264) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 16711983317) (lf 1157540566243360838) (lf 16711983317) (lf 16711983317))) (node (node (lf 1319065) (lf 9372080975723843518480) (lf 9224110709665224228886) (lf 1319065)) (node (lf 13758963909) (lf 9298059825442386935848) (lf 13758963909) (lf 13758963909)) (node (lf 14832853149) (lf 891801246032773128) (lf 14832853149) (lf 14832853149)) (node (lf 115457138711704186634616894) (lf 8707502788712033533960) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 40134926082057) (lf 3260715) (lf 9224434961141814099976) (lf 40134926082057)) (node (lf 61027123585039) (lf 7895918118056491204636) (lf 882795691481907236) (lf 61027123585039)) (node (lf 130305886871693) (lf 9371783754641110941742) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129453998121) (lf 945844442366623764) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1220629) (lf 3539297) (lf 8781596011980690964492) (lf 1220629)) (node (lf 3825639465) (lf 7896161312436369653788) (lf 891820483057057842) (lf 3825639465)) (node (lf 1728595) (lf 7527172404258653405242) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 1157532867514368038) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 33537051025429) (lf 6198817656675055681552) (lf 6051207677487115059220) (lf 33537051025429)) (node (lf 8523341871) (lf 8043708244528061857822) (lf 1044943973120802886) (lf 8523341871)) (node (lf 14564368585) (lf 8855392031758801862734) (lf 14564368585) (lf 14564368585)) (node (lf 66528440148023) (lf 1157555959674814538) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 30239724216359) (lf 7600770210677578252312) (lf 8560172038198548529174) (lf 30239724216359)) (node (lf 127008023060679) (lf 9150548923247225389096) (lf 127008023060679) (lf 127008023060679)) (node (lf 6375989279) (lf 1157503178955145228) (lf 6375989279) (lf 6375989279)) (node (lf 2105597) (lf 6124994647185017716744) (lf 2105597) (lf 2105597)))) (node (node (node (lf 42334217805837) (lf 3375425) (lf 6051207673089068548108) (lf 42334217805837)) (node (lf 7583703087) (lf 7527046286976412385308) (lf 8781541981979301953572) (lf 7583703087)) (node (lf 61028197556239) (lf 8855401021365870575662) (lf 61028197556239) (lf 61028197556239)) (node (lf 9150666052579048063176) (lf 1157533965952270358) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 117110136348821) (lf 3506545) (lf 7305586271203111387150) (lf 117110136348821)) (node (lf 9150418326558640242840) (lf 6420223629252828135454) (lf 1044946171204288562) (lf 9150418326558640242840)) (node (lf 121510330785989) (lf 9150566947541339553850) (lf 121510330785989) (lf 121510330785989)) (node (lf 8855513644349823500462) (lf 108862456250418) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8117414157133615939724) (lf 7527046280379342618640) (lf 1071938082557018132) (lf 8117414157133615939724)) (node (lf 499769) (lf 9372080983420424912926) (lf 8707908153360427843666) (lf 499769)) (node (lf 104576584825608357357895706) (lf 9150666042126304673878) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523849851) (lf 1126027460996972648) (lf 8523849851) (lf 8523849851))) (node (node (lf 57727112224777) (lf 8855211858086892765208) (lf 8707908120375079010326) (lf 57727112224777)) (node (lf 99135754527527676485861384) (lf 6863008545114027376684) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 778273) (lf 1157536164304470028) (lf 778273) (lf 778273)) (node (lf 3244301) (lf 693629117324804104) (lf 3244301) (lf 3244301)))) (node (node (node (lf 5301739535) (lf 3490121) (lf 7305649320498383061004) (lf 5301739535)) (node (lf 3691421747) (lf 8043591149838238384156) (lf 882796790993535014) (lf 3691421747)) (node (lf 131405532717199) (lf 8855355988668131672116) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722466349) (lf 891801247240732698) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117659959230615) (lf 3441021) (lf 747675611388231694) (lf 117659959230615)) (node (lf 137451571470490) (lf 7379481342685233922078) (lf 1126029657402867762) (lf 137451571470490)) (node (lf 65426781003847) (lf 9298086864632337252424) (lf 65426781003847) (lf 65426781003847)) (node (lf 132507057856721) (lf 909834887673495620) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 122606218076303) (lf 7896107262643771342864) (lf 1062930883839623188) (lf 122606218076303)) (node (lf 1515697) (lf 7379517376979811090472) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029675210) (lf 725156514947497992) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1144052860663316666) (lf 630578717978099720) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8560081976655523119240) (lf 7822320290746845429784) (lf 891797393312727066) (lf 8560081976655523119240)) (node (lf 8560262142083443753096) (lf 7600977387255553949740) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2105565) (lf 1157509776159227918) (lf 2105565) (lf 2105565)) (node (lf 3473689) (lf 891787497708077064) (lf 3473689) (lf 3473689)))))))
set_option maxRecDepth 524288 in
private def p37053 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211435286a7041e32343de8cad10e61394722544d8f960e62439c7bd195a1f0420d87bf0f8619a41e6839b10e638de143872c90e721cc9d08e3690e70e443e5c875278a06b20d3c7c30f7e2114352841b0d4e083c64687c103ae1cac396861509a2138c14381af105a18bc31681a7070e0e0c1be83751d323acca1a870f1d69069e0d3882b0f9621cc1cc8ebf00523bf2416cea71e0e20b40d3543790564f2e4578872905b20b49e58398991b21143de87c119761f0c65c87bf0c12181431c863d0c762e2c64a861f0d4e1a943958c8d07360fe29d2c8ed11fd200e3eb8802991b1f043df8387070618543968635035e07f2422c7c10f7e0e0c1be8611289a4e94a2a81a30cda184c30886790f7a1f0c65c87bf197a1ecc304860500ae08845f286ad191a098c18a8219088e211442387cf0fa6235c480878f0bc61bdc31c9436a8ab5154a26866d0cde184c30886790f7a1f0465d87c319721efc65e87b30c1217fc1c4837d02c22a3c2cb83170f1e23ec3e788d70e563234a0a86ad193606bc24f8b8b04ce18f437b54558c224e22a26d451289932363de837506fa0be464687c119761f0c65c8c950cbe18eca29ceed05d63d82a28c6110f821efca27c2930e595136004866f0c221f0c3e087bf0c1217fc1c3837d044a1ab4226944b89de1caaa24c123288f1da474a544587361caaa21cdeb04223aaa371c7c30f7e18242ff862300261a9c356866f08991b8637186130dc151067b182371d9d50fe798845b1ee150f631883caa87705ec09954398c121814006943780020ffaa1ac7bf0f7a1dec2bd87c4a8673da4a18c7171ddd50be28a83caa85b3dc438b8ef0a8571ef42e9860ca85309cc0d781fa94cf50a4185830714cd50a652e8315153d509ea028862a83712c4a0d54098bee1ef4a04542586ea17dc0c6469d8d3a1852a11c19d063a0d0c1c5542189961602a0fc085010626e2a0ec26b0455506e1cd83faa83306bc14a54178da21852386c7c3096e1c326eccdd71bb20e2aa0ac39b0b421132a09c6510caa1852a08c7c30e19503e4df808113c55036430836a96671ba435d4aff966602140418afe96672ccc0408c40a80707eca018204a7fb4ff41b5540b835e0812a04c48b092219cc36e54078fae22fa155c1c7055550163e888ea96d72e2c19f8b6aa80718bc0ea5401833a16a403a815ea7ff23f444e48bb8faa22ec2f74891862a21262c98681043210b442488bd11214ff642f89079212241a9fdc52d0b22136444e889f0f9e1f4447488110ea60d7c0a753f98c6a18529fbc66d0d5537366e78dcd07154fd61398321035e089275aceb51d6e0e2a9f9c19f023218141c553f191da214a9f7c62f0c294fb630b86149c6b38cc71a838aa7d7066c0cf89b6a7d30d0c17b53e789c613329f2c405185a082a9f1c6250c2904660cf8118830f066c1a38186a7c318c430a53db862e4f6a27ec6290c2913de27e84f70bdd4f7e27284cc90b7242442d53dd8ce218523d1c7b50f454f6e3db859706d6053c43093d991fa203a9ebc7bb0dea4f561b588db11ba2192342c7b70f761a129e9c6270c29229e48488a6a7a323549e7c909112923d641c88c391ea230a6a7cc2d080d31be3e187bf0f7a353c3598d4a989b1f0c3df87bd18ea31bc33d8c4ca79b18242ff80071727000422a4b91870e0df4009800d045d221e3e187c117262e3431d8b9090871f0c3e088868f9b1f3442153cb8f9a21d29e4c409276f30b410647c58f8a19c49db53c78a2a040a6dbc3d307ae3c4c0038db6996b1f0c3e0863f0c8232d2443c63f0c82357a41ec8e5110d1f2641e81a90f92209a9e2c7cd10594f0e10993c1835a1fce4118838825304f409480cf100a23d43f953bf827a04a29dec7131ea1328635b86b319414eee11b8208a7731c647a847c58f8a4ede3df87bd27261df29dacf6d08b63cb29d9c13d019d4ec630787c30f821824302862d07f619a29d7c29d1cdd4eb6271872aa7572134411c8f510454ea630793a78f821efc1c1837d0e5a4e8414a53a5852a1cb29d1c8050fbb23d43ee53a18f821efc272872a909f233c427539f81620252639c74518e54e3641784089d1322141ca4c2d908220be45788888f8f1f1c41781c48f8b1efc3de866d0cea4e4c3bf93970bfe17dc2c0854b037a0dd41c382510c261f147448f63046e30b420488890f9621049c682e91ddd30b60de87c30f7a0e0c1ba845708b63c941e58f650a2a399c15982a3185a1ac46184e81880e0e64442c88310db23d443647c5a72e17fc2fb85810a9606f41ba838704a218443e087bf110a3a0420388830f8a21b439584d109c60e647874e81883e108c787800d1bdd22162ff85f70b02184c30887c10f7e182411b888500523a0439584e308963bf420f8ee105d230ca442c5ff0bee16043e0854b0f7e22149ccc4c50e55221611b84cb110a1f1c46687bf0c1217fc1e483cb08ae102435d88890f96210410493990cfa312c9cec39b08954e6e1c183750559221641d88850412101c9ccc7c30f7e19fc3408c6ca72f3d0c9cac7131dc54e4e1ba837d05ed4e4610b8423271f04f4031538da7023d8a9c5c41f07314e263e087bf0e5921de47b8876a70f239441e53858a2a133a72fc0250052397a9c1c8f7105d4e0611b820ca6ff08dc7ac537d870e0e0c0e381fca6f7182430283bb07f1) (ReplayFast.packedGroup 6 0x32f43d994590de219ec4b9806d19351cd606a84d10f7a1f0c65c87c1197602c464a863b0a62069c3df8cbd0c1217fc7aa867d0cf62f9464d873508aa015c036807512e62a3c37882c705862e2c63b81af10591cd63de87c319721efc65e81a70f8232ec0588c950c763d5433d8c9b0cfa2f9406a853107060df427786250e6a015c036807512e62a3c378872d058e50645c547358f7a1f0c65c87c1197602c464a863b0f7e32f40d38f550cfa2f941c3837d045503563de87c319721f0465d80b1192a18ec0d387bf197a03545c88be50ca219f47aa40d58f7a32b432885ff0c12069c3de87bf197a1f0c65c80b1192a035464d84550f8232ec31d8f550cfa01cc5f240d58cf60e3c78540b18f821efc3048605016200b406a865528c60ffa32ac7c10f7e189439540d587421ef406a8c9b016200b43048389070e195405e8c8d12e5195600480b1005a181430483fb0f7a1f0c65c87bf197a035464d867b034e17fc1c483831c8e046c27889f5020e399c28a80fe81ab02c401687c30f82182430280d50caa0e6c1ff93b10c32198232ac7bd0f8632e43e08cbb01aa2e2c31e82c7016200b40d387bf197a1ecc30486050bfe0e241c18cad0a5a163c3a988e90f9e227432a867d17ca515c4b9803913ea046c05f84d9071a1cd232ac7bd0f8232ec3e18cb901aa2e2c31e81a71eaa194630c884481ab02c401686090c0a035431c839f07fd035606a81a70c1217fc7aa8655108a0e6c3288454908b1f043df872a8ca3069c06a8f550caa1944058802d0f7a182430285ff07120e0c1cd941b08960024723811b09e227d408386151cce1034a1740d5834e1ef43e18cb90f7e32f430485ff0cfa2f9406a873580e61152378c7bf0f7a32f418b85970f8632e4253826903321f0465d87b307121d4c47488eb0f9e1f4440787eb116e053405585ef023a05b403c9425163903563de87c319721efc65e867d17ca0354058802d0f8232ec3d986050bfe0e241c1837d071a0e6c656852d0b1e1bc431c875311d21f3c44e84d9017e046c4fa80c328b91bc63df87bd197a0e6c3e0839d0f8632e4058802d0cfa2f941c383830de20812058c1a70f7a1f0465d87c319721efc65e86090c0a0e1c1c180b10c7218f45c588451b5e0ffc102867d0cf618a45f28c9b035e0e6c39a4c8d8f7a1f0c65c87bf197a19ec0d3838706fa37ac02e822b17c921163de87c319721f0465d80b10c7a012c5c546f1835e1cd2058c1a70f7a1f0465d87c319721efc65e86090bfe02c433e867b17ca326c06a884528b6115402b806d00ea25cc547819904d2165c18b86f10fd21f3c407814d029e323429a89f5279a517a06ac7bd0f8232ec302838907060b24161946713ea31dc06a811a908b1f043df88451b56518e30c872a908b1ef43e08cbb195a14b43df8cbd0f661d4c47787d3106a23ac3e887eb0f8632e4058867b193619f45f281a70c1217fc1c3837d28c61bc422a822f073a068c0f28735035e2e2a378c05700da25cc0cc884481631ef43e08cbb034e36bca338f5507e20fdc3e18cb928c602c446c87d110663c94378853513ea014c5c5802903c5519e16382c91716014c4fa46f1834e36bc7aa83f107ee1ef43e18cb928c602c446c87d111d61f0465d87b30ea502c60d387bd0f8632e43d986090bfe17dc37b86f1093e126425386af193632944b9845501621242a31c26704d22e2c0288972a8bf18141c4838301ae046aa2dc1a70f7a1f0c65c87bf197a0e6c64d867b1b5e0fdc7aa4c8d823a069c3de87c119761f0c65c87bf197a1ecc30485ff07120df405f815d151e1d4ca2c813d11d619f433d87d117ca326c3f5845500da25cc1348845894e02ba0d3c61f108a1ef43e08cbb0f861efc30285ff0d4a069c646852d0a6214d46568c9513ea0e6c27880d90e593236a2d80bf191a19e43de87c119761f0c65c87bf197a1ecc3048389070e517c54781950b2e0c5ca2c878f06c60b1c16488fb12062e2c4fa87cf0faa235c40a86f7029e128c2538057192a25cc02980bca8bf516c05f87c30f7e211435286a7191a19e43de87c1197632e43d9945f0ea623a447588f10f9e1f443ea88fb11b22004a3189f5032e0434016945712e6519613484a70ded518e3df87bd197a1ecc06980d1195a31dc2c7946186221e3aa2fc2c9058627d40688c76a8b71f0c3df88450d4a1a9c3de85ff07120df4a2d945d951e01d40b0545b991a19e43de87c119761f0c65c87bf197a1ecc30283890706165c18b878f28b223ec1b182c705921f3c5c589f511ae046c37b805309463252a2cc3170b2e1d4c3c7945591d221ce47e88fa834f069c0d193a6834f21cc05f87bd0f8632e40d38b8b04ce1f0465d82c7191a19e43d9860507120e0ca2c87530bca14d437b89f511b2046c3e8802d10660792439c7bd0f8232ec0d38b8b058e12fc3df8c8d197a1ecca2a887328b2516c3a954578c120e241c39456a8b71ecc3df87bd197a1f0465d8c8d097e069c5c582c728aa21cc65687c31972099c42286a50cf2182430285e50a4e14c437b8cb3192a23641cd87d10c2a20cc1df81e5005a0feaa2cc7bd0f8632e413387c119760b1c3df88450d4a1a9c64686790f6618241c4838711d623bc3e887d311b220d437b81e5094e00b44b9945780da02f2a2ac52d0b1e1d4c26b93ff11d121ce0d387c30f7e)) (q (ReplayFast.packedGroup 6 0x218c3fec8ed0ff9525e3048389070e023405d5495852a4e22a49d47d070e0e0c1be800b0012000414a93890c3250e41028d2ca923218c1b5548f8c36197aa46c6390ea5509e3a9942706d5522e3e187bd0c1250243705489832e043405794878ffa23b43f553a18c1217fc06893a10c3e5216312844aa90715746b548a38faa228aa40c23b1da551fe17e8ce890ab242442a547d8c0a0e241c180090002046aa3dc5830eba1e2aa3cc6790f1d51de164874f021a23c4a3ac8bd100151ce12f86f6a6ff4dfc766545b8c7e516aa38c7c30f7a18cc12686dca8df3c8c79b845b1eb151b607b81189a5f0c5c0a748379a5e20dc77e83d71e0d518e77687191e91513e3e0944e81a71f0c3de80d30c76518a069c7c30f7a034c68c540b870e0e0ca054ba78c7a2e9aa35c7c30f7e51a630f86a6a8cf5064459545f8bde51763fe88ed116d1f4e3e987eca89f1efc30f872aa86f2354a0cc90910314e969d2889e91c7043447e814e847f23dc47140d1847e000c06853fb9cce3bbc1c18375055e3d949d8c2a100d134be41b83d91a5d36867928f4b09fe3d925c5c6050c120fec3e187c10f7e1864333944f0ca103465c580d0956b1f0c3df87bd156a50646b84b8b8c321cd63e087bf0e5a0384395438fa86e0e5a068c0bf01be1f043df87bd0f66182430283ff1716517c06893b128ba519c14980d90e6a19ec6b98d1f15ba36846ae863b032a015c1c793faa8cf1f043df80d70e5d1cd63e187bf0f7a35c439a8ab4a8bb182430283ff0f861f043de945d1eaa35bc68c94638c822f329d8c38707061f043df93b0a8bf1f043df83870706517c9d8d3b10409517e304860507fe1f043df87bd1a5a517433d8d731a3e28a4640cbd30c7632025c5c7c30f7e0e1c1be86a917160a4c0048224a8bb182430283ff0f821ef47aa8f0b1b5e0f640698d1c97433c4c20f8f4281a718f45d040d18f821efc06980d10e5d516e01e8daaa8af289c39f8a20a8a71f043df87bd1ae61cfc6b354298bde1d4ca0288b6a83319fc61053b185264ebe313872c9b431efc3de87c31ae218241c4838706fa02f4117899f1842017433f8dea9a6b1f0c3df838706fa08943544ab58f861ef455a4d2f87aa3c8a696c7c30f82199c3de8d6f144a2f3468c8641190300fc6d54c079dea4ebc76a4ab58cf61a0460d46518f861f043048605070e0e0c0fd83fb0c5e197a11fc4ef0ca9037e11f80df0f7a1f0c69a87bf1a76194433e8735180d194632881d7156a08fc06f87c30f821ef430285f70c32198431693a71e4a14647b28f4b09fe34b2328cab50ca2037c11f8eab156a1f043df84d119023c2c69782871b3b18643964c8181be3bbc11f8eab0f7a34e4640828909de391a69cc38306fa13bc14a4d2f873233dea1b81aa99771f0c3e0862f03ee198264ac7d70fe131361c3823f0f7a037c3df8d3b0f8634d41be822f180e19f4a214ba7807236aa55ac23f156a037c39a4ab5847e037c3de87c11a721efc69d87c31a6a0e1c1c18c070cfa3d5431d863d19ee2e9c0258204847f002c11f4a0f9dda1c4c7ae48ef855e01a211fc0df070e0df411587bd0f8234e43e18d35047e18ec67b863d174e20c44c780df0f7e34ec2ff838906fa301c33e8deb00b22ad40078160906318241c4838700a202f211fcc9519a61ef465d8c810c3a068c3e08d390f860a4c6978ba70cce198431582c70f7a1efc69d837d0bfe0e240b08ab5062e165c0ca8605070623bc4c7823f005a00e408d8a0e847f1f0c3de8d35094e099c3df8d3b0f660e1c1ba81e5106220cc3e787d111f61fac43188d90f1e02b41b586f500f208fc12a8c4c91df1f0c3de8d3504ce1f0469c87b30c120e241c380bd005a013c0f28a0f106a14d43e988ef0ea534be3de8cbb036a3202669c61d0f861f0431781ed0cc132ee3e087bf050e325430e872c99371c3c3c54c9586fa037c1c387bd0f8634d43df8d3b1eaa19f41158c06991b149c3a940df8f821ef469c87c31a6a1efc1be83750d52037c5c5861f0d4a184c33693f50cc22e9c17c863d28a6334a63bc39517cb50dc0d440df81be2e2e3e087bf0c3e1cb206fc0570f7e1f0c35482210cf21ef43e0838306fa187c352866d0cde1cac5c58ab501be0a5247ec80f11fa1fea5c5c7bd0f7e34ec3d985ff0bee0df41ba81950b2e0c5c3c789030faa20540a6811d05fa161466981231a5d236e3e988da8d5b14d416494588d531ab430886a892e70e1c1be81b710fb00041174735870e19a61be82268ccf19a430786668dc702fc3718734906f36846ce83d31b551b8e1c1837d0dc60a52416c75307be23bc46e887c8e6b01a43e087bf0e5a187c7b282a11ddd1b8e00581b7000a1b8c6d746f18026001c1024263870e0e0c0d3c1fd01ab001410140b18fae20da034c0d50f7a1f0c65c87c1197602c464a863b0a62128c0d387bf197a1ecc302838907061cd430c872d00d22f94131867d062a1bdc46b88d90f9e1f4447d88eb0f1e1d4c2cb859305922a3c64d89f501be4f3408d40698e6a18643e087bf0f8602c432f872d0c5e19a406a81a70f7a0e1c1c1837d285206bc016822f00d227d406c829480d3015c3de87c319721f0465d80b1192a18ec29884a30f660b243a988eb0fa21bc40cb87eb151e01a44b98269015d1bc602b87bd0f8632e43e08cbb0162325431d85310f7e) (ReplayFast.packedGroup 6 0xe241ba818b16ba027c6b58121084a3a54696c6750ef510963df87bd0f8635c41be83750eba1da4a3f409f813a03943df87bd0f8635c418b8597032a524c3d986090c0a17fc1c48383084a34b45128117017e052c40a80d10faa240c04f878e9a5b1ef43e187c11ade14d421287bf1ae20c5c2cb8195113a3564061814b102239ec3e88719113e135a212c7bd0f860dd42fb809d01ca0e240c58b5d06fa05a408f8ce91a5a35646c38a25018610926c3c7c30f7a34b46ac83750bee0274072838903162d7408f8ce902d218141c1837d022e02fc212c4250eba0bf2696c7bd0f86027407283890c0a0e0c44e8a25022e1ef43e1889d01ae289244ec7bd0f860dd42fb809d01ca0e240c58b5d0c0a03ac6b1888d898a1472430d4550e9d10963df87bd0f8635c418b8597032a524c3e08d6f0f6618241c483870a5a1e2c47d88ff12061f3c3e887d50ff622d444f88150bde13646978425189a102c6a6849b092e267468c80bd1062013c0168bcd144a0b1c0864849898a13c20b9c37d070e08943e187bf01be1aa455a9442813f19e422a83170b2e1ecc2ff85f70c4a4eb4a3d409d8f7e1ef43e18d71062e165c3d9809d0f9e23eca3c809f29261f0c3de838707060df41ba822f183621240b982131b9905ce42487bd0f86524c1be8387013e08bc0b948498f7a1f0c04e87cf11f61efc6b883170b2e1ecc3c7409f800a027a214c451156a037a0b9c2151835043e161828a813f1f0c3de809d0f9e028c6ac8609070e0e24a4980bd133a23ec40787bf1ae20c5c2cb87b30c0a0e0c3c7867902e602fc08d8a2501823214087809f07fe0e6c06f805b156a36040d780391799043e3de87c307120e0c30280bf023628940608c850c120e1ca4980bd133a3464696810f035e016460d41738f7a1f0c30483870712524c05e899d0f7e35c42cb81950bfe34bc02d8c4d08aa0e6c68c84ef0f7a1f0c30483870712524c05e899d0c0a0e0c08d8d8700762892051c7bd0f8618241c38389292602f44ce88fb113a203c3df8d71062e165c0ca87c11ade1ecc2ff852d0f1e19e40518d2f09b2016c1c684551899028e3e187bd0c0a0e241c180bf0186028a087c7bd0f8618241c38389292602f44ce87bf1ae20c5c2cb81950c0a0e0c0a78d81017e00ec051c11b1449027e66987bd0f8618241c38389292602f44ce809d0f9e223440787bf1ae20c5c2cb81950bfe17dc04f838d0736037c02d84a1029a374c214811d0f8a10046fa85852905027e30e8cd30f7a1f0c30483870712524c05e899d013a1f3c47d880f0f7e35c418b85970f821ecc30285ff07f618b4330809f00b2016c60d8c4d035e1154642867928c1027e0ca86050bfe0e241c18dc7029e02fc08d84f10a2a4e6c07f409d8f7e1ef43e18d71062e0654a4987c11ade1ecc304860507120e1c3fd88e9013a321404f8a250a6a0b240858109005a030c05e8d59133a00e401d8bcd1a32028c0d181af18360164087948d07fd043e130838d0736037c250884881471ecc1c38383291a081204fc60507120e1c1c1837d06ea027ca4f8116813f23a4a4987bd0f821f0c6b787b30c120e241c3949b1ac6149c04f899d017a5294087804d009e2f3433382c71bce39143a8813d2945027e3de87c10f8635bca4d8d630a4e22d440d87bf1ae2165c0ca94930f6605cc1ac82c7057a2f34034949d01e6043c5ae85bb0bde05e4051809f1b0105ce47487bd0f86027464287c11ade526c6b18527281622d4430881b0f7e35c418b8597032a524c3d9837d06ea0daca50810f0e9e1cfc03480f316ba16ec19985ef19d20bdc08e94a302e6028c6c054a18f7a1f0c3d988e90f8235bc293860507120e0c08d94a10ea552761c483830c0a011c08d540b8f861ef41c1837d06c609941308bcd183606bc14a87bd0f821f0c6b787b3021e502c3a9549b8f7a1f0c04e8c8511d221843df8d71062e0654a4987c11ade1ecc3048389070e03d407b8b5d00d20af419c836b2936043c06c80bd1ab22674296826504c21d4c5e68c1b281718e4a05549b8f7a1f0c04e8c8510360654a4987c11ade18243028389070e0e0c08d949b293a267402680b9294a199c03c8e451bce04f40b8549da9261f0c3de826504c22f349fa8c1aa9371f0c3de804f00a626741328bcc813b218440d87fb0f7e1ef43e18d71062e0654a4987c11ade1ecc3048389070e0b0ca4d8a25293a176c293852d0a62358c6ac8d19295203d407b8b5d00d20ce41b5817900f202e44ce809d294d52a630283890706035c08b409d8f861ef4302838306b6099404e8bcd02f2014c5ae80f50231529e3de87c30f8235bca4e85311a32149c6b185db0ff6526c51282c310c2206c3df8d71062e0654a4987b31b8e03d407b8b5d00d20ce41b5817904ca02845e680531b015296026804f01a5528e45a881b0f7e1ef43e18d710b2e0654a4987c11ade1ecc3048389070e1cfc03480f316ba16ec2f7817300f2027c05c899ca93b1ef43e087c31ade0b0c3d988e90ea61feca4d8a250c0a0e241c1949d02365286024804701a552761c3838306fa0dd4a4e949f80064fcaa4ec6390f7a1f043e18d6f070e0e0c087949d01a6003c102549d8c12181400883fea9370b0c0ca853501820422a23c121288d20d646e883491c7065c47148ef81d223ba9d6c7c10f7e4eb2a4cc36b0216))) (q (q (ReplayFast.packedGroup 6 0x14d415d8197013a1ef43d986050bfe26742cb83170d5a030c3c7863d0c7623ec48187cf0faa23a440a874f029a1cfc60a8d551786343c02c805f09e220c41cd898e8a4f02743e087bf0f7a1ecc4f089b5144e28a45108895062a165c15e867d0a4e21843c749fb870e0df42808853044926762cb83170f1e052c4bcc90312c722f440a493da7723bd2477c62d07fd22563e087bd28ad214e0db93888dc703b473746a1874e1152349c6090bfe51ac30a862508a9027e9c9809e8aaf155c56a8aa1024a29222abc6e31662048467145539d161ba47434501870e0df4313861f045d05ce6f38e87027a391204fc5ff06fa0e240af87c10f7e18242fb8387013e154c2c28583113a05cc313872d000a06dc28080bd0851154e04f85ff06fa0e240af87c10f7e1ef430485f7070e1df430886130cea19b4395858108a208ac26284290792011405e45018c1217fc207946b08aa0ea49d6417386fa0e1c112809d0f7e1ef46768bf30cfa05cca21840f28d5027e04f87bf0f7a1dfa04fc5ff06fa0e240af87bd0c120e1c1ba8963113a338c04f80b9284a25e459881211b9637fc02c805b0102214c626850104561a4c35093f9049d027e3de889d19c617fc1be838902be258c30285f707060dd42a98e95112a027c74185571d0a4e1408b818b1c9e27ec4778b30912b1f043df86090bfe11ec20984190c22184c33783c70e561f6e1cd84548aa701e43de87bf19da0c5c2cb8ce3075e02743d985f707120dd40908b3103164e1449e8f530f1615642a988f91e8a1f6c23d889519b21264232493d8f821efc30485ff0aba156c7998de308f6104c09e84191c82184433794510e5a1cac69c8454913b2274177893c92c71efc3de8add15aa2a843b4889d127b0ba477c4821824a3a523ebc7d71041227674a82eb1cf5214e3df87bd18422be460b944717e510a63e187bf01be1aa455a8428901f4f5437b47d1813a1f043de8ceb0c7a2e52371c123023e2d62280c7bd0a0229e22afc2ef041514063df87bd18ea31a4a248c3e88531ef41c3837d1bd608ac212c425127a017c4b1442580b6017453440a39d9a3d7414f8eec813f18242ff80d108a21134277944e813b524c3de87c3013a2b641be85ff071205843e087bf01b60374397409da9261ef43e1860907120e1c1c1837d06ea027407280a3017a4fcc4ce8a25013e037c02d8d81020e03446e1410f8d522ad46f5409f8c12524c04f85ff089a114431086790f7a1f043e18d6f070e0dd41be8383013a039405193f3144a0b2429a8389017a26743df8d71062e165c0ca87b30c0a17dc9d6878f11f61f3c45a88e90e9e14746b185010a0a378c6d380a70bdd028e04f809d01ca1efc3de87c31ae20c5c2cb94930f8235bc3d986090c0a17fc2fb838306ea00b40518d59084a043c5128535059210a42af8c4d282a1144226867909c61b8c3c7945911f6034c3e788e90e9e14741598d630396140428383c91e3d157e0ca87bf0f7a1f0c6b88597062e00b40518d59084a157c0a69493070e0df402f8c1b0456524c3de87c3032a1efc6b88597062e00b40518d59084a157c0a6805f1836106c0878a250f8235bc29a82c9085203046428729013a03943d9838306ea19e469a86a50f1e06bc30988fb0f9e23a43a782af00d2074c15082a31d75157e40a87d51206203c3e788e90f7a1f0c01680a31ab2043c51287bf1ae2165c18b87c11ade14d416487b319361d3a214c1951a59043e212809f013a03943df87bd0f8635c418b8597032a524c3e08d6f0f66182430285ff07120e1c1c1837d022e036405f8c850296204440a87d10faa214c481810f0f1e068c33c822f0851109604f809d01ca1f0c3de86050bfe17dc1c4838306ea04740c58b5d024235ac2c0889d144a4e8408b40a3813e027407287bf0f7a1f0c6b883170b2e1f046b787b30c0a17fc2fb838907060dd429680a3023a062c5ae81211ad616142c0875d097e1e2c47f87d1113e135c05f80c30849028e3de87c10f8635bc29687bf1ae2027c04e80e5062e165c0ca94930c1218142ff8389070635345128117017e052c40887d1113e13641c6844d01a1027e04e80e50f7e1ef43e18d71062e165c3e08d6f0c0a0e241c1809f023a028c016855f1ab235345128d19022d353629681950592030c696c10d11fa052a68cc0030145157e051809f0f861ef42af8d6b0af204743df8d71062e165c0ca94930f66182430285ff000e13c405f80d10296115440a86790faa240c3c740e19b0e01a2051c7c30f7a027c08e80a301c23562051c7bd0f821f0c6b7838706ea0df41c1809d01ca4fcc51282c90a6a18241c49493017a26743df8d71062e165c0ca87b30c0a030c051814b0f9e20443fd88e90fa204343a9889f007618e426c8d19071a0ffa070c7bd0f860e1c1ba837d0706027407293f3144a18241c49493017a267404f855f1ad615e42be80e11a3200ec6dd87151b4d03863e087bf0c1218142ff83a107fe13c40708d9c8abf027407287bd0f8618142fb838906ea157c2d885b50b5e35345ae8d63031e33a623d851e8abf1efc3de87c31ae234b467487690abd34b6696837d06ea0be26c3c38306ea0aba2afc09f023a10043df87bd0f8635c418b85970f66157c45487db11f21e2a696c54b0f7e1ef46964425822e289204fc09d01ca1f0c3df87bd0bee) (ReplayFast.packedGroup 6 0x1da40224a798eda1d9c0224a699ec6116c7924a298ebe3382513cf4d0e223db24b5c6b112d6020c5834a2597b21ac45eb49fb97d2278652e805b12b926d6211821512e5267e1e98394931f37bc2118f6292e7353c10548fb8d6e1ad404e48d99d160bbc7b848d19e8a1c3c7a1489581060214582488181be1f0c3df8d230d622ffc33e8d24888f184c30787c30f7e111c352487b8c2618242fb88190c62122a43ccc411a021acc67d48618c6a0942416caff12f520663e187bd070e0dd437086db0c66093a40ac19501860b1408647238e461852400c0dd064e05823f8c7bb04ce18fc37b47ef8d76101441788d08fdb17243d847cf8b9e14623a6cc2f18e6318239ac32b0f2d1bd6258859b0c191ab63dd86f48d27067c07a818e82c306740b04667862e1e32282c5d706aa1ec207bc0f705a2127a281c5390b9a12ac30645018bde519c0bc44fb832a0c4c02c814e89ef17bca2e8108893f14f408b43e78f861f0431683e5291d0f7e5f28396857b0b1c0f2410f8fe221ac44040d191be014e45e87ee809b09a425380aa808b014c016804d0c72043c06887bf0f7a1f046b9809d0f861ecc1c485ff06fa00049c4816115ba06540228d1f0cce128c2988047008628a44cf82c904d21d4c47588ed0fd62364057946500b219e44b98c20808b1efc3de837d01a217fc1c4800102c22b740ca8005005a013431c87c11ae602743d9838700920114514899f059214d413484a70ea623ac47687eb11b202bca3280590cf208bc610409f80160a52029c0530c12181404f83fb028f0e8432a409f87060344087837d013e002ca4a40538f7e1f041c1804d021e1f0c1c386670cbe18bc39681b503f5013606887bf0f7a1f046b9809d071218142ff838306fa01340b08053023628a40a38d1f0c7636ac01d8065133d051e1c480d106fa17fc026943902c1014e1be80d10bfe0e24026800102c101363de87bf0a02321c06887c11ae602741c486090c0a0e1c1c1804d00a6046c1ff8a291a3e18ec24f8daa80a71ef43df87c11ae60274029863b0c7a347c0258bd280a700043df87bd0f8235cc0298535059200b456e81950f661d4c47888bd1002042c07288eb11da22dc068804d1e0e391430486050bee027c6f383f91e46051c68f83cf0bde140c28f8d6680a700b402687bf0f7a2b740ca80d10f8235cc04e87b30712182430283831452045c1ef83f9009e014c04f899f17a6015c13484a70c7a0b1c05782bd0fde145445e8d6711e232321efc7bd0f7e140464387c11ae602743d98d1f094618ec29883df17a6099c163875311d623b446c86f70cf225cc55a93cd1a750f7e3de87bf008e28a215ec7bf0f7a18142ff84f10d263572026c7bd0f7e14046438add032a03443e08d73013a1ecc1c4860507060e3437183e71a3e128c31d85311c8a3d2427b802d0d5a0f7c1ac8363057a0b1c164887910fe21ec65e8bd31452242445e88ed009a045c40c88f10fd6267c07280f701e61d2c0578d6716be04f427d817489ef02743df87bd0f8235cc31d83890c0a0e1c1c1811b1b5628a424fc03f17a606d410243e78f7a1efc56e86090c0a0f9c1fe800d013d0f9e3df87bd0f8235cc1f382c705922f4c0298a2887cf0f9c01686e301a21efc3de87c11ae602743d986050bee1d345148535093e18f45e98051133e09a425384f70e9e14646b385051a760e6c6ae80c31c821cd471d4505832a165402d80af0fe21fb443588dd117e1ffc2f78505021513de04e84a704d21efc3de87c11ae614d40ca88eb11e223b445e87eb100202bc086805b018634ec1cd8d5c893f1efc3de87c11ae61d34514853507ce00b4371819501a202743d986050bee39147a48753018623ac4788d5d11da22f41cd88b7100234ec085849f0b2a039427b851b1acd1d361f3802d0dc6065408787bf0f7a1f046b9809d0f66013c029899f17a609a4253863d1e923c8c39a874d11d61cac476839b0fd634ec02d80ae8e6b1efc3de86050bee13fc28c8d668d5b128c31d85311059140608787c10f7e38da087c6270c321ab431280d10f7e1ef41c485ff06fa14043e78161184234ec087805f15b91ab63df87bd0f8235cc04e8387070650e4a3e80011a3e28a41028c808d27391478384d31e91034606887350d5a183c30880090d251ab600186ad0f7e1ef43048605102a0ff468f8011106d205635687bf0f82512c5c547358012140439a46ad8012027a212c2131d4d03862cb8d2f12f21e3a04fc7c10f7e27ec04f80d10f9e1894a25409f93f6027c3e187bf0f7a18242ff8389070e0df40b080e1102a037c354810f084a02e405e817b0f7a109400380410d5a20c628a80fc902b20543e7410f8f861efc08780de902b1f043df838306fa0e9c0098527852a1cba070c52701c11ab655a8f4b1c8e1ef430285ff09e23c2c2698ac500be3042293c9fb0a4e1b8c3e780df156a1efc3e186ad0f9f18242ff844d08aa19bca3546e38c4a4eb2356c6a927f5149e1c483830c0a045c1be85ff02c227ec04e87c10f7a17dc28e85270f9e205433e86ad15b61b8c56648158f821ef460f8c150dc71cfc37146ad8c0a17dc28e89fb06fa17fc1c481610706045c29387cf032e027c08e87c30f821efc3de87b30d5a26746b280c301da356c73384f10d5251ac1cd87d58c260f223e7c7bf0f7a514c3718d668d5b)) (q (ReplayFast.packedGroup 6 0xab40358631193613d41df873e80d70dd41c182ad0c720e1c0348079049e0a6430985f70c6e21ec65a88eb0fa222746308579082e04e409b8adb0d2601ac60884f5170e13e402a8baf0e7a3b0c6c983d7177d1f4603480790c7218dc43d88eb196a0dd41c182ad070e093c3e087d115b613d45c38887175e1cf4619863f198d2efe3e087bf1a361d846894baf846a3b6205dc3890c120e1c05d800101712e6e31a862f15b50a6e3e1829b1736190431e8cfa97371f0c3e08d490c7e33f25bbc2990c1218145bb4b6f855a2dba5bbc6e307f12dce2bc841896df309c3e087bd18ae1cf462948eb8532184c40cc7bf0f7a15dc3bd44f98f861f043df8b87037e0a7c39e8bcf17922e6c3b08ef8853301a403c838706ea0a64318863504aa13e42798c9b10321cfc0108ed490330a6431a939a8e9b0bac61d44f9853218d41c3862d0706069c03482990c6a18c464d807906ea0e1c12a862d0e9a0efc27c474d80d201e431a8375070e18c412a862d07062dcc223c4471eb913e627a9462888f0ab439f429980d201e430285f7070e0dd414c862f0c661464129874d191213e411d844708c23cb439f81cb15b613d2223c069053218cc3a684f9047618bc644838706ea01e412985f70c121244309860f0f861f043df860506fa31446298c1f0dd218f41fc83fd1b422dbc0f586a7088e08923a6c387053218cc1ba806900f2094c30285f70a321824248874d1032072c51388fb08c21cfc79648198bee184c304806900f20a6431984910c0a14641c3837504a61d3462387bf082a18bc3a8860f0f8231cc421474d8c6618bc3e187c10f7a35046a38d430e9a3db47ac873d0c7a327c0e58baa8ea33c8c2308f5889f32efc7b644f58f822dda14dc7c30f822eba14cc06900f21f043de87b30c1218142fb838707060dd428c82ad103218dc24882550c72326c39f8f2d1daa3bd47a88f6d08c2313c6138c5718a613d427c829905362f1c3a8875d11d61e7c476890c90330dd41c182ad0c0a17dc28c806900f2184c3df87bd070e093c43d8819196a1df46468bf3182e08d439f8ad505d63bd2646c06900f20e1c1ba824f0c560e0c15686050bee14646468c9304c62b6c4214cb58c261efc3de837d06ea0be417b8ca18afa1dea5f9cf3117e63dd260bcc171da93236034873f00463cb2644cf231eba13fc7a44bc58f822f12634cec308c23b4a623cc8d19123ca25bbcc69188e2ddc31d8b6c978f1c547ba4bc5978a2e6e5e3863b1735326e11a9480982f3b0c27f8ec890871f044218c16992708d4766406b871218241c3806b0171323622f84611e352fce27f8f52977f3ca427f8f4c90871f045df884317e5322622e8f3e990f32247b64c17977e342c31e8b9897a30dd41c182ad0c5a18c41df8515180e2f445c38c1690f31f0c3de88788d4318242ff86a0990b19ec06f4c75a8fa0e24304838719092f163e187c11a2235a43208bc498d31f0c3e08c8c97a33b647b08b871df20a74739474d8f861ef43a68c4e977f1f0c5e8406980d218d4319862f0f7a184c3df8b950ef61df43e187c10c1218142fb837d06ea0bdc2be812f0af6122428c8c9315b6321c04c8d8703922efc6349463170e034c3a2873d1abe1ac46a14c699e5a009c73740698f7a184c3df8b950ef61df464d8c7500d218b41c3837504a20e0c1be82ad05ee04bc04c8263077a0f0462f8c07170e4dfc39f8f5c80d3184c3de87bf0efa1dec63a8cb5070e0dd412887c30c1217dc1c1837d055a0bdc2be8489182a301c0348ca118d2309c9da8f42996b3b4ca1a8a2698eb18c431587bd0c261efc3bd877d0c0a17dc1c1837d06ea0ab417b812f0af62b6c131851928c62e1c0818c0798ea395460382a11d7530460698c109937184c5ca8e07286a324e70c87191c1530ce06987c30f822d7c3b1888719ca19046624b5f8f861f043df8b5e97a32ef44218d0881a71f043de809d01a62f4431f8d1c977f1f047948f591eda3d345c384ff18661cf45df88431a153246278872a96e71f0c3e08b72988f18f431f8c46991b31ac5ba8641188931862bc84ce982f305c7ae4c5f82f6040a619c7c10f7a02746b2863d1785306e7b686050bee147c60d4b7398c22dcc31e8c5e984b23ec3e187bd19ae1acc66c4ad586ea0e0c15686130c1e1f0c3df87bd187e30f461c8c250ec230dc20586a5186619ec56a4c898e263bc261dc7c30f821ef461a8c3f187630e4612873d0d623db2643c3890c120e1c07e809328fa321602080bc970f1f0c3e08b87196a324431e8c9299031c447a94c75980e0a7c1518e58956b2ad47b04b878f861f045c28b870c762dfa639d44507f131a630486050bee0e0c1ba8489182a147c159873e989b30e43b18c6c98831d8c3b093c8985f3bb41758c34975f2eb45d7863b172d2f463e087bd01a62f42610c5070542327a39fc7c10f7a1cfa60fc7c30f82314c628863b1881306e7948e6b1de2141c17582a11911305e7ac8e651dda1e649d8474d9a8e1acc6a0473f8e9a1cfc39e873b18551cfe3de87c10e9a01a439f8c64982b05ec04c4889911222bc4208a790419233647b88cc98230e0c1ba82ad014601a25f9c63b177d2f5e7a886e31e252e5655a8b8b9eea1c4c77c4b5f9ada2f2c3208d1695b7182430283f9000e0ff256acecf1eca0a7c7774ab58e1e1c5c77a4aa18ede) (q (ReplayFast.packedGroup 6 0x8aa723c18b01313916190826b0715378e31883c69bc3378c6f0838a9c8312cca084e3b8a3203f271bc423083e425270cc423083e422a705c2770e11372e3178dca9bf750143a94dd3895a0f1a6e5c1ed03a136ee9fe87a09b4f20f42034da1842a0182680cd011115234e3e688d29b3b18b41f28bc89b0f3f4c1748fec9adf1454a1783c9095635ba6b9c39909a213326b7c3c9099e0fb46a14d6b899a132c2858d429ad311c467e4d658696094a6b1c7810efa0d3c3f64d5f838e2f1a15ac47107d20f1a158c2b506de0ac26adc3e907da350c26784cd0a22138430648ed879a23b26a6c4b70a7e0fe26a1c5650ade18326a0c4e3099534ee31781f5054e074a69cc4b30e1134d625687089a5f19c49f14d2d8dd2191a68fc1f103a1347600b90dc9a3304cc0ce81570c19344e1ca80611a231f9443a4d018f9a082267ec3e1078d33b631683e5078d33960ec81a899c708ec1044cd988a20eb265ac62d1969335e00e8fbe997b152c2044cb587ca0f22650c7f30411327e30d8614992722142024c8d842606b2644c841041131ce0bd809098df07540e8817d18d30b3c1574c5385e60bd41c54c4f8b560cac0b048e991d230ee439878a848b18cc1228c3383ce0742617c213182d307e2568c1e91db23b41e34c1f84f6504260dc1d70351305e0ef81a89823097ca484bf38fc621025e8c24d03a12f1e0ea81d30462075c5e34bc988ae0f1a5e3c7c904112efe43888b30d112ebe104899d83ae08c40e8496b8ce218c49e949099176244247bc21508461a22476c45708092396211840491bb18fc34348cf8de6231e46d88ac91831adc4b540e1832a038245fc7b728b122f63dc94768a0b1ef428248b9832a267245bd41f281d22d60349408915f06549ed48158a5e2052429c62710a5199e3db866690ff1eeca39486b832a34ba3a9c7b90ea51d2e3dc874a829b06540a6414b832a052a0a4c1950291053e0ca814e8f3f1ed43cf47a18f6a1e82054c19901511d3e3dc874e8f131edc3c440af833202ba055c19901551bde3dd86f6821b065c0864109832e0422085c19702151e2e3db878a8f1f1edc3c747878f6e1e1a3c6c7b70f191bce3dd86f2902f21ac40b485d917a21fa40fc8bd103d202e42e880a8fcb21743f24801915e2002404c8af10111fde45787f68fc722bc3f1489791ba225a447c8dd111d211e46e8846913f23b444f485791da215a015c909005522a648488a8900f233c40347f5919e1fd2459c8e5118d1f7e47287de916323dc46045ef917e17ba456c8b90bdd22ae45b85ee90cf22d42f74865916617ba2e1c8b10b85216645585c2900322b42e1436b90ce0daa3ecc86506d50b2e42c82ca80571f6401547f18f8601a43de86da82eb064c0ba4177832605da0b8c19302e102b60cc80ac82f3064c0bc41c98cea0722251c4a30fe101be03788008fdb1ef43f647358f7e1cd224fc19f093d2e6e18d941c809b06640264b778f7651925b7c06929152b5629f941a931f12c4a0a48eb91f631ba05ec1a1017905760ce815c8173068405c415b833a056a0acc19d02b1057e0ce815e831f066c0c7418b8336062a385c7c30e151c263e187088e0f1f0c38347058f861c1208dc19f023504560cf8114822f067c08b47b18f7a1ec23adc7c10eb506260cd8188831b066c0c647af8f7a1eba3d6c7bd0f591eae3de87aa8f2f1efc3cb40f7833e03da443c3272801218e0f1836b10c620ce476883290f71b9c22b86de90d30dac2f7940710d1217e42f836a90f30dac4358868909705ec04947d18c6212141e5475182f604e23a6c4930e9a4c1438c936a8e9b1c5438b92ee89271c44389870f25e1123624985f509191cfe3898ee08ca3334c03487c30f82198465d865089f3242442544479c52141c6fd43898086024214cc7bf0f7a1df20e4c7bf0f7a32820d8c6190c2901ae3888f1e80d30e1c1c1806b00d218b431a81a680d301ac14c806900f2184c30787c30f7e18242ff85f7088e18bc31981c909220e245b98b9b188e13e40f581b10026002c3538837089a21e4677898f1e7d13e69d4829887130df41ba873f05f217dc304806900f2111c319849100d6072c0e483890c0a0e1c1c19425113a30ec6128f71183603ec023811b001e500a223c73f09f218e4131806b80d201e430485f7070e0df41ba806b0c5e18cc31a849104a61cfc17c8447173613d43a88c2f1ec1111e03586330c5e01a4223806b0c6a17dc304806900f218cc24882990c261d345b98b9b188e0a6a3a6c37d06ea1cfc17c806b0c6a17dc304806900f218cc248889d184a321a223c23b1eb101ae14c806900f20e1c1c18375049e01ac39f84f90c6218b45e88c9b088d1cfe14c86130f7e1ef41be83750efa1dec2bd82f689f301a439f8c9b0bee182403c8491070e0dd412782990c261efc3de838306fa0be427c8b73188e315c62a8c350ec62dbc7ba44f986fa0dd417c80690e7e326c2fb860900f212441c3824f113a13e461a473f8c563b34349c0291e4513e6034802118d101ae1c3837500d201e412782990c260e0c1be806b09f2326c27a8693077a3b541568ef5286a0be43a68f748d270e1c1ba806900f2093c03584f9193613d431c8b7689f30e1c1ba806900f2093c3e187bd0dc221ec76a8ef5196a23ac11a8f7505d62b52035c38706ea01a403c824f0706) (ReplayFast.packedGroup 6 0x1f0c3df86090c0a17dc3218489144e1ba40358d4b19f61a041fc839b1a4501ae9da845b00d5190e32184570fe219c43a6464380d21f0c3de874d0ce2500c11886dc84c74e5c06c863900d2182430285f704c60fe41fe838d0dc6185458b8c810ce2122451386e9013a1bb4104883b116223343218b330e6e4ed2376d3b100d20e1c1be82311fa6089c115937f273e381a131c2630f8203643df872d0e7e1d04796426381b21f043df872d0e7e1d049cb87c30c1217dc37686ef1a2e1d7c13186af08b6122467d46ef81b21f043df872d0e7e4ec41c3837d0dd218f43778bfb280e2e7a377c7410ebe098e034861504c63dd2376d3b10f861f043df838706fa34545fc8d1b0dda1bbc115875f0cf6015c679807500da2ab44c28597062e1e2c48087d3004602aa3a0d3b10f861f043df86090c0a17fc2fb87410e6e342c68a8d1b0a3219ec371844b19e51cfe9d887bd070e0df4069940717f9036603487c30f7a18242fb80d916ea1cfc33886dd0db608c422b848b28e2500c7718ec7286a1c64799473f81b2035430485f70912321c9cb893d276a116c39f493da7621f0c3e08d490dd213d206ccceb17160364421c843277a3b9a421c7111de91d0e03493dc81b303647a184bf108a03541e693b100d21f0c3e086090bfe2f5c49e86e3083e277c22580df1a62185435982638ce23db206cc7131dc621141e6893d0e860f340348845127a18e41e4826301b207523a1c06907060dd406987430e822e1c421851503a20aca5e2cc9b1c49277e3e187c10f7e31c4635867b0cfa4ff422b8d00927b01a43e087bf0f7a08c41e483c70c2a115c338893d041a0b849cc877e927b20ec42088cd105e101420f8b330dc63c3a422d3b109eb3d943898eee81b30e0c1ba8515055d035627a80d9127a18ec422864119d60f345c5854b0f7e1ef43bf863906fa0dd417b87c3070e0e0c1ba82ad13be301c06a8b8493bf01a430485f7070e0dd41e389df091e094463a4b7599d62e2a5b4c7370f3d13d649e83cd00d20f1c675863b01b218e41c3838303fa19043e1837d2762089c5b4849d127a0f341ba89df04a22dd427a82132881277e03487c30f7a0e1c1ba84850ce2093c36e449da7620e1c1c1837d06ea3da41098eb481b324f431d809d108a16cc298864119d60f3431c93b100d21f0c3d9838707060df41e380d9093a08141138bcf03a22da42c58315292e25640cc84a512c330ec433449d927a0f3403483c70c1217dc24e8bc519d62e2c06c89611b4a0f640098f0092c31efc422854b0f7a1dfc170849d127a0f3403483c7090a08c422b863b2762083441d8841119a20bc35d84051ec6107c0098f0e893b01a40e881b52711036606c863b00d20014422849d03a20df41c393b1044e02742d985310f861efc3d985ff0002000c021816101ee258460c8bd913be29940cc84a504ba162c19f82c9062e21a224ec63b0c8200141be83872762089c06c809d108a16cc2988ceb0f861efc3d986090bfe000422880f718322da44ef8c010b16071c0cb849d11762f8c488833b0e7a1e7a5e2d417091d036603480d9008e074a07bd443042608546e740d9879a24f403483c90f821efc39680f70f821efc06c872a927b18ec04e87371279211631d809d0e6e211449ecdb71e59211631d809d0e6e3d0c31d8641013a1cdca048ceb079a1f043df8f75108a1cb49fe84570812222c3e687bf0f7a24f43bf8bc505c2082c10981b51d6524f603483c9098a24f277ac7191de950269d88f649e8b3d1420f8f1699d733ac04e875f0f7e1f0c675875d06fa0dd453c82f919cd4e6e3af809c99d74e6c31d875d0f821ef41be837514f21d7c17c8ceaa73718ec5e79409281619fc30485ff27621efc3e0939aa8174ec4a18539b9a6e4e6c22554098f7e1f0460e93b1070e0df43969407835e089a378c38707061bc2a01c7bf0f7a500a9dbd3b70809500e3bd877d0a96500617093c8979f0f343e087bf16be18fc31d8bcea7fb01a41e353fb872a21b441c53f38cd61852680cd0108093d6648786f285333d641e98f2883930df41ba829903920bda3e5c7cb07294f6e03487c30f7a11e436d53d5855e074a9dcc66d27594ec65ca866d00d24eb630f8614a7531f241054c4d8f861efc62653a190e6219a63ac17b01f631d4048538da71a2102640cf750dc632029cdc38d162f1c3c38a8bd693df27bc0758b16986b30d43e187bd187e1ac461c50dda1ba3d829c9c45f08b6384a703c23b046e381a512c7c30f7a2892487c8db121d4dfe0f581d0a5e319b49f150dd8f323d7278dc66d27a52f6e79b8f1b07a63c023b5c7650ed60112512cfd3144a2f6a7e9c8fb0f861ef460486b318193d4e337843f082936ae31186149b2701a40e884f50002364a27ace991d4e3abc11b84f49b273d4c6d581db1b253d4e0ec81df1d993d461c38383000208127a6c66f08293d2e481878e9e930b4c3ad4f1f833222b445587d30ffa02b41b1810c9df316642c24ee19dc2023c20a4ef1864e08aa776c2710e113b861a8818c9c1f3834707860c9db315ec2664ed58132024c137c26f01793b4e1ff85f50a393b2622d84049d870d2c1574e639cca398c1c54ebb8fca222a743c78b1d0b21cca064e838a9604ec09b4e7b883e0e6420384d10a961332737c0850159396631586149cab15ec2674e4f84e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac4642429b808e4e5a103c8450c4e4ec40238c870c221f0c3df87bd0c1218141c3837d044e10943bd877d0a960b8414d88fb0852084c1038841105e10e422d8407083e189477e44299d46116c74f429b8c4e0df41c393b1044e011c30485f70912211464387c30f7e17fc14d8c0b1a961ba433f8d250896186c1d4429b8c4e0df41c393b1044e011c30485f70912211464385ff08521a04440844b073a186c14d83a88853189c1be83872762089c02386090bee12244228c870f8617fc604867b08511096023842511a110e6312861907f251bc5ed86e917ed1096313837d070e4ec41138845190e1f0c3df842508b650fc74f8213087201143588c188873011c4228c870c321bb4a3744258c4e0df41c393b1044e011c30485f70912211464385ff084a3f4c47586810853521444044258c4e0df41c393b1044e011c30485f7091221143e187bf084a12746058c090cf63402212c76b14f24f221d4d3b1084a3d521d2cf6504263aca0b9c8b30d0d02ee04e867b0089011e42193b1008e184440c9432808f05cc02386050bee0e9405d83a9008e10a437486191cca009c79144298852184440c837506fa0bf405d86af02e61efc3de838708f6094c223823b187e30f43af8b8a87530ea40b9861110320df41ba87b305fa154c20584390f6610a6308842888734ec43e187bf070e0df46738ccf0d0210e45f745538aa6184440c837506fa1ecc17e809d01761abc0b987c3070e11ec12984470476313461c882118cd154e26780470c0a17dc28f43a981761abc0b980470c224ec43e186090c0a17dc1c3838306ea1cfc3a08553113a063c0c5808f08f615e437784cd07521a84000800b07f6186410288371b262e7244ec173008e184440c86050bee0e943e187bf16b60df41ba82fd1d2a1d8c59545538e7e02ec35787b30c32154a3d9c173008e18142fb83a58af20e9467484ce8e831cfc05d86af02e6011c9d887bd0c1218142fb8375013a011433d867d01be102c3a0818f08f613341d486a100e600041fd8619106e2ff23a0c09d008a19ec06f867d27621ef41c3837d15f2089c11580750c3a04cc2a9473f808e184440c87bd0bee0df41ba811d03160bf439f889d16611cfe3088819008e1cfc1ba837d023a0bf42fb818b0f7e1d04177875f165d1d0679880271ce51cfe308881906ea0df408e82fd008e17dc0c580bb0d5e05cc3e1838708f6094c223823b15fa2c1c17793b11ed21ba430c8f60874b18441d286ee8ddb1ba49cd4447a76238847168e290f32027437486191c3902ee22381730c221bb43778819017611fca1640bba76217fc1c3837d0012002c05d815d044e01da223c6110dda1bbc023881906fa0dd422382fd113a0e1c1be860900f202e42ff815f003e0e1c1be93b10456399c6e3821513f5111e30886ed0dde05cc0238819276218142fb838706fa0dd417e822b285a11fc23c8dff1c2638847168dbf0a3e0bbc223821517d51bbe2bc84168ddb05cc02386050bee102c37684cf19d20e9630485ff276205cc20584cd074a115402385f706ea063c03881328ddb1bb402385f702e6102c302851f099d1bb602385f706ea062c0b9840b0c2220641be93db08f639ac7458e2502ca0bec7b887bf0f7a23645948b2f0a4f1d8459844398c4e089a0b9c61110320df41ba8b7305f618940b9861116e610a640c889c82e7011c2fb83750c222dcc0c587f1276218242ff838702e610e41298093082a019c22a41738c221fc440c942c808f184440c806906fa0dd40238b73285e0bf43128173113a10a221ccc25186910a630893b10c1217fc1c1837d082a4f3422a947d001600240388057052a1864304860507f61f0c3df87b3106e3314664842918f105ce31286111032011c5b98069285e05cc20a86090c0a4ec49e683fb06ea0df417e889d00e62f9c30c883682e718943088047276218242ff84550829028e21c8414808f011c28a837d06ea184440c82f927621f0c3df87b30706028c0b984c5082e1a849e68ad500e601c402b947d0016002409b8295113a186441b8cc5199231e45f38429952227dc33e8315018203820b9c0a30c2220642668579081618640b943ab8cfe19f466841738f821efc1c1837d26f605cc41b80050006149a0b9c89d06fa0dd417c93b10f861f043df87bd198a33246658cc7197e19ec39b8f6481470df41ba861110320be49d887c30c120e1c314861b075600341d186f11722001c26680bd01ee15e444e8be717de2574a2d8b60808f132c1d584cf00d215e430486050bee0dd430c804708f60f240c683ff009203f2023c4cb09ca189c3948619099e102c2bc861110324ec43e1838707060df41ba8adb05fa089c44e804703fa0ab407f947d01ee2f7c5f78be716c218fc051404786fa0e1c9d8822715b617fc0ae87c30c1217dc1ba8047116a063405d8172808f0df41c393b1044e17fc0ae86110f8617dc0238ee1011a05ce0818077038e03dc5b08a5d17de2f9c31f8172808f0df41c393b1044e01a43e0838303a208147a88043005a011c07b842917ba29745f589d917e22f9c0ca80c10a4a1cec45e44f584763402035d3b100d613d2131c41f0c8501ae06c863927621f0c3df86090c0a17fc131806b0dc6112c1fc86430cfe1a0468b46438f861efc678867d19e901ae06c939704c61f043df872b0c72) (ReplayFast.packedGroup 6 0x11403582c71d990ea69d88f55272e107c2118f07001a379a163c04500d618242fb8489091651c43388ab48533011403582c71d9a0ea4214849d05311a8633887f085334ec4022806b1eaa4e5c3e186090c0a17fc1c3837d08960fe4783841f01be2ffc6808d2319de08ac11886b3053220dc9cf8b6e893b10a41d493b1008a01ac7aa87c30f7e18242ff838706fa004c1138c0b181219ec5ff800d08a110a6022806b1e464e5c3e187bd28de1174370824d1c3910761188d0087534ec4022806b1eaa0ea410a800b1bcd098e304860507fa4ec4022806b1eaa4e5c2ff844b1e0e20dc13142c7a72e011403487c30f82182430286610cbe0b1c04ec09d074b07e400983fa813b4ec476780450f8601a43e0865f079a19840eb838707063a640fd821307ee027475f42c7808a1f0c03487c10cc21ef4669841d0dc21fc43388231049a071c163849d0e1e0e92163c37d070e4ec4113939708524ec43e187bf0f7a34046048c0d181619ec1634429a72e01a45e38e9f08ba380a20ec37d070e4ec46698227008a1f0c03487c10cc24e5c20e8a690d4210a41098d5f14491a860228cbb1e5200746d9441d808a1f0c03487c119a64e5c1be83872762089c33081d70f7e10747b18eaf0426302460581a90cf60e7220ed397008a32ec9d8841d1b5e0074792441d808a19441c68cd30f821f0c034866103ae107441386eb0d423a7a375ccd3008a32ec3e180690f8219840eb801d1b1e1a8610981a8883b0df41c393b1044e1efc3de9387107a10142048423083a152c35082e115421dfc24e8fd304111a86106820b04b223ac10988908cd32b845c180eb139919065758bab0106255a2a9cd010cf631421d2d3b107490f6e7038bc485374f2c1cb40d3808a1d0a023cce1023e2b4a022c29b0c221ef403487c3008a1b6c22b86dd0462500c31380471a021014444849c808f18443de80690f86011436d84570dba08c4a01804701a618942a940d386fa0e1c9d88627044e0f6c30887c30f7a01a402286dd04621b6c22b87c10f7e189430c80d3083e02ec7838e9b1882084ca1c8c19183a18ec5fd40d38c3218943de861100d21f0c02286db08ae1b7411883db27621efc1c383831e163d5475580012872034c6d782051882077c1ec8b9e81a70e1c1c18001287208140694553a7623d147b4408d811a34c2298cd290cfa349a1edc6110f7a01a43e180450db6115c36e823128060f6c312820687b74ec431380470c1217fc22885530a620f6a2a9d3b106fa0e1c11787bf01ee3012298c047276218242ff84510ebe037a212c8c311050f6e30887c30f7a01a402286dd04621b6c22b93b11ed237d410a8d00840f0e1c1c1837d06ea081c2118dd9083e081e9d88f0b084237aa0d2c213013b107c63b4045808a02740d98206813b189c02393b10c1217fca4293b1008e027479d8f3f008a0e1c1c186191e6e08143748001034a377c9d880471e76109c3128f00813b186404e439d880a20bc41542c798823da204ec047008a4ec403487c30c1217fc1c383830c4a189c225820503fa081c04e8f631d563c2c00080f71bd62f1c210937d01be2f543598c00813b189c31282c71d5e027478742c7873a1ba4163439d8c4e1894753809d1e0d0b1e02283870706189c30480470bfe4ec4312844b040e08141be8375034a107c21180011bb102763138609008e17fc9d886250896107c3e087bf013a1cbc1438c8701be01140eb86110f7a06ac4158827105e22cc16386e90d62100c2a5876b0ef63d82163c1a5041e1a1a04ec0450c4e075c268809d1d5e084c5f2938a813b1894313820709a2107c30480470bfe4ec4225809d0349081e1c393b10cd106960228387070608149d887c31802000407b409d8c12011c2ff93b10c4a112c20f80df0d62324c9c5408d8f821efc69b867d1805011642281a5008a321c374829b083e18643128f06808b321c04e8045034a21143748425040e1f043df808d058e349469b83bb1a561cec30c8f5c858f011c9d886090bfe0e74225408d813a011c9d887c10f7e18242ff808d290a34da046c09d008e4ec43df86090bfe0234a428cf4811b321c42281a50dd2027402286b30dd6109410383af008e14c4046885d11e2189402393b10f7e18242ff844b174a0b1c3a9408da7621efc30485ff0bee0f6c1ee838d089634946258ba5091e023401e898c834b182402387bf0f8602742128d4b0f8235b40228845276217fc3128619089634cc5d0873b1ac2154c9bd841f16be3c1a04ec845190e186404e86e9141d027630c81a50f7a1efc308877b0a960a6c30480470bfe4ec4312844b084a211404e841f17421c4c76e409d813a1f0c3e08d311746100c441886d0e6e3d743208f12834b027430c8609008e17fc9d88625089621143138c870f861f0486e875f1e2e3d1475b8d3117460694320c6410729154e02393948a5b108c60044258c4a1092223cdcf03be3602212cc87008e4ec43e187bf0c1217fc225844701be10943588d32888f186414d8457040e21141c3838306fa0dd420f84231bb250e49fe4425990e211430480470bfe4ec42258425013a189c3e187c11a62111c39b8eb2888f182402385ff2762112c3e1838706fa089c1098c00834b0b1c43888b30d0e1d7c39b8315034a31fc3948d270b1e14b43c594550e9d10e6a0288aa884b)) (q (ReplayFast.packedGroup 6 0x371452780fb03f6071c0488b7514d92826003800d1afe0dcc1c2838106f6004c6e68b6f03ae07645048dd096df001c0068d7f0022370400983810342066c1bd8385033e2dbc08380c11b8a03ec14a896f16162df40fd81c70122308c5bac0811b792dbe006801100262e1a504c00d06e60e141c0837b0026373400885f90c16067c5b781df1bca18bc30d866303a22dd46f886150d7e37b438487b10cda28243cc8df2970f37041b9838507020dec6e6819f052a375414489e696eb37041c081a106f6030401c829512dd2dbe6e0838106f6067c4e880c1052a2df25b3c3d907a6367a5b2c2d103a50b5616a82cd03a500d63fb93cb019a00d41cb4b6384920bda5b0c3f1078d08b676282a31cc108a6114837904592d7e30b8e58966310846894b1784d2129c3564b07859214d40858af9a90e02b257bc081067a05e2579c2cf04da071c1014adb85921d3a0c3c187068e063428985cb099d2ad629f853707912ab62f885fd091d087e10f821b01a92a8623d84148dc30f2c36f86e10ce2194245ec8bd1ba61c2a386c70d1ba650423a1c2710e8622f43a04a798c662f42534c62f0cc528ce339847f0829289e15481d48e0b12b43824a2587fe0f224c6c98d141f283c22f8461259d283e971845d25ad27ee1aa85d70319277e2ce879693b306d40e846dd8c661b724d2c7970e652636887910508b6441a4afc62f03da0b4c0e9495d8b921ddc3d646e58db61b941389410927b0f1c1e588218b8a208247ec6e90d0d23ee210839491d7108446ccc93073123462d481609017202c44548bd896e1c2a45ac633049a075244ed2d307aa4b12448c1ed0c5e074a229c4a9091d113e22985fd089d22361ea839491130b6407d488183e6073a429c63503a9211632e8204908715dc267483783ee0742410c539028d20662cd844c8fe310d41f180d88f8b07b43e1c62f0cc91f0673b813d1c651efe0eb87bd879a01523d9c2f902611dae3038601000e000c27845d58e8612b43858489091a09f42ea80908e8712b436582710e151d0631a83c68e7f184c30786ab0d4e12cc385472f896e1c1237ac5370de3173406c46dd8dba1b9460f81d08dc7107c20246a1868e172c097818a8d2714ec3ad46818a6e223233fc6710c5606c22f4c5e10bce17a43b183351d0d0ade19782b72819194e2cb887327b21e34177814c8ca3173c1a787ac8c9710dc7a646438a920b7408d460d84fa02f2304c5390a8e03fa08bc549022d17fe2ff86050c2a192c362870a8c0b1a3435f87088bff1a5432994108aa7504438487970c9619c40d84531800600040b0450391fa0422223c2151b422fcc104441d8c3a06ea1f3c3250c2a19c43cb43a18aee105a1c5c62b0df21b7a1c3c59f0b4a13321c1c59b0b4213321bec66d27d901160228e4486eb01146ad4301808a35ba17fc0451a31098e0228d6a840f01146a141c9808a314a0a3c0450de903de022850281bf0114a1140d9808a183206ac0450715034e17f836d060102ee9e281a8808b01145ca8675039102760238b56811b048454f406b99ee0e5a034c47b083101165ca80450016002406f404581b201140da8146808b0e1c30480d9000a02f43028383001e046c42280bb00d602741be93b104564e5c0698207011a098c02280690f861f0433083ff0ca20f24321851501aa399206cc0bb013a01149d340d381761b8c04e40bba76218242ff865508a1027602287c10f7e18142ff809d001a0024648409da7620e1c1be822b013a21140698215017502363e187c1011902ee3e08c03108a02ec9cb80690f861ef434987371eda1a8433886dd08ae1072069c09d108a02ec9cb87c301b21a4c0698dee81b30dd41c3838306fa37849d887c30f7e18142ff80f70026003c6ec8dc309e2134c298409d908a01ac9cb804527621f0c3df8423040e0f9c0038b910026154c04e8de7088e03641d086810cfe2f2a1d0cb6307422d9a349c69318011bbe00582268ddb0d043d046eb801608aa349c6b10d66340232ac00d089519463e189db12be30045d38b648bef17041a0886884c7210c1ba838301ca0abc4229397008a4ec43e187bf0c1217fc2fb8c070dc64e9c225800b10a6098a2fbc37507060394157806903a601143e087bf0e5a06d49d3455387ce1bc224eca3f01d226ba214ca3301d626921edcab3167a047c66643ab8af604ca1d4c3ab199d0e965f48a5f023e2bd214cca2d15ee048c57940df87060df414a8146817702ec06f4263840e325c64c867d17c1051e0229388813b134432a406b808a01ac13181470139098e1318ab4813b02740de838700d21f0c022806b0f820e0c34986610cbe012c0fd4263813a0114035939700d21f0c3de826305321a8433886dd286a08c422b81bd008a4ec403487c30f820e1c1c194630cc2197c01481fb1e4a3a7c1fb82131dfa0b1e20f8d0085330a6404e87c5037a18242fb838706ea12241288c151cbd0a6604e93970c1217dc24586a1053206f41c38375049e4ec43e187bf07b600a46288c551e4a19f42a94299a72e4e4c6238e2484c7051c022806b07524ec430485ff070e0df456d800b000a004c228822b106e098c5fa4147808a01a43e187c10c12181433083a50cbd027602287c300d21f0414c865f013a051c328409d808a1f0c03487c10532197c3308609272e181404e42998532) (q (ReplayFast.packedGroup 6 0x9a4a134b938336067452085c10c160e1438486af0f4237ec48643f78f0a270c3038381179e1dfc1fb875a90fb1c8456043f794523d9c0ce81a1126e066c5ea8acf0cf619f41ed8a6303f236e401d80391552197452b41f98c1618040fc83f7172507e60d0837b070a067c02a81f910f92f560ce81a1126e067c5ca865714ae2f4602a80391b712f3e3c285f906e61ec43d686710f0128a62fc83730eba1eb4514474f83221d3a5e2c1a10336250c1348b2a953b066c0ce8b2d02422a72046c19b033a02325d3c19b033a067c4d3812113751d3e45d88f10e9d2e96026813d02112e8e568811f16a92e8608f859716ad270e0cd819d033e270c08f89b0972b182c1c28659282128a60cd819d1452155a5c8c0ad0fa61f62514c60106f61d743cb8b8b0ec228a25c5c19b033a1dbc3b1809c8ec3066c0ce8761011b02345974b8786a61b543d8459f8b3e05725bec21103512dd6012802900363f12512ca0914492d362a1811a8d7708ec35d415f8b3e057a585c7ad0cfe1ec253ec0f90ba2062a03ac07511a113ae13a80bc89cf139c27580d894db50f44108de294130f2425583ca94074f0410549f7882e12a420c49d18cda1e443c0465580ee166c32a464787b2077c60b8647135322c441249898d8612b438549858c221cac16b873291df17cc2fa83cb11de0f1237ac4a90706133c37a84cc92eb19cc20c496f84224ecc0d689638fea20a2435c64b0b8e105a418c62d07ca186c331481d83da198a377c1a1033a0dec3058601070a112c377807690371c4478848138e323b7a408c38103360dcc0cf82ad01f52036300860b0bf2181c707805700020ffc6c183d900551f0e0cd819f195e2d340748a1c8eeb066c0cf8cb316a203a451045e58e22389a281c1a10336024a1acc6070342182c0cf8055000e0fe21abc1a1033605de23d809282eb3a4c3878e8e829f1d9c344414d87aa00aa0a4c19b033e20c2077c6070bf2182c3008e0f09a6385a03dc38106f60e141b98de109a6375a015c1a1033606740cf8a0916ea002c0048001005624bc48e894500f6030c060897d12de1c843938729130a261c1648535062e165c077884902662604090814d1cfa362c73a881116de50140ef875281df06840cd8945033e24740ce892f07020dec1c2837301fa25fc0758e511b12396c5b781d703be076473187c31ca501ee0d0819b005625140cf891d033a24bc5ba8001001228241b98d8500f6052442480ef12fa16442978177029e0d5c0ba8e310b8204c44ae898886af06840cd8945033a24bc1b9811f12ea25744c485c1002e05e20fdc7fd2921053e40d881d27b21ff40a7835f021105de1ab83590a06053a0a4c1a1033625140ce892f026626040908e3081df00ac0d0819b128a067c073891c80f706840cd8945033e247407e897f01d638ba015cb75001200040158d85005e2dd40048a09005600046c2819b033a067c4d489bd00f6048450181490b2203ba0a4c19b033e27fc42480fd003238ba077c02b00f6067c0cd89bd033a26a4090811f13ee280c077819f033a26a40cd89bd00f6047408f89f706f60dcc17e40ef8eea281c43589631206274203dc19f033a26a45ba8009005628240cd8e31026603bc2c8807a81df067c0cd89bd13fe212407e8a0101de38ba03dc02b033e06744d4814910261f4c408889f101a50640fd84bf033626f426b85db0bca01ec0bb835b015501ee0cd819f00f626f20fdc19d03362dd4004802b1c6204c4099819f1352282430385f90c0213c44ff85910292258c48189d103f615fa4e8c75d0eea281c3cec3170f1507ee015819d16ea002471f819b1c6204cc2be87151c9500ae5ba8a09005607ea11fc2891b2d07ee0cf819b137a06744d48001034207ec09889f7023e362c018801b003201ec4e88e771c9a37f45c380fa83f7002c0048001033e066c4de819d135207ec0998a030242362c0d0819b06f6006c03d8e771bfa2d8c04841fb833e066c4de819d13521e7411f80c713fe212450081fb13a203bc0188d8883f70e041c281fb040a18bc30c86150ef2279e1bd837305f108fe1c0837b033e08fa3cec19f033a26a41c0819b06f603f442489ff018e08fe14a89e68057282401580a99db61c4c788402b96ea002c004800116fa29b453e80c301820e5c437887510ee08fc9e281ad06262e2c0cf819b00722dd40008d8901f60a5c07e800900160e041bd802b00f62c2a015c4f3007235d413282c50342066c0c88d830152024c3f387eb00a6115c3fe836b021614d401580291b3e12146da8db10f3a1d1a015c3b900552e2e5ba800b001229f4060838103360dec0738b0b852a2c2a53ecb75001600240008a6d00722df41c0819d06f62e2c6cb4a6d96fa0e040cd819d06f60e140cf8b6f146e293c0fd8a6d038e03ec54180e9052a067453e82891cad29b60ce819b146e2df41c081a106f6024453680811c122e2e14a828914f92df61c081a1033606741c2819f1b1a041c01c8e5101f62df451b8a4f03f6071c0488b9114d92df60cf819b1b1a041c72880fb00720e040d0838501822e2c5be8b0b03f6071c0488c23172302047004b8b87020dec14a4b87838e02425bacdd50e2637c25b7c0c3018201aa424c6070c022122504c3810342066c0ce8385033e004c003800d002237046bf8a09125e28dc4d481070072) (ReplayFast.packedGroup 6 0x18e431d83af005a0ff45484167834206740238121125a2e9c0cd835b068205ac0b3833d0672155c5358a8112122c5454d8a9d094e2c1c01c8bd91499011e0cd819d045e2ca40b48cdd008e0d0419e8557121230da023c19d045e2a640cd8b290c160e140b48cdd0e1250440b78047062e165c357819f13f20a2c66f853505920cbc0d089771452064457985570b821e844888913117621e424d825d19aa1b2c61b4af38c160e1438481a112ee066c594819112121b1c61b8cd504ba16fc24d88688ddb170437648e991d21d4a0b7c37b0c0219fc3cb4169833e08bc4fc828b19be14d4164832f033a2a640d0897703362ca40c8837b070a09a4253816902120c3c189813f028631ec5f694890072501c5c74169833e27e40d0897703362ca40ce834102d6059c19e83390aae2c1c61b8c8b172600b401c8af3171d04260b484a704d221a41b58141028a014ca3a804d02ca04220b4c26902de05b40b4836b00a651d45d2428b865e08bc0cf89f9033a06844bb819b165228a45c8828b058a0b045c78c7b172a2c5466e8557094e17040cf89f9033a2a640cd8b2903221c8438e8cdb008e16442978960865f08bc0cd8b291452067430583850f761ed43db8d7d19ba155c02387710e12504436081b0851708bc5e78b910516067c4fc819d153206844bb819b165228a40c8836b281a51d44398b55171e00e440a832f19b52d561178bcf17220a2c0d0897714522e545aa84a719b92f3e0cd8b29033a0d0415e4b91833a08bc54c819b16520c3c18b8c7b0e3a011a5aac19f13f2067454c819b165206441b5940d28ea21cc1978cdb0b2214bc061886902d204222f3d47500a614cc569432f8e36011c2cb878a851706844bb826504d22e3c5ca8cdc845f28a40d0819b0322270c145811f0612253411785e70bc214bc2998535168a2cdc5aa832f0e72211443c826504d22bb45e78b52908b066c160872116191ce60cd89050e362f5a197c19b033a0cd415ecb150aad08be0cd828b023e06844a68309138628a40ce832f15da00e413282c50e72155c5c88b53094e2c545aa863d045e02bc6fd87ea845f0b141328039033606741bd838500ae016409e8299021a08bc3ff81a3106a0af20fdc2c504ca00e41b581fb00a621125c8c1a1033625340c8860b070a1c243638909167e025c582849b112a0cc46bc8b908e73270c16281a10336047c4a6826500720c240c8860b070a1ed419a81fb10f20dac09e891300a602bc2ee84a70f422d4c3578708865f066c145811f138628a439c832f05920b045aa8b0d172a2d4c5efc19b033a047c58a85570342253425383090c0e0e040c8871d0eb62e845ab877f0c723dcc3c589011206236c45d879b162d2c5630385f907020dcc1fbcb0b0eb50cbe145811f033606741fb8331065e0cd45828b150aae2f660e38bd917b61b3c2fc83730f021eb25edc38506e609425ecc5f906f618041b987970ee22e4c5ec87b09213182c1c286c90e110fde145811f0e7206840cd894d145206440ce837b0c1618041c283f704c209741348299160a2d4c3028709179e1abc36586c9166e2cfc2ab8783094a16f43cb87a1174224221fbc28b023e066c1fb8b0d138606844a681910e720c24a4887fd10f224145ed872717ba2d121fbc1910516047c39c830929221ff44e180c107ee04325eec0c3005e04325edc28b0612047c514819b17422f5e3c58b56979f182c1c2865b28212b4e01d84a515a30434422c13d015d1ce60cd87bb0f722d4c5ca8b5487ef0a2c0cd811f13860684017894c85c719d430a428b93860e040d0819b032206741c2819f148224dc19983f715a60b8c38e871b14fe038c5608305058203142978d7b03f6295c5ca8acf04d252443fe93f1021a0a2c016803b0346211455441fb807209940fd810c85c718041bd819d07ee2b4c3cb819b14820ccc4e1860b070a2b441648535179e50445678bd70ee21ce4183830505c6298c53f8bdb14ae18f47754bdb86f60e14a034739833a068449b84a704d214d416487b9032221e442f836b11e6506427c80530ea62b6c31d863d15521ce40ce81a1126e066c52086070c1616fc2dd816d15762b1c05683bb005a0ff239cc5f906e61ec4357819d14ae068449b8269033629041c0873915122f6453a8af70102090407281bd05652f661c083850daa071c9e981fc97af06740d08937070a182c1fb8ad313862b441648535179e504456782690f72066c5208333145206442ab85c105ca21e44898b68979f067456887b90c020dec3cb819b14820ccc0d089370322182c1c286390cfe18643a9870911e62b3c1348879060e0c145318a7f17261e0c30994070cc12e4e2fc837316150fde0cd819d14820ccc0d089371386182c3c2830b07ee2b44164853517261dfc5e7863917ae098412e826914c629d456786c91c152f5e29a82c90f6e0644a134bcf8f0a0b2429a8b930efe1edc0ce81a1126e17e40c8860b070a0dcca088acf04d2129c43c8bcf27ae2f5635787b0979f24143c2877f14521e240ce83850c165044567863b155224140cd8a290cf60f6c3c586070bf20674305860106e6163c560839b0f62112c1fc847912e92e4e3db819d034224dc0cd8a41145217e40c8860b070a0dcc7b387ad0aae17045c9863928222b3c13486e91b752e4e0ce87b7034224dc0c88b93159e)))) (q (q (ReplayFast.packedGroup 6 0x134523858b06161e2c48188bb0a5e14d451e8a450e422c545188557058217a2026c16b033a011c0b381250342066c091892902d2290c25382690f76067c4d0819106f618043cb804d0e3a1c9c3928a45147a185416485350b0e1dc445d8557066a0b941b5404d8c020dec3cb816b033a011c0b381250342066c091892902d2290c13487bb033e268451481910c160e141b98a31060a0b0414585570f060cd433a836b10f2014c48987a10d6628bc1298079009a015c228822b1472017414c416b808e06740cd85f906e616cc2ab87b1033a011c0b38123024a066c2d88a3b0b66155c30086d302d60c2c1828a4714621c941f3416b82ce011c0928123033606742d985570b6228ec36c8a2f06621b4c36686af033e26842d78a3f162a291416481a1125205a452184a704d228a40c893d70c7628dc1dd83f70ca23cbc0ea80291dad05a60238167024604940cd819d0c160e1438481690b6616c42ab86c7147505a60238167024a048c0b581690336067430583850e1250440b78a470616162c3db8a29032225820b5c19b033e06744d085330a6a28dc0b58a4482d3059c0cd8047024a048c0ce860b070a1c24a08816f148e0c2c3db86af034224a40cf89a1145206442ee849b094a28ec51b81f90d9605ac2ab8a2f148a0cd412e82c91b75059e0238a290342066c0c8819d06f6182c3008385174e059c51a8943062205a454e82c903661774253849b094a2cac5918b1f0e1207e436585530d5e155c57e808d067e097418b8dba8367066c0b38047174e067451a8169153a14d4188858d032206cc2ab85b3045f22ec478873715b506ce2fc83730f620c440238ba702d22a7429a819b033a059c51a858d032206cc45d88f10592182c1c2822f282218e43a9422f8336059c27e8b230d5e0c440238ba702d22a7429a819d146a16340c881b30bde200c64a8865279e22ec46f82c90342250c30383810c160e145958bc5045e1ab456982bd0c7a2c7c0168ae3040a0ffc1fe8629075e18c4234808515fa1b3c30a44fd8d5e0c440238ba702d22a7429a819b033a059c51a858d032206cc2f78803192a22ec46f82c90342250c30383810c160e140fc86cd0da62cac5e2822f0d5a2b4c31e8b1f15c60af421cc02d040a13f41ff42bd9006325456841b3808e05a454e819b033a059c514837b0c020e142d785550b622c9c59181f916560af414586cd0da610e41fb87971ece3d7c046867d0c7a0a6430a8ae30366089a21cc19b077611e458f863b1e690fde30385f90a321e0439184cc857b17e41b987b1045f18e40b3819b008e2e9c0b48a9d0a6a0b240ce8a350b1a28a40b7808d062e23a20fcc60b070a1b1c38441698622066c0b38047033a07e411781690b660af2188c19b02ce067430583850f761ed4595855717265042117c19b02ce06740238ba70c0e0e042978533164a2c7c58a8557045e1d6c0b58bc503362cac0fc81a112860e141b986390cba2b8c01c82c5015e1fac029883311be078c35681bd0d5e1acc1288afc845f066c0d08943033a28d4305860100ae016c3ed8b2082d7182c1c2816a83f3066c0d089430c160e1425384a516562c7c0b5c657282105a6023819b033a059c51a858d032222ec2f789031006011c0cd819d02ce28d42c68ba71452066c0d08943033a28d43ce8b2f0e361c745928b0905822f720b3c047174e06840cd8191033a0dec300819f024216d449681690aae1ed40b58a9b094e059c3cb87830cea07e454e871b0e3a2a5c53d80e30b0e14bc06288671c7a4ffc2ac84d683f318041bd81670f2e05a43c186750c22184c0d0819d008e0484496816b1536129c0cd85570f6a16d45d3860b059214d418883f70c762a440fc819d008e04840b58a9b033605a42ab8737045d0fde0c88f350ea6154421c43118e9206840ce892d1536129c0c8860b0c0218e432f875311e222ec0fcc5890b0e2a4c9ce8a9682cf059c0d0819d008e0484496816b1536129c0cd81690aae1ed42da8ba714520644046877f0b163d9c7b7867d0cf61ba452e8a931ebe07e454e82c90a6a50a20fcc1a1033a24b40fc8db9007600e4548865d1499059e0d0819d008e0484496816b1536129c0cd81690aae1ed40b385b5174e28a40c8837b0c021abc3d08911065e1e5c046858b117614d41888a9c865f19c43c14311921621cc4888191033a162c3c588bb062214bc53d8721152d05ae0cd819d02d2155c0b381a1008e048449685b5174e28a43058385033e1c24a0886af0c7205bc3d0877f121a50140b58a9d172a195c5e88a4c82d70b2429a875282d306840ce8047024224b4514819b0c160e140b48a9b0e12504448486c714d6025c040867f1c5505a602386070bf20e041b98169051605ac1fb8a9c82d706840ce8121125a29ac04084a70f7616d45d381910a6a05ac432941901ce2bda0b5c19d0c0e06840cd837b0c1618042c585870a9e2a7c54b879702de1dc40b586310da6025c70d8e170c76138c1fc8a90851717e41b987b082d3011c2fc837302d21ec2117c047174e14d416481a1033a048449684a70f7616d43a7416983420674090892d0b6a2e9c35786cf0daa1b6454a808302d605a458a8a9c82d314d40b4416b833a162c2c38a9f0e462a5a0b4c1a1033a24b425382690f76181c0c8860b117621942f788df279e32543568469015a) (ReplayFast.packedGroup 6 0x19445ab86970d322cf403b805b1aed04fe0d0819b026a042408f894d04d21944023819d04c20a6434a868d04ba2c141888614809b066c09a8109023e0c244e18191033a01342f0852f0a6a2d1427e8b15108a155c43c87390e362e2a026c19b026a042408f89c3033a013416482c109fa2c3458a85570e3a1dfc5c585e917be1942026c1a1033604d4084811f129a0c244e180470cf2181c0c8819d0c161f6443c940d06d6211c44788db120a4f64a3a85e7166e04fc0fd830f009a21a45d08595028216441ed810d168a1a5c016839b0ca20ffc31c867c809b04d4084811f03362bb459b81a1129a0c2402386790c160e142ec83bd0de6194432d870b043202743c6804d0d8e1b2444a8b3e843306840cd81350212047c4a683091386011c33c819d0d321a5c14c8b3d00b2086427d8b6f08590ef62ec8079033604d4084811f0342253402386790bf2067430583730d5e118c59f848f0922100433783bb077a2d2c2dc85570f5e1e042288b3d00b610aa187c19102120c24a06813f10f224143ec88db0fa606840cd8135023e253402386790bf206741b986d50156176402c805b05320f6c351869b013a19443c6828b0eba013435787ae827f06840cd81350212047c4a68309008e19e40ce84a1094e0f6c32886970d36027414c80590ca5042609a80470342066c0c8819d0c160e140cf8b2913f225dc09f830f0aa613f43dc85350c3e27440b585570682042466e86cd0c721c2c335872519aa262430a4725832204d40cd8b29034225dc0cf89f90aa613f43dc8535061e04fc0ce804713a205ac2ab8341021233742e086790936020c36a826117da1a6404e859711763d2a36ac7d910d21f4c0a280aa8d9f165c3c746cd8f7219e445f875319c223cc34c887904c22fb22a9c135179e0c3c09f81a112ee067c4fc819b1652011c33c8191033a27440b585570f6a154c66e8269021221e42f0852f120a336c3c7871b19c1154e0cd819d026a011c4e8816b0aa6155a187c13f034225dc0cf89f903362ca409a80470cf206440ce836505920b0427e8c7b162a155c2e0871d0e42027466d85970a5e030c3c780e11206016402d88bb17da0f6c253869b19b904fe09a804706be0d841898143061e04fc18b8bed18f6338434c8cdd0d9a06844bb84a7033e27e4a44852f0a6a336c39084fc8d9b2fb4023869118f606844bb819f13f20e041c2802d007200ec5c78cc3035f06bca0982048d3b1e3c25093a08cfb09a4253880e8cf706740d08937153204d4023826104d2298c34c86508ab71a5c3b04551894e231c5bb40a78336067409a804713a219ec062812102d6155c2d987b50342250c2c68ba70322067c38d871d01c62c94584852f01860b0405340c5826a19ec5d3804713a219e40d0819b032206740cf892d146a05ac2da85570f6a154438d871d01c62a5c53d85870a5e0b0406280a79c9615742ad8e3d09ae19bc0b788a527fe37044018867014e04322a8c19b033a28d41a085b5034224b45d386070702067c04687610b161e1c47c8901120e236c3d086af0eb618e45bb8a9b0cb2195c2a88a4c8cf7011c4e881350cf2181c1c081a1033606740cf8123024a24a44d0816b0aae1dbc2d983350cf6291c185878911f2240448388db0f421abc3ad863916ee290c32c86570aa228aa33dc19b033e06744d0871b0e3a038c51e8a310cbb0314725465183360674567811f16a517a60cd819d026a17e41b987ad0aae181c1c0875b1386011c0d0819f0df2196432b80550b5e153c01c803f130116be0cd819d14ae047c57645538c0e0e043ad81a112ee067c4fc80470df2196432b8b8f0aa3015401c854f9b7236d43cc8db08a4f19ac9d644fd826a13f466f41e584ca00e416287d9106a079204ec1350336067404e44fd833606745d144f5808e19b43c087830bf20dcc22886330f611146336869c887319b45af41758c56327a09ac04713a2066c0ce813502e90fde3358b5e87cf11fc4ba432f870a0dcc127863304a50c46305838506e61b14385862f04a10a2e13486f283f309a425388ce836719bc0b7c43f082d05ae2fc83730f59011e0cd819d026a011c74787131cf105a6118809082cf117c27a404d809a1da43b18b58809b149c5944047833606741bd86011452011c0b38125024605ac02686af02d2155c19783350f2e1e84523890b0b160c2c61d4169809a1abc0b5819d008e059c09281a10336048c49481691486129c3dd819106f618040b781b303f22c5c46f88bb0b16161c5238a3d0f2e1dc439141f9808e059c0928123009a05ac0ce819b02d2290c31c81b302de06740d0819b1252129c13487bb033e268430385f907020dcc3d6875b0ce22914164863b0c7a28dc515828b03f20c442c58587148e1c8c51e431182de06740d0819b1252129c13487bb032222b43e9801f01590a2e30383810c160e1421c41f9833a06840cd8929033e26840c8860b0c02042c3ff87fd0fa622ac05785890b0e015c51c87db147906ce0ce81a1033624a431886330daa1b4c51780971476021470880291c0901362fc83730f620134309819d008e059c092819b024605a45218a290f063d9c7b786e91ebe18bc3168ed700523cba0b7c19d0336067c4d08535162a2912026c16b033a011c0b381250342066c091892902d2290c25382690f76067c4d08a290322)) (q (ReplayFast.packedGroup 6 0x16cc2c6809d174e0b2429a87b90cf2181c30583851642031409f838d01421a2c34b808d117e18e41fc93e10e1502860cd81a1128606445958bc5094e028209fc19b033a04d402389d1009a0294090816b0aae06844a1858d013a2e9c164853507020dec1c28373027e2c941cd8f150aba1d8477f868f0d4605bc14c80591bb104fe061810d09b24ffc3fd40c5833606840178942814b04d40268ba703420674496802f0336067409a804713a205ac2ab804d146a16d40d0892d013a2e9c16485350f7219e40c8813f02822a6c052836104c2297434d869915261a7404640a5833a06445d381a1125a066c51a85b502822a6c1a080a5094203142ad8a92828309a425380a4827f066c0ce8a35026a011c4e8816b0aae0d0402681a1125a2e9c04e87b90322162c2c48587027e02345498a9715361a8c393826914ba29ec18680e7077904fe0ce858b0b12023434b8a92814b02942f78109992a02b2062c1a1033a24b433c81910bc61284549869b0d2e299c0468879120a1e32053c03b094a028615e85ee813b03140268135013a04840cd8123165a16340238679033a182c1c289d102d6029c2ab808d0b661d8418b878f11f2241c050835b178a1e8432c86af0e15028604e8135009a048c090819b165a029c04683170b1a011c33c878f1202236c06281a11286181c1c0875b0c72196405086f7165503160268135013a04840cd8123165a067c4dd81a1128616340238679033a2b8c01c89d102d6029c2ab808d0ec20c5c3c78db911fe1ff440a8b250e422c240608e4b27be1daa050c4a7094a2cac32b8b1e813b013409a80c50336067454e81251489013609a8607070206840ce804d153224dc084826504d2295c328809d09fa19643ad409d808e01340848135033a2a640d0893704d21944050826514ae097453a8363033629040cf89b107020dcc29a809d0216039407482ab1511027602681090cf602740ce81a1126e09845318047026a2a6413486510d362acc2c983610cf21fec43981410f1902960b2816d28be042a050c19d034224dc1328a5704ba29d41308a63033e26c41c0860b070a00b401d80a501422aa432d820504061c2c110824d1b7904260cd819d009a29040cf89b1034224dc54c8135008e0e041c2813f043205940fd835f060e0c145318a7f0d221c7427e85350212042c01680390076295c0d78aa88213011c0ce804d027e086403c819b1482068449b808114ea020c55d830f153207ec1828a7f0e3a13f409a830714c61a643288557062205b408483330cf21fe43ff890711b6095437b863d0b5d07ee0cd819d026a013409f821900f229040d08937010229d40418abb061e155c3da816515320ccc0cf89b103220b041de84fd03f652443fe810b0a5e1c6c56043bd8a6a0b24a4c430f870a0dcc36c825285830c440ce804d033629040d089370432020453a813502da01e409f8a990666067c4d880470bf20e040c88385005a00e401d8a5715520b0427e87b90592217ca488907280a0c3c33682550aae2e1ca098dab040909560ce838506e61e7c3d0873d0d5e2a240e3825486230674026819b026a0c4454c4219833a013454c813503360864188c75d02d61db42ab4219833a013454c813505ca067c0ce804d136204fc0d08937043200e452b803b15520b0427e82c90f722a640cd8a41005a0ccc023860707020644305838529225014187866d28260ff410182050c6a36aa187c19f033a01344d882c109fa14d40cd813502d62b6c39b85568583067c0ce804d1362011c4e8871d0e3629fc56080e30cb9086609f8109033a013454c819b14820ccc0d08937008e06440568053043213f40fd871d13a229fc6be830506d508660ce81a1009a24dc084819b1482067c4d8838106e62c1c07280e9055e2a220fdc19f033a01344d882c10e3a29fa09fc109033a01340d08937027e08640fd80ac8433067c0ce89b1034200bc49b41fb828206740268a99013a0c2c023867903f61fa209fc19b033a013452081a1126e0e141b98079010229d4129804d033a066c52081a1126e020c55d808114ea04d409f85570282042454c80470cf21abc36586ed1eb219420fdc8730f1104fe0ce819b026a027409f859307b6013452081a1126e17e41b981fb157608640408a750db22f6c27a87ae843301340ce81fb1576027409f858f1582066c09a859307b6176454c830b0f6e04245208333033e26c40d0893703222c5427e82c90fb20dac3e9881f015a05e4016803b01d62aa456383bb15a907ee0ce804d013a04fc2c78ac1033604d42c983db0bb22a6418587b702122904199819f1362068449b819101062c5427e82c90fb21f4c44b80ad015600b401d80571552263c56a8401075e119209fc09d027e05063ae85f906e6066c0ce8135013a013454c87630f5a155a09fc19d009a2a6418587b70212066c5208333033e26c409a80470cf206443c68903120a21e416482c109fa29fc58a85570b8222ec297887c821306740268a9903362904199819f1362068449b8135008e19e40c883850bd6178c25084a709360f6c3288abb0d361a2c34b809d14ce04243c6890510f20b141648a5709fa19644c493ac821304d42fc819b033a0dcc3ae87630aae1b1c3d7404d826a042409f814105ce01320a0c1a1033604d4084811f129a011c0ce87bb0f6e) (q (ReplayFast.packedGroup 6 0x211241ac61f10691fc631387f0908b18648ef48358c324ac2410c61f0c324d7a407c61f0c3245f2406c6190c3e4d4a401c88b08091ffe4458ec88ff71c4c8f847f9842a018a3f8c61924e51f6e10a820a8fb3189c30f926c8f8b344403147af8512280a3cec61f0c324bca3ccc28104151e3e30c861f24491e36213821700c51e260ed8b7c8f071c448b041e390062412058c1e3016223823b8c427133d1dbe013918e8ed74eac14247698afa10623b1c71326491d863898ff88e9f0a240d54749805200747f9473da4061ce638992228e6b084c1748a028e4f1c4c9b1467b803a19ea392c21314051c6e92286f38e2649ba378d2450e2e49c2370d2c30db31c4c98c46d5842620ac42086cd975e06a2364c4dd098d1b1e011802921f11a8e30c861f26350b3e0ea82cf03a11a7e13c869483d707ac53c469d85d2082a34dc71125ed1a6638892fc8d2f1c64802469583a2075416782048d171c4c340c71724f919f692381dd246119ee0138fc08ccf1c6432ec7112595196638c86538e224932328d1050c1b1c4c891460587b2077c63b45578aae1a1a2ffd1030bef1c4c88c45efa2161c4c89a45eb851232322f4c717226d179e2f085e38e261c5c89e45e1a2261c3c88845dda21216d638991308b671c5c87a45b18e221c6488840cd92c6033208ac53d022905ce0b988708b5f1ba410986468b47232c34345958e2249821a8c3510315164e6d388708b1b14dc2784449889203622c5c5c71df116261af80d908d610522c3c47706bd01ae1ec81df00d50c460c983108ab706b434485579166209a2aac7ed0ef907c61b8837f03e24f522a9c6030a3d13d609684f48aa30d0c06a435f88660d7a29ac1d518d2074227dc34309f513f61b6837906ee0abc10281d289b3183c26c44fb868a214a27ac31d02b913662858ab50995128620c89f70de11246153888903a511b60f981d288cb436c17490d488c711c437d82c087db142c1f6816a88a3184419580df0ef910f6111821d01a910b623c841914da1052215c3ed0a1e0f22201c5990b42105a1fcc41f08050f6e236843308290ef628684ca874315dc10c838b8dea10621b1c59901b10d861f883c886bf10f406c435b8b06011a199c82108310c9e459887086231ed42fb430f8f761542186c197077907960cc81e483f306640fc430786860aba182c2710bfd0c0631683008593003440642c18c621b8215bc305056d0af61f087f081c30c5c07040c58c560312052c2690149023612f808c809b0c6c02642b5886e21aa155c7b711710a2e253828a8403165c3ce41ff84020dfc0ff42998cd60e2a130c5c50d0109561358604849f0854104422f8c3a1f1210cc675074107ee31882b4835f165c3334191869a29f203ac32700e905be31a83ca82db18b45b0416b8c6a0f220b2c4bb0c19045e16e811682830d244ae406f8b4a01ba09fc5ab0e6904d61ec8396824b0ca4090c5a30f2d031637c8660814f189c14781ba814b129c05580d105150286135824e813b097c356408d8d6a1ab2026c77905f1011e2fc819b033a0dcc0238679026a01340468123024a02942ab80a7014217642ee85b114760274523830b0f1a240446d80c50f5e19b43c040c5833a06840cd89290d5e1b1c1458a42813b066c0ce8135014a155c026808d024a048c02380a7014216c451d81210aaa17742ec809d033e268416481a112521ee433c819102d619b4228861514721a7c14c805d0856224c17380c4824317e41b986d30f61029e3ae816a814304d404682e70336067409a80a50aae0274026808d0246067c09289a10a6a068449487b9008e19e42fc8373014e23840908299060e098405085e30b1616245238a390d2e290c5ea86f28143241433c819b032206742f7878d0142291a090c19d0342066c4948191024217bc25084a714721a6c52141218336067409040a7813a04d4026808d0246066c0cf819d024a268416481a112521ee40238191018a0a6405381218b16162452386a31471029e09a819d033601340468125032202743dc8123034224a40cf89a10592031414c80a50aae14d402386790bf20dcc0538a470d32290c5ea81f8818b0c1c1308878814f027409a804d011a048c0cd819f033a04944d082c90a6a068449487b9008e19e40c8830b0f1a21e4481826904c222ec521829909421a6c51c40a5813a04d4026808d0246066c0cf819d024a26841648535034224a43dc80470cf206443b785b3066a0294523858b06161e344818905117621e425084a704c228e4521869b053102960468335009a16cc3b7809d026a048c0cd819f033a04944d082c9034224a43dc80470cf2181c0c8860b014a16242c38a39147a1a5c3518a43053209a4183867d10f218e431d8913146e1e843cf839b0d621cec1fc8a3b077628fa052c047026a01340468123024a028419a85b30ede02740cd819f033a268429a87b9032221944838b68814306740d0819b125212842538a390d2e290a046c09d0f72013409a80470cf206840cd8191033a2e9c29a82c913a20294090858d128605ac2ab85b3018a00ec25280a7014222ec1b0826112061e3c14c869901190316026819b033a04d402389d1014a04840b585570b6606844a1858d013a2e9c29a87b903220314250822e818b013409a80a50242066c58f819d008e187c4e8816b0aae) (ReplayFast.packedGroup 6 0xe041c2820f06f60dcc7528da91c8631ac01a84d3003231a2635ce4305123baa01ac1ad006a20aa634ce6302923d1a633c60707021d6c3984c51870a0dec30f82268cd70e141bd8225044e083c77f81a1033606740008d9b0c3e3144336866b13ce314c786854b02620b841058841105e102422b845f01263832628cc51003a3bea629c5f90c0216144f34c518342066c1c2837327f2185475e8631004209440488e0c80e701cc1124b5385ee2d4a626c7190e263d3a625c3cd14d1311e0ef81dd1d2d3106023837b06e60bda61fc01f1b8930f60128df8924700fc491482d8342066c4164c3b8ed20bda4f3c9e7008d30e66dc80191ce12d9e5b38da907aa3c82416caff105a259c0448944905b06840cd882c986f17e40d0819b0c160244049824d091130d6105854b05c2011a619c23719423392611cc231e4e059c7084c239846388c7028c25846e116c6804c2388ba059c68082351da1307e30385f9033606741bd8373033e4fe417b83ab1c7530762e6851c983310847404c178a964f7a349c75b0d26150426549df8cda358a487c1ef048607422f6c9df180e1e5a29ec53d0a86132a2efc279017906261a680ff03110f7607f818a86cf0ec41ee435d8bda0d9c1ae85df0d621ab448787a0981b183c30986a498170dc41574c09896a1132603c4e109992fee1688bfa8aa30b342a84c05848630ca600c7910cda27443be85c90b321602125c24b144d298e531820897fb18b430a4bfb8a7a51b2250c40309412fe625686cb1dd92fde2cd840b0b092fd62cd858497e7188c3534bf1869609c406a425583da18740dd82551b952fb6399872b0a8a2fae16b875a97cf143c08d80fa8717184c1c58416894314dc2504be58b3214dc2e280d897c710842034be18eb2152407f80fd069a0ab25efc2cd05a61cb25eec71122750b8e30b82e297b718b40d84bd9850e2cfe30f8b3e97af11ec3b44bd593ee16a422a40db80e2036c468469f8c621a7a228c37908a107c631781f0861f066418741f98f7607e2182c4b706092a765848a9c874319d41d042c98c720b22070c7b701c1023624c808c818b185c06242b58cde0ad2215c62d08550f6e33983da86c318b41b040518c6a0b0453c80510e1b09ec3864bd18cda187c9fc431b86360bda5e7c7910ef52f165e2914b000a3eba5e2c00f00063f9a5d7c3f10cc92e9e25b8e0a974b12dc29c83fa974718bc5d0c67503612e5631781f703a52e4e23d83ca97231e449fb4b8f803a402a5c5c6a50d821dea59fc675167d250e33a89428ed319d43b44b878e32223a5b7c66504f61c2214cc24d05312da60eb81ce96c31e44352446388c619b433792e688c74bfc33a92e080a312143e888b5049a01441e3853908c60ffa39fc79113a21df439f83710fd91be637c8662967f1e4459f4b5f86aa1ec259fc7330e5a100c59f469f8d3e1be41604adb8f222b6c4e84b598f221cca5abc42121212d562a589d096a716040234b4b884208444b9435b8386083217dc3730c020dec17d835a968b46ac38991a0967f15042784b3d804a475a59bca2925052cbe1098556965b1ec43bd45578aae06a20e0c1a903820822066c0cd03552cae479928496531c4c38c92ae964f1c644794b25846e291a476c875111623b2489c71126011f5e33a84188f471e8c0bc87d712250cce1ab847b06662a82591c71911c12c8600d9003163f1c4c81941258e6204943964b1595124b72586c71323d12c26389871726f12c1e389927a960b1c4c8f04afd890a05b2476c41f11d92aa655487130e2e48ba579c713244d2bb69738ae38e1e4b9256dc77b15ab0d243d84ad38b4e1152160c485049a0b0445a4ad18e661cac567c2d70d25161e33a8586885b19cc2164ac7a49a1c3c9274ac1a3722aee38791ba95674a3c387928c9553482c54fc70f24192a76980870f26052a6e44792d095331c6454bc71326752a562ac87b9883e3a02186c7b9061911b6153846c95271c4c8eb4a918e3216d2544c71326a11fee3fd91ec9503041c5064159863a056253fd2310e2648f253ec7131fd529ee9218a758e2649a2536d24114d71c4c9304a678e2643ca531c8f50d0d295e21090bc8893110c2244a4d94561b52523c2130411291638b871326ed290638992b8946f1c4c89c4a358c3e186489949a9935234b2518c0d9040e13842634a2f99260e52515c41f12c528a638992aa93f31c4c87f49c38e2644ea4ddc71321a5205e40b88a4926f187c49b49b1890611cc06c498f8e264d9a4c0d1f30e2647ea4bbc283140525d64158963a79620bc476c8ed072923a69e287cd11d125768ff8713242d06ce2be81b2929b101c405812a819f04ec06749438afa105a49ec61f221924de30c933c925b187c96a49098e321e72479c711251923c638891f091d3084c36648e18e224b92463c217118d233e00c8f8e918f109c45fc13d0f8a0e6245cd1210dd24472455c1730731224e38c8892912f1c643c148958e224442449c7112415223e38892d88b0f161c2b985690b111a7e242824d14f2014434f809480a312141268a79012a01441e3488985d24e022c3c4190b0e105a435caa108f60d5c435486986ae21a243ec2130d3921ae49e841890d32a8423d8741066605ba432c42327223aec203485f8e26495a423c2e905091a8e31286a28fe3187c3f848458c3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a8410886ef01ce1b5a3dfc1a1033a00ac03b83fd003200943df8dd11b2210843758211000a3a5a3dfc1a1033a140c3df802b00ee066c0488093186e115c4168421083e2f446f4482d84624eda408c63503420674015807707020dec1c283731bd229346e647bf87fa007c01380250a06381470887bf17a2387a3dfc3fd003e00646c180251c0a001470080271c2218d45268e148f67006400f8d828daf1b5c48c46ef8342066c0ce8af5145a016c4a046eb87fa066c0cf89db01ce2bd236bc19d033e268c02d89da8d230ff401280271d8119ae73b82ef1dad18a601a8c3f1b79140e1bd837305f2066c0ce813118a60ff4281801f1c120d5c0138ede82d305a410645038e2e1c4c7b9414f908223240a7820a89130844104432f8bf2182c1c28373065e140c36b88610911122e30586010c2a4f8c30f844a8103066c0ce8081026511864f880eb1961069e1c08385034d0ff601a866a875738e409e8dda85f718ac9ee411f823e311c76541dd96da253c01d89ca82932de45d8808915e1047e0ec81dd1d4900d601a811e810315e42be8080809b106c7404035806a013477287111de501361b980350702066c0cf81491dbe0bec011804d1c110bee01a85771dee00d43878ef285430dec1b98577008e0a7c17b422d8ce60eaa0dcc02b00ed06ae1d384cc829b1de40d840818102066c0ce837b06e61eca040c5f905f500d638987191e9e00d438980811b6a001c7884081806a1c5c3898081099a152c6da8f730aee15ec7a08e8f000a3ac40008df105d22d2a040c4e509a20e3401a87130342066c0cf8db51c9203ec14b80fd000a2124758804705120b841428851109a4f2c41183970f7e06aa01ac713189a007401a404d81f630dc156403582923caa015c3ab010200d40158c3706f60e1431a800b045900d60158081000a181c2fc819b06f6182c1c2819f075600d40268149091603ec009800b07f608ac78d862f039a05343148691105a38220a6cd9f002e3842026c081075600ac0cd819d06e615fc09881330372013460f4035875600ac0408381070a0dcc157803510a625ac129403586e60eac1c2803504a60cbc338814c806b181c2fc860b09160dcc1c082af005602040028dcb03aa0ff431982a1006a20b40098628806b181c2fc851f0c16122c1b98381055e38546fc8e091c4e388c01a8c20854317e4305848b06e60e041578edf1c223cac72e8f2708c20a8411d8c268da318d478d46918c0e182c1fe8629105a1c4c713468d93e227b439d89f48cd7395c3898e6c853b0a741518ef28c532d9c78283d71b3511862308f19006a3c9a230c45d08c23cf21d5cc53053e0eaa040c0810cd606840cd809101261b5c368814c8143066c0ce9401026102060408628810f03b407889b88103021c2fc860b09160dcc050802b01021a340058dbd0842004c706468d8056021c1b980a10bf2182c2458081041e047c2a5897305c21a346fe82e91c111a360cd819d0261047e0cd819d02663102040c08108ba00847604081841e047c040807d1a010206040800b0d1902060cd819d14de020451d411f841e06840cd819d12d225244988235023e002c6e8842100263af208fc19b033a4f94170811f026239da335c02b0cd608842fc860b010e1224281838506e6094410781a1033a18a461186911e4e3b447118ded08ba08d4375469198460e141b982510342067401a86911c0a36f411b86eb94de016c4b44691870a0dcc12881a1033a08ec53789690d1b016c6e880291bb519ae015837b070a1baa314cec500423852043c02b0c52314c4b586290afe05240438ed1004a39a2314c0870c5219ac0108ed08cd70a7c1d586710c620532314c29f010e18a433585e51c2d19ae0d0819b090a024a314c1a103360e141b982510122388a043c087070a0dcc35782510342066c4088091047d15fe2fc837b0c020dcc5a943ab8bf218042bf89e6853f066c0ce837b06e60eac3d9423f987a3812116cf1b04550536015837b070a36ac30a822b0c521bba043c60b0d5e00ac1c28811010e1c2c705862d0d1a36aa043c3730bf21abc3d8823b0c1601e4247838504a20e040cd819f0566021c4f18b01184e03a47368e53053e395a015c37b070a0894006802a810f0e041b982b30342066c22f88c11e8208b4618403588b6117c708402b8cd60e141bd822500ae089c10786070c1600040048035010e08fc015869107f6053478c46918bf21804316837d0afe052400c8e60805731441c2837b044a000401a823f0a96083c113866b0012021c1fb80570bf2066c0ce860b0c0200ac316861506fa1a44629813105c230d424783cb0afe152c0a484c50e660a1c1058841107220bc61c88230812319c0d68eac98cf1c3c22f8e26986b06840cd80930122115c11893c88057181c2fc81a10336182c1fd84890056024c1ea8e111e4e08ec22f83ffa71a082211fc38506f6089c1fb85f907fd021e1fb8d8d1b4636146d88087047e06b44158827105e4e1c61a840887ff279c164c66d15b5021e0d0819b08ae117c0498d82806b0e141bd822500120004628866b00ae089c10786070c1618041ff802b16ce00d41ec8d8d1b46021c1438c6709e205246c480251b222f440b5826113cd021e0d0819b035a20ac413882f270e082c10482e10462011c048854b0592021c204403596ce) (ReplayFast.packedGroup 6 0x4cc18e82f883e718b4a1793850a2a068421585c7065e28242b380d883df07bc0f980d482bb16ac195815c865f132c2c584ce8603107c1d48be885ff19d443542fd8a961322171c31901a900ae0158bf085a300ac25042bd80560e2a159c02b17c90a8e0158550854300ac224429d805628c2131c02b136109860158586847f00ac1d0423580560d7a116c02b0b11087e015842c843300ac21e42078056139a101c02b043d072601586f4837300ac15e4045805601120d3c02b06e906860158300833f00ac131419d8056081a0cdc02b0391051e015814681ef00ac07b4169805650aa06cc02b01b1035601580d4823f0f4c1cb88850811041e015860f0796171c50484cb09b20d8a077c42f0829039e01583c517ca1062054c06d09d502860bf8ed480f703f402fc2d1023500d61a58096805700d40cd819d0266152c01a802b07fa06840cd801900be001c10c8357012602446d184570462028202fc02b000e017a02ec62127e5011e24e8a86806b181c01a85f900ba147c015860100f60dcc1bd82fd008e35042c1407b80ba0ff403d80271e5501ee1fe802700ba01ec15080a880f701ec01584e30afd01ee03d8c4081531c4478e407b8c0e00d42fc805d0a3e1804a10405d805600d430385f906f60dcc00682f7008e01ec02e862d07ca32d428e82610aee03bc64f405d80f60dec1b982f7008e00ac009838100220a5401a86070eb602a4307863100ba098439840a98056001c1c08013070a081403d837b06e60bdc023800d006a0abc30385f903a6041c054851d04c215dc07383bb27c603be015860b0c0218443368cd881cf0dec1b982f7008e00d43038381055e00ac0038013070a08140e98107015209843ad8011052a0f1c1d1873080f70dcc01585f90c160e143d68c5300f608b431884790db633b432594108153039c077405d870a0e0401580070c6a080c02e407b805600442fc83730f5a0d5c0d0800d006a0e04157800707fa0e14129885300f602a411a829d12ca30c4314809b0a9d039e07383fc820f047c6d48d8d03b63642077c3fd0336067c33440e781ce03c407693ea81cf0ff40cd819f13a603a4575405d87020dcc01a82b3005617e41c287b104a205a441880e7034e041c07786b300b9069e30383810eb60dcc2fc87b107fa069c3ba8c2b19622e0c359863d1ead069e30383810eb60dcc2fc87b10336069c57d8b1d16321acc39d8f6a834f181c1c0875b07fa067c07584610d1a273431e8f5a81cf0ff40cd819f01ce27bc3e141698c160e14384870b010f18b41be405d87fa066c0cf808700b903be1fe80ef1da1041e1fe819b033e1dd407880ed139103be1518f6a81cf0ff40cd819f0f8603c407689c4810f0ff40cd819f010d02a61b9837b05fa0ff41c0819d070a067c6e88e351b221f043358107134d020621b866f0d4901ee01a823e80bf05a41fe402b80f60204073805f015218b403d802b06f60dcc17b83c70816011a073c07b0152017c1ab83f1043102a603d805f06ae086407383cd07fa017c0d0819f00aa001400181d7034e1d0400f802b00f6102c0dc843f00be0d5c054841b1b7a37dc7008b7d10564f2c1cc84d1099a03ba073c0a907fa0b8c03d802b037210fc02f835708360bfc0028003003e0e540738dbd1bee21c409e87df0422018a17fc07b00be0d5c10c42e380f60ff402f8357003e37f20dcc07b00be0d5c015860b0c021154000821880bf00ac1fe860b0c02017c22a800102d3009c19783fc80bf017c0dc83fd000a0cba02fc1b902d23a7434883fd00f600ac21f82e303ae0bfc4208ddb0422157c797805f065f00646cf405f80be0d6217fc0a90056106c1fe81a1033e4f2c00c83950f7a367a171cddb07fa00ac20d8b7d042220ac3f1801900c6367c00183aa8373009c1fe416987fa009c73f407b83720ff403d80191b4501ee171807b0a9600ac20d840705c6066c0ce813105c206e444587cd0342066c0b4821885c7182c300802b0896314c33681b90342066c245832f0122086214fc009089908663d983fc83731804305802b00021132073c3fd003e380203dc02b0c0e17e40cd860b0c020bfc226405d960603a44f2402b80ba140c015821910363c0a015c02b00ba01ec6eb8edb0342066c0ce837b06e6039c0dc8e7d05ee0ba44f083a48373017476d8719053e3c0a073c05d0a06085436b8f0880f706840ce81b880bb0ff400f83fd0a06017410c807b1c2e0d5c0138f1c80f7017403d83570bc901ee1fe80271025017e31782e280bb06840ce86d100ba017c0dc8dc880bf017c02e85030c0e06840ce8601005601dc6ee8dc1053e13c403d87bf07fa066c0cf841f1416039c59d405f80ba06840ce802b00ee37740d0819d00ee140c1c0837b070a0dcc00786d71b9a37a420f82130dd50176281805d0842109c79c802b0dad01761fe802b00be039c02e86ee80bf06740cf89ab0342067c4ed8059123d01760d0819b033a017451c8059128d01760d0819b033a017c02e8928902319243ad47bf9bd21b5e30f8b908da3140c1fe81a1033a00940138019005601dc36b87bf0da237446ed8d7f000a2f4440846d185c2066c0ce8421074a0ff400c802705d2084410a8849105a367c6c686d11b5921261fe80251d7120b60028e9d17a23aa236bc1a1033a00ac03b83fd0032067c6ee8da3000a)) (q (ReplayFast.packedGroup 6 0x1b5c336861f0f221a9c259872b123e0b5c14889730b36016406c85c90efa0c64408825880b31b5c336861f0f221a9c259872b123e1d5402c837906321c2c3be86c10c29016648f861f0f221cac33686a7052225cc16b805904b33c6c14a40598c3e1e44395853b0a8a15243aa85210dae166c33686a70966247c16b86790eba05043be84f500b203544c482a30a061c2c1a386af0622354c6aa8c0f18b2340c50b8abf1a7a329c5a1831704b2165c13e431192921bb40578acb159a2a9c4d78a6114e62ae45438a3f062a096413ec49705760c42057c195018628045108a1f14261ed43c385e51205016612b827b04e209f44b48949015e34346098a1f1782266456582c5007e016418980c311c502be3db878711fe2404482889f0fa6135c05789af14c229545398197062a0b1443c833f159902be0618a0113ba24944e98059094a02ba4b4cd5312d235546078bb518b2285c55f87b7062a0b1419f8e85035d25ce16b866d123227441a4831901aa1c0437e89518eb617cc56d4291852214844e442919396247c1498291017e1b5c336861f0f221a9c259872b05ae19e43ae89cd0b3603643aa85490a760044265861502821df414f85810e7e10fc35786330dfa1b140af895101aa0cb41a3889b0dda25262c8858f15951bb637684d6913731644b98d53168635545da8a17181e096c18a85c1058a2522376c89b1146241c4818787169e1bb46b3473f8e160dc417b429f8b3615f414f41418cda187c3c886a702821b0439f49cd923e0a44336861f0f221a9c39582d7123227441a480d50dfa1ec24e5c5f3139319b430f87910d4e1cac48f82d7102218523d9c58f0f65271618c93e8938323042b880d89373411c10a90ee910b2214740409b91ca108c04d88830fba36824dbc63503a1027e004809e936315e4209847708d61334267818f0a6e169406c49ab896226a62a283fa934f1e44a34435181260d4404a48d38476338c4698b32934727d407889c889ff450c27f914692f312944334977950a2afc3a28ac489ff13fc8a249738326065c4e049698332065449949658f4a1d6c1bf870a893b0cf424e495184f607f24a7c25b007239ba4a4c7b51b7516e62db85b917650b762a482dd0eb50cde5b5833b066e2dea1eecc5f07b9248e4a4892312f9252601e803913fd122e4a4848b1fed25260ec81db207100ee5c689cf0076254206dc32301b5251e019825d00fa02b213fc27f12ed146e2fa86030a3525062e78918926311cc1f083c4925310bc06c491f8c3e2d6248cc66d179d192e2b685f50be22dcc209866f08a903be23580ee856b0ad4103846f0c9523be2138217177e0e62468c45b023d230626784cd1177144444ec4df01b1226611084430dad223615086d6910b106c36b48618c221cc2428c60f0e6112ae25584b9012512062378414863b0f2460e83c68357189427181ab07590586a1d8751063a05821d2c481074921361248a26909317142c2482d8e22402a40dc7192011204e38c8ffe8fd33e6c3e1c7191f251f063888f868f7f133c3dec4cb079628242e38599156a03623d9c78b274a135a151c31905451e8e2e384a901b11dd630e93ee8a2f145c23b83c48ea71084517473b913220f45e484088df3109c10a86888deb04e4099831d11a11bbe213888c8dd718d40e946db8cea4fe2257c091095e02622adc427042e156a0c7c133031e04da368c4d11db118f69e5863c8d9f152c6b946b789a20e3a348c41b12850b462bc82d1099d1a3628a81068cfb1c5c38993268cd7475c28a93308cd3139476c463d905e39ea168c6110af20b442664107820e133a299c5770999062e1aa818a854b0ae40df82a489ef065c2c880c309ed02c6251803d0c7e02c224ec5c101121adc3d1408d811a022419e849c88d3126435a808d27a211a219cc3390b7e05e2085c03b057614cc085462986da0de4129460ba83a09ac1b682528c0f171c247439d86a61eb2060c4df0999016e02d80c11ef1034658b80d106c50da61ce874e86cb3c7c1b28369021b2be4086460189ca132a2fcc3170d9d17962de84971175175e0ca8597274206ba161c2c30ea516ae3aa80d889070fec24188ee8b17172c0c6437586ea41b410a91ee81d303a415d810a8b13064c24d80830b0f16fc28040a98c0617ec0338c09015211540b280150cde2fca08cc2dd0a9204620c7c347031d062e2eb818a8b07168425880d88aff12d4054455f8abe15fc4e980f1139915fe07480eb1705157e57589b701da2b822a8c7bb18210d8e25383628a9f153c92e821520fd153e10982112165147628893850b9603f2281c319068a0352275c21708461ba42ab41fb83f60fb406c8511090223ba273c1df135230ba264c45b046e4f22257c4af0bbd128631586170df11276a1b817889174acc0ef923a88f319f40ec81df250d11c68058711200511867fe83d31ffd112e44e844987ae0f6495f443d83b23e9a216d1a5235613fc8d443fda5321c4c93f43bb851249fa1d5c2131a010ea617482eb245d0e9623880d8874721cc3f4438f871e06b20c4c18903190e864bc814a8717109c84c4385a4721c649184381a0fa107c840437b8e2e43221bac211042641d2057c03d015d0dce38c909886c709a4056435f8b8e23ba1acc63502de28242e380d880bf03f4081854300bd0d5e0bd80fc8657) (q (ReplayFast.packedGroup 6 0x1da406c8573123227443d482f6811302bc320852909fe15440fc80c3047a2dc201dd0d9085a190201cc7910cda187c352891f00b20c8439582d70cf21d743ad82dd159e2fb430185f30a420a9412c840b013e10fc4218769110e022401c93f500aa15440fc86af15b62d7c3d88777012e0dc41a782250202157c14980eb0076077411d846481d73eec7bd813d1f4d00e644381d700aa00e40868197007e03ac0c5828b03c616dc24b82e3058a266a0f1cabd03c6352a162c1970b6e0b8c56b8c6d0b22030c042836485172b246b081e3902a078c0d7418b932a2b0c6ab8d511a7e12943db818a81d700fc075410d83ae015427a84a5021a26b450c8a1b142e28443dd818b8b6e175a086c4a5033204345118a1d05162852086c03d01d718fc81d8711205900e6443803909ea27fc5038a01140a27f40cc8310811309d405c80d506aa026201cc197110e022428380390c2a18cc5af4089832e221c283803906aa062c4fd82ad07b900e601c8d0512fa340c67c8d0718862cd43dd8597011100e62c880c30072260c6848d1719f6311459c87b701130cf4075858880731eec01c896712f6251424c833d011225fc0cb85b701d6140201cc267058a00e457f84a70219141e4978aab15462a9c5578aa50623129c145c5b708f107e62a8828b12a62e7c5cc8b9d172e165c0fc428b8622141c25287b70bf2175c48088db05162ef42db8bac8623255c4aa831112b515465288a4f1256294c52a8a590b6e125c0cc82e28a0f2ee45e08bb1179616440fcc5b703f113d649289151242247418889268817187c3c8891f0e560b5c3ad866d0d4a13d43c0840b013f247c02c83210c3e1e4439582d702be027c19f44f5854a187c3c8872b123e0b5c3ad85f306921ec43698526854b247c30f87910e560b5c02c866d0d4a1d6c3be84f50a0e0a92284ca830e8a2ac2152c91f0c3e1e4439582d700b219b43528acf0eb617ec2f9891909ea0a9419081b70449141e1b8831a89eb24643c8866d0efa247c02c83210c3e1cac16b857d0336057c10e833e825b04b4443445982be1132152c43f2841045e291835311f2241ca0c8855114e1e7c08b84f5032603c40bc82e30a120a9422c8c5689eb1edc5248b5d09ea2d0208bc7b7194a2a3c27a8cb880e70c8416b80d5065a01cc072811706a623e448394190f3e351c5a88c65011205e208bcc63169e359c24e8d4480e70c8408b829300e502c613480b081570d4c0708901157229cc49a8a3f154e1f4c044825b094a02aa15cc32105ae035419685250a0e2d0c6a98d51194e2afc0c987b70bf2099c15c83171d09149629282b90b561e7c5628c5d1aba356418b82a510ae06542a845ab921624344398857054a29c40d78c5a8a4b32b45898c29093a3272283c32105ae035419680e5022e02fc149822500ae01b42838a8501c232aa283c0f10572252c51e8b49168e09a445744c98a0e2ed45c08ae901e21322283c5030f3e242c4888873103e0d4c5e08b8915e205245d880f10671140e5e18bd317662f3452d85230f6e13d624c85d689932eec5748b71093a2ea223cc52305c510a629585d686a7163c3c342e38f6e163c171433f8bf6180c226431584ee1c2a189c59b0b0217d422642f58642088414a42e390ce21cc3c342a3833214944bc429f8be2166c56d427d81e2023212cc353008902c615c81bf016107f6336879104ee066c06a87810efa1e9c3d4856b036a180c37f875a836b16ac38541418cda1e443be89190b36172c097858081db166c2e280d881b724644e887a905c50166336861f0f221a9c39580590c920df202cc91f0f22187c39582d700b21d6a057c8b71242245c044891a8153438487290d90992437a023c047085203c407689a080b3187c3c8872b0a7615142a4852127721b5c05489190b36247c336877d0632016435384b305ae19e43ae809f01b6057c22681410afa102c072873f0d421abc37e86330d8a026415180d5062a0cb402380af112e0a4c00181fd0abe12fc38c801f08f21fa2057c0bf052a06d4057889a82bf00440098294828314ec2a286d70b3619b430f87910d4e12cc226857d08161cfc6f1863317c21c648d78029234102be4a480ae81531b5c336861f0f221a9c259872b123e02a42cd85c901b21d540a0861481531b5c336861f0f221a9c25982d713a20d2418c80d50e021bf456d85f312c9016630f866d0c2a19b430f87910d4e1cac32480590f0205043be40598c3e1e44395866d0d4e192416e805909e602a4265891f0632187c3c8872b0cda1a9c32486d709660b5c33c875d04fa0dc41a482f5068e1c2c4c489190c6618c43ad859b0be6160421f815f068613cc0808259062646a213ec91f0632187c3c8872b0cda1a9c32486d705ae035437e895109660bdc008829e84b314842a2831481531b5c48f861f0f221cac33686a712e60c64324805909e60b5c14a82590a92004c13e86fd0d8618cc31880d50546066c1a3810101510c5618a80f101da26fc4de89a10622271a18ac429062a16ec07589a313d227ac4f987b5092e175a18acb11161e2c6c188c5b7092e1edc2eb42918e264b42054c5f309e60014054835109960a44188842d062700a48e443118a0e4a6c00d901c852344c400f91dc84fb166c259800b089a15f439f4259923e187c3c8872b0cda1a9c3248bea80b3) (ReplayFast.packedGroup 6 0x2a404f891f05ae0164190804500da0fdc01f84310bea2b6c04086790155011e3c8866d0c3e1a9439580390eaa02a404f891f05ae0164190806d07ee022404b8adb0c2a18bc5fe841b041e19e4039804701570aac08e942080e74aec955816721fd011e04b802922464cc49a3823d08be29ba01fc61f0f221cac48f82d700b20c8433686a500721d54054809f008a01b404086150c5e0fdc03a864d021600ec33c875d01b216b405c80db0b9215cc096803f000e015422680570432087419680470572045c055404781c21edc039403f80b21e44336861f0d4a036c096803901521cac3aa80d90ae615d42e4854b017216b448f82d70642027c022806d01021edc30a862f07ee01d43268bfd021600ec20d820f0cf21d740788011089a015c10c821d01c20cb401f804700e725dc1a9858f01562404439850911b6128c1518938808f41048118ff9184a40aa01fc03f01ca04040238525022e01ca023c0e112ee0d4c05589010a12236c251803d127100fe07080970232011c49180eb0156045c057803f0a1103c602c87910cda187c35280db007202a4395875501b215cc2ba819d123e0b5c19082f502be0c4a06dc7910cda187c352872b00721d54054809f123e0b5c02c8321008a01b406c80b9012e185431783f700ea2ff4085803b0836083c48c80db0f52087410d810f089a001c008810301e204340b481d9004e452a0b4cfb11f6e059c7c4410f8f2219b430f86a50e5600e43aa80a9013e247c02c832118750436013915081e3450421e913e81730fdc28285cb123101b625a827500da02e406c80d5030a0262040c91f0c3e1e4439582d700b2011433680390c2a18bc1fb80750c9a1a943aa80a9013e042c01d8679014a03c406c85ad010103c633c87910cda187c352872b00721d54054809f123e0164085803b0c2a193416b862f07ee01d402280a517fa18e424a85f508622b6c0448777012e04346b08c6d196e2d6c6b880f10e8a1272086c26702d21bdc46f885d021a021635a80850316034487e829303b243c2052ccff194631544c980b11a95020601c861f0f221cac33686150c9a1a943aa80a9013e042c01d86390102345c4cd8d611aae31b42958497007a09940428367021e02b2040c791123e19b430f872b05ae00e430a862f07ee01d43268bfd0d4a1d54054809f021600ec31c867904ce12640a088df10ba05a4052808100220224049810d03171ad404290d082d3261c4cc897112da0ec40df86b5253d0296133814111be217446a93cf09320294086cc5b18c63124291803d06cd029624c86b5010a119c0528401021905263c085c90ef9050624c86f6821719b430f864f0c2902a61fb80a8813f12a43d18169123100ee30f87910e5600e43aa86390cda1a9448f805906420b5c33c875d007618545fe83f70c5e193403a80a902821df448c8045025a03b42e28495096a147c072809f01ea0d1c06a8257021605245dc8bd3173e2e2452c89d70f6a14ac15d8bb10b7a13da0a4c3530bf2294a085c8ff12021ff446d86f7173a27544ac810b1709050631c86790eba141412c85cf0f9e036428f8ed9092a12d40728887013f027c2ec814111ae21cc3c38bb10b7e2bc20a0c1410b7e25545bb8bac82832bbc43f8ade813f027c5288b9712aa2eb45d48bb10b2e14ac187409f8282027c5e58b79011a2bc20a0cae916e202345db409f83160d4c17188f90a5650645728b6d15ee254a01dc0390c3e1e44395866d0076193430a403b813e1e4448f866d0c3e1cac16b803914d2128403a86390d4a016433c875d011200ec24a84b5028209640c5814917562bac5cc8bb5178216fc0cb4149829216dc2dd8ae68293066423c8bb117962e7c5bc8149076211a20cccb8115d22dc45d4827d176d062e0c98199127d050601d8495028200e4250861f01121e4448f866d0e560b5c53480750c721a9402c86790eba1df4022812d066e07742dc84c903161edc0f1874514962dfc2148b8083c7140c5dd41dd97562f0c5cc8bb517822ef41ae85bd032f14ac171403b8072128430f8663011200ec0a087910cda1a94054891f0e560b5c53480750c5a1d5402c86790eba03642d685c90aea1df44438045066e1324226805700da0bd404b80bf032e2eac389898c832f062c0708a5b0e8a292a0c5cbd30e8a2e2201dc791123e19b430f872b05ae00e453484a100ea1a9402c8007002215fc01d41418072128430f80890f2219b435280a9123e1cac16b8a6900ea016448c89d115b60d242fa80db043209d42268007002200ee321855f007502a6336829e81131e44336861f0d4a1414265814080eb358c1a182ac8077027c01c861f0cc618b42508a690f2219b435280590e56247c16b86790eba040403a877d12320b842a5859b025a132c022803b012e02a201dc0790c8200ec2dc80af0292022429487b7092a175c2a84045868a0112044c641015e05240448529017e00442a880e1021b015c2264075899601d2075c465015101d648f861f0f221cac16b805904b2025c080809f0072198c31684a114d21d5433686a508360c8410786790eba00ec07580d50f520a84112829300ea022487090e5184a437a075c7910072187c48f872b05ae016404f866d0d4a0c841b8821d161617c42fa8458813f00e430f87910e561d5433686a5123e016419084310876)))) (q (q (ReplayFast.packedGroup 6 0x144428580af0822184c67e85110a1602bc0fe8412882303bc0fe84108107020c85e821124d9020e10a8082870707f406c83830825119e23d89b088c30d4405583c6831f16a40c7442f8c4a2b442ce93e68743084c1d0433387c20eb42548cfc814719d4077806908f62a8419985c50afa028c217800704dd11669b393690dd24d8a228c62d07ca186c10c443587ca06aa18dc34906350dc642087e3271d09be1a880bd04de0dc472340af886a24a2037c06f015d113611881188893030406c414b902e052a21ecaa10b3601a2215cced0856098a217c47b0a2e10bc1e2850f01b110ee2718038885b03640ce8513099d10a64458875080e13049c542f591160bd20d7c635099606bc267440b8af20af21fcc65b0e190e1e213838687ef109c0b943dd931e4baa0b9c17307290f0e10a869c83fb15b40fe43b1887610c406c439d8dca0e743d686df06e239021d0c1df27510e6e3e28394870f4fec127425784ae1c6436c4367842a084c83e41e783ce07a406a436584224f143e686cc86bb21042a593cb1ae50d660ca859712c10d563c9872c86a7156439d84c2869f107c74483f8868f084c9d4433d8e26431a19cc61f218e1c4c84f4337804200a48264313989e04da188c7132139064e0c98195024d0c3e18783130622007449b4311861e0c4c19b801910890c3e19c8835061e20343f886a300020c44210833d126e0d049e5882f072a0d161d984048683183c415884116fa2674244433d8842183c19e896303ae21040e8823109110ce60148937004a0ce219ec60f065b10844ba8b7c861f0c3c189832d00020c42196c32d0f1e1e7417487f104220c3c18980030f5e203a19dc1d7046226da196c2d106590ce642283378d1a0cb648488208627186430f90368623187c30c90c2861f18443078017003a28d443589368417084410542f7870e056a17ac8751cf50b8e1a2862905ed0b7621f8a3283df07bc0e842d9842a298a162c423027a1fe215dc3cd08ae0f0a15cc01d00523f82159c71324810aae23e80d8854b1c4c8f642a38cea4f8a14fc3e30a160f2213ec27d04eb009413a427d84fa436400d8f8a84fb008400f827c85270b645b2428b83aa0b3c605869484fb005c7df4275803e00647c8426d8e26486a133c713245109963978705078d096e138870684b3117c46942578cba4b0a125c28912dd08f69c893a3277d08665b7865e83fb158c06c41f989a200e20f1c6310a4d077639687330a823d220dfcbe702050666096839b033106be2cc8ab506b106662fa8482832f300401c418d8346122a0c5c44908c1039e23d80e6814317d405041858c5e20720bcc37708a102c61a080b082d312944a3415f8c6235a20a0c5c717ed04be2428de2825b14fc2c141198c5e20da08bc6330495043e3a189b6821b107c1098e81271615344388875270e22cc9e2820b04121a240d481ad0662096c185878b057e3a12085c51b0565040629d80d881e312d413740ed946e4432075c9b90422084c82840d187aa0f4c06840e5a1120386389909281b7414c389904a8173109c22340b18b8205e2057cc4f0d5502ae29c84b901b100ee0498487007502a63898fa2814b14ec395409f8072115204bc713261d023629f8038811311fc3b440858426107c61240838426420a040c3170402165c1d0405984da0942023c4cf099613740ce403f833a133a01dc47501b100e63c8861f0cda1cac02c803904ee00ec30a8649131100ee48f8059007209dc30f87910e560b5c19080d5008e0d2448c81fd277219243ad8acf0bf617cc01d803e808f19b430f87910efa1e9c023406d9f461c4c7c940478c2a192438586030eb500ee1908293099608947a9858080731e4448f866d0c3e1cac01c83f70d4a1d5401d81490f021df43f6837100b20c84150804705260892023c32105ae00fa022c5cb068e04bc0c6403b923e187c3c8872b05ae016401d80bf064200fe0db8294807b173c56a403b80720fdc336803f007624642e78ada807700fc30f87910e56247c16b8059064219b435280390eaa02a404f804500da185431783f700ea19345fe810b007618e433c875d01da17143bb812d092a146428f84bf1db2039401e8047014a02142c8808301ea022426b88a51142325446d8081133631b44a78a22811314bc2958a068107025c04140859a0e355c65589970162316a041c1950b22020c133814111be228c26b852b189202144c3408396b6345c4cd8c6d1ae20cf4041852b0f6a161a023c0e50cf2165c0d788f911fe2404a0c889f11b601cc040804709ae176c2958983188a2bdc59c40479a7e2d1c6548047132901ce1a3831a807b039403980f5068e061c06a807904ae022455e8ad715b22aac49c8ac3136616f4295803d0b1e0d92044c6f711aa237c46b890700a621cc046835301120292046c933124602b2044cadd151a0cec2de86b10f4101ce04b80730112029449d8ad7010a29da044c78706a617645618ab714e2023451e407391f22404a0c88db00e6020613386f680e72af45458a431272011e0418338807f187c3c8872b123e0b5c02c83210cda1a9401c87550152027c022806d0c2a18bc1fb80750c7219e43ae8081007e12542fa843115b61ddc096804700e625dc1a9890111b650840cd82570dee2b645458745159101ce3c8866d0c3e1a9439580390eaa) (ReplayFast.packedGroup 6 0x1a42b9847b023a162421883b104de143c04683c480b319d40348573087a11ec0de811d00aa03641f783c50a1e1c4c2bf405588f60fac25a83c502ee0d4404a80f50302016402a4509a5d24bb4284909a886b18c43168675086a2a8420a85930e4e076c10e85888b2700848844435886a10fc39381db0b130ba4389834726cd10d621f841b25d24bb497581db086908763c886d7181a08744c445878aee161c33a841913ee0f0423b829c8b0f142c36445838cea27dc20c862b08ce132422a87810ef617c41a48b0a8aff00948ee44ef8cea06c4277823f0afe4cd428b821327724cda2bfc2ff004244ac28b8213277244b2280c2110a0206b2284c2110a2d13be148821f05fe08fc010912e852308fc148933a87e7224c1b4873c878f13bc01c4375878e3f6a1b4c08515510a962728038810b0da4042826d0ff60dd415283f3003a1c4c284921287e747f400e80071fa90dd6136808506d21fec152857f0b0e0fcc3899217242618c421d83750a4648a21f9d1ff23fa0fcc318852306e90a962bf85830b120f4c4c0863306ea116c3a9801d0549162601485838afe160c2c3c9810c6a25722c1c5830c6225722c1c3750a2e006c10882a5895a1c4c152457f95e648122afc56f054113ae0ef84ea8983134408f43f38876481a1e3c00120e50da604283690c5e00a44c043698c5a2572026cc0d0a960132042c085098202141e340a582820f22042c893010a09b42af857f014a1cf214ac2110359029605292f10c4a138c69793e309ea35049f380110a2614343b9800701b22614568873307e60a541d68379083634e433181d70b0647c4905922d2292116c1b445838e26160600e8fd4814b18949f184e31a824f9c2b78773014a147a2bfc95d0abf1cf4042855186660f22297c15f1176067a28cc0271f7510a620f842887f3090c68f42c183ee04641f8816d0c322fe43314271825e0b041fc8a78810b224c0424207933e21c441e8ec8810b1cf404284c1078e0216138808504da081c8f89213244e4ee4914841f0a5e485c4cf93cb0da90a967ef800120ed081e9dc808504da0a941038519058f18f436a427184e20b1c260452983ee2eba163c3c704e314a43fd826d06fa0b1c9099229242e107c138888b0a42482a163c2070c320bec163826d06fa0214389920723fe107c22d84050a9b20bc36a4529810a1fec1368bd10a5214be9098a4d245114a6103808517a209b43898a4d240d0fa606c83e90175149690386e92411148e10985168a43084c9e287cd0f3206b228dd2190e2e47fa28bc1db0f924eea21ac6e9165d02164c08085098202141e341ab89c606ac6a083ad0b8a2fd20a0c3e50c36138c21a8ced02820eb2283c4e31a824f9c2178848810b021413687fb0a0e145c91381db1a5e4ee4916922909d6003483b45178e22141c3fd80850a2e09b228cc713240d145e28b8713005247fa28bd3b91a5e0f2490e9221243e076c275800d20e5141e3fd80850a0e0df49148d2f245a084c9dd883910463394284c0071fbd141e04287fb0e260df430d93dd000e481c1098fd518664822280c7f327750cce30d84e30666067a1e4c5011a81021604283c9098348bc38b920a879302141e3c713153d02ee1e383c8810b02ec0429217005247ea138c67f1d9248b2042c0bb04e2081c13680850ff64ee4389920523fe481c0ed83d303490216103826d054a0df404244ad9faa000483840858cfe1c4c8ff9207010a482205dc893017647ec9118445004a4632222c51509fd02ee05d82078e2647f205dc20727720a94138826d0e264814901920703b6084c05d82f484e31c4c8f942078eba09b41be867f040e1c449168e8d1d2247c48fd92132452084c086841f277613046a742078cfe0df4103827106eb48b4163c713241109c613891f524220684012918684e305b422b826d04e247c48fd9229042608dc163427182da115c13886e30e26222c3e691f3277600041ba4271a3f2487c0d080252315081e10387131fbe006c8fd4207a3e6006c7ea41b599da32d42e683e50c6a18944db88310cca09c45fc86cb095a06d41038445075912860fb83f10941140e31781ed0cc22e9411745018a22142c31284e3085e0ccc06c43c7894a0f1a27fc7bd270909b6136920089ef14543e844f58aca301a26fc6b90e6e191226cc21114050e462c983908993105c4fb8ad2819b0a2406644c7898a1632080c5c50201127624e928c89873e14809842120510cae195813889531c5c7d244a58a16098a251c71723d5127638b92bc8933084c108909e8313062407e4497884608540d4882b27521f8c41780630246101a245c6330a4d119e48c85d3059111261f580d884d7181c267422784d609441b682268823291c3f98c2e82430c7c09040f78c4a138c6a080f707590f2e1f983ac855711bc15540ef879603ba1f1c5130306017a1f0c57908264e1423340c18ac603021e5c4db07c613641d640ef879603bc20881fd08ee11221e5c4690c26132c26d84df0faa0f8406c84770795040e2458aa080f701ec08140cf819e04da16bc4830eb60ddc16b89a489072144241872a808709e425a8067008602f224ac0690917184c5c94487a25a1ba489542eb85d60ba417792da85d747fc175921889070c943cb447d89c6131a23cc537113911a6234850b08d622ec0fe84cc88d3)) (q (ReplayFast.packedGroup 6 0x1640008afd06a61766976909b046e10841088d0086bb0d841a9835d0c564b441be80010a9e0704295c2f525a907069e287cd03810d761b0852b00024b5c84b823708420844322835d041114ae1a992d086c314ac1b0805506a617e42e343618a560d4c02a80250b8e0d8438985d88a5701541a9852b0b63006c01285b08bf3006c012902703423f1a2ecc66b26a116c62fc90268a570154960867f00aa0fcc1a985d900024b8c316837d0eba08dc84c82112776009442088390b621f8c9e588c3084e0e1c3c6868907324e3c295814382861eca2ecc055259d16c69a6932d034247521a9c71906a51566108869c86a700a402a83f306a600442ac85d9111d156602a83f306a616c432680090ca2156400d8ffd0c8a3dfa326c05507e6000c1a945b18036000c800435386a616c40ba80070c9a006c0068f7e8c9b19441088559046e006c1ff8d9d1ffd16c6003864286a716c432683530bb24afa1a9c64d0c5619c42ac864f152a3a04210835300360df4803435380020d4a327c4d317b6455a326c64d0c9e196e00d8ffc8ca3006c804464f80363eac7ff84d30c5a0df454a90068c9b156432692bf259205b4000823708ae177484a464d8ab200041a984210c8a3a04269915e86a7415484b84d306a519161088be3185a4eea2d8c75d22b24b0496785b10c87006c80045b189a618e40009099118e0c3c2318bfc86a718b41f8836109e60d4a21cd0010002426202cc0290042191421c805500b20fcc0de86430c1a006c00385b08c93138c76c46458052008432285f70871191602a805907e610e4010809f037a190c00d80250c1a16c400086490c8a1c4c33491308b633e6c2d8827c8c8b0844210871321a60a2432285010c6244ea324d04f0b624112322c9750359190e38c84388b63145472a443980aa10e43218021220e443488581db00b20fcc10981a910564f2c41785b122123b6473d84e32205190e02a805907e600842d891091caa15ec31e81e300524412320c66d0dae269c20d86e70fdd177610883fe887319fc01484390bba00848879105221a18b411b8213148e210441c882319ca3e4c0038a2b220510e602a805907e610e40108895221218fe2bd8e550c7b274401e89188c131b9c35d45efa786291a2eec0550042441a2dfc8952211162e2d885dc88cb2c8c58a41c9a20e015404f40db89b610b202cc02900360162036d3850a2a15bc265818900be2d341b7858a80b3008402c806c819b1454300405980060162046d0db0e26439a02cc007004217fc0e48021011a11943288059019a16fc389802521cd033627a811d270a1454222854b0ade132c0c4863100ce134408285ef01b610b474081db07d6106c20f80cd078a08748864465839200840468055023a19440b6808703e6115c076841f0426009423293e48393008402a81c88c0f1c4c88345f9a03607cc7e345e580be132a199c62d0665176e38c805511c117663388bda82eb19c40ba45d78c420eb22e9c61b0759172e3e688ec8b931c4c9aa45c78e264cc22e0c6311a5d16e638993428b6b4004389902a8b071c4c855408d8b7202320e4d107013f1c4c8934055847e027c02a86f300aa027c9224055813e160c2da80550afa250c3b481c908f600a454b4055847e16d402a809f0e7116d62c1809f0b6a1da44a1857d08f6072401492d08b6b08fc02a809f2405160e11f809f011903ae00e8fe2813f1c6404f800101d6006c7f140eb8052027c2e080eb0ed211ec04481b300021c6496a8fff25ae084c619443580e250ea075c0eb013f00a42c1809f086a1da423d85948b07027c38c802121d510d604f85b511e1027e01484350b72027c5c34435805217042dc876908f610d42dc85c10b06000c3b4847b0036204a2c1c5c1128616e43b4847b0afa022437a817b0422160c01291cb0a2e473a2c1c6750b0606c22e0c5b5112516fe01290da8b731c642dc45bd80363ffa2ddc841277516e63888021222116d625f85b48b6f1c4c8ce414787de051a2dac71900aa16b632992448b57000c81645a9800640122cec0032015166e0008fac887f10fc7a9821d2771165e000900a8a1f0f4c1cb431186224312218c711214509862bb93e6822713441ef40e7a0622c94817405580520152051c4d100724bca033c50f0226062202cc9bb219d0156218805504c2087c02c8675023a028c2cb8aa1001a000421f806701ce006c80a40e780364044291901280cf000423d8aa101ce019a2cbc05500b203ae000802100361f0a073c1db03b21a5a051c4310c5a2e82033c41b0be6019c04a83510462143c1e283cd0c120e5414b87c710dd0156218805505fe087c02c8675004206c49dc80eb17ba145c2cd4055886201643168055043e028c00d87c10422145c40d40a380361a5a04fc67500d215cc21e847b1542028c0dc83c480ab10c410f81bd0cea04742cb8aa108f610f4034857300aa03641f783c501ce028c04f459b8e2244d22cbc431043e165c01080db81b6270c88740db8a2e084406d45978c5a00842f745938e2642d22c4c62b268d15fe80f800322d91426091806289df00948de42b5856a00e221ac719212d10c65c3805885231c4c81141778e26474202cc4ef047e016414840f58e26430202cc62d0c6219d421a8059154202362c980210b690166284872703b600842da80590cea) (q (ReplayFast.packedGroup 6 0x6486d4373a5164bd41adc1f1172a359408c428589420b020f1ccb519da03de2888aad08a603da0c7c15f0c360f9465a8ced0a2222ec1d283ad0ace063a0edc70f251d071631886352515070e127919a825311cc67e40cf819e1c64073c0cf017e1bca067c0cf017e194a067c0bf2489033646488fc817f02fc07380cf00aa17240f140bf805204a405f80cf06e6039c334801b0b5502fe09480cf03c60dcc073805507e60ba400d802503861c9c06680bf0afd070e7e591db000e00049ef91bf20d2152c5a54129819e078c1b980e700b2070c00d81290e4e15ec76c938502c2000480f41298036070c06781e306e6039c02a83f305d21c9c094916d08564e1428a8d410a962d2c8b3412985d2006c1448735038a4e1428a854b0aca15bca1084d102521c4c2d041c58036407c99e8001007210ec85884d109124c2a0e1c0cf03c6039c0128b04819f070c067802503b6078c02a801b0e26071414293850a2a15ec1f982e9275208443008fb900024172142c01b005245bc0019022838b3f3c00191468387006c06781e306e61c4c8bd80032065033e01280cf03c6076c3a78829109e209c9c3871305120dcc02a9351005219ac72a835b07e5033e29781e303b61d3c414884f104e4e1c41587f7051201541ad81c507e6070c2bd8ed9050a134417080ce8a5f078c012837300b2015429783f303b61d3c414884f105620bc3898289038a08c40e1828505c2477460a875108ae32f20e2c827270e20949c181c505060832297c1db0e9e20a44278827270e0a241adc2e906b6211a28bd09500023ff227bc59b20ad10ae82d80011f69078e01281e286e315ec76c816189de05820f1c02909ee039c02c837103c610ac28b91b3236e076c318812f0fa214e429791ad065a418c000852380363f0228bc059088a14549c286310996152c26880db2592306485080010ca110ae27b81e30856006c2d2442b81ce4b4c0ed80550f12084441593c5275220bc170842b257e4f9c21d857b25aa125c1f9442b85ea2f8c5aa92d483c70dc427b837301ce016497492d125da076c318812f079a078c69792eb034a4b0a1b8c4f700b2153c1b885230a2e083c108801b0b4a167421590628b3b167428a93851efe401c265854b001a13444428ffc8b4b425c0008ffe8b3b145426593850aca167206dd3850aca145449880da8b3b13742ce842c86e3153c1b98517042207041b8454f89ee039c2a792d323664e142a585a5003614022d2c645258a006c00390048b4340ec00090c48a9f039c1b992e889ef0dcc02c80550a9e13da2b5d3b90f221bec60644f7a5ba46c496784f725c5153e2a780550ad51676131858987d60f122b5c01b0a2e084421c454f80aa039c96f43738e320dca280d09d000240121b9c02906e62e1c00684310422140428b87110b824c02280c0e70d350dce1b9865c885700047e043738856134c02a88e10912153c1b9448988420844244442b80361e0c388859c821b40ac00090ba81cf039c0868669085513be06e943a87d318b428883e88857039c086857b27ce00a4280805500b2039c086842b09de006c01287131f9e068481144ef9db213442bd800102da0584277856b051215d401290668aeb0844210944c8ad700948a1450180b2039c0868501005201640d385bc8a033b642bd800102da05840148025235d10ae2158029097e16c2215ced90af600040b0842b02da00a42e3442b804a46c20b0d43b0b4a05820b6c3f10c9d0436086801100b2039c086816d0052006c003901d085600947e4416d8e3205b2215c00d07ca05ec215856b0dea50ec2d285d282db04340b6800706e105b60038372821b05b4086801b03b31c6458f410d82da196c086816d00aa0dcc014900303b24b74968862d00120cb484d4373803620b2086c16d021a0dcc00d8b1e86e704340b683718036400a086c71902da196c014816d0bb61c642de837109a6006c3ae8d991b2a021c086900686e3006c7d543538aea05fc099416d800600a40b642378b4213c20b6c37101ce01641b9816d06a60704144800100b242bc3168afd217e08dc2f7837d21790706000909a82db015c0b681c12612459457e82890a024c5a0e0c4210422162414481ad09b2070441582e111161f8c5f18e8300c51626108842122d618b457e89630b7645e20b6d2c325a22bf40b684570bb10dce1b8805906e61c642a7c00108610dce333821108421c641b984d309130e640e0887486e7108410891570c5a2bf44b185bb22bd0dc602a805900520dc41b9800121710dce000837286e32c8c994917125ba2bf41448501269d0d4e000905881cf00a407383530666153c00380e686c308441b8848886a70d4c073800716410d763b192c881cf00a402c858901ce069e31684f5034e02ea073c58906ba0d841a986e106a619fc00d862d010e40bc2e580e68b130d742a7c5bd00360a421aec36106a601641ae854f15fa05b41f8800108ae1624327c62d0c9917e63bd803d0f01162631693172152084411b8d0108460df498a454f86ba025c95f435d80b201541f9836106a60d742a7862d02da0fc400084570c9a0ba4043808327ca107c52b454f80aa0fcc1a98a9700021c4c2c4854f0d3a1f3417a93428b130df42c490b50a020a94144916e86bb0d8402c835d0c5a0fc42fc864d89ea02ea2fcc16d08ae) (ReplayFast.packedGroup 6 0x14441df80d901ee0b5a0dcc15f03c5041e389924281df016408381fb08d203bc0dc8843093907ee0838059008a001c00b902a820f0164083846901de210c0f881b982d605bc23b81b88393167402c4189808a0722083c107008a06240e4c70f0e264b9a0c4c64900b1041e3878059008a0624083815f26b5041e02c8045053e18d4083871325c5062602c86af03c601642838059008a0a140c483ed0525062602c86af0c6a07ea06bd12703921c3c894405980b218c4222804500b2087c06b91b1008a087c00f910681af016410f8045013e1c5c00f8059008a062406b821f0c6211141494189843e103206bc21f0c6211148ec40598b82016402285c9220d016602c823f003e170406b840b091d035e02c85c1047e007c56084450c26035a02cc01f0b82011497291b1248609ac31a80590e1e4b9a06bc2bd0ada158c28a8189099614f406b81fd045a005423585888b830f842e085c9847e179a2e0c3e1008a027a1f0c0210b820f842e0823f06b3007c1ac45c1803e0114514840d808a18d4389844523ad0f8611f852e85a30b441f08579035e4fe42668511081a04b43a045bd95da1c5c2d8c71326b9140e8ec87172361127e33e92c0885715dc33a8635108614cc39185f880b3011402c8b3687db007c0e4429f8e264a0a0e4c1c921f50a4e8cb85a1234d0236149849e810f140c8ce4075941210ac512406d86661672033c67d08e50116033807507da16c40de829f010e14541428045270a3954265854b0ade13440c4853d007e003c03683eb078a115c204888310da03b49c585fe810f0fb4046802500cd01d62d8896b053d0116311866d010e1e44022807503b916ee91386e9245109ae28a826a8b670854831415f8c62057c1e445b1853e019c2d083ed0a9d110622085d682bf18b40af459b85ea45a2281c70f233d0a7e28183ed0bc1057e0a0829f02bd140e1f685e289b700940c743ed8042019a135ca0904d650ba1d2c41f145d071611d841082bf057c0e240f788820eb2033c0670c6a111407b83a507da436c00280191f250fb61d28635088a001438990e700323e8a1d2c3ed0c6a111400283a4880b002c84f43ed8c6a111400283ec81ef019c31a840501ee2f441e484db0a0643ac886853f2205140e26d863507922f4451b871321e614fc88c44db8c6a0f245e8844509b6140c00f85bb2321140e31a8445003e46d226dc63507922f442228713003e067e8f2919d0a7e470a083d3dd02be041c26d819e89131c4c99044058bce019c2028488891f111456044898c6a111400f8ac0885717cc2474405803e019c1acc635088a063a17ed2ff0e1e4bf215dc4d105f90a76389929880cf019c10e42858a2a001c72a801100d9019e033828524fe001c00b8fec850b1c4c94c8007002e3fe2033c067043b27e487b40458a2a4e149e38e5513f601143be406789fe03dc142842b002e145422293851fda3954265854b0ade019c268829d07d60f147408c190836107c844821d25110a1627f82850a2a007c5a2428581ee395400f80170e262d147fc8445270a019c265803f0a9613441f58e8118320f1420d841f2126087495c427580323fb20f8c713156503de07b80c503e107ce4458875080a0aec1ca40c5891203120f8c27503e210040f991a084eb03dc002827483e303dc3168285088a031600588910c5a07b40e8834b03e20abc1bb82cd05a61074a0e80c504a50a1607b80050a5e09f60d0827c81ef18e407b8359010e0b040d082850b660a1404382c10b350a1614283330342140c2d885bb8a7e46b22d8c087034246d2281c08705820ccc2818285010e007c8864285810e0b040d085b1050a16ce86b80171f790a162d8808705820ccc0d085b30a7e0a122d9c2c11f9a005c87145b1810e0b042cd808705820ccc281801f010e28da281c53f0032007c7ca43598c7203dc0d0842b0c7203dc0d08b450e26007c87f4317800a140a06ec31706b101be06e806e80cf17cc033453f8c6a29320d5c6250355120e3078482885f138c21744db89b622ea0ccc53f03310d7e2e2835e84e318d413842c18c5e0b02263c599098d16ae33689a68217131408541858c3a06122d0c1a3017d01d6166807487d3114c3df850b07d1167631a83c88aff1c4c95a44ff8afe13fc947457f8e2e2aca2a7ca6721d514a6316852887db007c1f644a98952493a1f8d3a90426084419c41c59382159c46040f781ee14540d7854e81ef071407b854f07e215fc38b91e28aff007c2f443f187e215fc00f85b287e316742d083f10e2e43a22d0c63501490fc631a8717238a29348f38617002e3f441f881f7172a046433282d31d85167600f85e281ef071407b868a8b37007c467457f8e2e467a254c71324f903de0e280f70a9d07ee0f183c881ef03dc0fd835b8e2e1c4c9b941fb8d5e0d6c0fd83ed8e263f3c00b90e683f7007c00c84a8831f1c5c38991ea81ef18d407b83c90c6a1c5c9b8931f149a122c9b740f788020fb40fd8cb519da063c07b42859a3a3f0a0fdc453153a18d414281fa8a9f0714297c71709ff1c4c95e44a18e2e4ada244c5150c5a13fa0e2c1c50a2a06bc20081f3250d114e2b38c06838b071435783a508560d6c2294473a5960dce38792cc838b07141d2837308560a14229d1b3003e442a215d0f7003e46821d2c3a51f26007c7e043a5802e))))) (q (q (q (ReplayFast.packedGroup 6 0x144017812d0e2646ac38b91eb00d2006c7e7412d80a200bc389918d2356470c4448841031e4f2c417804500362cf47e78e7b23ca00e4268839908420004835406d804211ec2bb87d680a300bc036805100d204b2036c06d00a30094297404580a20112036c06d025b1c4c01280a580323fe2036c713004a47ec94c806d00a24aac05292b90072134400090931832152c077c63d099d029617a80010f9a0f0c849406d89ea0232034c453011a102c01080011caa15ec285851107820efc31e80d9089e02dc04a825b09790146309802108f601a421e84150b0e15b41a884b503fa142c26e83c507de15141378f5309050116010847b10d62e4c308851108c2158c270806d082500be31a802f008a0ccc07740458b3a00be0108045005e121414c8270805f011401780a5236e00840288019201102960178b0d008a00bc010812d00a318642948119172a1d5c0a040458c6a0084022847b10d62e4c16887410c2214442308563014a104a022c02100a200bc02292e3259200bc0a392fb17a22a720a3d1b70a7e00649258005201101160108051005e2c340108051005e011454e414184920aba022c02100a20114002812d8e260064820404597a20084028871326b24c949ba853f24f500be31a8045005e04b4077c0ef028104b631a83c9005d02ee157817d027100be0178045158200bc022818e805f02ec022802f000a06e4135402f808a00bc05d8473028e493413582d125ca18d4000812d2145051e05d8045005e11cc0dc82d115da1c3c0008635249e4294096c42106ca051c0f940ef87d2008205dc02f0e26011438b86350f7e114c0e4822c811b07243df402f808a00bc55440458c6a035c1e480450d5e00bc06b842b011a46c48d691b3230a3b6426880bb17a246d205dc6e90a7e107c8c888ab001616ca046c04501ae2f44357842b011a002c002871323ae470c8f091e520d63f3c20f86e9042a0f640b9408d8d5e10ac389819f23ad011606b8635079200bc06b80450d5e10ac31a802101de395476c84d10176301478d800b001e001445e808d025a069c00c9004834f069c00c9000834f076c374841f1156085400c8f7e825b113c96292c1258e3ff484a812d22a902ee5e886af0856069c05d92df25e614fc92340bb9db21344357842b0176490c97086e9042622ac3238427087102ee0108ed909a23954288850b0af61abc31a84f5094a02ec06c80ab03920f342558095072e14141188871270e22cc10682e10efe1e140ed86e9083e1a0a0edc019200d069e72a863500323ff40a3c453039103be215863500420da4136920523fa3c6c9038525083e002c838821502e60f343264045808a035e0d38020808b00bc38986af085618d401080451caa3b6426880d7180a3c6c005800f000a22f404680ef003240ea077c14701de006481e8f870dd2107c10a88aa828f113c9899321215645a480b812d8dd2108c54040d7805e1c4c02286af0856035c98e8bd1028d035e0968bd11db21344357842b01ae49a49ab86e9042622ac32384270219035e72a86350032035c27a81c98a22142c01084490175035e06b8fea825b1abc2158bd12626495c357863504ca4c8437480190426405c000844f045214b485540458d5e10ac31a836904da484c78d92290b76107c005801920ee3f7c10a937f0462298a017c12d005e0114062402f8c6a15440968045004207248d881a7235a46cc357863500422f448da82650dd214fc20f87bf09ea4644285851101760364055800f07d612c44c5808d005e3f020e4c021034e1abc31a802117a2099438991d723c2470c8f2853f083e1ba43df84f5233a142c28880bb01b202ac00783eb0962262c0468fcf005f00bc506412d823a18d4010847b1726142c28884610bfa0e0a052c12d00db169c5684045823a18d402280a500da011602281c903b609f4002826a84fb1c5c002822c83b701140e48713000a06e20e4c0450392076c92692e525964c142ae82ef1696428c000826b8032402a0edc67d03b61c5c116c0192085076e00081db0d0207ee38b82e9219a46040f1c2110f5d076e000868105d21c5c9ae90cd182e2d2a0e4c0450e2607241b981b900022bb4387924f0c6a458c8528421065a0cec1b041c9800606e63878019201906262108e8917c5057e8038f7f200a085437483f6828f49d49aa853f26d9041e29f92fc808b008431a87bf0a22047427a84a5008a02ea06bc53f2079011605583508043008402285e680eb0f142b68146804301d41f080d700424a3206bc3e1008a01d401081da818b063c5604075808a18d400f848f008a0d6202cc02525190116022867500b2161c9e9404580ea01148938075008a181a03ac0750026016203ac04500ea2b8c38b8075808a01d42d892e680eb016403a80c5000a09f203ac02100ea18c406b8059008a11148eb800501df0064815407581ae01149558059008a0ebc03a801f0cd5035e0c480d712d6016203ac0050c6a01d40b740d783120164313875d008a1c4c960928325c64b7c00293f92002118c1ec823b070e002c84c405980b203bc06b84691086179a06bc0590372011407781c901ad03be02c815f01de0114083926883730ccc0dc4107808a041c077c05901de057e2348d4081df03bc2d0805902be01640f180ef00b2168407bc6250792138c6a0842f0a16) (ReplayFast.packedGroup 6 0x14ec2414087810e492c0438b0682af055c128418189ba0ef2043c0870046153a043c25b0372091c0b78181010e0004135802720be10847648883111621b43e6899f23320464317837d0462070a135c0272325021e0138086848f091c12d81ff04d6098c1378271005248c2138c713005248f2137c00104de41ec2108ec91106222c43687cd133e491c08c862f04620df4127924884df00041b8840106d2116c1748713045a108476493b7110608c44368119133e49d2135c1af01d509962bc84cd099e14dc28f85cd0c95096e53d825b03fd098e3458ac682af15e40ab943a84b7096c38787172499096e11f84a884a315e40b0c1610999091e0dc885f247d055e21a815718c2104c28682aa845b000484342278ed2023c0f941ff8cb21c6a0f9c9430afa1bd20f8c4af03a1076e4a1857d086906e600381b88217042c28f85d1026506e60dc80ea839318bc1be41b9800e06be00e8a7c834f0aac3eb41a18e2e49e20cfc7190de50666312860307ea1d5410c418f827a29720c0c01d004e3ef20b7c0290edd05b60b6870f0e2249c20b6d27d0e2a49ba0b5c54b27cd0506931870f24c104d633782ab07621052097cc4f0a0a1dfa05dd1810012433203ac7510175013e38c802f80421bcc010804f005e1c4c00d92ae805f00bc01087170281013e09a863502d601d40278021001a020c0068713005e008400b801122f60a240d68019104e4e1c1048231136e44c409791dc817f02fc36a416b805e008458f413580421bcc09a802f00421c5c0a0801b165105067f985a1206904d6010871324de04d431a807508020fcc1748713004205040b693a903ae06d4010816a82db0034041416ba6ce0e849b14141805e045209ac0210e2649bc027c635009e01d429f8021131d04be0bd84ae825b1b9c6254115804240ca088c69f04e1041e10883650daa109c43a88cb0fc61a24031839909a60202081c42102cd01f603e87e51b4100be003802e81fb008459440f78e324a4a017c719005d035e21380a48083035c02088e101b71c6406bc04100424b740108a88817f20bc4724041800e0102052c6e905b101d601093b90e9901b62d0874c805f0014010804f005e1d32027c02104ad01060028041009700843a6404586fa0b02020c02104ae00bc38c8711249a02fc9468bd1020d00be010871b00421684017803596524a12017c02117a214fc1ee4021805e14540108035008211ec08183c50332132a020c02f0a2a35040368035808a008401785150096010401a4045805e1454010847b092a01d40814035808a4e14265832f1df20f140c1851d278e04440278035055901060bd835718be044402082ad06960242025c02f0a2a05ac0b78021009601244db808f01f901b6022802f0a2a00849c2860109960d7c77c817b00bd0116010802f0a2a132c2678565035e01b426e842d04c60f141f58045014a190c94140a58e264aac00d902a808b00bc28a84cf0aca132c26e842d0042098c1e283eb01b60114005868d088a184c25b84b116c213442a581af014a035c7408c191c6e427a06bc65b24fd029601785151caa0084022800b099e159426584dd085a098c1e283eb0c02036c036868d088a184c25b84b116c2017c0b183cd09a2152c0d781a1014a035c3dc80f700363f7207bc2e9025625344028421098621b409a90c281af122406b801b1fad035e17489b50b05029614e839100ef38645ab4045805e1a3422286130a2a133c2b284cb09ba10b40108263078a12dc2588b6107d60f340d7806d03421f4402280770b42006c7f44077a54a3fc4954923709ce4a9a022c021005e14543e88e55099e06bc300856509961374131842d078a12e425883eb00be060434684450c2612dc5b0807701b613442a5806d014a01142d080d71d0230641c0908481af006c7f24045808a3a0460c8e19213d02960178515099e159426584dd085a008413183c507d6180402f8181096212e40d78e550fa2029403bc095044e094403b83790b3d029601780210a2a132c06d84d1099e152c05285a110be3064055c713210d029601780210a2a132c06d8e5509a2133c2a581af008a3064070408d8cae1aa2034c55d05de26d202cc8c90d0d014609e878c808b10041b4844f04524a5c845914f06ce108c09e82f714bd00be0178051008a01648dc404580a201a402280d7157501a6012802f008a035c0f84051808a1c4c02880d7094501460128045005e1c4c8d5852f004205b40524045805e0114318805100d246848dc8abb27ba1684313919080d30144022802f00d200945594069804a18c427a808d00d10146028802f09b614ba028c04500421f44288812f090a00bc15884f501560d4431893dd1db21c7c3388ed90af618c49ee80210fa21444097848512d6114c33487230e52023405581150f0207fc04a82df048e066a022c04501ee0144022802f000e004c03485a1004a4642034c27523410146022805101ee168400980250b6d01460178b45008a00bc0038713014901160178051008a468429191b90e1e46ec2d08005232101160128045005e014494681f100d209d2022c02500a200bc022827524fe4a34941870f251e000c0a0914d23e604b4944803909a205cc000908882e7108410888be828f1a4c6014141800a48c2096c41f05ea084c00087e5271e4222028c051161a)) (q (ReplayFast.packedGroup 6 0xd942108802822723f42128ec880df05240ff80710e9a044c336806f25da4b4496e845b0c3e00e43c884d1025e4b0c47588d92136106c36b8b61041e088c08d862f02662f1c9f48138823700e426892ed08b64ba418a811f0bea046a097c007003a400a037c149152e01bc038814903fe044c544874d0cda187c01c84d10e26095c9b4845b11d62364860841b0dae2d841078277044609fc09783f3032e0ba45b193e916d24ea2097c039026604bc9b18d4d0baa0f4c647415185c2075c11889df039d01be038814903fe044c006874d078e01bc1f982e90e2643040f1917a822705240ff807102264bb496892dd25d6116c0a8909b001a4b0c20f86e3040e20bc974862f0da90546109842311ca220c41788c30daa23f431792e8822705240ff8071152e044c544871307ba095c2909369083e1ffa0a4c151091605220afc00d000e0b620acc6331a5d05265c3871902b205440a4874d0072134432e87112602116c47590a3003a165a0acc71900e223820a8c71900e21d340a888e114f2075c3198d2f0ca61a643888213259606a49e2842882a31c64447871903fe01c4470871126020524388815082ab1534371415188b6095c97e841f003a081c1d5900b089a4bda0a4c711000e2e3a08ec17b109a12440598243040a04740cd80d503a61fb40988793064605e40ee4015856218bc0bd8d3b109a066c06a813102a2055400a41398cda277c0a4877d03aa09243d8406f8f2200e430f866d001a0e9c03786d716c20d4c13b822505920db4179855482671e44336862f056204bc0ea81d3049207d40cd855513a104be3c8861f17be066c4ef411d82f607bc3a84107826e04bc09c40ff8c66093412d40718e9a03fc0ff807125a2041c0e492e9056a4b0c1e992c3007205642688b3f050e01ac1c7900304220702083c04325da4bac109810725d21ba4099800700024b0c08e909a82674ba480183d70559041e5d1874c80e303fc54b80ff03fe1d3403881070266056601c84e909da04d42b981a6826701c43a681c9087e1c4c3a6825722f64d8c860803907a60a2410886b6820f03fc0ff8071056a1d32038c0710006041a038c11300861d34038862f0e26095c1ee917b08b24d8c109828907a6191c09986910f9501c6089874d17461d34038802d0002020c0be8133051245948bb905902b245d2099c1ad026620ac41393cb270e1a7490f921d0ee20dd2038c0430e9a0054038916522ee45e47d982b322e901c602b807102be0074817415f85121cd400e837482674c5439a921080e30a242be8769128601c40998137011e0b840e881d503ae0a5c3b5874e8227001c083c713003a40ca07fc74d037207fc083862f0e322e1c021815f04ae03fc00480030e224bdc851900b00720f4c10881df0225062e00e900881ff19d438880390f222cfc01384030b1a13c42a191b901fe0d5c4e28d6282bf010c12b815f00021c4497e930125ee0acc805415f89321c4497e930121464bdc374811d87a60fda08dc54b0591041e0ff81b900861d34083871925ae4afc08d85a5023a2e8c0aed2d30896139a08dc21106ca232c08d811da7724b5208dc42711fa2e8c969410783fe06e43a681070e32046c000800902a64ee45d1801d1f56401c269811c82371d349dc87190372010c3a6811b0006054c5d1801d0b5240240c5815e82a700747fe411b84521c6408381ff03720054487802d0e9a010c08d8ba30e22054c82a915d22b605661b288750ee1054e26992fd023b231c36a85012796143a08dc499023a19d49649155258e425409e8ba3258a1c1c3748a6502ba056408d815a820f07fc0dc87190e9a041c9dc80010086054c7ea920923fa481c1ea84e7174648120a9c00103b619ea083d3b9020e000c2c080030cea15f44a189f708aa054ca1d867a820f1d7400a802d02fa12b48fe81072772481a0f7c491033505f648786750afa07cc113817d059e07bc0cd827d0f01096e0bd8c6e8373010c00381b90e9a096c38c8b87056a18bc38892fd25ee4c0414c900a84b70a8c3a641b98372096a135c26b24890b66126863303e30b640bd81f085b3075429a834d03e101d60ea82cf060e01d2059c695012202cc0f842ada5d60ab497442d1803a009c7e842c194f218cc1268695051609e463942b387a6139a158c62f07f1010e319847f049a010c51942ad89ce400a14fc001053e184c20c841700e204dc099817d011e0be41bc8377055e08140e7429f800213f4145824905f204dc09c8071011e104a14cc3d709cd0a4e147873284fb0c7c1894043812a010c0e840df8272037c09940f18132024c078841281af1abc06b42198c3604a41f28cb5043214ec18e411b8ad21e02024c5470092046a138d26102db008415940d7810e035c0108a6c81af09c413e804102da01541498385008219d402a829917460a7c92990ed24d608ec000908327f2035c3ec429f80822e8c33a805505321c648759247247e08ec000907b17a2035c924429990d20e12149c00704fb09f40cf90eb002e3f8a142c63527c5043e31a810f04f622f213ec27d050a09f4138816d0e3209ac02a9238850b3f8c00d923084fb16b4138816d0c6a0bfc13ac71904d509c6043825a82db021c0b68021028109be2ae8be310164efa135c02f24c9096e920871924b5094609e84210735091e21984808387) (q (ReplayFast.packedGroup 6 0x8448634015809e008472a8ed90af61344050837102f61d44a1d84ef27ce0194170813b002a024408e8231039a03ec082820d10821fdc00e80cb1f71041e046804f0042395476c815f00d6005405040c18002008472a8ed90af6000c1b881070a6e147c08582f30be214c2050c5370a3e042c2e885cd01260194050408d811a013c01080c101ff4b6c38792d88183023456380430802013c08680ff0002001c0968a9d14f201ac24581d706d20304852849725fd04b6096870f25ee4b2c09490a2825b4be485292cd02531084103410d811a2b1c021862f01fe00040038119049a2a7422d810d0e1e428c08d92ca821b429408d92cc81ff0234078c1790e1e2e3a060c2ef09324ea205dd2c90a2e116c2ee408d8d16023453c81d70e261c5c2459377017601ac1d4834681771c4c38b808d009e00849a4824d023202be00e9042811b1a2c021804f011a0d6c021804f00421c4c38b93491612116c05780bb0cfa0f4c00e8753018102ee2008007017502be02187170e261a2c02780af26ee19f406fc52105e90236389871700424d24584845b080218bc30c86150cee023433e811b003a0306866800120850236010808d1a82138c9f385c50a3e14e429d85d70d1e1caa05dc08d05a102be0218401009e0504060406b94f2093416080ff0711014606b925e8087013c0288043015e0724035924325be0084967848b087600e43c892c109a20f4c1cb887110ea4e1c9e2801d2002000484c821104162df40a8820880d7013c0288043015e072405d80df06d21c4c9aa82a5087600e48b9931309a20a244b7806b0219037e0278051015e07242bd863f049a18cc45a80ff05820b3c48780de817701440218a74815f014402185bc811b4f9c6a085c509c614340468507085e05ec06c84ab0881023627186210c5e0ac469d884d01aa1e54399872b06420c64191807503560e7c046407582f604c2021c04f008601d42bb84670fad01d60278075004219bc30f8615057a158c2b6813509ba132c28680af01e24b62057c70f017501d602787130cde008430f8615057a158c2b6813509ba132c286871723d6009c9a4406f8c664f72028c05100de01d405792e102524b040278021259e084c09692df07a605f49718a79027e075c8008c7700020e2a0bec2130dd2139c1fb8438825b084c0278619027e4004000811903ee42641188427070e04b4531413f804200749674129809e00849678007003a16d2057c05100de013c3899357015e1c4c98980212662084c09483690e6a0a2400e9173000616d2094c0210e264cc43348ed922e61344144944d071e109c1ea810c815f013c0109331000e0074815407580a229ec037c23f009d014602880430b79014603780af00a216f43178075009d03c601391b881774b6c01391ba80eb102c30982bd0ac601d426884e509ba0aac0fe8415048e106c25a8399012a2aa4438823101764e1c24c820881771c4c0fd40758c1e03c2028c5bd00ea01bc057804f01760e3409480d300422aa454e805105de1c3c96c92f725fa0f4c10986e907ee05fc00490a280a3008497c92db25fe0f4c36a84e700a2403400191628177013c1c6812900421c4c1d48a9d06b61c5c9a493770e4a0f4c10986e905120fdc05d4129809e00840ab8579053e099203ac0750b79038e38b933280eb013c03780af0252186430a807501a605f497e93052416084c1778bc714060a1c0bf84e50c02000c3998bfb027e038a0bfd20b00424b648b0801d2016000411482f7031e428a0bec02115521c3c23192db0daa01448b1800302f3007480640518fc60074806800100a24292094c713004201d4554871726924ddc00e873520860a24001918080eb00840ab857900ea1334267824909ba0cac0bf851e815f013c05781290c5e127c0a0c4e30996138c307842f03860b5a094c0af093e030631286770c2902be02780af0c5e019c30784e3018203c624182d70eb21a4a057c04f015e03c40334111a58e3ff461792c481e3189430a862509c64f9c6a0840f15a20eb42f683250a720ddc3ad8860815f013c03386190c2a138c0cc800d000e03041558111082603c423e85d1015d044620783cb03f901be0278021010e0502027c74d00de2f443a6806f0c6a0bfc0948111269a013c975411182f204a4088806f0e9a18d417f8b15005e14fc961417982f204a60be806f0252013c34c417d80de19640888129009e04ce388853f259504a63a6806f0c6a0bfc591411180de04440998129032200bc0be819b25d5069e3c981dc833701bc088802f000e00349769003213613ac974419182fa04cc3a6806f022218d417f934d269e001c9a8902702524d2c37484e703be30bc1e688250e8222c4466845709bd05f609981798e9a01bc31a82ff04d504ce38c800d00de19640888007025201bc088891300de1d3431a82ff11c21c4497e90a3201613ac97b4129800e003431a812900220ac41f28ced08a2186c10c8d350cc60b6c09981c7011e06fa0a4c0d724cd04ce31a8129136e177c4298cb5012207c40c8412f8c720c3a038c41f040d01be038814900de04bc96e924514f2075c3a68671049a0564961813909164baa097c19f00de29e40eb874d0ce209340a4812f026604e424583dc827318cc1098155083e21ec2ab413380e20524544412f84ae18cc697874c8237) (ReplayFast.packedGroup 6 0x84404b861f00721e44041863f050e0fcc052c2e909b1025e98481032671007e1088229089e007c052863300de0d043f180970842046c03f8060814b08a4227801f0422017498681032681017621181670059007e108930726524cb4995805d084e028c997863306ca007c43a88cb238e0e54343846d0c76051a051c23b014902860178713002e001c8114095805e08fc54c40838e5a07742a0875b05b6073c1b7837f04a501c621b8942805f008404180710e3200bc8924071810618d4010821f0e3243b48978071222e2f445d18487225a44ac10986471f3600048278365084e168a041c0210146020c06d8719005e0282041c021033e1c6410f8635004202ec5d1800101064c5c9b090bf04222f4436d936501661b54213922106ca4f2c1ca809511962372041c0210e3202ec000821f1746043c5e88083045202cc6718839104606b40d481d7136e0b8c389828108b22fba05dc0210e26005c81940b38002087c33a857d0ed202cc264847709f62cb2059c6750afa250c5ea8136814700840038719005e01c4050c017204d0236010827480e319d4142406b8c5e06c202ec0172035011e00f80191f2d010e0108592806f1c5c168402d8e264d1a00ac02102ed002604680430802013c01080150012490401b824d14f201bc0eb8047005a04642d2806b06d2125c4964047809e023401b806f14f2075c338824d0042005400492410086011c95f8139125900de021804f004200540049241011a100401b8fff0b4a03041b48007257e017496a8039054a13440b9915680bb013c0108015001200dc2d28043011a3ffc00392bf080203041b482f50fca0b140019156806f00240278021002a4b5c920808d0086100401b92bf00ba4b540e4863f00720a94969844b06d2134426e915701de077c1ef81730ade083c446909680bb008495f815d05ea18bc47440378086013c0108015001249040468401001a425c27193e70876004476c854b25aa455c43283688013013c0048001002a02340218401006e09343198a790ce201bc08c81d700d60da402e8d2f07e201c419c821106821f8c41780a1084214245f140a189164b1a038c139092e425202ed07b248e001c9dc923f2492107c17a83d3042a1f340c4839b02461f6a01bc04f0012000400a808d0086100404380c106d2001c01b805d21424bec964821103924bd415283d304a2457a02ec001000e00dc22d805d213e42540e48039213a019626880ef0a96047a02ec007000200dc22d805d00ca108447582070145019601692c70c3e00e43c882a509a24554077896f0a960a1c05d81dd0e5a08c4440869280bb0724317811b258d00de71b803721424b2417a87e52722000c8af4037842600b40de845b1d924f94680888305ce0b9411882331046230c08c81a9035a23f434282bf1dd2218a004c015011a010c200804f006e093431988b514f219c4037810701d6011c02e812f0d2a0a2c1bc827904f609cc36f845708ea019419c8009016603e4267854b0b3e01c432a40658236054a02eca7903ae093409c8152808f023453c81d70ce218cc126804f008600340ba805d09321a5436e81a904f61e9441586df105e115c23a84090a96133c23c84cc806f010c00a804f011a021c01b804700620724032805701de152c0c5845b00e300742808ffd098200e2032c06520124b2485092f508420844302406580ca007480281291ff9011e021804700ae062c02180a1003a14040388ffc8143010c22d862f02aa054a023ce3700ca062c33c845b1d9202fc441862f104621b40888771003a401201bc08700860054046804f001a019401b8423008e220c445882f1046230c3e686d516fa23dc1058a470c26075c3c282e10462358c0e74065803a3dfa023c16b080d00de21d8031803a401a00ac08d008610040278021002a1c4c93080310002001c85a930f006e0a0417485750da20fca01bc0210e2613645a582890a964f7c8b74031809e00843899261204600c43198a790cfe34bc24581d7267e4c3c9a183d9034900c6389804f004249848118401008e0da41748031216a00248b782890e4a280c9a1820f007203bc36b84dd0abd00c617480210e26084426c93a9051200dc018916f166200449874047809e008438992611db218fc271809701be4d0a00ac04f011a010c2008015049a29e403781d7008e000408c806b06d2019404ac2e907e10196389822d000e122c174925724ee0bd43e687da808f00540d780430802013c0838369011a01bc53c81d70c66093416788b505d20d1c1878639051608140598279012a03e423a8046802b02340218087002a010c200804f011a03041b4800700021c4c03281c90e2600e415284d101de152c0508c192196234486240a18e2645a412590aa80cb0004050806526ea431c9b681292641019643e87350f9a0192050c2e902322e541188297041a20fc3e6884f108e019614480030b3645fa00ac0870e261004027801506d2019405080fb019600e426880ef0a960074820903b11a2405a07dc87d0f9a007417a9016814310ec00880cb0e6a0a2400e8fb880cb0724065887d0f9a18bc17480650142015c00487350512007417a84f68197007481e40a1803a3e1c820903d08b602fa032c62f001a004403281d703a208c4106801d10823e1c7dc903d0fc60b12032d3a9068e)))) (q (q (ReplayFast.packedGroup 6 0x57a0b3c0412501044694e87170bd64a8c9e28167166e08fc0884167a53a1c6494d864905ea4a420afc713254105767df800322810566949929b07a64ab2075ca251da603aa0a7c1e905aa06ea036c06d1a5d016600f85e6805743fc00f870f2201007e015801f029d00ae0a5821d047e0014313806f0042020c009800b00560164336863f00721e4415280ef098e179428281870ef90166010815d222a413488d911f02b2108445c821500b1057600e8f9d1f2a3ddc7cc8fa11f3e10840aac215022500ae00586270042020c009806f039218bc0f68dcb112234ec00782310c52182c015815503761984420872102b23b6400e8f8d1f2a3ddc7cc8f89022a3e7a0acc82f2796008488f91151cf6446a0aac155003a447c127904c82ab3e7c1278f768107011c04190de82a7447c88a838720990256313809482a31ba410a84271155053e10e814b820e168404d4117848a045c06a82a7029504e61538138829718cc08b81e703a500ee2bd8ed906e213bc01d41478af60bec0774141851a06ea09fd08d0046412202ac10700a904ee940802321ed04e61548202825f08fc038929281cf16840838401011901b60738719025e041c2d6806d025d04d6309860f1715039e319803501ce4bbc083926f0b421c5c9b540e7820e039c2494133820e49442d093108263041c073412f825e04c43198b28826318cc479412f8c6600d208dc7170081044638c929a8097085c08d40418082168402580fe8083041c02080ff805204442d080fe825b052c26b4111820e00a492040b78ce60f9c23f8a3302220b741ed856d0ac608d41ce84dd0996040424140b588a602da01dc00108a605ec2f285130a1a036405a803a816f05840bd85710302036405b803a822318640884129a0ca471403491c0824724641a489d0823f1c3c96d411d8e2e42da08dc423022504663b387da822b0bd43f282c4822319cc72c410f80d24c42083c005020d043638b80978e26025a085c06920cd036e33686150f2200e408286d701b606dc9d7854109e217f42cc83150d822462083c0290036041c7ff802108e1041e38c8713022a408a082c33f046d040e2108be305760e4a07dc4b70cc103d69e5882f01e9017602e824e81eb10843678be280ef0e3403b40ed8c3a0c5a06ec7b701b903ae010831c81bf189c14940db8cda2d82042c0550109011e013804680a3021c02840cb809e48e2004c009003d013e027801e818308540a7409b8136153a05fc24f11ea1be204dc09b003e027e32c923901ce1bc204dc021004629b204bc0212691007e00f809b012e43aa04dc097003e299a032c431213500be38c80f4803f007c04b85e6803f02fc04b802f2206026c11f9107003e18cc9ee82c71279007e04b802f003e026c05f9103047e441c1d7910f131a027c317910b040e107c886910300ca00e204fc02f012e026c05f9103047e441c0aa93b9221900be01786330a4e025c04d809f047e030204fc097017e17da017c09b012e02fc00f85f7005e032c31780c1013e1c4c89d91350072116c03240cba772030638980ed01be449a017c02f017e025c04d85f70cea15dc2998843000213442fc87850e26414c3c888ef01d9026e04b809b0b7d02fe003802e8177122c31f40b38c3e15f43b4809508cd02a637783270df100be0178097003e00747c940a393a20c6c48c40a188ba0f541d2402f812e00bc00f409b9522025e011801e812b18cc3398614810700747c5402f803a02a200fc02f0106007c07f40458e2e0112041c717005e007c022c713269100be025801f805e007c9208041804216b2017c01f005e010495f80450c5e2e8c967809525a2072416392d4808b007c0178041257e44149698045259e223c04b8083125a01ba041c02f003e441402092bf25a60114967888f012e020c96a4097a5a2084c12c92d705ea18cc474408381064b5a022c01f005e2e1c11f92d08083007c0179105008a18bc020809725e24b5204bd2cf0c36084c44792d100de4b5c507823b02d60ffa022c02f003e0254968804508764b5204ac02f170d0116017801f00824b3c9699105042609640ac92d6808300bc00f8b8704c24b42017c01f005e00842df402f97a2007c04a802f174618d40228041012e005c80340978c6a011429f80171ff9010600b9000805f2f4400f8095004200bc97592e92586084c29f92dd043e4bb411d86e90822298c8018427038100be5e8801f012a00bc0998698805f2f4434c802f0082087c000869b00421c4412b93012146109c051402f905a00bc34d84110476244a04acbd10c6a008400f800702b20a8c04a809719da003422b80a120064bac04d909a814333b422b800d0d3218d438880bf2145025e0ac8021000e2f4400f809720064bac97681c525d1025e003815917a2007c31a82a3012a1a6410987112602096497b4095a5c24b8c80082130476338c208883925be208c60d81b4805f087c470401f805e007c53540838c3e19b422f823b0c82083c67181671076106c466860916c1007e017801f0c19010e00b900e803f007c0178001008501fe43e805d8f9a0bd2021c0170521007e0178719003e010c857401f81420254017801f00fe072433f821100ba16e203fc211260e0724114844f265a109c33f848d265e2ffc11d807f088d007e01780a10e32025400f848b0b8e) (ReplayFast.packedGroup 6 0x61c015c00b005601940678047001e041c4c084ff0ce201dc03382f500d21f943899093058a454a03bc065019e011c0158627020e00dc0c084ff09ea1e44216856b00721bec20d84d10d4e3a04037c54b014501a68a681152111019e520928880cb011c015800f0c4e00dc24580db00de002c0028377051e1a4c398812509c2029c0328059000a068c010802305d6005c80d8f83178a3f64137902480cb093445a83e3095e03e402ec585099d011e3138107000e011c9608b3700de19f2023c007020e011c24583fc808f002c00280070056189c0838021008e007494890a7261a483c037810e808f3fbc7eb8f81202601bc03490188057189c003802b00de019c007800b006e00ac06d828f06ee189c34993af189e1cc40378047024204dc2a5807509a216f401087b900b2008c60c90b28057002c0238107006e001c01080cf012e02d401580a100ee0174011929c80bb008403282f500fa0172050c0210d8e4a4204bc007020e008404b80b32521025e0838037012e087401d84fe812f011c08380cf0042025c011815e812f4a047f680a12511011e245803d012d00de02380e30216189c0378005006e19ea085c04702c2038e31381070042038c037816c81c7008400280e3235e00647ff40e3800a1c5c010818923a5011e02380e30042042c138810b0042045c2d0803d0cd20024940811122a1045e0858021001204340b3410b800e002408580118022009c00e8029000246840ae91a320c20a2407e882b0529042e004816e81c700840858117166e01040718117025300a459b41178012042e067862702f1011e0a781070c4e042c0238b3700de009c2814047829e042c0238107022e04a40139182825307ac00e8518822f042c023814f0c4e001c0c5848b03d601bc005800f004e04a400e8fc11f4e3f4408b8f7a8317042c0b0814e830f041c0bfc67f09fd058608381608217053c083812302fe011c0a78627000e008424581eb00de002c007810b231200647ec410b830e473408591d2830f0624177818683130064812418780323ebc807826f1f0505fe023814f020e008459b91c703d6006480d4047829e0084002804682fb008c02c417980de16f20acc02102cd053e004802102b205d40a7804082eb00840b68161804e2d120acca7f02b205cc8ce4159804205cc0139260828f16840a3414f8e261c5c2d080292691052e0038066828f001c33e40e3a4b21684071413f8e2e409209dc2a705520352098c62f029e1874082895f174e08ba097cfed0c0a4a1a091c02102d9045e176826e820b07a43178174817b11bc05e40fd88424f2c417834511f5019619b813e805f00bc03240f7807a065a038c62700e100461d78010810b041c04240db822e0022067c107166d032e0038fee8177001c93f409b820e00d2041cbd10e9901e6004918e80e30a3c1aa4047808e020a036ca991535013e0ec8470808f01e40118047002e3f1201ec03d0e32013a028c01d202d013e028866d00d600f403688f2807b014430b8147007a01b40279284807b01c4028866d0eea00f2046c6ff0956061201ec06d007901c6036800900e200f601e823f165101c60288617001201b40a3928480db041c2d080510c2e051c0ff405180a201c404d8bd700da1684046804100db01441d7804f00d9026e02883af009e052c036c06d00422caa038c05100420ebc027810700da2caa028c04f00a208fc038816d007a15ec00e8fed004e04ec0008161234101c6028857b0b42052c014810700e20226000801b1fcd01c60838161004a4652028c04f00a205b408385a10b2a04c2028c07100a2013c044801d0e3200147f94089809e00740028fec80a301c40278b2b0e32013c0388051007a06cc4a1841b011204bc0ac908f003a08447f987cb00062f62044c087013648c4044803c80e3041c067403d80e21c64065803d017601b2065c57b00da1c6405dc0010e9100f601c8e5509ba00f2059c01d1fdd01c6065805101fa02cc311806d01761e44038812304060a349d7875701b5032e0658b370a9607e460c80510af603da07ec6691651032e059806d0e32423c05dc3af004608741b88005002102ce0708b37016602ec028829c817700e4268842107323064438854b270e2744170820a816701b4043809b02de1c6401d80ca80db01b45e880fc80db057c027c0bb009e188c03680b30209052631781ed030a26ac33040e7830a26a4330406d816601b407340bb801e013e05d804e820b002433687750176088402880da81cf014405d804f00e300e436b800f020901b605d800b009d00f63368791275a274448c85cf007a0a8409a40518026002400380511652004c0048051000e2caa028c007002601c42d080d700da05e402880e7249501b62d0806d029105e6003806c82ef1aac35384b310310556211815482eb257c330401196ea0042003c013001205d40208717000d05d6003875d09fd025e08384fe8023009c66b4007800e00360098008800f003404b80212546001c00e8ffa801b025c003800d002105b695087132501004611f843b09c63b64008802100264f9c1f9854b00122cdc0ba816d057105d694e908d22a2219491a416d803a3df47d48ff51b0e08f204bc097005205b20b9c713008105b601081070b4249842d0810702d9025e010802925b600a404b416b8042)) (q (ReplayFast.packedGroup 6 0xe543ed825d07a20f3c184833100ba031c06180270ab6008c01480ad07660ed43f387eb00a61f4ca0c84f910b65014419817104820784266854b00d21ae43da876d06d622b4178879b05061d2c16540698f761acc40088ac809b164410a8427009a020410084d5120200743e98069072a0fdc43880230fbe0d8c6d040698402240446d87d311f222a4a0c8427003a08541e783d301ba01a405c8da10fc61f7442088c91106008c01383b3076a1f6c34388e5066202742b081710d662162034c21500d220e401188c306c61a1a034c169049d013610a842700d23684026868711961f3408c40698fc6210408c404d8f6e16440ca842704d2129c02686ef072a0f443b387db10761f34466802700460ecc1da80ad01a21f9c3e987650ebe506445686bd0b8608e40b8405d8b2204b2026c871270e046201fc215084e0e6445588710fbe4e1c4598da100c61f6c37c8269094e1d9c10089010fa6008c00e80ac8033013402e8215084e007400c8399115621c43ef88b31b42018c37c8269094e0804011803f1201006600c805d003a109c10a804d097e134426684cb0a9613cc034838707360e541fb825f10de21c443b87df11660ee46d086f90046126c05683a3040101a600e8427042a0f441e783d300d2232c47386f90d0e1a142c7806f0fc21f8c3fa88071082093c3ed825f05ce0b943d9878b027a23e447f8873024e064c0118027283250143fe80b100e61d1c161830d019101ce15b80e9019101be9c7814300c501a610a87e50f9a36849c78063049e09740a284d700460424452405d80ba00640b9802500cd017602e800900630094002803080bb1c4c00cc05d10820064034802501ea08fc9ab405d8032009402e821124ee0074002903c80bb1a7497e401980ba006400e806900de210407a823f205501be1e1900a80d30134057801900bb00a400a802525724a3402dc2f50f9a0f0a026c4bf05de013410a84270fb6210441c87e32796230c0308063271e1bbc1ca83990d0e16441e884d7114a32540118362809b1d74012871705f900fe3e980ac804b013401f802125b2009408f404d807e0094086403f809a00fc00480250e2e1c4c00e800520850136026802509fe041c131403f804203fc01f8009000a0094078404d8052068c004803f89fe00960038024807b17d42a94025809a00e426e8025007e00ac01e80ef1132067201fc5771086250402d403d807a004401c84d1007e0094010802b01de152c02e909718324b3a02ec0110cf500f601c84dd0f2213d4152866d004a188c21685f51132016c01580ef098a05dc02f866d007a01a201fc0250c4619b401e803f009a0a9401c8791001603bc262857702ee01742f280698a0a01cc3be405d804200448d68027257d01360028024807f0094083866d1b5618cc93f8025020e19b46d5863305390096012803f004203fc389802924c100fe012800914fd009600485a102ea00fc02685a1001213d40c080ef085a15dc0128b36807f01342d0803f001200f401c84f50302134421685f50df6016c2d58b3700de3062026c0090b4200fc01e91f5054a00e48a784d1077625ba01fc04d0b42002401f83fc809b00fc0048021246600a4928403f807e01340108029011241fa026c03f0012008483c923500020ae201fc0090b4200e427a84dd009a03640ce8941007d01362fa805b009a2cda02dc03909ba1e449dc8577076204d4077404d804a15ac22180e4804b00e426887912772008431b80ef0dfe0132009c0290007000c0438013003a00143b04003803a000c00980250022008c10e800100b6210438984ff06e2424c2ac898080b7000400a80fd01c1009600987608007004c0018025003a032a001c01300060094011821c804b00940a38086800700a40038001004a021c00980112116000c8a78289014a47d402cc37109fd009600280070026041c0594013802200840048d3b0c5e004c6e58005004601646028037008e0124012871300a1012600580051122372c289850d01f2036404684ab030a05945fc8092804b132c26780090022372c0118059000a003c02f808f011634ec5a684d1004a016c11f80d311220aa43d5800b004218bc6028037008e056c181823103da068c31c8775081e029c147820f00d2012202dc0090022003c0118059004a002c01080050c5e301469d8dcb006e011c0ad823103da224400986390bca03cc0c185050116023c02e84cb0392133c26887750ef20c0c00481a3014e0a3c107805b00d30f34034406587fe16d202dc44f0093012400e83b7076a2a8c4bd8c7d19de016c4fe4049803a01241d98d0f173233044bf8a010f6a0cd40f24049957234846418a1300b62642023c1ed000a224400985fb0bfa0fec0c287090272029a012c01111220aa4005800f000a004c69d815702f60dc41958567004a0d5c03d80490a9208ba012c02101da04043ba808d0ced0066002800880230044013802500120014008802100320a4201bc24304920352012c03702d600940084037804e00460088a93047e031200acb37047e13fa008c01500220014389801d1f9d00460238079006e0e3400a8009002100de01b80478052005201bc009000e468a015c037005618ac0d8804701b607b46e580a704621afc1078329030a037c1e684d100ca01a614d8c8880cb00ac33f814a808f) (q (ReplayFast.packedGroup 6 0xd341a18001000a002c10d8019040609240118021000619ec013801d0e2e03dc7e84023813202f404840218002020a00fc01f0652189c0ee401f8016393c0008019006e26dc0018005003a013a00cc00b03d200643118021059a06ec00f81051b960b4c182822e803f000401082a703d200640028023039a007c0758ab500721d32011c9b7003d00860f480050dd6007e001801b803a0004027401986fe0ddc11581e90c4e050200ac00104ad004e3f193cb00c200cc1c94011801e00440838b268023000404d400f800207fa003cb27000200d2001c06d000300b40098001043a008c01080130095000600a80010042010400885a10006047401480148007000c00380188007004400780150b42010401080030089006600a802100821c5c0148132802300540208717002a010408380010156001c00a8041001e041c008800310bd0046003801500820044007810700020084928926300aa0dc492c805b07e5003e0038015004a041c00d80410022008492e8001210a003c92a801923de00ec0d0401b8036005402085a1000200941bd401b800e005402080110b420004009800f004a008400d811b264640fc9a28019016a00fa00ac013004a0054944801309fe000400a801106e2001c0184015800e000400f8001002600ac01e908b20f200440158013001e13fc00a823f007601fc1f9403d807a004c3ed87cd002a1c4c17a9298807b0004008801305d20164009802120de47d400191f68063004c0128021253a424494b801923f1007e009801f24fd00ae0098015001e1004015401f8026422400181588003002c00f8001002600b459b8031246202ec00980252512084c007841f02fe04ba018c031002600b40008713003a3fe2018c013006100b60098021005200b40ac401f801e08fc05b40138012003c04a802a801f00f4023801f001e004c01281a300124a24024800100850126007801f0026011c01e81a3001200747f6403d801e021c023803d003e004c01288912512001c024927e807b007c007801300820134007803d003e004c05d404d801e00f400f8013004a011c94480498006422400e80011fd9011e00f800f00260102021d089000602ea01ec00f02fa008400f800f002600240f680050c3a009415881311b9608c47618037008e029c024820f099e152c01e823f003a4024800845b00c900f600f800f0012004c00280f0801f003c018801f11220022007c0070062007c012806b001218bc010800f007a3bb44ec8254807b07b4002861d0c5e039a007c0210062007c004800503da009430e862f009a003c1bc82b10e06002c0c2814903a20f34118941d02a61074390871d099a00f411f8017027e3ffa01ec54b0062007c035862f004a008433b814d0af6010c01e80171fb1010e0128021215a4c1c1c3932c807b008401e804306020d3c1748a0e807b009401080172041003e00f803100120134169803d001d01360f6861d0c5e03ec117400f8bfa0084018801f001200140f68025001e18740dd800b041e3bc46e5822b04620d2c7618b9b04a60ca40248733099e13442a5805300ea017c0c28163079a08244208809279620bc026823f00a204ac17492cf257e040c84b4053803e17f401880090092133c2a58dcb046200840128d350976212c0498163041221043e68809009a08fc028812b05d24b3c29592be80a300940109215241e1ee4136404d80420bac095851a807b00841478721027600f42654031804200c4091404ba5421c4c0ac4031808200b608387130062011200fc007003e0094010802d0096015c96a92bf25ae4b4c00592410b5e1692025c02d003e009401092d5257e425c96b92d3042a109c0a888fd09a2232446584cd01ea1f3496787db047e15e4175402d803e0084022801f0e260094010823f009600b4004933f261e4d0c998800b083e42d410a80f50199012e389801f00424a8408380318b424982016c01f004200b200fc007009600c400f80250012002c0268051258e4b1484a92cd042a08fc9608e370225014600f804b0012002c01880250cfa1c4c11f9321263a42ac0aa9312809b1c3c0258009000a007c028404b8096021c0038107003e0ff2025c031003e00940148007252a4a5c14c8fef0002422c02580148063001c1ae801f803e0134029808700ba00c403180290941018e2d0857e80bb00c402092870012014e005801f8062007c18840318062007c029805d0082422202ec02901c1014e00f8031001200740298713000a3e1a029c01d001200147bf40318062013411f8053008213fa029c23f005214ba018c04d025200c400080530016021a029c41f07a60694103818c809b002c0044031803e00c401284050062007c012800b067900c601280090052019a00fc04d0012007c0018030809b013400f8003004a4a22026c01f008100fe01291f9010a48aa00fc00300320094133801100ae00fc1b88023003d00fe00180251489000e2138019042a00fc026839b00c60f441e783d30fbe1f8c41388411192093c3ed86f90d0e0c2c2c7825f00061ab446b88730ece1e2a001c58f0f0a210412787db06620c2c2688215097e1abc9dd80c10f161ecc47c84cb10b60bc42f5800301ae189c568404d807e13442138019097e06542c8804d015202fc37c88c51192232c45988cd0fc64f2c3e68da10ee2) (ReplayFast.packedGroup 3 0x874d000a16840014005800e00240d180038002000c006809f001a041c5938001001a026a001c003001e0004002858b002e013a001c015001e004400280190016224400180010e9a01c43c9875b0a82037a001c001006e214c027801d0005002e00c800b051e00dc00980030c6a2762009c0050035002e00c801f03da107400580050002372c01b8329041e08c4017804f0e9a037c1048ba309a2210423284210025007e00f80210c1e072c0dd402180020084602813b0e9a189c0d3402180420d3400c82ae8043007c00580050c4e06ec0e384ae803f006400f82030272)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37053 : (runProg 6 (evenMask 217) (s37053,get4 s37053 0) p37053).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h57 h66 h67 h85 h89 h122 h123
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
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
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s37053 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3437,(R Z6831 u89 89),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1039,Z5015,(R Z7436 u89 89),Z1039⟩,⟨Z1871,Z5477,Z1871,Z1871⟩,⟨(R u112 Z2480 112),Z6114,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z308,Z3660,Z6951,Z308⟩,⟨(R u57 Z1261 57),Z5127,(R Z7579 u89 89),(R u57 Z1261 57)⟩,⟨Z2020,Z5624,Z2020,Z2020⟩,⟨Z2754,Z6316,Z2754,Z2754⟩⟩,⟨⟨(R Z563 u67 67),Z3877,Z7106,(R Z563 u67 67)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5227,(R (R Z7728 u89 89) u123 123),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2205,Z5767,Z2205,Z2205⟩,⟨Z2879,Z6540,Z2879,Z2879⟩⟩,⟨⟨Z767,Z4863,(R Z7292 u123 123),Z767⟩,⟨(R u96 Z1653 96),Z5356,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2343,Z5956,Z2343,Z2343⟩,⟨(R Z3156 u121 121),Z6721,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3467,Z6851,(R u3 (R u1 Z100 1) 3)⟩,⟨Z1140,Z5046,Z7470,Z1140⟩,⟨Z1931,Z5508,Z1931,Z1931⟩,⟨(R u113 Z2554 113),Z6152,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z359,Z3712,(R Z6988 u89 89),Z359⟩,⟨Z1376,Z5147,(R Z7603 u123 123),Z1376⟩,⟨(R u48 Z2045 48),Z5683,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2779,Z6370,Z2779,Z2779⟩⟩,⟨⟨Z622,Z4743,Z7141,Z622⟩,⟨(R u96 Z1556 96),Z5259,(R Z7761 u123 123),(R u96 Z1556 96)⟩,⟨Z2242,Z5790,Z2242,Z2242⟩,⟨(R u122 Z2988 122),Z6578,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4904,(R Z7321 u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u66 Z1753 66),Z5381,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u112 Z2385 112),Z5996,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3235,Z6744,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3524,(R Z6879 u123 123),(R u66 Z178 66)⟩,⟨Z1173,Z5068,(R Z7513 u89 89),Z1173⟩,⟨Z1962,Z5543,Z1962,Z1962⟩,⟨Z2648,Z6208,Z2648,Z2648⟩⟩,⟨⟨Z471,Z3794,(R Z7020 u123 123),Z471⟩,⟨(R u32 Z1425 32),Z5173,(R Z7689 u89 89),(R u32 Z1425 32)⟩,⟨(R u57 Z2089 57),Z5711,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2818,Z6414,Z2818,Z2818⟩⟩,⟨⟨Z678,Z4769,Z7175,Z678⟩,⟨(R u32 Z1582 32),Z5291,Z7787,(R u32 Z1582 32)⟩,⟨(R u112 Z2280 112),Z5824,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u57 Z3011 57),(R Z6622 u123 123),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u3 Z942 3),Z4930,Z7357,(R u3 Z942 3)⟩,⟨Z1808,Z5406,Z1808,Z1808⟩,⟨(R u48 Z2411 48),Z6034,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6768 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3615,Z6919,(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1215 32),Z5096,(R Z7537 u123 123),(R u32 Z1215 32)⟩,⟨Z1996,Z5574,Z1996,Z1996⟩,⟨Z2676,Z6262,Z2676,Z2676⟩⟩,⟨⟨(R u66 Z505 66),Z3832,Z7060,(R u66 Z505 66)⟩,⟨Z1466,Z5196,(R Z7707 u89 89),Z1466⟩,⟨(R u122 Z2168 122),Z5745,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z2837,(R Z6500 u89 89),Z2837,Z2837⟩⟩,⟨⟨Z723,Z4809,(R (R Z7246 u89 89) u123 123),Z723⟩,⟨(R u32 Z1633 32),Z5316,Z7819,(R u32 Z1633 32)⟩,⟨Z2320,Z5858,Z2320,Z2320⟩,⟨Z3108,Z6672,Z3108,Z3108⟩⟩,⟨⟨Z1012,Z4965,(R Z7386 u123 123),Z1012⟩,⟨Z1845,Z5445,Z1845,Z1845⟩,⟨(R u48 Z2461 48),Z6074,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3376,Z6793,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3447,(R Z6835 u89 89),(R u66 (R u65 Z66 65) 66)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5020,(R Z7440 u89 89),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5484,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2484 112),(R Z6126 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z320,Z3668,(R Z6960 u89 89),Z320⟩,⟨Z1315,Z5133,(R Z7583 u89 89),Z1315⟩,⟨Z2024,Z5657,Z2024,Z2024⟩,⟨(R (R Z2759 u50 50) u53 53),Z6332,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z588,Z3881,(R Z7121 u89 89),Z588⟩,⟨(R u32 Z1522 32),Z5236,Z7734,(R u32 Z1522 32)⟩,⟨Z2214,Z5775,Z2214,Z2214⟩,⟨Z2890,Z6550,Z2890,Z2890⟩⟩,⟨⟨Z772,Z4867,Z7298,Z772⟩,⟨(R u96 Z1657 96),Z5361,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2350 48),Z5966,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3180 u58 58),Z6731,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3493,Z6858,(R u3 (R u1 Z104 1) 3)⟩,⟨(R Z1144 u85 85),Z5056,(R Z7481 u123 123),(R Z1144 u85 85)⟩,⟨Z1946,Z5525,Z1946,Z1946⟩,⟨(R u113 Z2558 113),(R Z6164 u123 123),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z374,Z3733,Z6994,Z374⟩,⟨Z1403,Z5152,Z7608,Z1403⟩,⟨(R u112 Z2058 112),Z5689,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2784,Z6382,Z2784,Z2784⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4751,Z7151,(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),Z5263,Z7769,(R u96 Z1560 96)⟩,⟨(R u48 Z2249 48),Z5800,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u122 Z2992 122),Z6588,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4911,Z7325,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u66 Z1757 66),Z5390,(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨(R u112 Z2389 112),Z6006,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3253,Z6751,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3533,Z6888,(R u66 Z182 66)⟩,⟨Z1191,Z5072,(R Z7517 u89 89),Z1191⟩,⟨Z1970,Z5549,Z1970,Z1970⟩,⟨Z2659,(R Z6226 u123 123),Z2659,Z2659⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3816,Z7030,(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1432 32),Z5179,(R Z7693 u89 89),(R u32 Z1432 32)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5715,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2822,Z6424,Z2822,Z2822⟩⟩,⟨⟨Z693,Z4776,(R Z7200 u123 123),Z693⟩,⟨(R u96 Z1602 96),Z5296,(R Z7796 u123 123),(R u96 Z1602 96)⟩,⟨(R u112 Z2287 112),Z5832,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3052,Z6632,Z3052,Z3052⟩⟩,⟨⟨Z969,Z4936,Z7363,Z969⟩,⟨(R (R Z1815 u67 67) u97 97),Z5412,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2430 112),Z6042,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3322,Z6772,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z287,Z3619,Z6926,Z287⟩,⟨(R u32 Z1221 32),Z5101,(R Z7544 u123 123),(R u32 Z1221 32)⟩,⟨Z2002,Z5580,Z2002,Z2002⟩,⟨Z2680,Z6278,Z2680,Z2680⟩⟩,⟨⟨Z518,Z3859,Z7067,Z518⟩,⟨(R u21 Z1483 21),Z5201,(R Z7712 u89 89),(R u21 Z1483 21)⟩,⟨(R u122 Z2178 122),Z5749,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨Z2841,(R Z6509 u89 89),Z2841,Z2841⟩⟩,⟨⟨Z737,Z4818,(R Z7255 u123 123),Z737⟩,⟨(R u32 Z1640 32),Z5323,(R Z7828 u123 123),(R u32 Z1640 32)⟩,⟨Z2329,Z5863,Z2329,Z2329⟩,⟨Z3115,Z6688,Z3115,Z3115⟩⟩,⟨⟨Z1017,Z4992,(R Z7393 u123 123),Z1017⟩,⟨Z1850,Z5455,Z1850,Z1850⟩,⟨(R u48 Z2467 48),Z6082,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3393,Z6798,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3454,Z6842,(R u66 (R u65 Z70 65) 66)⟩,⟨(R u21 Z1101 21),Z5029,Z7446,(R u21 Z1101 21)⟩,⟨(R Z1918 u97 97),Z5493,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2507 113),Z6134,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3677,Z6966,(R (R Z347 u67 67) u69 69)⟩,⟨(R u122 Z1352 122),Z5138,Z7588,(R u122 Z1352 122)⟩,⟨Z2028,Z5668,Z2028,Z2028⟩,⟨Z2769,(R Z6343 u123 123),Z2769,Z2769⟩⟩,⟨⟨Z599,Z3885,(R (R Z7126 u89 89) u123 123),Z599⟩,⟨(R u32 Z1532 32),Z5250,Z7740,(R u32 Z1532 32)⟩,⟨Z2226,Z5779,Z2226,Z2226⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z6562 u123 123),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z777,Z4877,(R Z7309 u89 89),Z777⟩,⟨(R (R Z1733 u33 33) u50 50),Z5369,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2361 48),Z5978,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u122 Z3189 122),Z6735,(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3509,Z6865,(R u3 Z147 3)⟩,⟨Z1148,Z5060,(R Z7490 u89 89),Z1148⟩,⟨Z1953,Z5531,Z1953,Z1953⟩,⟨(R u113 Z2613 113),Z6174,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z380,Z3757,Z7003,Z380⟩,⟨(R (R Z1410 u89 89) u123 123),Z5156,Z7618,(R (R Z1410 u89 89) u123 123)⟩,⟨(R u112 Z2067 112),Z5695,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2795,(R Z6394 u123 123),Z2795,Z2795⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4760,(R Z7156 u123 123),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1574 32),Z5267,(R Z7774 u123 123),(R u32 Z1574 32)⟩,⟨(R u48 Z2259 48),Z5811,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u122 (R Z2996 u121 121) 122),Z6600,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨(R u66 Z921 66),Z4916,(R Z7345 u89 89),(R u66 Z921 66)⟩,⟨Z1770,Z5395,Z1770,Z1770⟩,⟨(R u48 Z2403 48),Z6014,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3262 u123 123),Z6756,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨Z186,Z3560,Z6896,Z186⟩,⟨(R Z1196 u85 85),Z5080,Z7522,(R Z1196 u85 85)⟩,⟨Z1974,Z5562,Z1974,Z1974⟩,⟨Z2664,Z6238,Z2664,Z2664⟩⟩,⟨⟨Z497,Z3824,Z7049,Z497⟩,⟨(R u96 Z1445 96),Z5184,(R Z7698 u89 89),(R u96 Z1445 96)⟩,⟨Z2136,Z5723,Z2136,Z2136⟩,⟨Z2829,Z6434,Z2829,Z2829⟩⟩,⟨⟨Z703,Z4788,Z7218,Z703⟩,⟨(R u96 Z1606 96),Z5302,(R Z7801 u123 123),(R u96 Z1606 96)⟩,⟨Z2304,Z5839,Z2304,Z2304⟩,⟨Z3077,(R Z6648 u123 123),Z3077,Z3077⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4942,(R Z7368 u123 123),(R (R Z985 u67 67) u81 81)⟩,⟨Z1820,Z5416,Z1820,Z1820⟩,⟨(R u112 Z2434 112),Z6050,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3333,Z6778,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3635,(R Z6935 u89 89),(R u66 Z291 66)⟩,⟨(R u96 Z1236 96),Z5108,Z7551,(R u96 Z1236 96)⟩,⟨Z2009,Z5584,Z2009,Z2009⟩,⟨(R u113 Z2718 113),Z6290,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z531,Z3863,Z7091,Z531⟩,⟨Z1489,Z5206,(R Z7717 u89 89),Z1489⟩,⟨Z2184,Z5757,Z2184,Z2184⟩,⟨Z2862,(R Z6520 u89 89),Z2862,Z2862⟩⟩,⟨⟨Z745,Z4847,Z7265,Z745⟩,⟨(R u96 Z1645 96),Z5333,Z7839,(R u96 Z1645 96)⟩,⟨Z2334,Z5871,Z2334,Z2334⟩,⟨Z3133,Z6700,Z3133,Z3133⟩⟩,⟨⟨Z1022,Z4999,(R Z7409 u123 123),Z1022⟩,⟨Z1854,Z5461,Z1854,Z1854⟩,⟨(R u112 Z2472 112),(R Z6094 u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3399,Z6810,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3460,Z6847,(R u3 (R u1 Z90 1) 3)⟩,⟨Z1121,Z5038,Z7460,Z1121⟩,⟨(R (R Z1923 u69 69) u97 97),Z5504,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6144,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3701,(R Z6984 u89 89),(R (R Z352 u67 67) u69 69)⟩,⟨Z1362,Z5143,(R Z7595 u123 123),Z1362⟩,⟨(R u48 Z2038 48),Z5678,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2775,Z6352,Z2775,Z2775⟩⟩,⟨⟨Z616,Z4736,(R Z7135 u123 123),Z616⟩,⟨(R u96 Z1546 96),Z5255,(R Z7752 u123 123),(R u96 Z1546 96)⟩,⟨(R Z2236 u123 123),Z5785,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 (R u49 Z2913 49) 57),Z6570,(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4892,Z7314,(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5376,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2375 112),(R Z5987 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3222,Z6740,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z158,Z3517,Z6870,Z158⟩,⟨(R u21 Z1163 21),Z5064,Z7494,(R u21 Z1163 21)⟩,⟨Z1957,Z5538,Z1957,Z1957⟩,⟨Z2628,Z6198,Z2628,Z2628⟩⟩,⟨⟨Z403,Z3761,Z7009,Z403⟩,⟨(R u32 Z1418 32),Z5166,(R Z7625 u123 123),(R u32 Z1418 32)⟩,⟨(R u112 Z2074 112),Z5704,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6406 u89 89),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4764,(R Z7165 u123 123),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1578 32),Z5273,Z7778,(R u32 Z1578 32)⟩,⟨(R u112 Z2273 112),Z5815,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 Z3003 57),Z6610,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u66 Z928 66),Z4923,(R (R Z7351 u89 89) u123 123),(R u66 Z928 66)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5401,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2407 48),Z6026,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6762 u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z261,Z3583,Z6910,Z261⟩,⟨(R u32 Z1203 32),Z5086,Z7531,(R u32 Z1203 32)⟩,⟨Z1984,Z5566,Z1984,Z1984⟩,⟨Z2672,(R Z6252 u89 89),Z2672,Z2672⟩⟩,⟨⟨Z501,Z3828,Z7055,Z501⟩,⟨(R u96 Z1456 96),Z5189,(R (R Z7703 u89 89) u123 123),(R u96 Z1456 96)⟩,⟨(R Z2162 u58 58),Z5731,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z2833,Z6448,Z2833,Z2833⟩⟩,⟨⟨Z718,Z4795,(R Z7240 u89 89),Z718⟩,⟨(R u32 Z1628 32),Z5306,(R Z7813 u123 123),(R u32 Z1628 32)⟩,⟨Z2313,Z5849,Z2313,Z2313⟩,⟨(R u122 Z3094 122),Z6660,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z992,Z4955,Z7376,Z992⟩,⟨Z1834,Z5427,Z1834,Z1834⟩,⟨(R u48 Z2456 48),Z6064,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3340,Z6784,Z3340,Z3340⟩⟩⟩,⟨⟨⟨Z300,Z3652,Z6946,Z300⟩,⟨(R u96 Z1244 96),Z5114,Z7560,(R u96 Z1244 96)⟩,⟨Z2015,Z5598,Z2015,Z2015⟩,⟨Z2734,(R Z6306 u89 89),Z2734,Z2734⟩⟩,⟨⟨Z557,Z3873,Z7097,Z557⟩,⟨(R (R Z1514 u85 85) u89 89),Z5221,(R Z7722 u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2200,Z5761,Z2200,Z2200⟩,⟨Z2867,(R Z6532 u89 89),Z2867,Z2867⟩⟩,⟨⟨Z749,Z4858,Z7274,Z749⟩,⟨(R u96 Z1649 96),Z5338,(R Z7851 u123 123),(R u96 Z1649 96)⟩,⟨Z2339,Z5883,Z2339,Z2339⟩,⟨Z3151,Z6714,Z3151,Z3151⟩⟩,⟨⟨Z1031,Z5007,Z7418,Z1031⟩,⟨Z1865,Z5470,Z1865,Z1865⟩,⟨(R u112 Z2476 112),Z6106,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3432,(R Z6816 u123 123),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3439,(R Z6832 u89 89),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1040,Z5016,(R Z7437 u89 89),Z1040⟩,⟨(R (R Z1892 u33 33) u53 53),Z5478,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2481 112),Z6116,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z309,Z3661,Z6952,Z309⟩,⟨(R u57 Z1267 57),Z5128,(R Z7580 u89 89),(R u57 Z1267 57)⟩,⟨Z2021,Z5626,Z2021,Z2021⟩,⟨(R (R Z2755 u50 50) u53 53),Z6320,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3878,(R Z7118 u89 89),(R (R Z564 u67 67) u73 73)⟩,⟨Z1519,Z5229,(R Z7729 u89 89),Z1519⟩,⟨Z2207,Z5768,Z2207,Z2207⟩,⟨Z2885,Z6542,Z2885,Z2885⟩⟩,⟨⟨Z768,Z4864,Z7294,Z768⟩,⟨(R u96 Z1654 96),Z5357,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2344,Z5958,Z2344,Z2344⟩,⟨(R Z3157 u121 121),Z6722,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3488,(R Z6854 u123 123),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1141,Z5052,(R Z7472 u123 123),Z1141⟩,⟨Z1934,Z5511,Z1934,Z1934⟩,⟨(R u113 Z2555 113),Z6154,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z360,Z3713,(R (R Z6990 u89 89) u123 123),Z360⟩,⟨Z1380,Z5149,Z7604,Z1380⟩,⟨(R u48 Z2047 48),Z5685,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2780,Z6372,Z2780,Z2780⟩⟩,⟨⟨Z628,Z4744,(R Z7143 u123 123),Z628⟩,⟨(R u96 Z1557 96),Z5260,Z7762,(R u96 Z1557 96)⟩,⟨(R u48 Z2243 48),Z5792,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u122 Z2989 122),Z6580,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z883,Z4906,Z7322,Z883⟩,⟨(R u66 Z1754 66),Z5386,(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨(R u112 Z2386 112),Z5998,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3236,(R Z6746 u123 123),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3525,(R Z6883 u123 123),(R u66 Z179 66)⟩,⟨Z1180,Z5069,(R Z7514 u89 89),Z1180⟩,⟨Z1966,Z5544,Z1966,Z1966⟩,⟨(R (R Z2649 u50 50) u51 51),Z6210,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z472,Z3810,Z7022,Z472⟩,⟨(R u32 Z1426 32),Z5174,(R Z7690 u89 89),(R u32 Z1426 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5712,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2819,Z6416,Z2819,Z2819⟩⟩,⟨⟨Z679,Z4773,Z7179,Z679⟩,⟨(R u96 Z1599 96),Z5292,(R Z7789 u123 123),(R u96 Z1599 96)⟩,⟨(R u112 Z2281 112),Z5825,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u57 Z3012 57),(R Z6624 u123 123),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u3 Z953 3),Z4932,(R Z7360 u123 123),(R u3 Z953 3)⟩,⟨(R Z1812 u97 97),Z5407,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2427,Z6036,Z2427,Z2427⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6769,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3616,(R Z6921 u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1216 32),Z5097,Z7538,(R u32 Z1216 32)⟩,⟨Z1997,Z5575,Z1997,Z1997⟩,⟨Z2677,Z6270,Z2677,Z2677⟩⟩,⟨⟨(R Z508 u73 73),Z3852,Z7063,(R Z508 u73 73)⟩,⟨Z1472,Z5197,(R Z7708 u89 89),Z1472⟩,⟨(R u122 Z2170 122),Z5746,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z2838,(R Z6504 u89 89),Z2838,Z2838⟩⟩,⟨⟨Z724,Z4812,(R Z7247 u89 89),Z724⟩,⟨(R u32 Z1636 32),Z5317,(R Z7821 u123 123),(R u32 Z1636 32)⟩,⟨Z2326,Z5859,Z2326,Z2326⟩,⟨Z3109,Z6676,Z3109,Z3109⟩⟩,⟨⟨Z1014,Z4971,Z7387,Z1014⟩,⟨Z1846,Z5450,Z1846,Z1846⟩,⟨(R u48 Z2462 48),Z6076,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3378,(R Z6795 u89 89),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3449,(R (R Z6837 u89 89) u123 123),(R u66 (R u65 Z67 65) 66)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5022,(R (R Z7442 u89 89) u123 123),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1899,Z5486,Z1899,Z1899⟩,⟨(R u112 Z2485 112),(R Z6128 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z334,Z3670,Z6961,Z334⟩,⟨(R Z1333 u58 58),Z5134,(R Z7584 u89 89),(R Z1333 u58 58)⟩,⟨Z2025,Z5658,Z2025,Z2025⟩,⟨Z2763,Z6336,Z2763,Z2763⟩⟩,⟨⟨Z590,Z3882,(R Z7122 u89 89),Z590⟩,⟨(R u32 Z1523 32),Z5237,Z7735,(R u32 Z1523 32)⟩,⟨Z2217,Z5776,Z2217,Z2217⟩,⟨Z2891,Z6552,Z2891,Z2891⟩⟩,⟨⟨Z773,Z4872,Z7302,Z773⟩,⟨(R u96 Z1658 96),Z5362,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2351 48),Z5970,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3181 u58 58),Z6732,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩⟩,⟨⟨⟨(R u3 Z113 3),Z3495,(R Z6861 u123 123),(R u3 Z113 3)⟩,⟨(R Z1145 u85 85),Z5057,Z7482,(R Z1145 u85 85)⟩,⟨Z1948,Z5526,Z1948,Z1948⟩,⟨(R u113 Z2602 113),Z6166,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z377,Z3750,(R Z6999 u123 123),Z377⟩,⟨(R Z1407 u89 89),Z5153,(R Z7610 u123 123),(R Z1407 u89 89)⟩,⟨(R u112 Z2061 112),Z5691,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2785,Z6384,Z2785,Z2785⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4752,Z7152,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),Z5264,Z7770,(R u96 Z1561 96)⟩,⟨(R u48 Z2253 48),Z5805,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u122 (R Z2993 u121 121) 122),(R Z6594 u123 123),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4912,(R Z7330 u123 123),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u66 Z1758 66),Z5391,(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨(R u112 Z2390 112),Z6008,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3259 u123 123),(R Z6753 u89 89),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3536,(R Z6890 u89 89),(R u66 Z183 66)⟩,⟨Z1192,Z5076,(R Z7518 u89 89),Z1192⟩,⟨Z1971,Z5557,Z1971,Z1971⟩,⟨Z2660,Z6230,Z2660,Z2660⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3817,(R Z7032 u123 123),(R (R Z481 u2 2) u9 9)⟩,⟨Z1437,Z5181,(R (R Z7695 u89 89) u123 123),Z1437⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5716,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2823,Z6426,Z2823,Z2823⟩⟩,⟨⟨Z694,Z4777,Z7206,Z694⟩,⟨(R u96 Z1603 96),Z5298,Z7797,(R u96 Z1603 96)⟩,⟨Z2295,Z5833,Z2295,Z2295⟩,⟨(R Z3073 u58 58),Z6636,(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨Z971,Z4938,Z7364,Z971⟩,⟨(R (R Z1817 u67 67) u97 97),Z5413,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2431 112),Z6044,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3326,Z6773,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z288,Z3620,(R Z6930 u123 123),Z288⟩,⟨(R u96 Z1229 96),Z5104,Z7546,(R u96 Z1229 96)⟩,⟨Z2004,Z5581,Z2004,Z2004⟩,⟨(R u113 Z2708 113),Z6280,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z519,Z3860,(R Z7084 u89 89),Z519⟩,⟨(R u21 Z1484 21),Z5202,(R Z7713 u89 89),(R u21 Z1484 21)⟩,⟨(R u122 Z2179 122),Z5751,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z2843,(R Z6510 u89 89),Z2843,Z2843⟩⟩,⟨⟨Z738,Z4822,Z7258,Z738⟩,⟨(R u32 Z1642 32),Z5328,(R Z7832 u123 123),(R u32 Z1642 32)⟩,⟨Z2331,Z5865,Z2331,Z2331⟩,⟨(R u57 Z3117 57),(R Z6694 u123 123),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z1018,Z4994,(R Z7397 u123 123),Z1018⟩,⟨Z1851,Z5458,Z1851,Z1851⟩,⟨(R u48 Z2468 48),Z6084,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3394,(R Z6804 u123 123),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3455,Z6843,(R u66 (R u65 Z71 65) 66)⟩,⟨(R u21 Z1102 21),Z5030,(R Z7451 u123 123),(R u21 Z1102 21)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5497,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2511 113),Z6136,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3679,(R Z6969 u123 123),(R (R Z348 u67 67) u69 69)⟩,⟨(R u122 Z1353 122),Z5139,Z7590,(R u122 Z1353 122)⟩,⟨Z2029,Z5669,Z2029,Z2029⟩,⟨Z2770,Z6346,Z2770,Z2770⟩⟩,⟨⟨Z600,Z3886,(R Z7127 u89 89),Z600⟩,⟨(R u32 Z1533 32),Z5251,(R Z7746 u123 123),(R u32 Z1533 32)⟩,⟨Z2228,Z5780,Z2228,Z2228⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z6564 u123 123),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4881,Z7310,(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5370,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2362 48),Z5980,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u122 Z3191 122),(R Z6737 u89 89),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3510,(R Z6867 u123 123),(R u3 Z148 3)⟩,⟨(R u21 Z1152 21),Z5061,Z7491,(R u21 Z1152 21)⟩,⟨Z1954,Z5533,Z1954,Z1954⟩,⟨(R u113 Z2614 113),Z6182,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z382,Z3758,Z7004,Z382⟩,⟨(R Z1411 u123 123),Z5160,Z7619,(R Z1411 u123 123)⟩,⟨(R u112 Z2070 112),Z5697,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2796,(R Z6396 u123 123),Z2796,Z2796⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4761,Z7158,(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1575 32),Z5269,Z7775,(R u32 Z1575 32)⟩,⟨(R u48 Z2260 48),Z5812,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u122 (R Z2997 u121 121) 122),Z6604,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z922,Z4917,(R Z7347 u89 89),Z922⟩,⟨(R u3 Z1772 3),Z5396,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u48 Z2404 48),Z6016,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3264,Z6757,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z187,Z3566,(R Z6899 u123 123),Z187⟩,⟨(R Z1198 u85 85),Z5081,Z7524,(R Z1198 u85 85)⟩,⟨Z1975,Z5563,Z1975,Z1975⟩,⟨Z2666,Z6242,Z2666,Z2666⟩⟩,⟨⟨Z498,Z3825,(R Z7051 u123 123),Z498⟩,⟨(R u96 Z1446 96),Z5185,(R Z7699 u89 89),(R u96 Z1446 96)⟩,⟨Z2145,Z5724,Z2145,Z2145⟩,⟨Z2830,Z6436,Z2830,Z2830⟩⟩,⟨⟨Z704,Z4789,(R Z7225 u123 123),Z704⟩,⟨(R u96 Z1607 96),Z5303,Z7803,(R u96 Z1607 96)⟩,⟨Z2308,Z5841,Z2308,Z2308⟩,⟨(R Z3078 u58 58),Z6652,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4946,Z7369,(R (R Z986 u67 67) u81 81)⟩,⟨Z1821,Z5417,Z1821,Z1821⟩,⟨(R u112 Z2435 112),Z6052,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3335,Z6780,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3639,Z6939,(R u66 Z292 66)⟩,⟨(R u96 Z1238 96),Z5109,Z7552,(R u96 Z1238 96)⟩,⟨Z2010,Z5585,Z2010,Z2010⟩,⟨(R u113 Z2719 113),Z6292,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z544,Z3864,(R Z7093 u123 123),Z544⟩,⟨Z1502,Z5211,(R Z7718 u89 89),Z1502⟩,⟨Z2189,Z5758,Z2189,Z2189⟩,⟨Z2864,(R (R Z6526 u89 89) u123 123),Z2864,Z2864⟩⟩,⟨⟨Z746,Z4848,(R Z7270 u123 123),Z746⟩,⟨(R u96 Z1646 96),Z5334,(R Z7842 u123 123),(R u96 Z1646 96)⟩,⟨Z2335,Z5872,Z2335,Z2335⟩,⟨Z3139,(R Z6710 u123 123),Z3139,Z3139⟩⟩,⟨⟨Z1023,Z5000,(R Z7412 u89 89),Z1023⟩,⟨Z1856,Z5463,Z1856,Z1856⟩,⟨(R u112 Z2473 112),Z6098,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3412,Z6811,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3462,Z6848,(R u3 (R u1 Z91 1) 3)⟩,⟨Z1134,Z5040,(R Z7466 u123 123),Z1134⟩,⟨Z1924,Z5505,Z1924,Z1924⟩,⟨(R u113 Z2551 113),Z6146,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z354,Z3707,(R Z6985 u89 89),Z354⟩,⟨Z1371,Z5144,Z7598,Z1371⟩,⟨(R u48 Z2039 48),Z5679,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2776,Z6364,Z2776,Z2776⟩⟩,⟨⟨Z617,Z4737,Z7137,Z617⟩,⟨(R u96 Z1547 96),Z5256,Z7754,(R u96 Z1547 96)⟩,⟨Z2237,Z5786,Z2237,Z2237⟩,⟨(R u122 Z2984 122),Z6572,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4899,Z7315,(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,Z5377,Z1749,Z1749⟩,⟨(R u112 Z2376 112),Z5990,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3228,Z6741,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z159,Z3519,(R Z6872 u123 123),Z159⟩,⟨(R u21 Z1164 21),Z5065,Z7497,(R u21 Z1164 21)⟩,⟨Z1958,Z5539,Z1958,Z1958⟩,⟨Z2645,Z6200,Z2645,Z2645⟩⟩,⟨⟨Z404,Z3762,(R Z7014 u123 123),Z404⟩,⟨(R u32 Z1419 32),Z5167,(R Z7628 u123 123),(R u32 Z1419 32)⟩,⟨(R u112 Z2076 112),Z5706,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6408 u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z671,Z4766,(R Z7168 u123 123),Z671⟩,⟨(R u32 Z1579 32),Z5278,(R Z7780 u123 123),(R u32 Z1579 32)⟩,⟨(R u112 Z2274 112),Z5816,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3005,Z6612,Z3005,Z3005⟩⟩,⟨⟨(R Z931 u81 81),Z4926,(R Z7352 u89 89),(R Z931 u81 81)⟩,⟨Z1796,Z5402,Z1796,Z1796⟩,⟨(R u48 Z2408 48),Z6028,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6764,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z262,Z3589,Z6911,Z262⟩,⟨(R u32 Z1206 32),Z5087,Z7532,(R u32 Z1206 32)⟩,⟨Z1989,Z5570,Z1989,Z1989⟩,⟨Z2673,Z6254,Z2673,Z2673⟩⟩,⟨⟨(R u66 Z502 66),Z3829,(R Z7057 u89 89),(R u66 Z502 66)⟩,⟨(R u96 Z1457 96),Z5191,(R Z7704 u89 89),(R u96 Z1457 96)⟩,⟨Z2164,Z5733,Z2164,Z2164⟩,⟨Z2834,(R Z6494 u89 89),Z2834,Z2834⟩⟩,⟨⟨Z719,Z4797,(R Z7242 u89 89),Z719⟩,⟨(R u32 Z1629 32),Z5308,Z7814,(R u32 Z1629 32)⟩,⟨Z2314,Z5851,Z2314,Z2314⟩,⟨(R Z3103 u123 123),(R Z6666 u123 123),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z993,Z4957,Z7377,Z993⟩,⟨Z1839,Z5430,Z1839,Z1839⟩,⟨(R u48 Z2457 48),Z6066,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3341,Z6786,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3654,(R Z6948 u89 89),(R u3 Z305 3)⟩,⟨(R u96 Z1245 96),Z5116,(R Z7562 u123 123),(R u96 Z1245 96)⟩,⟨Z2016,Z5603,Z2016,Z2016⟩,⟨Z2748,(R Z6308 u89 89),Z2748,Z2748⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3874,Z7099,(R (R Z559 u67 67) u73 73)⟩,⟨(R Z1515 u89 89),Z5223,(R Z7723 u89 89),(R Z1515 u89 89)⟩,⟨Z2201,Z5764,Z2201,Z2201⟩,⟨Z2869,Z6534,Z2869,Z2869⟩⟩,⟨⟨Z761,Z4860,(R Z7276 u123 123),Z761⟩,⟨(R u96 Z1650 96),Z5339,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2340,Z5887,Z2340,Z2340⟩,⟨(R Z3152 u121 121),Z6715,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z1036,Z5011,(R Z7421 u123 123),Z1036⟩,⟨Z1866,Z5471,Z1866,Z1866⟩,⟨(R u112 Z2477 112),Z6108,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3433,Z6817,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3441,(R Z6833 u89 89),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1041,Z5017,(R Z7438 u89 89),Z1041⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5479,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2482 112),Z6118,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z310,Z3663,Z6954,Z310⟩,⟨(R (R Z1275 u9 9) u17 17),Z5131,(R Z7581 u89 89),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2022,Z5649,Z2022,Z2022⟩,⟨(R (R Z2756 u50 50) u53 53),Z6324,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z565,Z3879,(R Z7119 u89 89),Z565⟩,⟨(R u32 Z1520 32),Z5230,(R (R Z7732 u89 89) u123 123),(R u32 Z1520 32)⟩,⟨Z2208,Z5770,Z2208,Z2208⟩,⟨Z2887,Z6546,Z2887,Z2887⟩⟩,⟨⟨Z770,Z4865,(R Z7296 u89 89),Z770⟩,⟨(R u96 Z1655 96),Z5359,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2345,Z5962,Z2345,Z2345⟩,⟨Z3158,Z6726,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3489,Z6855,(R u3 (R u1 Z102 1) 3)⟩,⟨(R Z1142 u85 85),Z5053,Z7474,(R Z1142 u85 85)⟩,⟨Z1937,Z5521,Z1937,Z1937⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6156,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z365,Z3715,(R Z6991 u89 89),Z365⟩,⟨Z1385,Z5150,Z7606,Z1385⟩,⟨(R u48 Z2048 48),Z5686,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2781,Z6378,Z2781,Z2781⟩⟩,⟨⟨Z634,Z4745,Z7145,Z634⟩,⟨(R u96 Z1558 96),Z5261,(R Z7764 u123 123),(R u96 Z1558 96)⟩,⟨(R u48 Z2247 48),Z5794,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u122 Z2990 122),Z6584,(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z894,Z4909,Z7323,Z894⟩,⟨Z1755,Z5388,Z1755,Z1755⟩,⟨(R u112 Z2387 112),Z6000,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3251,Z6747,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3528,Z6885,(R u66 Z180 66)⟩,⟨Z1181,Z5070,(R Z7515 u89 89),Z1181⟩,⟨Z1967,Z5547,Z1967,Z1967⟩,⟨(R (R Z2650 u50 50) u51 51),Z6212,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z475,Z3811,(R Z7025 u123 123),Z475⟩,⟨(R u32 Z1430 32),Z5177,(R Z7691 u89 89),(R u32 Z1430 32)⟩,⟨Z2110,Z5713,Z2110,Z2110⟩,⟨Z2820,Z6418,Z2820,Z2820⟩⟩,⟨⟨Z680,Z4774,Z7181,Z680⟩,⟨(R u96 Z1600 96),Z5293,Z7790,(R u96 Z1600 96)⟩,⟨(R u112 Z2285 112),Z5826,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3018,Z6628,Z3018,Z3018⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4933,Z7361,(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5408,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2428 112),Z6038,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3318,Z6770,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3617,Z6922,(R u66 Z284 66)⟩,⟨(R u32 Z1218 32),Z5098,Z7539,(R u32 Z1218 32)⟩,⟨Z1999,Z5576,Z1999,Z1999⟩,⟨Z2678,Z6272,Z2678,Z2678⟩⟩,⟨⟨Z512,Z3854,Z7064,Z512⟩,⟨(R u21 Z1474 21),Z5198,(R (R Z7710 u89 89) u123 123),(R u21 Z1474 21)⟩,⟨(R u122 Z2172 122),Z5747,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z2839,(R Z6506 u89 89),Z2839,Z2839⟩⟩,⟨⟨Z735,Z4814,Z7250,Z735⟩,⟨(R u32 Z1638 32),Z5318,Z7823,(R u32 Z1638 32)⟩,⟨Z2327,Z5861,Z2327,Z2327⟩,⟨(R u57 Z3111 57),(R Z6684 u123 123),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z1015,Z4973,(R Z7390 u123 123),Z1015⟩,⟨Z1847,Z5453,Z1847,Z1847⟩,⟨(R u48 Z2465 48),Z6078,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3380,Z6796,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3451,(R Z6838 u89 89),(R u66 (R u65 Z68 65) 66)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5025,(R Z7443 u89 89),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1900,Z5487,Z1900,Z1900⟩,⟨(R u112 Z2487 112),Z6130,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z336,Z3672,Z6962,Z336⟩,⟨(R u122 Z1348 122),Z5136,(R (R Z7586 u89 89) u123 123),(R u122 Z1348 122)⟩,⟨Z2026,Z5662,Z2026,Z2026⟩,⟨Z2764,(R Z6341 u123 123),Z2764,Z2764⟩⟩,⟨⟨Z591,Z3883,(R Z7123 u89 89),Z591⟩,⟨(R u32 Z1530 32),Z5242,Z7736,(R u32 Z1530 32)⟩,⟨Z2219,Z5777,Z2219,Z2219⟩,⟨Z2892,Z6554,Z2892,Z2892⟩⟩,⟨⟨Z774,Z4874,(R Z7305 u123 123),Z774⟩,⟨Z1712,Z5363,Z1712,Z1712⟩,⟨(R u48 Z2352 48),Z5974,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3182,Z6733,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z141,Z3496,Z6863,Z141⟩,⟨(R Z1146 u85 85),Z5058,(R Z7484 u123 123),(R Z1146 u85 85)⟩,⟨Z1950,Z5528,Z1950,Z1950⟩,⟨(R u113 Z2604 113),Z6168,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z378,Z3755,Z7001,Z378⟩,⟨(R (R Z1408 u89 89) u123 123),Z5154,Z7612,(R (R Z1408 u89 89) u123 123)⟩,⟨(R u112 Z2064 112),Z5692,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2786,Z6386,Z2786,Z2786⟩⟩,⟨⟨Z654,Z4757,Z7153,Z654⟩,⟨Z1572,Z5265,Z7771,Z1572⟩,⟨(R u48 Z2254 48),Z5806,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z6596 u123 123),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4914,(R Z7343 u89 89),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1759 u97 97),Z5393,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2401,Z6010,Z2401,Z2401⟩,⟨(R Z3260 u123 123),Z6754,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨Z184,Z3553,Z6892,Z184⟩,⟨Z1193,Z5077,(R (R Z7520 u89 89) u123 123),Z1193⟩,⟨Z1972,Z5558,Z1972,Z1972⟩,⟨Z2662,Z6234,Z2662,Z2662⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3820,(R Z7036 u123 123),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1440 96),Z5182,(R Z7696 u89 89),(R u96 Z1440 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5720,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2827,Z6428,Z2827,Z2827⟩⟩,⟨⟨Z695,Z4779,(R Z7216 u89 89),Z695⟩,⟨(R u96 Z1604 96),Z5299,Z7798,(R u96 Z1604 96)⟩,⟨Z2300,Z5834,Z2300,Z2300⟩,⟨(R Z3074 u58 58),Z6640,(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z980,Z4940,Z7365,Z980⟩,⟨Z1818,Z5414,Z1818,Z1818⟩,⟨(R u112 Z2432 112),Z6046,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3328,Z6774,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z289,Z3632,Z6932,Z289⟩,⟨(R u96 Z1232 96),Z5105,Z7547,(R u96 Z1232 96)⟩,⟨Z2006,Z5582,Z2006,Z2006⟩,⟨(R u113 Z2712 113),(R Z6286 u123 123),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z522,Z3861,Z7088,Z522⟩,⟨Z1485,Z5203,(R Z7714 u89 89),Z1485⟩,⟨(R u122 Z2181 122),Z5752,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨Z2852,(R Z6512 u89 89),Z2852,Z2852⟩⟩,⟨⟨Z739,Z4824,Z7259,Z739⟩,⟨(R u96 Z1643 96),Z5330,(R Z7835 u123 123),(R u96 Z1643 96)⟩,⟨Z2332,Z5869,Z2332,Z2332⟩,⟨(R u57 Z3118 57),(R Z6696 u123 123),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z1019,Z4996,(R Z7400 u89 89),Z1019⟩,⟨Z1852,Z5459,Z1852,Z1852⟩,⟨(R u48 Z2469 48),Z6086,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3395,(R Z6807 u89 89),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3456,Z6844,(R u66 Z87 66)⟩,⟨(R u21 Z1105 21),Z5032,Z7456,(R u21 Z1105 21)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5498,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z6138,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3680,(R Z6982 u89 89),(R (R Z349 u67 67) u69 69)⟩,⟨(R Z1354 u89 89),Z5140,Z7591,(R Z1354 u89 89)⟩,⟨Z2030,Z5671,Z2030,Z2030⟩,⟨Z2773,Z6348,Z2773,Z2773⟩⟩,⟨⟨Z613,Z4733,Z7128,Z613⟩,⟨(R u32 Z1534 32),Z5253,Z7749,(R u32 Z1534 32)⟩,⟨Z2230,Z5783,Z2230,Z2230⟩,⟨(R u57 (R u49 Z2910 49) 57),Z6566,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4885,Z7311,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5372,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2363 48),(R Z5985 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u122 Z3202 122),Z6738,(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3512,Z6868,(R u3 Z150 3)⟩,⟨(R u21 Z1160 21),Z5062,Z7492,(R u21 Z1160 21)⟩,⟨Z1955,Z5534,Z1955,Z1955⟩,⟨(R u113 Z2617 113),Z6184,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z383,Z3759,(R Z7007 u123 123),Z383⟩,⟨(R (R Z1412 u89 89) u123 123),Z5164,(R Z7621 u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨(R u112 Z2071 112),Z5702,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2797,Z6398,Z2797,Z2797⟩⟩,⟨⟨(R Z668 u69 69),Z4762,(R Z7161 u123 123),(R Z668 u69 69)⟩,⟨(R u32 Z1576 32),Z5270,Z7776,(R u32 Z1576 32)⟩,⟨(R u48 Z2261 48),Z5813,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u122 Z2998 122),Z6606,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u66 Z923 66),Z4920,(R Z7348 u89 89),(R u66 Z923 66)⟩,⟨(R u3 Z1774 3),Z5397,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2405 48),(R Z6022 u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6758,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3572,(R Z6906 u89 89),(R Z192 u67 67)⟩,⟨Z1199,Z5082,Z7526,Z1199⟩,⟨Z1976,Z5564,Z1976,Z1976⟩,⟨Z2670,Z6244,Z2670,Z2670⟩⟩,⟨⟨(R u66 Z499 66),Z3826,Z7053,(R u66 Z499 66)⟩,⟨(R u96 Z1450 96),Z5186,(R Z7700 u89 89),(R u96 Z1450 96)⟩,⟨Z2151,Z5727,Z2151,Z2151⟩,⟨Z2831,(R Z6444 u123 123),Z2831,Z2831⟩⟩,⟨⟨Z705,Z4791,(R Z7238 u89 89),Z705⟩,⟨(R u96 Z1608 96),Z5304,(R Z7806 u123 123),(R u96 Z1608 96)⟩,⟨Z2310,Z5842,Z2310,Z2310⟩,⟨(R u122 Z3092 122),Z6656,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4948,Z7372,(R (R Z988 u67 67) u81 81)⟩,⟨Z1822,Z5422,Z1822,Z1822⟩,⟨(R u112 Z2436 112),(R Z6058 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3337,(R Z6782 u89 89),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z293,Z3641,Z6941,Z293⟩,⟨(R u96 Z1241 96),Z5110,(R Z7555 u123 123),(R u96 Z1241 96)⟩,⟨Z2013,Z5586,Z2013,Z2013⟩,⟨(R u113 Z2724 113),Z6294,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z545,Z3866,Z7094,Z545⟩,⟨Z1508,Z5213,(R Z7719 u89 89),Z1508⟩,⟨Z2191,Z5759,Z2191,Z2191⟩,⟨Z2865,(R (R Z6528 u89 89) u123 123),Z2865,Z2865⟩⟩,⟨⟨Z747,Z4849,Z7272,Z747⟩,⟨(R u96 Z1647 96),Z5336,(R Z7844 u123 123),(R u96 Z1647 96)⟩,⟨Z2337,Z5875,Z2337,Z2337⟩,⟨Z3141,(R Z6712 u123 123),Z3141,Z3141⟩⟩,⟨⟨Z1024,Z5001,Z7413,Z1024⟩,⟨Z1858,Z5464,Z1858,Z1858⟩,⟨(R u112 Z2474 112),Z6100,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3417,Z6813,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3463,Z6849,(R u3 (R u1 Z92 1) 3)⟩,⟨Z1137,Z5043,Z7468,Z1137⟩,⟨Z1927,Z5506,Z1927,Z1927⟩,⟨(R u113 Z2552 113),Z6148,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z356,Z3708,(R Z6986 u89 89),Z356⟩,⟨Z1374,Z5145,Z7600,Z1374⟩,⟨(R u48 Z2041 48),Z5680,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2777,Z6366,Z2777,Z2777⟩⟩,⟨⟨Z618,Z4741,Z7139,Z618⟩,⟨(R u96 Z1548 96),Z5257,(R Z7757 u123 123),(R u96 Z1548 96)⟩,⟨(R Z2238 u123 123),Z5787,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u122 Z2985 122),Z6574,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4900,(R Z7318 u123 123),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1750,Z5378,Z1750,Z1750⟩,⟨(R u112 Z2377 112),Z5992,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3229,Z6742,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z160,Z3521,(R Z6876 u123 123),Z160⟩,⟨Z1167,Z5066,(R Z7499 u123 123),Z1167⟩,⟨Z1959,Z5540,Z1959,Z1959⟩,⟨Z2646,Z6202,Z2646,Z2646⟩⟩,⟨⟨Z405,Z3763,Z7017,Z405⟩,⟨(R u32 Z1420 32),Z5168,(R Z7632 u123 123),(R u32 Z1420 32)⟩,⟨Z2079,Z5707,Z2079,Z2079⟩,⟨(R (R Z2813 u51 51) u53 53),Z6410,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z676,Z4767,(R Z7172 u123 123),Z676⟩,⟨(R u32 Z1580 32),Z5280,Z7782,(R u32 Z1580 32)⟩,⟨(R u112 Z2275 112),Z5817,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3006,Z6614,Z3006,Z3006⟩⟩,⟨⟨Z936,Z4927,Z7353,Z936⟩,⟨Z1797,Z5404,Z1797,Z1797⟩,⟨(R u48 Z2409 48),Z6030,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6765,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z263,Z3613,(R Z6915 u123 123),Z263⟩,⟨(R u32 Z1209 32),Z5091,Z7534,(R u32 Z1209 32)⟩,⟨Z1990,Z5571,Z1990,Z1990⟩,⟨Z2674,Z6258,Z2674,Z2674⟩⟩,⟨⟨(R u66 Z503 66),Z3830,Z7058,(R u66 Z503 66)⟩,⟨(R u96 Z1458 96),Z5192,(R Z7705 u89 89),(R u96 Z1458 96)⟩,⟨(R u122 Z2165 122),Z5743,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z2835,(R Z6496 u89 89),Z2835,Z2835⟩⟩,⟨⟨Z720,Z4802,(R Z7243 u89 89),Z720⟩,⟨(R u32 Z1630 32),Z5309,(R Z7817 u123 123),(R u32 Z1630 32)⟩,⟨Z2315,Z5852,Z2315,Z2315⟩,⟨Z3105,(R Z6668 u123 123),Z3105,Z3105⟩⟩,⟨⟨Z999,Z4960,(R Z7381 u123 123),Z999⟩,⟨Z1843,Z5432,Z1843,Z1843⟩,⟨(R u48 Z2458 48),Z6070,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3372,Z6788,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z3656,Z6949,(R u3 Z306 3)⟩,⟨(R u96 Z1247 96),Z5117,(R Z7566 u123 123),(R u96 Z1247 96)⟩,⟨Z2018,Z5609,Z2018,Z2018⟩,⟨Z2749,Z6310,Z2749,Z2749⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3875,Z7103,(R (R Z560 u67 67) u73 73)⟩,⟨(R Z1516 u85 85),Z5224,(R (R Z7725 u89 89) u123 123),(R Z1516 u85 85)⟩,⟨Z2202,Z5765,Z2202,Z2202⟩,⟨Z2870,Z6536,Z2870,Z2870⟩⟩,⟨⟨Z764,Z4861,Z7278,Z764⟩,⟨(R u96 Z1651 96),Z5342,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2341,Z5951,Z2341,Z2341⟩,⟨(R Z3153 u121 121),Z6718,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z1037,Z5013,(R Z7434 u89 89),Z1037⟩,⟨Z1869,Z5472,Z1869,Z1869⟩,⟨(R u112 Z2478 112),Z6110,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3434,(R Z6829 u89 89),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3446,(R Z6834 u89 89),(R u66 (R u65 Z65 65) 66)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5019,(R Z7439 u89 89),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5480,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2483 112),Z6120,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u3 Z319 3),Z3665,(R Z6957 u123 123),(R u3 Z319 3)⟩,⟨Z1307,Z5132,(R Z7582 u89 89),Z1307⟩,⟨Z2023,Z5652,Z2023,Z2023⟩,⟨(R (R Z2757 u50 50) u53 53),Z6328,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z567,Z3880,(R Z7120 u89 89),Z567⟩,⟨(R u32 Z1521 32),Z5231,Z7733,(R u32 Z1521 32)⟩,⟨Z2209,Z5772,Z2209,Z2209⟩,⟨Z2888,Z6548,Z2888,Z2888⟩⟩,⟨⟨Z771,Z4866,Z7297,Z771⟩,⟨(R u96 Z1656 96),Z5360,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2349 48),Z5964,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3179 u58 58),(R Z6729 u123 123),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3491,Z6856,(R u3 (R u1 Z103 1) 3)⟩,⟨(R Z1143 u85 85),Z5055,(R Z7477 u123 123),(R Z1143 u85 85)⟩,⟨Z1943,Z5524,Z1943,Z1943⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z6162 u123 123),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z366,Z3716,Z6992,Z366⟩,⟨Z1394,Z5151,Z7607,Z1394⟩,⟨(R u48 Z2050 48),Z5687,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2782,Z6380,Z2782,Z2782⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4749,(R Z7150 u123 123),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),Z5262,(R Z7768 u123 123),(R u96 Z1559 96)⟩,⟨(R u48 Z2248 48),Z5798,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u122 Z2991 122),Z6586,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4910,Z7324,(R (R Z904 u2 2) u17 17)⟩,⟨(R u66 Z1756 66),Z5389,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u112 Z2388 112),Z6004,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3252,Z6748,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3531,Z6887,(R u66 Z181 66)⟩,⟨Z1184,Z5071,(R Z7516 u89 89),Z1184⟩,⟨Z1969,Z5548,Z1969,Z1969⟩,⟨(R (R Z2651 u50 50) u51 51),Z6216,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z478,Z3813,(R Z7029 u123 123),Z478⟩,⟨(R u32 Z1431 32),Z5178,(R Z7692 u89 89),(R u32 Z1431 32)⟩,⟨(R (R Z2130 u97 97) u121 121),Z5714,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2821,Z6420,Z2821,Z2821⟩⟩,⟨⟨Z689,Z4775,(R Z7186 u123 123),Z689⟩,⟨(R u96 Z1601 96),Z5294,(R Z7792 u123 123),(R u96 Z1601 96)⟩,⟨(R u112 Z2286 112),Z5827,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3024 u51 51),Z6630,(R Z3024 u51 51),(R Z3024 u51 51)⟩⟩,⟨⟨Z967,Z4935,Z7362,Z967⟩,⟨(R (R Z1814 u67 67) u97 97),Z5409,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2429 112),Z6040,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3320,Z6771,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3618,Z6923,(R u66 Z286 66)⟩,⟨(R u32 Z1219 32),Z5100,Z7542,(R u32 Z1219 32)⟩,⟨Z2001,Z5577,Z2001,Z2001⟩,⟨Z2679,Z6276,Z2679,Z2679⟩⟩,⟨⟨(R u3 Z517 3),Z3857,(R Z7066 u123 123),(R u3 Z517 3)⟩,⟨(R u21 Z1480 21),Z5200,(R Z7711 u89 89),(R u21 Z1480 21)⟩,⟨(R u122 Z2176 122),Z5748,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z2840,(R Z6508 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z736,Z4816,Z7251,Z736⟩,⟨(R u32 Z1639 32),Z5320,(R Z7825 u123 123),(R u32 Z1639 32)⟩,⟨Z2328,Z5862,Z2328,Z2328⟩,⟨(R u57 Z3112 57),Z6686,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z1016,Z4981,Z7391,Z1016⟩,⟨Z1848,Z5454,Z1848,Z1848⟩,⟨(R u48 Z2466 48),Z6080,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3392,Z6797,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3452,Z6839,(R u66 (R u65 Z69 65) 66)⟩,⟨Z1095,Z5028,Z7444,Z1095⟩,⟨Z1905,Z5488,Z1905,Z1905⟩,⟨(R u113 Z2506 113),Z6132,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z346,Z3675,Z6964,Z346⟩,⟨(R u122 Z1351 122),Z5137,(R Z7587 u89 89),(R u122 Z1351 122)⟩,⟨Z2027,Z5664,Z2027,Z2027⟩,⟨Z2768,(R Z6342 u123 123),Z2768,Z2768⟩⟩,⟨⟨Z593,Z3884,(R Z7124 u89 89),Z593⟩,⟨(R u32 Z1531 32),Z5248,(R Z7739 u123 123),(R u32 Z1531 32)⟩,⟨Z2224,Z5778,Z2224,Z2224⟩,⟨(R u57 (R u49 Z2904 49) 57),Z6556,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z775,Z4875,Z7307,Z775⟩,⟨Z1723,Z5368,Z1723,Z1723⟩,⟨(R u48 Z2360 48),Z5976,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3184 u58 58),Z6734,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3500,Z6864,(R u3 Z146 3)⟩,⟨Z1147,Z5059,(R Z7488 u123 123),Z1147⟩,⟨Z1951,Z5529,Z1951,Z1951⟩,⟨(R u113 Z2605 113),Z6170,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z379,Z3756,Z7002,Z379⟩,⟨(R (R Z1409 u89 89) u123 123),Z5155,(R Z7616 u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u112 Z2065 112),Z5694,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2787,Z6388,Z2787,Z2787⟩⟩,⟨⟨Z660,Z4758,Z7154,Z660⟩,⟨(R u32 Z1573 32),Z5266,Z7772,(R u32 Z1573 32)⟩,⟨(R u48 Z2255 48),Z5810,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u122 (R Z2995 u121 121) 122),Z6598,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z920,Z4915,(R Z7344 u89 89),Z920⟩,⟨Z1765,Z5394,Z1765,Z1765⟩,⟨(R u48 Z2402 48),Z6012,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3261,Z6755,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z185,Z3559,Z6894,Z185⟩,⟨(R Z1195 u85 85),Z5078,(R Z7521 u89 89),(R Z1195 u85 85)⟩,⟨Z1973,Z5560,Z1973,Z1973⟩,⟨Z2663,Z6236,Z2663,Z2663⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3823,(R Z7042 u89 89),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1444 96),Z5183,(R Z7697 u89 89),(R u96 Z1444 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5721,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2828,Z6432,Z2828,Z2828⟩⟩,⟨⟨Z697,Z4785,Z7217,Z697⟩,⟨(R u96 Z1605 96),Z5301,Z7799,(R u96 Z1605 96)⟩,⟨Z2302,Z5837,Z2302,Z2302⟩,⟨(R Z3075 u58 58),(R Z6646 u123 123),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4941,Z7366,(R (R Z983 u67 67) u81 81)⟩,⟨Z1819,Z5415,Z1819,Z1819⟩,⟨(R u112 Z2433 112),Z6048,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3331,(R Z6777 u123 123),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3633,Z6933,(R u66 Z290 66)⟩,⟨(R u96 Z1235 96),Z5107,(R Z7550 u123 123),(R u96 Z1235 96)⟩,⟨Z2007,Z5583,Z2007,Z2007⟩,⟨(R u113 Z2713 113),(R Z6288 u123 123),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u3 Z530 3),Z3862,Z7090,(R u3 Z530 3)⟩,⟨(R u21 Z1486 21),Z5204,(R (R Z7716 u89 89) u123 123),(R u21 Z1486 21)⟩,⟨(R u122 Z2182 122),Z5753,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z2853,(R Z6516 u89 89),Z2853,Z2853⟩⟩,⟨⟨Z740,Z4828,(R Z7263 u123 123),Z740⟩,⟨(R u96 Z1644 96),Z5332,Z7836,(R u96 Z1644 96)⟩,⟨Z2333,Z5870,Z2333,Z2333⟩,⟨Z3121,Z6698,Z3121,Z3121⟩⟩,⟨⟨Z1021,Z4998,Z7406,Z1021⟩,⟨Z1853,Z5460,Z1853,Z1853⟩,⟨(R u48 Z2471 48),Z6088,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3397,Z6808,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3458,(R Z6846 u123 123),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1114,Z5036,(R Z7459 u123 123),Z1114⟩,⟨(R (R Z1922 u69 69) u97 97),Z5502,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2549 113),Z6142,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3684,(R Z6983 u89 89),(R Z351 u67 67)⟩,⟨Z1360,Z5141,Z7592,Z1360⟩,⟨(R u48 Z2035 48),Z5676,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2774,Z6350,Z2774,Z2774⟩⟩,⟨⟨Z614,Z4734,Z7130,Z614⟩,⟨(R u32 Z1535 32),Z5254,Z7750,(R u32 Z1535 32)⟩,⟨Z2233,Z5784,Z2233,Z2233⟩,⟨(R u57 (R u49 Z2911 49) 57),Z6568,(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4887,Z7312,(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5374,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2364 48),(R Z5986 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3208,Z6739,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z3515,Z6869,(R u3 Z151 3)⟩,⟨(R u21 Z1161 21),Z5063,Z7493,(R u21 Z1161 21)⟩,⟨Z1956,Z5537,Z1956,Z1956⟩,⟨(R Z2626 u123 123),Z6196,(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨Z386,Z3760,Z7008,Z386⟩,⟨(R u32 Z1414 32),Z5165,Z7622,(R u32 Z1414 32)⟩,⟨(R u112 Z2073 112),Z5703,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2807,Z6400,Z2807,Z2807⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4763,Z7162,(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1577 32),Z5272,Z7777,(R u32 Z1577 32)⟩,⟨(R u112 Z2269 112),Z5814,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u57 Z3000 57),Z6608,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u66 Z926 66),Z4921,(R Z7349 u89 89),(R u66 Z926 66)⟩,⟨(R u3 Z1783 3),Z5399,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2406 48),(R Z6024 u123 123),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6760,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z247,Z3575,Z6907,Z247⟩,⟨Z1201,Z5083,(R Z7529 u123 123),Z1201⟩,⟨Z1977,Z5565,Z1977,Z1977⟩,⟨Z2671,(R Z6250 u89 89),Z2671,Z2671⟩⟩,⟨⟨(R u66 Z500 66),Z3827,Z7054,(R u66 Z500 66)⟩,⟨(R u96 Z1452 96),Z5188,(R Z7701 u89 89),(R u96 Z1452 96)⟩,⟨(R Z2159 u58 58),Z5728,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z2832,Z6446,Z2832,Z2832⟩⟩,⟨⟨Z706,Z4793,(R Z7239 u89 89),Z706⟩,⟨(R u32 Z1627 32),Z5305,(R Z7810 u123 123),(R u32 Z1627 32)⟩,⟨Z2312,Z5848,Z2312,Z2312⟩,⟨(R u122 Z3093 122),Z6658,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z989,Z4950,(R Z7375 u123 123),Z989⟩,⟨Z1828,Z5423,Z1828,Z1828⟩,⟨(R u112 Z2437 112),Z6062,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3339,Z6783,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3644,(R Z6944 u123 123),(R Z297 u69 69)⟩,⟨(R u96 Z1242 96),Z5113,(R Z7559 u123 123),(R u96 Z1242 96)⟩,⟨Z2014,Z5597,Z2014,Z2014⟩,⟨(R Z2731 u85 85),Z6298,(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨Z548,Z3868,(R Z7096 u89 89),Z548⟩,⟨(R (R Z1513 u85 85) u89 89),Z5217,(R (R Z7721 u89 89) u123 123),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2193,Z5760,Z2193,Z2193⟩,⟨Z2866,(R Z6530 u89 89),Z2866,Z2866⟩⟩,⟨⟨Z748,Z4854,Z7273,Z748⟩,⟨(R u96 Z1648 96),Z5337,(R Z7848 u123 123),(R u96 Z1648 96)⟩,⟨Z2338,Z5879,Z2338,Z2338⟩,⟨Z3147,Z6713,Z3147,Z3147⟩⟩,⟨⟨Z1025,Z5002,Z7414,Z1025⟩,⟨Z1860,Z5469,Z1860,Z1860⟩,⟨(R u112 Z2475 112),Z6102,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3418,Z6814,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3465,Z6850,(R u3 (R u1 Z99 1) 3)⟩,⟨Z1139,Z5045,Z7469,Z1139⟩,⟨Z1930,Z5507,Z1930,Z1930⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6150,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨Z357,Z3710,(R Z6987 u89 89),Z357⟩,⟨Z1375,Z5146,Z7601,Z1375⟩,⟨(R u48 Z2044 48),Z5681,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2778,Z6368,Z2778,Z2778⟩⟩,⟨⟨Z621,Z4742,Z7140,Z621⟩,⟨(R u96 Z1549 96),Z5258,Z7758,(R u96 Z1549 96)⟩,⟨(R Z2240 u123 123),Z5788,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u122 Z2986 122),Z6576,(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4903,Z7319,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u66 Z1751 66),Z5380,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u112 Z2378 112),Z5994,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3234,Z6743,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z161,Z3522,Z6877,Z161⟩,⟨Z1168,Z5067,(R Z7512 u89 89),Z1168⟩,⟨Z1960,Z5541,Z1960,Z1960⟩,⟨Z2647,Z6206,Z2647,Z2647⟩⟩,⟨⟨Z459,Z3764,Z7018,Z459⟩,⟨(R u32 Z1424 32),Z5172,(R Z7688 u89 89),(R u32 Z1424 32)⟩,⟨Z2083,Z5708,Z2083,Z2083⟩,⟨Z2817,Z6412,Z2817,Z2817⟩⟩,⟨⟨Z677,Z4768,Z7174,Z677⟩,⟨(R u32 Z1581 32),Z5287,(R Z7785 u123 123),(R u32 Z1581 32)⟩,⟨(R u112 Z2279 112),Z5819,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3009,Z6616,Z3009,Z3009⟩⟩,⟨⟨Z941,Z4929,Z7356,Z941⟩,⟨Z1799,Z5405,Z1799,Z1799⟩,⟨(R u48 Z2410 48),Z6032,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6766,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z267,Z3614,Z6918,Z267⟩,⟨(R u32 Z1210 32),Z5093,Z7535,(R u32 Z1210 32)⟩,⟨Z1993,Z5573,Z1993,Z1993⟩,⟨Z2675,Z6260,Z2675,Z2675⟩⟩,⟨⟨Z504,Z3831,Z7059,Z504⟩,⟨Z1463,Z5194,(R Z7706 u89 89),Z1463⟩,⟨Z2167,Z5744,Z2167,Z2167⟩,⟨Z2836,(R Z6498 u89 89),Z2836,Z2836⟩⟩,⟨⟨Z721,Z4804,(R Z7244 u89 89),Z721⟩,⟨(R u32 Z1632 32),Z5312,Z7818,(R u32 Z1632 32)⟩,⟨Z2319,Z5857,Z2319,Z2319⟩,⟨(R u57 Z3106 57),Z6670,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z1005,Z4962,Z7383,Z1005⟩,⟨Z1844,Z5443,Z1844,Z1844⟩,⟨(R u48 Z2460 48),Z6072,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3375,(R Z6791 u123 123),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u3 Z307 3),Z3658,Z6950,(R u3 Z307 3)⟩,⟨(R u57 Z1258 57),Z5122,(R Z7578 u89 89),(R u57 Z1258 57)⟩,⟨Z2019,Z5621,Z2019,Z2019⟩,⟨Z2750,Z6314,Z2750,Z2750⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3876,(R Z7105 u123 123),(R (R Z562 u67 67) u73 73)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5225,(R Z7726 u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2203,Z5766,Z2203,Z2203⟩,⟨Z2878,Z6538,Z2878,Z2878⟩⟩,⟨⟨Z765,Z4862,(R Z7285 u123 123),Z765⟩,⟨(R u96 Z1652 96),Z5353,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2342,Z5954,Z2342,Z2342⟩,⟨(R Z3154 u121 121),(R Z6720 u89 89),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z1038,Z5014,(R Z7435 u89 89),Z1038⟩,⟨Z1870,Z5473,Z1870,Z1870⟩,⟨(R u112 Z2479 112),Z6112,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3436,(R Z6830 u89 89),Z3436,Z3436⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37053 ok37053)
