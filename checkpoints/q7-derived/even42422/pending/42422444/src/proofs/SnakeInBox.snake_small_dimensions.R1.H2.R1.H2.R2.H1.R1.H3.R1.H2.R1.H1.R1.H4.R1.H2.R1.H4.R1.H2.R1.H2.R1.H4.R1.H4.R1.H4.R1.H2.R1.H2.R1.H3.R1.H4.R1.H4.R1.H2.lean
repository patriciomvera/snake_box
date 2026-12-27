import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s17652 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 111059332120650) (lf 22541666230281) (lf 22541666230281)) (node (lf 103916399583387) (lf 8781397861293667696666) (lf 103916399583387) (lf 103916399583387)) (lf 66527500509225) (lf 7896107275837910876200)) (node (node (lf 1261056277933719577) (lf 5503221768) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 13826064583) (lf 1044943972181000228) (lf 13826064583) (lf 13826064583)) (lf 69827109511223) (lf 9150566947541339553850)) (node (node (lf 12215238823) (lf 84667898478604) (lf 12215238823) (lf 12215238823)) (node (lf 122609439694991) (lf 1044928579018194986) (lf 122609439694991) (lf 122609439694991)) (lf 3359007) (lf 17247649800)) (node (node (lf 8781505959783715651750) (lf 6272586617472006963214) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6376087635) (lf 9371927853336512643088) (lf 10805198884))) (node (node (node (lf 1171471) (lf 1157555961956515948) (lf 1171471) (lf 1171471)) (node (lf 16980091053) (lf 84670180524058) (lf 16980091053) (lf 16980091053)) (lf 68177238007884) (lf 9371864818334892130348)) (node (node (lf 120407194837147) (lf 93463052107784) (lf 120407194837147) (lf 120407194837147)) (node (lf 118761216090310) (lf 127551268519972) (lf 118761216090310) (lf 118761216090310)) (lf 8456732762) (lf 9372062992111659581512)) (node (node (lf 31888924573739) (lf 91264028819468) (lf 31888924573739) (lf 31888924573739)) (node (lf 7583965261) (lf 909820591136653354) (lf 7583965261) (lf 7583965261)) (lf 3424585) (lf 17247649804)) (node (node (lf 11879686289) (lf 7453232281387094294542) (lf 11879686289) (lf 11879686289)) (lf 6241820749) (lf 9372080980121890029592) (lf 91270270304294))) (node (node (node (lf 1187857) (lf 129749619933192) (lf 1187857) (lf 1187857)) (node (lf 17114325167) (lf 84670314856474) (lf 17114325167) (lf 17114325167)) (lf 62129856700463) (lf 9150539919346505515054)) (node (node (lf 10551960982613844549658) (lf 108857154650120) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 59928551710789) (lf 1044926379994939430) (lf 59928551710789) (lf 59928551710789)) (lf 8523800639) (lf 9372081013107238862932)) (node (node (lf 33538124849165) (lf 93466273333260) (lf 33538124849165) (lf 33538124849165)) (node (lf 1744981) (lf 111056177938500) (lf 1744981) (lf 1744981)) (lf 3408249) (lf 141296774299662)) (node (node (lf 65424767508519) (lf 909805195021025294) (lf 65424767508519) (lf 65424767508519)) (lf 6375989279) (lf 9298239962830412316700) (lf 1157533967294447658))) (node (node (node (lf 1482905) (lf 747682203089190920) (lf 1482905) (lf 1482905)) (node (lf 1515681) (lf 909820588183601188) (lf 1515681) (lf 1515681)) (lf 111225898279995991999184976) (lf 9150485880549023481910)) (node (node (lf 1319057) (lf 130849669234696) (lf 1319057) (lf 1319057)) (node (lf 52232104534087) (lf 909818392113397798) (lf 52232104534087) (lf 52232104534087)) (lf 3482023) (lf 9298276037806919712880)) (node (node (lf 91277957943850287122137102) (lf 111056177938444) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120901719) (lf 1071965570347974726) (lf 8120901719) (lf 8120901719)) (lf 8043492064049366286352) (lf 909811795781828634)) (node (node (lf 8120639513) (lf 765696601867190298) (lf 8120639513) (lf 8120639513)) (lf 2105567) (lf 8855419026968287068190) (lf 141300800766020)))) (node (node (node (node (lf 21991843299337) (lf 1157555959674814538) (lf 21991843299337) (lf 21991843299337)) (node (lf 855787295844155546) (lf 7305676349792728727578) (lf 855787295844155546) (lf 855787295844155546)) (lf 65977744687144) (lf 9150548923247225389096)) (node (node (lf 1269787) (lf 7784923144) (lf 1269787) (lf 1269787)) (node (lf 44535120453701) (lf 108859570569252) (lf 44535120453701) (lf 44535120453701)) (lf 69277286588470) (lf 9298239979323086733370)) (node (node (lf 22542605918217) (lf 91262015537164) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532684431) (lf 93466407764010) (lf 131405532684431) (lf 131405532684431)) (lf 3359023) (lf 17247944712)) (node (node (lf 8781505959233624260750) (lf 765690004797423630) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6107521051) (lf 6198808653873847435288) (lf 17247928356))) (node (node (node (lf 43433863667727) (lf 141303217045614) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228309039) (lf 8781541976481743814682) (lf 4228309039) (lf 4228309039)) (lf 139104396091597) (lf 9372080991117006307372)) (node (node (lf 119859250954395) (lf 1044928579017981960) (lf 119859250954395) (lf 119859250954395)) (node (lf 50033081294923) (lf 130849669234724) (lf 50033081294923) (lf 50033081294923)) (lf 8389566573) (lf 9372026965513663807564)) (node (node (lf 102816082665643) (lf 1044926379994693644) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448521) (lf 93466273660970) (lf 14027448521) (lf 14027448521)) (lf 3375457) (lf 17247944716)) (node (node (lf 12550856885) (lf 8781397854696597929998) (lf 12550856885) (lf 12550856885)) (lf 14832853205) (lf 8043492070646436053020) (lf 1157554857747251238))) (node (node (node (lf 26939175854089) (lf 693632409685573640) (lf 26939175854089) (lf 26939175854089)) (node (lf 516145) (lf 84670315135002) (lf 516145) (lf 516145)) (lf 61580100878382) (lf 9371909855430677545006)) (node (node (lf 12819095707) (lf 108859436351496) (lf 12819095707) (lf 12819095707)) (node (lf 51132458639373) (lf 91267384508454) (lf 51132458639373) (lf 51132458639373)) (lf 1153061708313116862) (lf 9371927891819419615318)) (node (node (lf 130304812884139) (lf 5503483916) (lf 130304812884139) (lf 130304812884139)) (node (lf 12544308438262711230546) (lf 127550328815684) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3416479) (lf 141296774594574)) (node (node (lf 12416639143) (lf 1071934784022282254) (lf 12416639143) (lf 12416639143)) (lf 17114587355) (lf 9371702681051725103134) (lf 93463991631905))) (node (node (node (lf 1745053) (lf 909811792090447880) (lf 1745053) (lf 1745053)) (node (lf 2105505) (lf 93466273333284) (lf 2105505) (lf 2105505)) (lf 132507192107241) (lf 9150666024534118629430)) (node (node (lf 3490021413) (lf 78069889089548) (lf 3490021413) (lf 3490021413)) (node (lf 61028197523471) (lf 91267250405414) (lf 61028197523471) (lf 61028197523471)) (lf 3490065) (lf 10805583884)) (node (node (lf 97318524477583) (lf 111058593857548) (lf 97318524477583) (lf 97318524477583)) (node (lf 5973286937) (lf 111058593923146) (lf 5973286937) (lf 5973286937)) (lf 7600833256674315042832) (lf 1044923634571608090)) (node (node (lf 16711622839) (lf 84667898560538) (lf 16711622839) (lf 16711622839)) (lf 2105565) (lf 9298239963929923944478) (lf 141303216980036)))) (node (node (node (node (lf 24740957921293) (lf 141303082745938) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094074909) (lf 765696606833295386) (lf 4094074909) (lf 4094074909)) (lf 131957033337000) (lf 9372026945722454507560)) (node (node (lf 3959660571) (lf 891803990382395400) (lf 3959660571) (lf 3959660571)) (node (lf 57729259986953) (lf 1071967769371164708) (lf 57729259986953) (lf 57729259986953)) (lf 66528440393833) (lf 9372080998813587701818)) (node (node (lf 26940786647049) (lf 111055640756236) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781587041621250719886) (lf 8707755008982864412714) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3424567) (lf 93461307203596)) (node (node (lf 3288702993) (lf 78070828793870) (lf 3288702993) (lf 3288702993)) (lf 999920078253801626) (lf 8043492068447412797464) (lf 91264028819489))) (node (node (node (lf 42884040736783) (lf 2416017416) (lf 42884040736783) (lf 42884040736783)) (node (lf 8523341855) (lf 8707773014585280905242) (lf 8523341855) (lf 8523341855)) (lf 138554573168844) (lf 9150404811357684154414)) (node (node (lf 10478164998020239958042) (lf 93466407550984) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 6040436811) (lf 7453250308979743342630) (lf 6040436811) (lf 6040436811)) (lf 8389500989) (lf 9298122896727891165262)) (node (node (lf 12483674283) (lf 91267384262668) (lf 12483674283) (lf 12483674283)) (node (lf 14027432081) (lf 8781713122063677227050) (lf 14027432081) (lf 14027432081)) (lf 3514795) (lf 747686058359308302)) (node (node (lf 1482805) (lf 7305676343195658960910) (lf 1482805) (lf 1482805)) (lf 16980353229) (lf 9297996768450533867548) (lf 141298385190950))) (node (node (node (lf 114910844559503) (lf 78069889089544) (lf 114910844559503) (lf 114910844559503)) (node (lf 1564857) (lf 909818389160312868) (lf 1564857) (lf 1564857)) (lf 132507191861423) (lf 9372062977818008420398)) (node (node (lf 1318945) (lf 111058459639816) (lf 1318945) (lf 1318945)) (node (lf 130306960629963) (lf 8781541983078813581350) (lf 130306960629963) (lf 130306960629963)) (lf 1056889) (lf 9372062999808240975958)) (node (node (lf 129754989985965) (lf 7919403020) (lf 129754989985965) (lf 129754989985965)) (node (lf 65426915254343) (lf 1071984262045827140) (lf 65426915254343) (lf 65426915254343)) (lf 5829855753602429288464) (lf 765696601867165722)) (node (node (lf 1499303) (lf 909805195557945358) (lf 1499303) (lf 1499303)) (lf 14967038111) (lf 8043600158137004769310) (lf 1157554858015686698))) (node (node (node (lf 14429708441) (lf 1071941381091704840) (lf 14429708441) (lf 14429708441)) (node (lf 5637734469) (lf 5503483940) (lf 5637734469) (lf 5637734469)) (lf 68727597867093) (lf 8043699252721969889338)) (node (node (lf 3087335463) (lf 1062927584632881164) (lf 3087335463) (lf 3087335463)) (node (lf 114912858300615) (lf 8781713119864653971494) (lf 114912858300615) (lf 114912858300615)) (lf 3375385) (lf 17247076360)) (node (node (lf 131403384971431) (lf 7785299980) (lf 131403384971431) (lf 131403384971431)) (lf 16711885015) (lf 9371729694952907980816) (lf 88521021751322)) (node (node (lf 16711622809) (lf 84670180261914) (lf 16711622809) (lf 16711622809)) (lf 1777825) (lf 8043564134837543878696) (lf 108860308865094)))) (node (node (node (node (lf 24191134990349) (lf 1157554862176436328) (lf 24191134990349) (lf 24191134990349)) (node (lf 16980091067) (lf 84667898822682) (lf 16980091067) (lf 16980091067)) (lf 68727060930637) (lf 8855220876281263800364)) (node (node (lf 6107160603) (lf 1062940778772611080) (lf 6107160603) (lf 6107160603)) (node (lf 99135754527527676485877768) (lf 129749620506660) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8523849819) (lf 9150548940839411433544)) (node (node (lf 101166882300070) (lf 130849265975308) (lf 101166882300070) (lf 101166882300070)) (node (lf 5436465229) (lf 909820588720734250) (lf 5436465229) (lf 5436465229)) (lf 3473729) (lf 108860308766732)) (node (node (lf 11879702697) (lf 78073110495246) (lf 11879702697) (lf 11879702697)) (lf 122060489179290) (lf 9371783742546483036184) (lf 891803994342080550))) (node (node (node (lf 113260302041231) (lf 108856348868616) (lf 113260302041231) (lf 113260302041231)) (node (lf 12819292335) (lf 1044919782925287450) (lf 12819292335) (lf 12819292335)) (lf 1135039063399170220) (lf 8855337970971087274030)) (node (node (lf 14832345243) (lf 127550328700936) (lf 14832345243) (lf 14832345243)) (node (lf 14631420107) (lf 765703203903062054) (lf 14631420107) (lf 14631420107)) (lf 1153060608667254972) (lf 9371927887421373104206)) (node (node (lf 24741897609229) (lf 93463991631884) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 108857154650180) (lf 5839167571) (lf 5839167571)) (lf 3441009) (lf 78073983172622)) (node (node (lf 1387172460931514421) (lf 8707628892800135020558) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 6376087583) (lf 8855419025868775440412) (lf 93467145961514))) (node (node (node (lf 679963) (lf 1062927584632881160) (lf 679963) (lf 679963)) (node (lf 1548465) (lf 91267250044964) (lf 1548465) (lf 1548465)) (lf 1144046262788145326) (lf 9298239976024551850036)) (node (node (lf 270353) (lf 130849266352136) (lf 270353) (lf 270353)) (node (lf 129757137731789) (lf 8560199068592405823526) (lf 129757137731789) (lf 129757137731789)) (lf 2105593) (lf 9372026973210245202010)) (node (node (lf 61026049810471) (lf 1062958370958917644) (lf 61026049810471) (lf 61026049810471)) (node (lf 14564384967) (lf 8560199086184591867974) (lf 14564384967) (lf 14564384967)) (lf 6420169578360718196752) (lf 891801247240732698)) (node (node (lf 8120639543) (lf 1071934784022396942) (lf 8120639543) (lf 8120639543)) (lf 778329) (lf 8043681222930297585694) (lf 141298653626410))) (node (node (node (lf 14362591384) (lf 93461307228168) (lf 14362591384) (lf 14362591384)) (node (lf 5235081287) (lf 7785185316) (lf 5235081287) (lf 5235081287)) (lf 68177774944340) (lf 9150548933142830039098)) (node (node (lf 100067236446375) (lf 747682203089190924) (lf 100067236446375) (lf 100067236446375)) (node (lf 122609439695047) (lf 91267384901670) (lf 122609439695047) (lf 122609439695047)) (lf 3391773) (lf 93461307203592)) (node (node (lf 105015105872015) (lf 130849669234700) (lf 105015105872015) (lf 105015105872015)) (lf 16711884953) (lf 9371783738148436525072) (lf 93461307228193)) (node (node (lf 4228341787) (lf 7305658335394219212826) (lf 4228341787) (lf 4228341787)) (lf 1908841) (lf 9371729708147047514152) (lf 1157555959406379078))))) (node (node (node (node (node (lf 40133852274697) (lf 141300800831562) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819325099) (lf 747682208323780634) (lf 12819325099) (lf 12819325099)) (lf 65978214719560) (lf 9371846801737359360040)) (node (node (lf 10330573028833030774792) (lf 127550328438792) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 14362935495) (lf 1062958370958917668) (lf 14362935495) (lf 14362935495)) (lf 66528440148023) (lf 9298140900131284402234)) (node (node (lf 1384489) (lf 1062934181702746124) (lf 1384489) (lf 1384489)) (node (lf 131405532717199) (lf 1062942977796112426) (lf 131405532717199) (lf 131405532717199)) (lf 3408159) (lf 141302814277640)) (node (node (lf 8781442908838841073806) (lf 693632412504244238) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 6376087579) (lf 9372026932528314974224) (lf 17247649828))) (node (node (node (lf 25840603766799) (lf 141303082811500) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228341815) (lf 84670314741786) (lf 4228341815) (lf 4228341815)) (lf 68177238007852) (lf 8855419034664868462636)) (node (node (lf 102265185861787) (lf 891806189405683720) (lf 102265185861787) (lf 102265185861787)) (node (lf 1044953874766045382) (lf 1071986461069115428) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 8322236474) (lf 9372081006510169096264)) (node (node (lf 3087368235) (lf 891803990382395404) (lf 3087368235) (lf 3087368235)) (node (lf 5436448785) (lf 1044928579018309674) (lf 5436448785) (lf 5436448785)) (lf 3457357) (lf 141303082745868)) (node (node (lf 11879653521) (lf 747675608972312590) (lf 11879653521) (lf 11879653521)) (lf 8389369941) (lf 6198817663272125448220) (lf 91268122820646))) (node (node (node (lf 9346855575561) (lf 130849265778696) (lf 9346855575561) (lf 9346855575561)) (node (lf 17114325151) (lf 8781695098869074690074) (lf 17114325151) (lf 17114325151)) (lf 69826438094895) (lf 9298113871936450363438)) (node (node (lf 86441664369572614550798350) (lf 1044943972181000200) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 42336231399437) (lf 1062940778772856870) (lf 42336231399437) (lf 42336231399437)) (lf 115457138711701987074490430) (lf 8855419057754612645974)) (node (node (lf 59926403915789) (lf 93466407550988) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158341) (lf 1044946171204288580) (lf 64327135158341) (lf 64327135158341)) (lf 3424633) (lf 1157552657113350158)) (node (node (lf 65425170161703) (lf 78070829056014) (lf 65425170161703) (lf 65425170161703)) (lf 8523603999) (lf 9372026939125384740892) (lf 909820588183601185))) (node (node (node (lf 1745049) (lf 765696601867108360) (lf 1745049) (lf 1745049)) (node (lf 2105529) (lf 93463991631908) (lf 2105529) (lf 2105529)) (lf 111225898279995991998988336) (lf 9371846809433940754486)) (node (node (lf 29140078370853) (lf 78067741605900) (lf 29140078370853) (lf 29140078370853)) (node (lf 61028197556295) (lf 1044926379995054118) (lf 61028197556295) (lf 61028197556295)) (lf 3547567) (lf 9372063014101892137072)) (node (node (lf 97318524510375) (lf 1062960569982205964) (lf 97318524510375) (lf 97318524510375)) (node (lf 5973385289) (lf 108859570667590) (lf 5973385289) (lf 5973385289)) (lf 9371657637358869921808) (lf 1157536165243994138)) (node (node (lf 12416639157) (lf 84666959036442) (lf 12416639157) (lf 12416639157)) (lf 1826977) (lf 9150566932148176764958) (lf 17247649860)))) (node (node (node (node (lf 39584029343753) (lf 141300801110090) (lf 39584029343753) (lf 39584029343753)) (node (lf 4094124085) (lf 765696604551594010) (lf 4094124085) (lf 4094124085)) (lf 132506789159081) (lf 8855419032465845207080)) (node (node (lf 2080612379) (lf 7919140872) (lf 2080612379) (lf 2080612379)) (node (lf 48933166964805) (lf 111056177938468) (lf 48933166964805) (lf 48933166964805)) (lf 65978684325942) (lf 9372026955618059157562)) (node (node (lf 57727112241189) (lf 93461307228172) (lf 57727112241189) (lf 57727112241189)) (node (lf 131406606491791) (lf 7453376411968333201450) (lf 131406606491791) (lf 131406606491791)) (lf 3391797) (lf 88521021014028)) (node (node (lf 3288719405) (lf 78069889269774) (lf 3288719405) (lf 3288719405)) (lf 121510733373595) (lf 8043483061248158040088) (lf 17247944740))) (node (node (node (lf 25290780835855) (lf 17247944820) (lf 25290780835855) (lf 25290780835855)) (node (lf 4228309023) (lf 891797396534116378) (lf 4228309023) (lf 4228309023)) (lf 139104396091565) (lf 7822230230848925761582)) (node (node (lf 119859250970779) (lf 1062942977795899400) (lf 119859250970779) (lf 119859250970779)) (node (lf 49483258363979) (lf 7919796260) (lf 49483258363979) (lf 49483258363979)) (lf 8389566557) (lf 9298276018015710412876)) (node (node (lf 102266259734699) (lf 1062940778772611084) (lf 102266259734699) (lf 102266259734699)) (node (lf 16174948559) (lf 93466407878698) (lf 16174948559) (lf 16174948559)) (lf 3408225) (lf 725164211931660302)) (node (node (lf 1532085) (lf 747675611254013966) (lf 1532085) (lf 1532085)) (lf 14832853197) (lf 9371657643955939688476) (lf 1071947978161569825))) (node (node (node (lf 44531361898505) (lf 78067741605896) (lf 44531361898505) (lf 44531361898505)) (node (lf 466993) (lf 765703198936973348) (lf 466993) (lf 466993)) (lf 69276682272814) (lf 9371927869829187059758)) (node (node (lf 122606218076303) (lf 108859570569224) (lf 122606218076303) (lf 122606218076303)) (node (lf 59928551661581) (lf 7453376409769309945894) (lf 59928551661581) (lf 59928551661581)) (lf 2105473) (lf 9150666042126304673878)) (node (node (lf 103365905588394) (lf 127550328700940) (lf 103365905588394) (lf 103365905588394)) (node (lf 14765719765) (lf 129749620506692) (lf 14765719765) (lf 14765719765)) (lf 3383707) (lf 88521021095962)) (node (node (lf 1515703) (lf 78073244975118) (lf 1515703) (lf 1515703)) (lf 14967070879) (lf 6862963501421172195358) (lf 93469293559850))) (node (node (node (lf 14295670941) (lf 84667898478600) (lf 14295670941) (lf 14295670941)) (node (lf 9445588753034933305504) (lf 93466407551012) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 132507057856721) (lf 9372026953419035902006)) (node (node (lf 1368103) (lf 891790796242665484) (lf 1368103) (lf 1368103)) (node (lf 61029271330831) (lf 91267384623142) (lf 61029271330831) (lf 61029271330831)) (lf 3358995) (lf 88521021857818)) (node (node (lf 131403519221927) (lf 127550328815628) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120901657) (lf 127551268520018) (lf 8120901657) (lf 8120901657)) (lf 8043555114444149587984) (lf 1157552657918656538)) (node (node (lf 12416622761) (lf 1044919782924910618) (lf 12416622761) (lf 12416622761)) (lf 1810593) (lf 9372026940224896368670) (lf 17247928388)))) (node (node (node (node (lf 42333143965709) (lf 141303216980050) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094009373) (lf 765696606967513114) (lf 4094009373) (lf 4094009373)) (lf 136355079848104) (lf 9298275998224501112872)) (node (node (lf 6107144219) (lf 909818389160312840) (lf 6107144219) (lf 6107144219)) (node (lf 44535120437257) (lf 111058459639844) (lf 44535120437257) (lf 44535120437257)) (lf 113643749955258445950812216) (lf 8855355999663247949896)) (node (node (lf 57727112224777) (lf 5503221772) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125297806) (lf 8781541985277836836906) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3375425) (lf 10805084172)) (node (node (lf 3288670225) (lf 1044913185855143950) (lf 3288670225) (lf 3288670225)) (lf 122060556427418) (lf 7822230218754297856024) (lf 91268122705958))) (node (node (node (lf 113811198713999) (lf 91262015340552) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819325111) (lf 8781559990880253329434) (lf 12819325111) (lf 12819325111)) (lf 138554573168812) (lf 8043618181331607306286)) (node (node (lf 85837127663781805736280076) (lf 108856349327368) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 120410416455883) (lf 765703201621360678) (lf 120410416455883) (lf 120410416455883)) (lf 114852675792886373586534460) (lf 9371909873022863589454)) (node (node (lf 1417261) (lf 93463052107788) (lf 1417261) (lf 1417261)) (node (lf 16174948553) (lf 1062942978333311018) (lf 16174948553) (lf 16174948553)) (lf 3539297) (lf 765690004797399054)) (node (node (lf 64325255864357) (lf 7453250295785603809294) (lf 64325255864357) (lf 64325255864357)) (lf 6376087639) (lf 9371783744745506291740) (lf 91270270599206))) (node (node (node (lf 936845490254913678) (lf 909805195020582920) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1564849) (lf 91264968343588) (lf 1564849) (lf 1564849)) (lf 139654084813006) (lf 9372080992216517935150)) (node (node (lf 270367) (lf 111058593857544) (lf 270367) (lf 270367)) (node (lf 1062970472298815690) (lf 891803993469665318) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1056881) (lf 9372081014206750490710)) (node (node (lf 1433647) (lf 909835981346619404) (lf 1433647) (lf 1433647)) (node (lf 65427317907539) (lf 127551268520004) (lf 65427317907539) (lf 65427317907539)) (lf 8043465042451602014224) (lf 765700457674129434)) (node (node (lf 12819292327) (lf 8781559984283183562766) (lf 12819292327) (lf 12819292327)) (lf 17114587343) (lf 8043618172535514284062) (lf 1071950177184858145))) (node (node (node (lf 14429905049) (lf 84670180179976) (lf 14429905049) (lf 14429905049)) (node (lf 5637767237) (lf 127550328700964) (lf 5637767237) (lf 5637767237)) (lf 68727597867061) (lf 9298077849736501100602)) (node (node (lf 3624206375) (lf 1071934784021839884) (lf 3624206375) (lf 3624206375)) (node (lf 131405666967751) (lf 1062940779310055462) (lf 131405666967751) (lf 131405666967751)) (lf 3408153) (lf 88520215609352)) (node (node (lf 105015105904783) (lf 7919517708) (lf 105015105904783) (lf 105015105904783)) (lf 14564368585) (lf 9371765723749927010320) (lf 88521021767706)) (node (node (lf 1531963) (lf 84670314479642) (lf 1531963) (lf 1531963)) (lf 2105553) (lf 8855220874082240544808) (lf 141300532396102)))) (node (node (node (node (lf 41783321034765) (lf 1157555961688080488) (lf 41783321034765) (lf 41783321034765)) (node (lf 12685058221) (lf 1044919782925172762) (lf 12685058221) (lf 12685058221)) (lf 68727060930605) (lf 9297942734051098345516)) (node (node (lf 50031738740763) (lf 1071947978161569800) (lf 50031738740763) (lf 50031738740763)) (node (lf 128107132035271) (lf 130849266352164) (lf 128107132035271) (lf 128107132035271)) (lf 8523849787) (lf 8855419050058031251528)) (node (node (lf 1044936280432255142) (lf 7784923148) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 5436465225) (lf 8560199070791429079082) (lf 5436465225) (lf 5436465225)) (lf 3506497) (lf 141300800765964)) (node (node (lf 11879702673) (lf 78073244712974) (lf 11879702673) (lf 11879702673)) (lf 6241869909) (lf 9298140881439586730008) (lf 1157533967026012198))) (node (node (node (lf 113261375783055) (lf 111055640559624) (lf 113261375783055) (lf 113261375783055)) (node (lf 12819292319) (lf 1062934181703204890) (lf 12819292319) (lf 12819292319)) (lf 1957999) (lf 9150485876150976970798)) (node (node (lf 990895282853224602) (lf 129749620391944) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1679437) (lf 891803990382641190) (lf 1679437) (lf 1679437)) (lf 2089087) (lf 9372081009808703979598)) (node (node (lf 59926403964965) (lf 1044928579017981964) (lf 59926403964965) (lf 59926403964965)) (node (lf 6107603027) (lf 1044943972181000260) (lf 6107603027) (lf 6107603027)) (lf 3457393) (lf 141296774184974)) (node (node (lf 1515701) (lf 765690009763528718) (lf 1515701) (lf 1515701)) (lf 6376054863) (lf 9150566931048665137180) (lf 141298653233194))) (node (node (node (lf 18388500506) (lf 1071934784021839880) (lf 18388500506) (lf 18388500506)) (node (lf 1548449) (lf 91267384262692) (lf 1548449) (lf 1548449)) (lf 139654017433774) (lf 9372026952319524274228)) (node (node (lf 1319071) (lf 7785299976) (lf 1319071) (lf 1319071)) (node (lf 1695823) (lf 8707773021182350671910) (lf 1695823) (lf 1695823)) (lf 2105585) (lf 9298276025712291807322)) (node (node (lf 34637770743823) (lf 1071965570347876364) (lf 34637770743823) (lf 34637770743823)) (node (lf 14967038151) (lf 8707773038774536716358) (lf 14967038151) (lf 14967038151)) (lf 6198817656675055681552) (lf 1157533966220705818)) (node (node (lf 3825639465) (lf 78073245089806) (lf 3825639465) (lf 3825639465)) (lf 106390194915959185433296928) (lf 8043699237328807100446) (lf 93466407551009))) (node (node (node (lf 14362787992) (lf 4563697672) (lf 14362787992) (lf 14362787992)) (node (lf 5771952199) (lf 7919403044) (lf 5771952199) (lf 5771952199)) (lf 65978550091828) (lf 9298122885732774887482)) (node (node (lf 100067236446375) (lf 84666958954508) (lf 100067236446375) (lf 100067236446375)) (node (lf 131405532717255) (lf 891806189405896746) (lf 131405532717255) (lf 131405532717255)) (lf 3440925) (lf 17247535112)) (node (node (lf 131404458746023) (lf 7919796236) (lf 131404458746023) (lf 131404458746023)) (lf 1794139) (lf 9371864802941729341456) (lf 17247535140)) (node (node (lf 3959775259) (lf 7453232287984164061210) (lf 3959775259) (lf 3959775259)) (lf 66528037642313) (lf 7379517376979811090472) (lf 141300532674630))))) (node (node (node (node (node (lf 40134926016521) (lf 1157552661139882058) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819325083) (lf 747682208457998362) (lf 12819325083) (lf 12819325083)) (lf 65978214719528) (lf 9371864816135868874792)) (node (node (lf 1515673) (lf 129749620129800) (lf 1515673) (lf 1515673)) (node (lf 14362984647) (lf 1071965570347876388) (lf 14362984647) (lf 14362984647)) (lf 69826975031351) (lf 9371927876426256826426)) (node (node (lf 26940786663461) (lf 1071941381091704844) (lf 26940786663461) (lf 26940786663461)) (node (lf 131406606491847) (lf 1071950177185071146) (lf 131406606491847) (lf 131406606491847)) (lf 3490079) (lf 141303082745864)) (node (node (lf 8781505959783715651726) (lf 693632413443768334) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 6107586635) (lf 9372080975723843518480) (lf 141302814277668))) (node (node (node (lf 43432789811215) (lf 141303082827884) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228341807) (lf 7453376403172240179226) (lf 4228341807) (lf 4228341807)) (lf 61579966644268) (lf 9298239971626505338924)) (node (node (lf 119857371906203) (lf 909820588183601160) (lf 119857371906203) (lf 119857371906203)) (node (lf 127557846040777) (lf 129750157590564) (lf 127557846040777) (lf 127557846040777)) (lf 8456454202) (lf 9298140910026889052236)) (node (node (lf 3892674603) (lf 909818389160312844) (lf 3892674603) (lf 3892674603)) (node (lf 7583965201) (lf 1062942977796227114) (lf 7583965201) (lf 7583965201)) (lf 3457359) (lf 141303216979980)) (node (node (lf 16174686377) (lf 8560036925811680657422) (lf 16174686377) (lf 16174686377)) (lf 6241755165) (lf 6346391615862070296604) (lf 141298384912422))) (node (node (node (lf 26939175854093) (lf 7784726536) (lf 26939175854093) (lf 26939175854093)) (node (lf 516157) (lf 1062934182240288794) (lf 516157) (lf 516157)) (lf 69276749652046) (lf 9371900848231422787630)) (node (node (lf 10551960982613844549646) (lf 1062958370958917640) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 51132458688525) (lf 1071947978161815590) (lf 51132458688525) (lf 51132458688525)) (lf 140754603065566) (lf 9150566962934502342742)) (node (node (lf 90673421238059478307651596) (lf 108856349327372) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 64327403610181) (lf 1062960569982206020) (lf 64327403610181) (lf 64327403610181)) (lf 3449251) (lf 1157554856136638478)) (node (node (lf 1396149973103861798) (lf 1044913185855406094) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14967070935) (lf 9372080982320913285148) (lf 909820591874850858))) (node (node (node (lf 14295670937) (lf 84666958954504) (lf 14295670937) (lf 14295670937)) (node (lf 1450145) (lf 1044928579017981988) (lf 1450145) (lf 1450145)) (lf 111225898279995991730552880) (lf 9371864823832450269238)) (node (node (lf 2953117733) (lf 747675606019325964) (lf 2953117733) (lf 2953117733)) (node (lf 43435743043599) (lf 1062940778772971558) (lf 43435743043599) (lf 43435743043599)) (lf 3383707) (lf 9372081028500401651824)) (node (node (lf 97318524510351) (lf 1071967769371164684) (lf 97318524510351) (lf 97318524510351)) (node (lf 8120901717) (lf 1071967769371230282) (lf 8120901717) (lf 8120901717)) (lf 6420241635954756255760) (lf 88521021472794)) (node (node (lf 12416639145) (lf 891797393312612378) (lf 12416639145) (lf 12416639145)) (lf 1810649) (lf 9298140884738121613342) (lf 141302814277700)))) (node (node (node (node (lf 39585103085577) (lf 141300801126474) (lf 39585103085577) (lf 39585103085577)) (node (lf 4094124061) (lf 8707628899397204787226) (lf 4094124061) (lf 4094124061)) (lf 136355549880520) (lf 9371927866530652176424)) (node (node (lf 32437673631771) (lf 765703198936973320) (lf 32437673631771) (lf 32437673631771)) (node (lf 57729259987013) (lf 1044946171204288548) (lf 57729259987013) (lf 57729259987013)) (lf 69277219209270) (lf 9298276008120105762874)) (node (node (lf 26940786663433) (lf 4563697676) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125297862) (lf 891806190211219498) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3424565) (lf 2416189452)) (node (node (lf 3288719401) (lf 891790796242845710) (lf 3288719401) (lf 3288719401)) (lf 122610245001371) (lf 9371648634557661675544) (lf 765703198936973345))) (node (node (node (lf 42882966880271) (lf 78066265194504) (lf 42882966880271) (lf 42882966880271)) (node (lf 4228243487) (lf 909811792627712026) (lf 4228243487) (lf 4228243487)) (lf 132507057627309) (lf 9371756733043346669614)) (node (node (lf 1286173) (lf 1071950177184858120) (lf 1286173) (lf 1286173)) (node (lf 5235114059) (lf 765703200681836582) (lf 5235114059) (lf 5235114059)) (lf 8389566525) (lf 9372081008709192351820)) (node (node (lf 11678351531) (lf 1071947978161569804) (lf 11678351531) (lf 11678351531)) (node (lf 14027448465) (lf 8781695107665167712298) (lf 14027448465) (lf 14027448465)) (lf 3440993) (lf 78067741761550)) (node (node (lf 1532087) (lf 747675611388231694) (lf 1532087) (lf 1532087)) (lf 16980353243) (lf 9371765730346996776988) (lf 1071947981584711718))) (node (node (node (lf 82209907429036952849072140) (lf 747675606019325960) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 96718788214909369626001440) (lf 91264028819492) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 140203907735759) (lf 9150666020136072118318)) (node (node (lf 14966579343) (lf 111056177938440) (lf 14966579343) (lf 14966579343)) (node (lf 100344827939109294114897932) (lf 891803991187963942) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1056895) (lf 9372026971011221946454)) (node (node (lf 1062952877965025450) (lf 129749620391948) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1761367) (lf 130849266352196) (lf 1761367) (lf 1761367)) (lf 3506559) (lf 747686059164614682)) (node (node (lf 12416639143) (lf 7453376396575170412558) (lf 12416639143) (lf 12416639143)) (lf 14967038159) (lf 8043555122140730982430) (lf 141298653347882))) (node (node (node (lf 116560313417880) (lf 1044919782924828680) (lf 116560313417880) (lf 116560313417880)) (node (lf 46734412161093) (lf 108856349327396) (lf 46734412161093) (lf 46734412161093)) (lf 9445818464106941382832) (lf 9372062982216054931510)) (node (node (lf 30239724216359) (lf 909805195020582924) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465358) (lf 8781695105466144456742) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3391763) (lf 17247535137)) (node (node (lf 105015105904807) (lf 129749620506636) (lf 105015105904807) (lf 105015105904807)) (node (lf 14564384981) (lf 1071986461069115474) (lf 14564384981) (lf 14564384981)) (lf 9297933711458680799248) (lf 1062938033081122842)) (node (node (lf 12416622745) (lf 1062934181702828058) (lf 12416622745) (lf 12416622745)) (lf 1777873) (lf 9372080983420424912926) (lf 17247944772)))) (node (node (node (node (lf 42334217707533) (lf 17247928402) (lf 42334217707533) (lf 42334217707533)) (node (lf 8389107741) (lf 891797393312874522) (lf 8389107741) (lf 8389107741)) (lf 1117024664621220008) (lf 9372062974519473537064)) (node (node (lf 50031738724379) (lf 91264968343560) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933166948361) (lf 111058593857572) (lf 48933166948361) (lf 48933166948361)) (lf 113643749955257345633878072) (lf 9298077857433082495048)) (node (node (lf 128104984289447) (lf 127550328438796) (lf 128104984289447) (lf 128104984289447)) (node (lf 8781650092566125265038) (lf 891806192492920874) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3408193) (lf 17247535116)) (node (node (lf 7583703057) (lf 1062927584633061390) (lf 7583703057) (lf 7583703057)) (lf 999920078253801626) (lf 9371765728147973521432) (lf 141298384797734))) (node (node (node (lf 113811198828687) (lf 93461307031560) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819325103) (lf 909811794909413402) (lf 12819325103) (lf 12819325103)) (lf 131957301805228) (lf 9297996778346138517550)) (node (node (lf 10478164998020239958028) (lf 111055641018376) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 13826097355) (lf 8560054953404329705510) (lf 13826097355) (lf 13826097355)) (lf 139104127525053) (lf 8855419053356566134862)) (node (node (lf 26941055131685) (lf 891806189405683724) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399313) (lf 1071950177588068394) (lf 14027399313) (lf 14027399313)) (lf 3375473) (lf 78069889245198)) (node (node (lf 64325524299813) (lf 765690007481827342) (lf 64325524299813) (lf 64325524299813)) (lf 6376087631) (lf 8043699236229295472668) (lf 141298385207334))) (node (node (node (lf 936845490254913678) (lf 78070828613640) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1564833) (lf 1044926379994693668) (lf 1564833) (lf 1564833)) (lf 139654084812974) (lf 9371765743541136310324)) (node (node (lf 270365) (lf 127550328815624) (lf 270365) (lf 270365)) (node (lf 120960239378634) (lf 891803993603883046) (lf 120960239378634) (lf 120960239378634)) (lf 2105599) (lf 9150666044325327929434)) (node (node (lf 26941189349391) (lf 108857154650124) (lf 26941189349391) (lf 26941189349391)) (node (lf 65426781003847) (lf 130849803452484) (lf 65426781003847) (lf 65426781003847)) (lf 5829873768000938803216) (lf 88521021358106)) (node (node (lf 3825655861) (lf 909805197839646734) (lf 3825655861) (lf 3825655861)) (lf 17114587295) (lf 9297996769550045495326) (lf 1071950180607967274))) (node (node (node (lf 14429905055) (lf 84670314397704) (lf 14429905055) (lf 14429905055)) (node (lf 1630279) (lf 129749620391972) (lf 1630279) (lf 1630279)) (lf 66528305913909) (lf 7896134307331279798330)) (node (node (lf 3624255527) (lf 78073110315020) (lf 3624255527) (lf 3624255527)) (node (lf 114912858267791) (lf 1062940779444273190) (lf 114912858267791) (lf 114912858267791)) (lf 3424537) (lf 88521021014024)) (node (node (lf 131404458746027) (lf 129750157590540) (lf 131404458746027) (lf 131404458746027)) (lf 16711885001) (lf 8043618164838932889616) (lf 141297579900954)) (node (node (lf 4094124075) (lf 6272640667264605274138) (lf 4094124075) (lf 4094124075)) (lf 1712289) (lf 9150368779262130241576) (lf 1157552660871446598)))) (node (node (node (node (lf 41784394776589) (lf 141302814376040) (lf 41784394776589) (lf 41784394776589)) (node (lf 16980091061) (lf 1062934181703090202) (lf 16980091061) (lf 16980091061)) (lf 62129722466349) (lf 7527172396562072010796)) (node (node (lf 6107389979) (lf 91267250044936) (lf 6107389979) (lf 6107389979)) (node (lf 128107668906183) (lf 7785300004) (lf 128107668906183) (lf 128107668906183)) (lf 8389353531) (lf 9298239987019668127816)) (node (node (lf 127555698294953) (lf 7919140876) (lf 127555698294953) (lf 127555698294953)) (node (lf 5436465169) (lf 8707773023381373927466) (lf 5436465169) (lf 5436465169)) (lf 3522881) (lf 10805198860)) (node (node (lf 16174686383) (lf 747675608032788494) (lf 16174686383) (lf 16174686383)) (lf 6241869901) (lf 9371927857734559154200) (lf 1157536166049300518))) (node (node (node (lf 927837191354318991) (lf 5503025160) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 17114325175) (lf 1071941381092163610) (lf 17114325175) (lf 17114325175)) (lf 69826572574799) (lf 8043708253324154880046)) (node (node (lf 1302559) (lf 130849266237448) (lf 1302559) (lf 1302559)) (node (lf 44535388921925) (lf 909818389160558630) (lf 44535388921925) (lf 44535388921925)) (lf 8523800687) (lf 9298239993616737894484)) (node (node (lf 59926403964941) (lf 1062942977795899404) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107619411) (lf 1062958370958917700) (lf 6107619411) (lf 6107619411)) (lf 3482023) (lf 1157536164438687758)) (node (node (lf 1548469) (lf 765690009897746446) (lf 1548469) (lf 1548469)) (lf 8523604055) (lf 9298140883638609985564) (lf 891806189405683745))) (node (node (node (lf 1286297) (lf 78073110315016) (lf 1286297) (lf 1286297)) (node (lf 2105533) (lf 93463052107812) (lf 2105533) (lf 2105533)) (lf 1974385) (lf 9372080995515052818484)) (node (node (lf 1319069) (lf 7919517704) (lf 1319069) (lf 1319069)) (node (lf 44535523139655) (lf 8781559997477323096102) (lf 44535523139655) (lf 44535523139655)) (lf 3416479) (lf 9372063002007264231514)) (node (node (lf 61026049810447) (lf 108859436351500) (lf 61026049810447) (lf 61026049810447)) (node (lf 122060287959238) (lf 8781560015069509140550) (lf 122060287959238) (lf 122060287959238)) (lf 6346391609265000529936) (lf 909811792090505242)) (node (node (lf 8120639541) (lf 78073245368334) (lf 8120639541) (lf 8120639541)) (lf 1827037) (lf 8043708244528061857822) (lf 93469293854762))) (node (node (node (lf 14362787998) (lf 108856349065224) (lf 14362787998) (lf 14362787998)) (node (lf 5772001351) (lf 909835981346619428) (lf 5772001351) (lf 5772001351)) (lf 68177573347380) (lf 9371909862027747311674)) (node (node (lf 11678318759) (lf 891797393312530444) (lf 11678318759) (lf 11678318759)) (node (lf 113813078204559) (lf 909820588183814186) (lf 113813078204559) (lf 113813078204559)) (lf 3473693) (lf 141300800765960)) (node (node (lf 131403384938639) (lf 693632410356760590) (lf 131403384938639) (lf 131403384938639)) (lf 6241869907) (lf 9371900831738748370960) (lf 141300532297764)) (node (node (lf 12685107371) (lf 747682206042079258) (lf 12685107371) (lf 12685107371)) (lf 66528037642281) (lf 8855256902879259574312) (lf 141300532691014))))) (node (node (node (node (node (lf 40134926082057) (lf 1157554860163170378) (lf 40134926082057) (lf 40134926082057)) (node (lf 12550758555) (lf 765696603612069914) (lf 12550758555) (lf 12550758555)) (lf 61579698176040) (lf 8855401018067335692328)) (node (node (lf 1777817) (lf 130849265975304) (lf 1777817) (lf 1777817)) (node (lf 1646665) (lf 108859436351524) (lf 1646665) (lf 1646665)) (lf 69277286588502) (lf 9150666026733141884986)) (node (node (lf 31338833174565) (lf 84670314397708) (lf 31338833174565) (lf 31338833174565)) (node (lf 122609439662223) (lf 93466273546282) (lf 122609439662223) (lf 122609439662223)) (lf 3391789) (lf 17247928328)) (node (node (lf 8781505959783715618958) (lf 8781343811501069385742) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 6107586587) (lf 5829873772398985314328) (lf 141303082745892))) (node (node (node (lf 43433863553039) (lf 141303217029230) (lf 43433863553039) (lf 43433863553039)) (node (lf 4228341791) (lf 891797394118197274) (lf 4228341791) (lf 4228341791)) (lf 68177036410924) (lf 9372026947921477763116)) (node (node (lf 981886983952629915) (lf 93463991631880) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1663051) (lf 129750291808292) (lf 1663051) (lf 1663051)) (lf 2072701) (lf 9298239989218691383372)) (node (node (lf 3892690987) (lf 91264968343564) (lf 3892690987) (lf 3892690987)) (node (lf 14027448525) (lf 1071950177185185834) (lf 14027448525) (lf 14027448525)) (lf 3391829) (lf 17247928332)) (node (node (lf 16174686353) (lf 8707610878401625505806) (lf 16174686353) (lf 16174686353)) (lf 8389369885) (lf 6862900449926877265948) (lf 1157552658723962918))) (node (node (node (lf 44531361898509) (lf 7918944264) (lf 44531361898509) (lf 44531361898509)) (node (lf 516153) (lf 1071941381495046170) (lf 516153) (lf 516153)) (lf 69276749652014) (lf 9150548926545760272430)) (node (node (lf 10671579279) (lf 1071965570347876360) (lf 10671579279) (lf 10671579279)) (node (lf 59928551710733) (lf 91267250290726) (lf 59928551710733) (lf 59928551710733)) (lf 140754602934462) (lf 9298140915524447191126)) (node (node (lf 130304007577771) (lf 111055641018380) (lf 130304007577771) (lf 130304007577771)) (node (lf 64327672045637) (lf 1071967769371164740) (lf 64327672045637) (lf 64327672045637)) (lf 3391869) (lf 141296774578190)) (node (node (lf 1396180759832100919) (lf 1062927584633323534) (lf 1396180759832100919) (lf 1396180759832100919)) (lf 14967070927) (lf 8043537107742221467678) (lf 1157536166317735978))) (node (node (node (lf 1482909) (lf 891797393312530440) (lf 1482909) (lf 1482909)) (node (lf 2105521) (lf 1062942977795899428) (lf 2105521) (lf 2105521)) (lf 111225898279994892218925104) (lf 9371900852629469298742)) (node (node (lf 3489988645) (lf 765690004797243404) (lf 3489988645) (lf 3489988645)) (node (lf 61028197556239) (lf 1071947978161930278) (lf 61028197556239) (lf 61028197556239)) (lf 3457297) (lf 9372081032898448162936)) (node (node (lf 131403519221931) (lf 111058459639820) (lf 131403519221931) (lf 131403519221931)) (node (lf 8120901705) (lf 111058459705418) (lf 8120901705) (lf 8120901705)) (lf 6862963493724590800912) (lf 141297579606042)) (node (node (lf 12416639129) (lf 909811792090529818) (lf 12416639129) (lf 12416639129)) (lf 1810641) (lf 9371927861033094037534) (lf 141303082745924)))) (node (node (node (node (lf 39585103151113) (lf 141302814277714) (lf 39585103151113) (lf 39585103151113)) (node (lf 4094074925) (lf 8781415875692177211418) (lf 4094074925) (lf 4094074925)) (lf 136355549880488) (lf 9298239969427482083368)) (node (node (lf 50029859676187) (lf 91264028819464) (lf 50029859676187) (lf 50029859676187)) (node (lf 40136939708425) (lf 1062960569982205988) (lf 40136939708425) (lf 40136939708425)) (lf 2039929) (lf 9372062984415078187066)) (node (node (lf 57727112241161) (lf 108856349065228) (lf 57727112241161) (lf 57727112241161)) (node (lf 8191291231262545068174) (lf 8560181056392919564330) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3359031) (lf 91270269943820)) (node (node (lf 3288719377) (lf 909805195020763150) (lf 3288719377) (lf 3288719377)) (lf 122060556427466) (lf 6198817661073102192664) (lf 765703206922960934))) (node (node (node (lf 42884040622095) (lf 84664140267528) (lf 42884040622095) (lf 42884040622095)) (node (lf 8523341871) (lf 8560199061995336056858) (lf 8523341871) (lf 8523341871)) (lf 139104127393965) (lf 7896026214343152943150)) (node (node (lf 10478020867438799962124) (lf 93466273333256) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 6040420427) (lf 7305676356389798494246) (lf 6040420427) (lf 6040420427)) (lf 8389501021) (lf 8043744299713359953998)) (node (node (lf 12483657899) (lf 91267250044940) (lf 12483657899) (lf 12483657899)) (node (lf 14027432137) (lf 1044928579823796266) (lf 14027432137) (lf 14027432137)) (lf 3473761) (lf 78073982910478)) (node (node (lf 12483739828) (lf 765690006542303246) (lf 12483739828) (lf 12483739828)) (lf 14832853149) (lf 8043618171436002656284) (lf 1071947979437228070))) (node (node (node (lf 82209907429036952849072136) (lf 765690004797243400) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1564861) (lf 891803990382395428) (lf 1564861) (lf 1564861)) (lf 140203907735727) (lf 9298239972726016966702)) (node (node (lf 8191210140627843104910) (lf 1071967769371164680) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 130306155323595) (lf 8707755006783841157158) (lf 130306155323595) (lf 130306155323595)) (lf 1056893) (lf 9298276023513268551766)) (node (node (lf 1062952877965025450) (lf 130849266237452) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 65426915254355) (lf 7919517764) (lf 65426915254355) (lf 65426915254355)) (lf 5756068777307456864272) (lf 1157516374034399258)) (node (node (lf 1564855) (lf 891790797048430606) (lf 1564855) (lf 1564855)) (lf 17114587351) (lf 8043564129339985739806) (lf 1157552658992398378))) (node (node (node (lf 12282224793) (lf 1062934181702746120) (lf 12282224793) (lf 12282224793)) (node (lf 5100863557) (lf 111055641018404) (lf 5100863557) (lf 5100863557)) (lf 9445818463007429755056) (lf 9372080996614564446262)) (node (node (lf 29689901285415) (lf 78070828613644) (lf 29689901285415) (lf 29689901285415)) (node (lf 100949364644900102929432590) (lf 1044926380800540710) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3424531) (lf 141300800765985)) (node (node (lf 96218744414351) (lf 130849266352140) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564384969) (lf 129750291808338) (lf 14564384969) (lf 14564384969)) (lf 6862972500923845558288) (lf 1071945232335880218)) (node (node (lf 12416524441) (lf 1071941381091786778) (lf 12416524441) (lf 12416524441)) (lf 2105561) (lf 7379481348182792060968) (lf 1157536168196784198)))) (node (node (node (node (lf 42334217805837) (lf 17247944786) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685107373) (lf 909811792090791962) (lf 12685107373) (lf 12685107373)) (lf 1941613) (lf 9372080988917983051816)) (node (node (lf 3959676955) (lf 1044926379994693640) (lf 3959676955) (lf 3959676955)) (node (lf 57729259970569) (lf 127550328815652) (lf 57729259970569) (lf 57729259970569)) (lf 140754200232120) (lf 8855401035659521736776)) (node (node (lf 128105521160359) (lf 129749620129804) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092016033906830) (lf 891806192627138602) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3440961) (lf 108856349040652)) (node (node (lf 11879702701) (lf 1071934784022020110) (lf 11879702701) (lf 11879702701)) (lf 120960977551514) (lf 9297996766251510611992) (lf 891803990382395425))) (node (node (node (lf 95668115996815) (lf 4563501064) (lf 95668115996815) (lf 95668115996815)) (node (lf 17114325179) (lf 909811795043631130) (lf 17114325179) (lf 17114325179)) (lf 138554371571884) (lf 9371783754641110941742)) (node (node (lf 12684861595) (lf 5503483912) (lf 12684861595) (lf 12684861595)) (node (lf 14631403723) (lf 8707628905994274553894) (lf 14631403723) (lf 14631403723)) (lf 140754468700348) (lf 9150566958536455831630)) (node (node (lf 33538124898341) (lf 909820588183601164) (lf 33538124898341) (lf 33538124898341)) (node (lf 16174948497) (lf 909835981346619460) (lf 16174948497) (lf 16174948497)) (lf 3408241) (lf 88520216051726)) (node (node (lf 1387141674337476644) (lf 8560054940210190172174) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 8523604059) (lf 9371864809538799108124) (lf 93463052107809))) (node (node (node (lf 114361021759633) (lf 1044913185854963720) (lf 114361021759633) (lf 114361021759633)) (node (lf 2105535) (lf 1071947978161569828) (lf 2105535) (lf 2105535)) (lf 131957436039342) (lf 9371864822732938641460)) (node (node (lf 270361) (lf 129749620506632) (lf 270361) (lf 270361)) (node (lf 1062970472298815690) (lf 909818389697478694) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 2105597) (lf 9298239996915272777818)) (node (node (lf 25841409253391) (lf 1044943972181000204) (lf 25841409253391) (lf 25841409253391)) (node (lf 65427317907527) (lf 909835981883523142) (lf 65427317907527) (lf 65427317907527)) (lf 6198808649475800924176) (lf 141297579491354)) (node (node (lf 3825655833) (lf 909805197973864462) (lf 3825655833) (lf 3825655833)) (lf 778333) (lf 9371783745845017919518) (lf 1157555957527330858))) (node (node (node (lf 12215107736) (lf 91262015537160) (lf 12215107736) (lf 12215107736)) (node (lf 47834058006599) (lf 130849266237476) (lf 47834058006599) (lf 47834058006599)) (lf 68727329169461) (lf 8043744288718243676218)) (node (node (lf 100617059377319) (lf 84664811470860) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405666967695) (lf 1071947978564812838) (lf 131405666967695) (lf 131405666967695)) (lf 3490073) (lf 91270269943816)) (node (node (lf 131403384971407) (lf 129750291808268) (lf 131403384971407) (lf 131403384971407)) (lf 14564270233) (lf 9297996761853464100880) (lf 91270269943844)) (node (node (lf 4228341803) (lf 747682205102555162) (lf 4228341803) (lf 4228341803)) (lf 9445732885817342951584) (lf 9297942731852075089960) (lf 1157554859894734918)))) (node (node (node (node (lf 41784394874893) (lf 141302814392424) (lf 41784394874893) (lf 41784394874893)) (node (lf 12684992669) (lf 1071941381092048922) (lf 12684992669) (lf 12684992669)) (lf 68726792233005) (lf 9150503889449974857772)) (node (node (lf 102815008792731) (lf 91267384262664) (lf 102815008792731) (lf 102815008792731)) (node (lf 1044953874766045382) (lf 7919517732) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 8523571259) (lf 9372026963314640552008)) (node (node (lf 1400875) (lf 765703198936973324) (lf 1400875) (lf 1400875)) (node (lf 5436448841) (lf 909820591002435626) (lf 5436448841) (lf 5436448841)) (lf 3547567) (lf 8657715212)) (node (node (lf 11879686313) (lf 7305658328797149446158) (lf 11879686313) (lf 11879686313)) (lf 6241869853) (lf 9372026936926361485336) (lf 91264968343585))) (node (node (node (lf 113261375897743) (lf 127550328242184) (lf 113261375897743) (lf 113261375897743)) (node (lf 12819226783) (lf 84670180638746) (lf 12819226783) (lf 12819226783)) (lf 69826572574767) (lf 9298086850338686091310)) (node (node (lf 10551816850933027127310) (lf 7919403016) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 51132458688581) (lf 91264968589350) (lf 51132458688581) (lf 51132458688581)) (lf 8523800671) (lf 9372026969911710318676)) (node (node (lf 26941055082509) (lf 1071950177184858124) (lf 26941055082509) (lf 26941055082509)) (node (lf 49483795300435) (lf 1071965570347876420) (lf 49483795300435) (lf 49483795300435)) (lf 3506545) (lf 88520216166414)) (node (node (lf 1499191) (lf 891790796243107854) (lf 1499191) (lf 1499191)) (lf 6376054815) (lf 9371927859933582409756) (lf 891806193365336106))) (node (node (node (lf 12147990681) (lf 84664811470856) (lf 12147990681) (lf 12147990681)) (node (lf 1515697) (lf 891806189405683748) (lf 1515697) (lf 1515697)) (lf 62129856946281) (lf 8855337975369133785142)) (node (node (lf 1319065) (lf 1071984262045827080) (lf 1319065) (lf 1319065)) (node (lf 44535523106831) (lf 909818391979180070) (lf 44535523106831) (lf 44535523106831)) (lf 3449251) (lf 9372081016405773746266)) (node (node (lf 61026049777679) (lf 108859570569228) (lf 61026049777679) (lf 61026049777679)) (node (lf 5973401685) (lf 909835984165224518) (lf 5973401685) (lf 5973401685)) (lf 6420178585559972954128) (lf 909815645750247450)) (node (node (lf 3825541145) (lf 747682203089272858) (lf 3825541145) (lf 3825541145)) (lf 1827025) (lf 8043744273325080887326) (lf 141298653642794))) (node (node (node (lf 1253401) (lf 111055640756232) (lf 1253401) (lf 1253401)) (node (lf 118211393167559) (lf 108857154650148) (lf 118211393167559) (lf 118211393167559)) (lf 69827109511255) (lf 8855419042361449857082)) (node (node (lf 12215189671) (lf 909811792090447884) (lf 12215189671) (lf 12215189671)) (node (lf 131406606491851) (lf 93463991844906) (lf 131406606491851) (lf 131406606491851)) (lf 3490077) (lf 10805198856)) (node (node (lf 7010555477762724118670) (lf 6125012664882062114830) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 6241869851) (lf 9298140877041540218896) (lf 141300800765988)) (node (node (lf 12685107355) (lf 8560036932408750424090) (lf 12685107355) (lf 12685107355)) (lf 62129453998121) (lf 9150404808059149271080) (lf 111056177938465))))))
set_option maxRecDepth 524288 in
private def p17652 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfcc1f7826704c6047415186170cd61a8a0ecc13b0f09012e26d84d7009615ea062c53109fd026e26d84d9081d01ce03985bf0b66026c2d5407380e6175c047868481432e5c2334073812a02342f3406b83f60492024c4db09aa114a022c06b0e4e012426a84db07e6099c13480570b0601ac1f4825d008a170c05d83ef0e0e010c3a380730b3e000c34f82d505420bf415c80a1007101ce26a84db008a01742e1406b89aa136c02285c309ae1b9426c86e308e211cc035404989aa136c1f9826704d2015c2c180490af6136c26b84d50c4e10e43028b8c809710e430287228093099c12e8ba502a1011e0a58432808b135c26a84db0dca08541d384d90dc6132c1f783e9008a13742a38047082e12cc238834b0d7d011e02284dd09f2012426a84db04ba099c0a8862707e609a400880468093135426d84d70dca08541d380d50169011626a84db01aa136437184f3008a167c1b581e10101011626a84db07e609a41338045008f015c2c1404589aa136426d86e300e61b341b0852b0a06135c37283a701aa132c022824703b2017c03785eb077e0f6c062804b008e1bc2022c54109aa136c022865b09b21b8c03986cd06c2012428a84d70dca085406a84cb049a2ef4249848300be01bc2f5822703521a2a024c4db09aa092c0c9861109aa136426d86e309962ef4024849480e7135426d80450cb6150428a84d70dca085406a84d90dc6132c1f9826904ce01c403985eb00be0764115824d177a019402b86bf0b060d940c984950c2201261fc8bae808b145428184f309ae135426d86e5042a035426c86e309960fcc134826703ba2f1c2cf8bad07b20d84366807100e617ac02f822b049a031401080530b06012426d84d50492011406280710bd5012626a84db09b21b8c5d683610d9a0f642798bc70b3e077428a850309ae1b9410a80d5099601c403985eb00be08ac12680c500921bc25d6c4d509b2136c37181dd09ae1b9423984cb0a8212541fc84d509b2136c371826704c62eb408e8602978f077406a836b0101145e12680830a2e2f162a284f49787145c1264bc189b6135422a4bbf86121162035c6bf00d6196a5dec4d709aa136c37284d90dc611c423986bf00ca196a5ddc54b0a1d2e765ce80b289ef14c427b47e3851a1fb41aa87e28cd70ffc3354bb989b613540be8454976f1fec24887fc976b12444064bb38fea2014171881a97630a3413746a9850e09ba301c4db09aa180c1fd86a88c07136c26a86030d3d2ebe133826302392eae26d84d908191d161ed80c30a0214a2273c4f50a8a14b2270c4e109cd14d629a85018a961402272c3db0a52139428080c08caf1fdc40883551049181626d84d709aa181432b86e48c43099c12e81510c0a1882354c4010c2119b63f682c11019180e1fe86028cd70014381466789ae135426c86e709b61b941f983ef054a1a8c1fd80030e05199626c84d709aa1b9c24186d28caf1074314462189ae135426d86e507e609a4133825d00ae05442c28629002a1074391460589b6135420c841f0c4d16de26d84d907e60fbc150840c8af72e9426a84d70d5a136c354826704ba15ec0a8862108361c122bdc26304ce135432b860502322e9426b86ad09b61aa41f983e904d209740a880570c4215ec20d8bab0e46004402185b70e8a02ec0b7812b013e00da32bcba509aa135c35684db0d520fcc134826704ba054402b86210af6106c3c3872301c6004432b80670b6d198e08487a68cab07cc09245ad8952207229dc4e10a7515ce13382630235149e133825d02a1017e02f84d509b219b426d866b09ae19bc2938665083215cc3338471104515ce26a84db0cd6135c33785270cca106402f83f304d2099c02b87230ae6004c03485ac8a6f09fc03e452780be0fcc1f482d889bf137c27a808280bf135426c866d07de0fa402f83650a4d017e26b84d509b219b433783ef07d2017c23885278696199a1d1c3891005017e331841709aa136433684db0cd6135c33784cb07e609a4133805f0b5a0e9c10a85270966092c2a384dd0a6e119c19280570ae5017e26d8663082e135426c866d0cd6132c02f84950a86137c29c83a30ae616560ca832508cd017e0f081dd0b2a017c32a4527842a0e9c24a84b30a8215242a343a387e609a41338056869311c41b283a3092a0d2429385408cc7135426d866b09b219b41fd866307f22eb61f983ef05492eae3e8872302721e1a5d4c7d1104205643d44ba785860aba5d2c4db09ae10c2237c4db066611ba389c7130e2a09aa5d1c4db08dd2e8628a824c973f040408c44e389c614ca5cec3db09f2152429545078a92141a0dbc223036d149e2a48526836f082c0ea824d173a06da285c5490a152e7628585490a2914362a2850c899b086c0cf826a898713342614b9b8a9213e25ccc4d308ca2e5e126853b0a7a14625cac153024d2e4e0ab81268d97136c26c86ca97230b941584b8f89b61364206828704f119a626d84d907fe100433446cb87fe10043654b8d802a1c8a5c5c15f01e92e2641583430fd92e1e1468278970b0b1c1574b7b890a194230cc4db09ae2dec30c4b838efe042c4024b818f12042c40e4b7f85820aba5bec1bf01e92dee26d84d7083a107c32746198c36106430c4b79827603a25bbc6b9087e1ad25bac4db09aa05c422a4b7382b2049a5b8c2e30561) (ReplayFast.packedGroup 6 0x94c0c444ff858209ba27ac54b0a11017e2db805e89e3081c098446783a20efa02fc46700bd0efe0b7810080bf0fbc1f0835d00be1e9c3da85f5077e12443d843bf89b2135c26a83e907c21b3c368849b093219e436282070725046e25e804480bf0efc02f83ef07c20d74075811b04ce095c09884f1030d125606380aa877f03ac08d805f0262095c133818707c20fa41c983bf057200d40a983ef06ba2df403e43bf87c20fa41c983ef06ba046c1d184950bfa17bc2b985f1097a150202fc11b09b213541f483e1040e0e4c02f87f90ffa1fd43ad87f30ff612f424883870db9017e1f083e9040e0e4c0d683ef06ba046c1f984f500be0ae40968315006a01f202fc4db09ae13d42198207035a07cc08d805f0746054c07884a317062e042548657077e09f227ac3e107d2081c1c981ad023603ac094805f05720b6c13c827d0ae60a1c2fe85ef0a2a13d202fc3e107d20e4c1f7835d023613641f9830d0746151c02f85bf17660b3427f882709221b12300c043005d17ee14684fb868609c208dc4d509b6114c16d8b7502361e6c2fa827c8237135426d845502a6136408d84818bf6103a08dc4d509b611540a98b750c022df43fa87fd07de0f841ae826704c613ec08d84808c03135426d845305b618042f787e304f1180626a84db0a1e114a259c15301e9120625984808bff1f043e7828d0f7513a6248848a896713a4259447188e21912274c48509d10ff626c84d50f4e1ed425e80450ca20ff42fc45fd89fe20a22dfc3e107d20e4c1f7835d09b6136426a85bf07461adc35a86b908fe10fc41444f589b213d22fbc5f70fbd17ee08180f08beb17ec3da45ef8fea207c1aa880e89f70fcc1f7829e89eb13d427d85f507f617ba2dfc4d709aa0fa41f086b30d6216fc24d8393040e19d22fdc79b06aa1e922fbc7cd06aa1f02259c4d9096617da27fc7f906aa204a259c4d909fe1b2c25945f789fe1a641fe86008be7017405143a38be60e8c3b345f3870e0e143b145f189b2135402286dd07fa18322f5c4db09ae011436b849b0cfd170e25484a28a87120421f85c30a85145624084e9087e14542a187a5070e1d3a2e1c4db09ae10fc24c84650bd21704047876a8b7f135c26a86b10d661264357449589ae135424a84390cfa126433d45b386aa09f22a3c4db09aa20a4406881705c60e142a345418a821dd22d5c4bd0949167e10383948b070e24158454796ee18f224ac4d709aa125433b454389b6136434d86d50802182a27ac4db09b213d227fc4db09fd150602c88168a7f0b6c29cc15308b1119626d84d909ae119228ac4db09ae03b421f860f0932182a287c2db04f913fe30386cb0d2d120626c84d5008a180c24083ff0d4113ee1fe83ff0c7513e626b84d50bf217dc24c85f089eb19342f984010c7113ce063807c89e3031c051805d00f113a626d84d909d219a432f83fd0cc113a626d84d90bfa17fc1fd85fa89cf1264158448189b21354301861484d312f4225405f89b21354134805f090211fc317405f89aa1364134805f0906192226fc0c7007d13760f9812689670fec30444958d8e126c3644493869a09f2232c6e10c1e100434e4439893e127402543bf90420b8c3fb436589ae15ec33984990ce10d861608756865f1c9409e8820859b110c2208044804b009401385ce84d318c45bd864684930cbc1d583f6842b134c23241dd84da0c7c16640b581aa083404a80b080c703541098011016901560f0836b07b6139c040404b89ae135426c86e704d20fcc13380570b0a036402585a103c20dac1b0854509ea0202025c3f307de012c15283f909aa135c133826900ae161426c86e7008a132c1f480610cba077402e80630b8a1b041b284750e4e125400985430d5a151416c85390491012e02a84d509ae0fcc133826900ae161402584d90dce011426d82630d460fec1df85a100c2197403182150d8211d440e8415023205bc1418071006d0efe26b84d509b21b9c1b383f304ce09a402b858501b207841b0800309bd0d8626a84d707e6099c13480570b0a199c1fc804509960fa429c8595082e0b6431086ac815f206c0ac87a68097135c26a84db04d20fcc133825d00ae16141b080af09aa135c3568629002a012a1b0c3f304ce135c26d83e904ba011c16c424b82de04c2057c431029d015602a873b0e8e135c26a83ef07d20d843a0405589ae135413483f304ce01542c280af049601c4037866f0cca1c2402187288497124c13182670496046404d424b89ae13542f6843904960fcc133826900aa161401286bb04fe09160e8807c815f098c13384d509ae16841f9826900aa16141df80010c2e0464075804309b21b9c1b581e101b20f8412b81d1010219bc03b84f109ea033c2a585450112143c27d81c5048a088c0578691013e1712249c4d709aa1364373804509260ff45d786168927135c26a826704c61e14381811d08ce198c30b446784ce098c0e8811d01fd10e626a84d7008a136437386a307f610e45d587028873135c26a86a309b2136c13483f304ce098c02a8585000a185c206811c87b31d1c3a184910e910efe37d870709ae13541f783e90e020d861a583430d810a8e08c840e8497135426b83f304ce09a402a8585042b16dc10a4249882e1652123c53f0a6213a2041c0d70105089e1aa835d0da5085602284d709aa)) (q (ReplayFast.packedGroup 6 0xfec0228213097e19b2109c3fb002e0d842108367063e12bc265851b04262e6c20044218dda0b04377436186c21d8a200c3e907c20aac1fd8045002e126425784b1071e136c2dc80b305960b1c3f0421387f6005c257836709960c7c28c85010556011424c84db07d20f841c785eb013e19b42f084c10181005e1fd82ab008a136c26c84d709960fa41f086e106ce0e3c36b8439076e0e8c34480890842108c18f839d002e170404f84010bd1005e06a8213002e2e72200c0d3046213921fdc2ab008e136c26b880707f61aa435886d687f7011c40382ab008a126c24c83fb0fa211cc20087091042139e25e882488e7136c26c83e907c21b542cf868687f7126424d804709b6135427382db08e6049c29c882085571b3414383ff07f61c0c15580470b2a1f9c14b87048d630e14408459588be106c25487d90df6209a155c71508be106402f859510520a0416d82ab09321ac414145958b2a012238ac05f008e1c244108283069a2094243c4bd090d1c260238bc116ea054c07887a88e071b341fd804709b2135c1f983e90e061c2420e82d30d551c261fd87090d991c0e3818709808e136426b83e907c220441c783850db51c0e21382c1058e1c5237dc3fd0a7f136c26a81230a7e0ac2366c3fb008e136426b83f307d21f8416986cd0d5609b423c880a8d9b011c40386c98952202a309c10b01e1119614384d909ae11941ff83fb0c250c3e1f983e1061a2ee418746c185b61b32354c3e907c20e3a327c4d909ae191636d849b0d01190613c851c808f011c38146098e4e1f5a04dc4db09aa099c12b818102fe0c0c22940478d92011c3bd84db09ae10cc09980e50206026c3f286090df5011e023864109b6135c219813308620aec32287070f05191626c84d709aa09cc074834308ea11dc31686e68c8318ac26b84db08620aec38480468c57136c26a82fb08a5011e02386410c560bec41382db02a609a4415462b8fd616dc3fd881d051a18ac5d2464382660392320c7eb056a0aec32086a9050119063f585b70ff62ec440e462b8fd617e615d826e8a87057c07845378686145433f82708a2b0d0c19f44f985860ab2239c127059a0ac221ec43d0c9d0ff621c8124808f17f41fe80470e3a136c26b84310d920fcc1f783e907c21e540af82d50d820bf439043fd87fa011c26c84d50ca2012c1f783e90fd611c61a5847087fb1c7402384bd0fd9011e26b84db08621c0c38e86c907d2097439282b305fa011c09884f1035a06ac05d810108e6026c1fe84f904ae0f84067851502be150c3d345158a2a1d0a27cc25707c2033c29b447384ce098c5cf43fd87d20fbc1a584d909ae026c1fe85f909f218b41a186410c8611cc315462d897a205a27ccb8109f117e626a804b0c5a17e4322847717011c9e25e87de8e4b1c0c390c3e109ae136c21983e904ce097415c839309e2052a38ecbc10fd2209c26b84db08620aec384c8130e0f0d0c139403d80ea00f2381c4db09ae10c4380c3f307d20b52378c15901e11b8e0ac81228da704e42fa46d1897a207a366c2bb05591b2e09c80e48d93017c023c4db09ae099c12e80468d8f066c0294183830606140cc80fe8d8b08fc06746c18e6e1cec1fb46bf850e104235dc03f0d6f00e40cd80568d6b0d5432e46b383a203fa10dc21b032e09aa358c34d090d1abe390871d04d51ab63b3876504d51a8e24884088d430d0c23e469f858e0b04490469b93060a3c4244699837e03ca34bc35504f51a2e19582808d0b04f400e467f850e19f61a6828283d307a424b467b85e619e614d82808cef04ec2fa435185160d4413d460b850e182a19dc33b04e519d61438280822f045c0e680fe8cdf01644f1466b85c60ab2334c05913c9199e0b5811501f9199624b840e8cc7016451446618212039232fc15d02451976171827c8cb71414126464d82ae03d20e1c1c30382138a324c5250a55191e02c89f68c7b043c078463b82ae18e608480f08c63055c091462f852209ea314c1bf020603fa313c05914291886248847a8c2f0b941564615818e00da308c3251731183e021801c8c1b0a3c13d460b8b2a0a02304c11301c9181e0be80fc8c0b0404301c153024517fe0a9845d08ad17f60e881008bef0b0415645f581ca048c081815301f917c602c89f88b7f04f416384268b2b0b6c156454b858e0ab22a4c4bb090d15160d880e88a7b0b9413e453388c614c629d852a80ab035c02a4349899e0d22297c05f0bfd14b602f85f683bb0e840ee44cd83d61332059c0d5016502c606a80b0809b0364026446189a61182040c0d70101118e26984628a0b14c428245258a7a1492291c53d0a4513be2a284ee8a43151429045118a8a1442276c54909d9016e2a5805a87b714cc1ed452b8a5e0f6a294c52d07b5146e29583da8a3314a41ed424d8a360932275c5190499016e275805a89db13b402d44ef89de016a060c0d30181030e06980c2817f034c05f404f81b2013a05ac39f016915ce269859480af038402b405381c2014a05dc0dd017511b626d846c892f136424b40cf81b6033a264c4d50991131e26a84c6898b135426244b989ae12e225bc4d7096d147602f87c089c709341ed84e30a39151e09d80e48a27144c126451f849a147c28e4541818e00e2284c30905090c5e08580f286230e141584189862e0f7c18841838306) (ReplayFast.packedGroup 6 0xf841f7835d00920c0c26c84d701360f643a4874106aa1b3a04dc3e107de005c022862b06ba0a7c26d84d508aa026c0a9804905b600c413c80bd08ca03dc03e414d802e011402482db0c561fd42f7827c808f005c022804905b618ac02387f7080209f202ac4db09b20154206828709aa011422a8153024e005c022804905b618ac3204055802e011402482db0c56015428e852f04f1015626d84d5008a2e5422a404580aa012c023829f002e05340d581f3035a0114254882504ae16ac134837b05b60ae212bc04702a604045d44045853e06ac0f980550096011402388230fb2106c09241ab80aa012c0a68045008e136c26c81ab1046106c16c840f020603943c441ab80aa012c0a68047053e099c12b84a9104a06ac12e8181062620642488269090e0b6c1a6828508010c4e02384db09b2103c08180f70f0e0b360d781b101cd097602a804b09b213541f783e908e219420d5c055009612a4023829f0599053602383211041048615d80ef85b60ad202ac313008e0a7c00b860900aa2084414812106c212a4077837b056e0aec1978426824301544138055008e208418984a908f20d0c3f440ef88fe14543f44055897a20ac02384bd104a0a7c30484db09ae12a4077812100aa1892090c0470a4d03be14f8609024207cc18984bd008e209425484db09b2135c133825d087e0d942078103035606bc0df80ef0f6a03dc0a680550c3506ae0238825095206c45c4847c8243011c25e882509520a7c30484db09ae0d2c0d581210d110d2e14f8609097a011c41284a906960d9c090c43f02410d9e26d84d909ae1b8432c84750d790d2e1f783e906950d861b0882a86cb117c36843138626012c023881109522052190c4a9104d0a7e023826704ba0a7c0a8812e853f005c02383f307d20f841038393053d0c4e3168812861f13942f242d3811e16c2166c1530bfa2ea2151c6350c6e1264319426382060392090c04b097a0154090420985fa0ae20ecc5b50bb6023433840958b4a173404a85ca8177138427e405f881218a42454017808e0fcc1f482d300be02ec00b84e70af5046e1c282ae802f11cc00b40bb80be0fcc1f4804705a6046c25e80ba82370d9c2bd40bb8176136c26c840d050e19b413787ec80bf136426d80bb081e099c131811900be046c3f4877b16ea0ff208dc0170176136c26c840d050e13fc02fc0471022005c023805f0fce0e1429b8822817702ec00b8473055d02ee02383f307d20b5c00b84db09ae099c131825d04ae0e1440788110d5e0b1c2bd84990d4e117c15680bb102502be16d82b080bf099c08d80eb09b6136413182a3059a017c12e8267008e053410484db09aa1f3c0ec80af05b611645d940af82360824023881900be1f3c0758017061e1bec057430f8c320ab2166c11b01d6082402f801704ce095c0c082cd061e1f3c0ec86fa861f011c26d84d9081e2e3c08187f70a3a151c3be42cd823603ac133805f04ae02ec0c0411b8b6e046c104830f0f4d046e10485b70f4e046c02382091032005c2fb87e4823708243fa801709b613545d982e508b205f43a14055808e0fea00bc80b00aa202402388070236201422f8017176a100a08dc7e10efe136c26c840d050e103c0818047100e135c07280e704de09c420e841f0dc211d4405405589b6135422a805516ea054c3e38047100e048c09e871a80ab01540a9879d09b613640788103081e2e0a05dc2db009101563ce84db09aa02ec02a805f0f8e056422a880880ab1e7426d84d90236103c081869900aa136426d811b081e040c20682870dfa003c006807f008200ec13f807a823701541668809100a046c40642cd89b613545df411b808e201c22f811a817702ec4048047100e0c4c166880486271e7426d84d9090102ee02a84db09aa116418482db0fde08245c7880480ab1e7439e80550f8e055c133825702fe011c40384db09aa0fcc1f0845510120c4c364839480ab011c40384db09b2135c26583e907c20e3c40184c1017602a402e870107460df421c838106ca0d9c24c86890d1a165c190805487471c040238807096210843f040bb89820fa41f0838f008e201c26b8257019e1d8c1d184bf01761b24272c683011a16f205dc3e904ba02ea260c803040e01643b144bf808e201c26b86c90bc912c626b857b0d4a126c1b244af87120aba239c26704c6097412b8473058e1c4c1608473808e1f9c1618722887b074403b442185961c6a20cc4d909ae1aac20d861e87fb19dc3dd41d9808e076440c43fb904a04ec3c543958096136c26b843d0c7d0d9e022841900950b66022804b08be16b2155c4990bad0a7e16c82b684130aac1fd801707e60fa402382d307de0fe414f805f06ce0b041ca87bb07fa08221cac4db09ae0e521b3c04704ce09741b3814d0c390fee00b83fb0803011c32b43fb808e09ec3fb4395883a107c34e436789b6135c349841b0d290aae00b82ab05b62034023880709b61354229880908be100c248880a8557005c15542cd88be011440484bd10190aae13c87ee842705f42fe42098582048c158853f059a1fa200bc2ab008a0fec00b849909520824157880a8413005c15580450932136c26c82090d521b52104c01707f6107c25482ab008a126426d83e907c2097412b821301120e542f58623041204a45e0866d06c312f441342138556))) (q (q (ReplayFast.packedGroup 6 0x36c04585d28143065419280a085470c9429885728497036c06e85b9011a1782116c023045a1a02117c02301b60374187422d81b6037425f41f581b6037c03c405f8922017a053c13901d1008e06d80dd014e008c0fa874c8047036c06e80a700461d4c1168153026108b606d80dd014e008c3a9824b045a05c4098422d81b60374053872b0ede08b406d80dd014e09a43b9422d85b60b9c15c875e844f054c13440af815e116a0fac0db01ba029c01187530262054c3a580f102121bd2011c0db01ba029c1138023063a053c1f883e304c2096c1f58255096e1dc43b984c7092e030c3b484910c8a1b72061c46908a9008e12d83eb096e0f8c12a8023098e0b4a011c31d044e0f8c12a84c7087608bc06d80dd014e1dc437583f104c2107424b818f01b6034406f822d03ee07d424e85a10bda1b9c1dc80230546030a116c18f01b6034406f85d70b321a4434783b9004608b406184ad0547078432d422f81b60374053877107e2098425d849f076e126415185d5045e008c06185050a9a130c24b84d4863b089c1f1825b07d6095426484b706d2036c06e80a70ede1dcc25e831d083b0a8c24e8652863b036c06e80a7063a1dba1b4c0db01ba029c3b78773097a192c18ec15d09021caa113c0db01ba029c12d83eb099a0b4c25b8b95044e0c743b784bd0ee50c7612d83eb099a12dc5ca82d3044e127c24d83f104c20c7424b86da863b10ec12d83eb099a12dc5ca80db01ba029c1698227093e037c24d859b03ea07dc375814f082e03440f0831d0dae06541928b9709710c7606d80dd014e1dc40a784690ed212443b9422783ea07dc06d80dd014e1dc408f814f07e2098406880df0ee6125c113849d09560aac2ce86dd09220dac0f08769063a10ec23486d9032a184218ec153023e1bac068826504aa1dbc0c2826900420f0418e8744844f036c06e80a70ee61bac0a783f107c6098407080d104b6099412a80df0dbe16842e285ed0dce0e7c1dc849106d61da435683850ebe0da40c2841d044e1d621b4c417087611a41b486e489af0c0c15c44d581b60374053876f0dd6053c20b80d101be1a0c2d885970d1a0e7c248836b0ed20da42348688899b0f8c12a84c6897306542314369832a0c9429942d7897a1232169c0e104b60fac16b84b705a50b5e070825b07d615d42c0849b096e15fa169c2d3093a12642bc42d38aee127c2c2414f81b6037405382d306d20b5c132825b029e1db43a9870b027a03842b3856b01c2096c1f584b9093a15b2265c2bb056d0da606d80dd014e0b4c3b682d70ea60da409d874a86d3036c06e80a705a60b5c3a983690e56048c240c0e101b6054c01b436985a6036c06e80a705ae1d4c1b4802302450b5e06d80dd014e0b4c265875f0eda0f8c130825b07d6099412a84b9098e1dc425482d70dbe0e1435642d781b6037405382d30eda12a4265848107ea0fac266849f05ae19ca266c0db01ba029c169876d0952132c24083f507d60b5c35244cb856e0aec097813301b6037405382d30eda106c3b842ab8556127424d85e685570aac2e9436981b6037405382d30eda0da406d83eb04b612e41f182550bca175424f84c70bd90da62548770818b093406280b0810713dc1b4808283bf0fc413084968003077c000419387e207a2041c0030105000600081930a2d025e04b85a88983144c5dd81c685a70f8c12a84c705a512fe2dd808d0bc50e9e04683a70bc912c606d80dd01be1644046858a85a7036c06e807307d6096c25c84b105a6036c2e980dd011616ba258c0db01ba127c24d830e85a7036c06e849905a61752240c75f0e160b1c3b64151832e054223fc28d04f511f606a80d9003106860d0805688e705dc098447185060ca4142446f844211960cb814a88bf0adc19382b8887f081c097443d87aa131a21cc3430c4105960b98165008d10860a180e4883f038406d841d85fa00e220dc4a9084d02065e2808083cf079c07f41e383d6078c07f4419852e09c210ac195064a0852200c2bd057e14a21b9c37306da0a0a1fec46f0d162e8a135c19d04d60ccc14043fb86060ad20e9c1d302010fde1e484c687e7090411b813087df08e4119813087d30f4c11e43e1846e131a02ac2b505720a0414283c500a90f66161826e87470f44362439582a604b21bbc3d1019d0dbe021800c86670ccc236436782fa04021b2c28f04dd0cae0f7807682df05bc195824a842f04c410b812c86c305c4096405586de01521a5c2e705610cbe098832b81fa04b411981e5033d0c86098812d033f067c10b80468627036c06f843c85b3036c06e820701450ace07080db02de00da10ec433086a087414fc3b1096d09ae1958451033a11b2133c3cd0091097613d800f01e60d3403f81bf00f5095e13d848301e5051602b819b025902ce1d38b9b0a0e02cc0fd814484930f3c11ec23d098d086e0d3805683570dbc1bb807a829b11a422b409b88d210d200bc0170435015600b82488097005c2664049802e0fda023c01704d501160a3812c802f005c0228049008e18ac28e82db0a5a09f2023c017008a011c31585b6808f005c022862b00920b6c02387fb102a16cc4154047802e0114315804700aa10e40f984db09aa11540a9804909b2135c254804b029a026c5db86e10c9e048c20e82b30266106204dc017008a18ac023814d0952) (ReplayFast.packedGroup 6 0x32e0008320816700040cf405580020152047c0010165005e000801680970004025404980020122023c001008d00a606586ba800f0b8c2c140058272048a001c1f30b55000600081f50626000416c800500061d32002c00105b2000c25f80db01be1a6403b40038052000416c83e301c2036c06e83eb01be000c00280070a9e154404783930aa5000e132831304c2046401480db01ba037c11880030b12022c2c7423181c2036c06e85570116156a014c25501b6037c03b81bf00520c4c25584ad03530424079402984aa00a4189800105b21d34385874b0086042400640298352000416c80290eb208c4395402987e20f8c06d80df005201e4118835c84ab07d4000423181b6037c03b841f035a0e420fac2d90dea016437f41a984ea0fc41f180db01be0d7403c408d8212039a014c0590e7d0006014800101b6037c0d680768053038406d826504aa0c4c2618029006e129c01c402981b6037c014834d00f100a618984c307e20f8c0fa835d0052036c06f8077037e099412a817f0352023432686f283530dec1f180db01ba09543ee87cb00b21d4c05184c703e616ac3ea82fb08b5023606d826504aa0c4c0bf80e101ba096c0d481f30146023402c872b02ae052c3a5870b008604e42b2408d84c2038406d80dd04b6099412a873f0d5e1ab40ab80430ab202342af41a981b6037c03b826101c2037412d826504aa06a439f86af02ae010c2ac855f0ade02542b8808b09da0f0c1188503018106a61bd80db01ba0d0402c81a901461d5428a877086830dec06e80df00da0d0419f44c982721982014c26504aa05fc1bd80e101b6037412d87a10f661cc43c7870f0dee010c02c874d0146052c3bb81f3027215942ae85ab00521eb417d856889870f8c1f5838e897f04243a5439187c6036c06e83eb0002028c1c844b9858e04f420d44b785ce12c60ae8268895b01643d044ab80b21e02253c303030112860ab80f089371264080823f008d07a61ba81e8893303fc0cc8100892707440d744818346015a236c9a113520b8c4cf423b847601ea231c463144a0e1c5ab4463870a0e2451342ef84ee0bba22cc19b08b105ee0bd81d282cf05d40b3445788ae0e1c1c48b4088af28641c28a1688ab11544f4838513cd11561c483871515113e101816d0261113622689fd07122b5a226c387070a27ea10fc21f014511260268393087b0eac15a442f8416076c289412b840e04aa216c239033a011a215c38509410a6e14d868b081910a6582815f155910760ab815d15cd10260ac80f48567213c0af88ac81ef036407b40ab856602aa0b3c167008d0ff60d283fc87ef0a5c089836e87eb0bf414043dd86d20daa1ebc46908190dae13c836b01e10ef6099843687730c0c0a643b7897a12821d3c149040204ba1d2c1330c09014e0d1805287330f3c26243978976030a1cac46908210dae08186be8487090c264436988ba1122197c03d08d20c32195c15d024d0c8e17882f900920b441c582b6863b129c21b431582a607cc098430f83c6005a186c30902fa115a183c2870bf10bd609d812285d70b040f242d3860e0bd402441e58c1609ba0b7c10b02dd00f6284830902fa0d9c30381e500790aae17e841f00a9058627a8160854b0b6c24942a38596050c00f429d82161b2a10fc21f025d09fe55b8143123d03be15d80ef04f105be072816f0c2507960d180fd0202079408e416b822605aa133c28f04f1095e1ee83e70619092e0b88100846f0d34142423388ba1052117c2b5078e0e4a116c233046a040210dc2b908be099a0e6c1cd065603fa0fcc2fb00a907860ac861283bf07ec5b941d9851e09c20ebc1591369064e14e8359050506460cb8186831f042433080f102df04cc1ca416b81ce11d4204414f858209ca0a2c38516fd03de26982a281a306840a240b3865e0402055c16f06cd028609e8122813b081c0554099848610f204bc3370435025611b83f68107095c204407385760ad2031c469081d01361cc83dd072d00960b5810080470eb425b4013843212da008c199047203dc0bf40018046000404e80010046024c011800101b6037404c85a68003037400085af0046036c04b400180460b4c008801303f20002009c0e101b6008c169808d0ac2053c26984cf0496179421485db00261ba2008c0e101b6008c169808d0ac20f8c12a818f032a173c1258011089e1322008c0e101b6008c169808d0ac20654125814f01ba064404a842b055608ba000c02305a612c4000836b03be08b2000c0db00460b4c04684b10002075c0f085d1032608b2000c0e101b6008c169808d0ac20834258814f082e0fc406880dd07ea13ac5d0824d0a762e6c04185d901660004008802509c60e9c1d281d90852092c15283f90141009601182d3011a036c2e385d901c215840a7841707ea09941eb804d08c6092c205846d00c608bc155844d089e00942ee406381c2036c01182d3011a15840a780dd0856018c04a404d8042036c01182d3011a0f8c06e83f504aa10ec17585dd062a09fc2ef83bd099201ca008c0d105a608345d080b309d614ec27080e101b6008c0468561029e105c1f180dd04aa01340088013012a0764217842d045e092c25c82ab08761322059c0e101b6008c169808d0ac208340a7841701ba0c8c19281d9049610a4216822f012a004405942d38046)) (q (ReplayFast.packedGroup 6 0x3b4244c123024e11be09981f3043a06ba079c0f501e6054c08180c300c612ec247848881db054c076864308dd141e0f285038586240217dca0b14760b0409d8b7f05f6109a280c2eb147510360ac82e304d10fa64f189eb075227920a7c343029d0da60818368876305c41d1c0c307d205321b4c2870729085603b83a300f5070e50b89e7042a070c081836883871acc0e14369884223fa10ac869145a28d41a18a31050610645128a2f06d228cc0e1866708d205ec08b85fd03a2011c07f80b3837a06bc059821508650da60e18a2d146a0d0c1388287022e064c14084970bfa0b6c206815306d108de07e80ff02a606fc13482d705b608da1c0c3550c1907a61ca81e900c50df61aa862e838721a44fd8a37142e070c4f342d588660ec416a41c3821228b451a8283144a070c0794283851e13ea0e1ca2d0eba1d841a1810901e209c41438295052619840468283031606d41a6833f06fa0e040e144ff87ae0c4c247854889d30d5427444fd869a02f412244f785220a5c4a244f585c613e2262c3d30989036613b80d9067d11ee09c8630846b066c11a8180886b081c2054321868611ea011c4350862088401141d783ae057c0ae8ab083af26840ac89b2834710ec190815f03ad015e0d1833100ad13ae194896d02722a62194c13d09ca244a168c1330c1d067e0cf80e10569067e16882cf0652067a240c0570902025c12f866489cf1adc26f44db85d209e2205c0c700c201da0d3c059140d05a60b481a709b6044c56043fd88160ff2272c143027624e2203c63d0bfe101a1f8c4a907e1138609e81391549136e08481a6880f043c203430b92360d0c48642d985b2239c185898889b3048c26ac13d02762432269c2bb0c1d109616d8600832b065421242a98d4619fc27441f19282246c09d897483df125c0f882a883d707ac0f7806c89a3080c02344cf87f6135c18183ab09be00fc0668392899b0d5429e416382c607f4023416b852e05ac20c44c38216128225fc38505620b6c142834d0a2912c60228046895b03d4255c2db02a6137a253c20708e5092612483e90509126e1bd84cb06750d161a2828b04e10f0626784d108f1085611a821481830f0406041ed83da005a237c14d0d82026a1b7c29706dd116622f82b705a201220f3c1ef03cd114e128811c8853043c2a1433588520cd44ce44298852055c0ae8ac481070a44087808287ab23bc09c89908447044c07341c584460712014c3df00510eb61848280864f0eac1934013875a004a121c3d5048510f60b18044885b074403d43cf828619821e6c23f047201da16cc2d9027204ec4784337879a0f3c22d430b8272050c4dc42f785ee0cdc185441d879a0f3c22943a1828604e45984335939205644d7430b80720c2c19a425b876a096a1cec1090de1096e12d839d0c910d6e504835514150cde19b8452866b0bdc024432d80b221b2194c3ab078a01220b4c1a71172042c44740f985d212c201bc1d1018e073403b82f300c2081402380f902d2068c01b406180c206ba179c0b703fe028a16cc8e3027a2652077c28d01dd098614882788477081c0d741dd893e112a0d3c87b14e6043c5264079847601e206cc3a106c614ac29181dc81af042408588a8814b025416c889a812b042408588de80e3298c534834314b901a649b89630276244202ec329066a00e2019c2e904f9002e3e4800b0f6d00b618282608017035406c80d300b21d4420e87bd0df2002c042805d0ef201a4016855500660bcc07e85a302121e32016c0590ea210743de800b010a017403482db01b2034c063802d0e6501a60348071050901a63ed80d501b2034c05180a50aaa07cc10281ff06f6025402385ab034e1f4a005c0d701aa0364069800b00f2161c2a8835906b602e40248335065a0a02005c6f90e221de421687c301ba1f4c06b80d501b21f6c04c84bd0b1a002c00480190036019c03480e304da164a216c0d501b20b0c00d441d883a1be220fc2e50621107606b80d9051e002a019c32d00650f2e43482c110dd0ea61468696854b137c15284f2806b0f2c1d48393009a00d421e43a987961b120ddc1cb037606ba1b9c28508e20f1c1d48373009102ce11a80b2864f0f1c193804886eb0dd424b40f982d203e21f8c2cb027a109a1f5c2e504f10f8e1658364806700cc36343d183320464128817e87870b9c27c43bb839e080c0d7439180860b1c3424379806e0bcc01f4371859609ca1a0c1390249048613c812104dd03be0778bb0866703c4013800c809706bc025812e85df0c6c1774247849e09640c242418482131a10cc43108de10d210ac219008d065610a8247032906960d2840b0665069e0d3845881bf012406f832586b60a120f8c37903e2125a177c3bb05dd0656192819486470d041918b11028624d21a0ca83121e04f452f4323827604e44ac432193461074559431388d2114a187c13d0b7e0bee24e812485e70cb424042ed894a049c25d815308b50b66576811314ad0b4e063807685530dc403d426587a20d72130c2f3009108ee11d80ce84b70c6415482ec84ab04e44954231818e028a10fca45027628420cac195009d086e1e382848403031c03c41f98402087a000c001061d059e000816683eb0004216419f8002086a0b2c00109350386000832281bf000416940dd800207e206dc00102c9) (ReplayFast.packedGroup 6 0x3461a183708197045c0e980cb01f900e615a8039066203422a4ca77007e15244c582e90a96054c278807e8a9300fc03f80db840e031c27881f90376036a0a8c4f102a210fa12cc9f3049f113c0e884f1087e000411d4217849e09640c3821687870f0c48944ab89560c4201fc03f0a2f2a6c53b888705062aa201fc03f14c6297443c828f0d2e29aa03fc66f14e100fe01f807e89b70a3c26d407f8a2e29c444089e9001e077c529400f851e09ec1a6842d00fe003c08186b28a2f01644f1823990be0a0c4f8403f807e08e428b8267109603e4445451785d2153211cc517131500fe01b803f05b608e413e82670a9115364c8884b0702266a11cca4d02b2152a01fc0c7007e15040cd8181040a08e4205454b84d229ea2a4c88106aa222a193c331064e1502299c1330a6514fe22a82b08a7700dc1bc44238952108a055c2e9015514e617485b289fb13f40184519840e13c41d381bb02cd12c60b384b0886f10dc53f8a8114da14641a18a868a33106443e4437886e2a3429c8a8a886f10dc29d8a5b14aa0d543178876886f10dc539830d110510de07785188027004c21b453b952e03bc538453994de0a3434b8a948a6b01644f745338576106a28cc87b010629ea28bc0f914f5140e4ef805914a50de602c803c85ab11a416a809a865f031c1bc42cd865e0b32279c2c3023513ae09c865e821f2454087883089cf117422344c1829a090418944b5827a1b8a1ccc399098a0a12249c21908670a7c219448985e219e2242c37b0b55114e047805502a6103e16d8268881b0dd42074409893203fc22981828553040407e81bf02060aa21fec54b058e0284013868487d30b6c2c14319858612ba12dc31904b50ca608f84ea85ef047c194416382da058a0e2c1d50389086e1e2821a81ab0fb417b40c581aa031202ec05d07bb031c27343bf869a06fc279433d85620cf413e43bd85760ec60a683b101350dae172846902ae0daa008c01103d10dbe174815f07b90d9e50480dd141d0d964c680dd132d0cce087836e861b0a3c090426b827618c20b0c10904ce0a3c19940c182c210ba055c15f04d1026609c86e280bf11a4219403d8156026401e805f0182070c0e8845716e2107c50f83671305030604c81c3018229241a181d910e9030613a86b5099a074408080ff02a6040c07381b1035e07cc09380c104960efc4c340c1870a121202fc03d0156070c4f189f308aa030201ec0ab03860d9401e83e9142900f60558099038600f451180b30536286c18882db05020a14143834d00be2882059c52f140d00f605581c3007a0e1408d8b7f0586240a01ec0b3015602640e1803d029e119c0e885fd093208540b6826b03ce058c02381af029208720a7c1710bf900f601e81d10bfa03fc24c821503ce0472089c2e7062100f601e811314261b4c4834113829e290c507887102261b2c482414f870a08dc2d5810303e6039c0d88492816702ac04c80b30536053c0e142cd875a0c341fe8606829f07442fe8529029d02ce04c80b30537045c0e885fd093205b40b1804701bf06f40d740b38386026406f811703a217f407f849902f211a40bd80b3008d05e60e885fd01fe060c081822d0599037e0f282bb022e064c0e885fd092e03fc24c81790536040c02380df01ca12d41de43b18266180a1b2c0ab13c6279428b81c2815702ac4f48a39081a2862055c09903860ec450c8a2706ca289c2448a0b081228f428180ab0a31122651384c1147a11a4244450185b60a1c27f448983a204040a9848888130b8c27c8267105d0ec64f4809903862864280853108ce26141d88a3d05ce1022298ca0b0a5f0744296c5fd0a5303fc293c1530206148e09381f3059914760d881ae8a33185c4c2430782060c1a260c2e304ce21aa1d8c3b1049512960df82d689470e142264485941211345084461867209ea0a7ca0d029e2842226c4fb056209dc28a42238c7a088c0d48661045206d40d9818b09810f2e3518397850e0f2a076c2e3062102660e180991446278c4fb80ed072e286c2268a1501062192226c10b07960a1c3518a20872f0e145118865021206a407880e7037e054c0d881af144207cc2d585c3094a287c1cb8a1c81db286404cc1c301da02641c28ba7120d026607681c30132113406089f90a6e280a20ec46906260534142841d04810fa61c28ba711f909b61c280c186aa1a5c19f826d0235026604c80c101d90f2e18e8280843f0b0c0f240c1838603040e183850796063c10f43cb96fe21ba10fc1c3070a087c1e582ae843f06a40468661037e06c410f81af0a2a07cc24284a4863b0b6c18840c1870a2e9c08d82bb105e06a40468661037e06c409981af03e60c74251409981da01340e184550a2e0fa44f28311083e0d5416e82e312fa02645bf89ec813327bc16d83f9082e11a40a6831302a605dc04c824113c2107409386c30bbe07dc23085350181145e25f89f08a0f0b6c33a827081db03b452044bb85c607760ac812703ba0ac2076c0ed13f90c1e1ca83070135103651f816b10d50bee160861681db03b417d89e886cb28ec160836510d5102627c890085f7063c43540ed81da27f44f48a0b1472042c365890081e70b0c5d840ed838603b44fe82fb037e282c20480f3147903b64fe81c30a0e03b417dc2fb13d103b64f48a0b144e103451e846901e6)))) (q (q (q (ReplayFast.packedGroup 6 0x4cc0b1826301f5058e0b881ad0261052e06e814f161902ce01980b302c614bc4da40b38a5e02cc019814b02c62c9a0a5c2e902c6118a059c03301662d8c019814b03a21294302414b811e2caa059c52f006602cc5b0808f164d02ce0b18033161a08dc2fe84bd0206054c123819901ca111c0a5832908ba124a019c04d006602cc121852f048a0a0c0a7884e848b053c4dd42438a5e02cc019804d048613ec141828d029e0164431835f1151090e0a78059142222bc1af8b2f07ee2502059c52f00660374026814f162a0d0c02c8a0906be2c3c20c88a2806714bc059804d0066016412189bd0d2e0a3c4274243849e1a6c0904033816601340198243115a0a0c59a424380b2093c4388283148d00ce02680b305d20164121803306aa09e414788b08487093c0198355061a21d20cfc1b1047502ce059819f03a2090c302813912bd090e58b824f04b1067e29780b3033e2c4c1278662833f01340e8810102a6058c58a82690686059616d807380e609ca0b1c24f01bd02ce0598163023e01642fe81d103a6091c30281170326059409c813b048a241c0cf897682c701642fe81d10932023c0e98247030a284c08b8165045a17cc1e640b38a5e013402c80b302c613ec143828105b611220b1c16303ff093c0c4c5fd03a2060c116806180c20f320b1c0df06cd02ce05984bd0bfa054c225811585b6015206fc5fd03a2085422780ff03ce058a059cb35049e291a026c26103fe045413089c3016609d40c48b4f169a2d04172804d049e037a026cb4d169e12f45a08457009a090a130c0b3022a09844e080ed07262722130c11501660de413080cb03a2040407f81530206107c2918afc819705c427840b3822a02cc4e180cb169a07fe0a783ca81972d3c06580df81f22bfa065c0cb116d02ce08a80b313960e4c1aa89c905ae07fc0df83fd135d02ce08a8261029e02cc1ad835501be0b7c1afc1d102f6045c21e42df84ea1a5c0e881c905be13dc4a540df914207440bd80250c5e2c0408b80de816701640594261822a09841af853906b5098614d84af16a622fc1308b54895f14e45a8837d1179129609c897288c72cac224c1d10883089c08042438cba1ae41a68243048910f633380df81be011a206c41f163d09861748260881300cc4674393829e0e4a1fec605027223a208ac115138607fc1c9c52f135d07fe02c824f130504560ff811503a2053c08080ff0a4e2bea008c011074507fe1c981ff079714bc57f430183a214a20ffc1150602199c06e81d102f6045c02c8047007a037e0ff80de86030e4c18085fd03a2054c07f81030a462c0458483cb160d0fa608e81e309ba06ba180c393022a037418043c7824e04740f981ba8727053c08a4389827225520e4c1390c09012e1bd8463013a081c0e880c9009603fa08ac115167e2ce40e48afb09d625120e4c24f0c4d045608a81c907122d345a08b4f096e2bfa1c4c11503920c04089835f960a17d41abc139129d0c062978afc839305b45a68b41169e08dc173834b020609a422b80e502a604cc095416d849e0de2000c207074e13c4097843d02da000402381c9047504561808357053604541adcb0903a2181409c8950822b14bc58284bd046e17f408a8153048e052c273849286af0a6c1ab85f5027604e44a6435796122c0c582823702060d5a180c1d3011f113c127808f00aa0be436281d1039a03fc0b1c1630095084e109830086af0394210813b12650ca6272832916490a46369883c81970ba426d8279169e0a4413480cb16910d1e1aa85b30a021a5a16fc83f01de20da13dc28f04f6099c138835f06ae13b416f83470a350c061d1810085db19ec16a42cd82860b2c00e421388d2086207ec2c3167901fe16182c1122d015e48683fd14e900de1c48056801f04ec0924007806e01fc00382cd001e084c233803d01fa2c6449c84af05862bfa07ec399009a07ec18086d312de03f44b94213806e01fc007803d009a001c1668a9b1516119c1cc8a9f01fa298a007c2ab000f119c176803700fe003c01e821306b62c34593800716310d6e0fd839303f60c041a0800712dd0c061a0896085db01fc109825680af0fa4176400f80fe00dc02b825708ce0c04298835b161a003c453435b83f60d6c1c9c34112a90d6e369800f10790c0650c8aff0602252203fc03706f20aac29d807f006e015c233839300b20f1c5048a1310c60d6c30643c7878e1b4c47e43c78da6241c1c0882e872700e4334407f806e01fc155837880ff00dc1bc8467006e015c03f8059143e28545038a2306aa1294296407f806e01fa12bc03914fd028e12b80a2834b0f1c01440fd871207ec25e8583024e0b6c220815305021b640d280fc860304e4035425980b228aa0bec40d0821015e181817d07f600ec02b80fc847f0e4c1ef83010d7508e628382688437087c48941d383a210242fe413d85fa082410d8448819b2984488813d151d028e1e3838e8073145c01f80a300722a2c1718a9f0a7e0b8c11384f08073028c01f8549007202ae133888080730b6c17480391321028e2a480cd00b20ba401f80a3170e074a051c0cd00b2008401f80ab040e10fc2788197030e08fc1dd80670145074e127825903a627aa055c9df015627ca066c5490a9a00fc2a4805901b608e201cc2b901b600e4066844883a709a4065c1530195) (ReplayFast.packedGroup 6 0x2a1c52f8a6d02ae0d0c09381f3151219340df81af03620c843508483093a0cfa017c033005e29f45498a6f068624441388059050e00f4278828102a6109443f402f80660094017804a813f10fc2788055028e061c0708087079900be06f809f01ba2aa448d815f1112010c08a802e813f016404f80ff13c605160c980e100a9027e06e809f01ff13ec1a1828704e60aec15b837b0cfa145206fc0dd01be2a8c5528a7502be0d0c07dc239154d037e06f891b14f20b2c02c89f111120b4421f40df81ba009410b84a900b203345c581bf01be0344350819f11ed037e0a889e2819b24640688a76813f29cc53b842910f5012e5438a6d086e243c1a183711506012c5428a8902be0594134404b921e012c06f815305b600bc021887c80e32984066863080cb2aa4534891b09c21b8a019c02500ca01c407d809f00660d542d982db028a040407f4145804a293453a8a5d02ae136204fc09f14a503ee038802504ea019415384370072004407d8a5b14f629ac0ab80ca81f700e423483470157294c0478a6280e3009413a8065054e10dc05580fb00e200ce0198a7a80e30d5403880ff023b09f408bc2db02030ae41bd851481ff1a5c147888880e329e453a805913c601c42d940fb92262a6453883e3110102ae01c80df05b602ac53d8267111502ae2d980ab14e1037e15c84c107920c4a065c0f106d20482032c0cb00ca107c537828310fd032e5388a8b05ca0ab4059c2c31225027e54c8a6305ee18c2047c157024611bc5c9406580ca2a4a038c2db087e14cc15a4065883e2a72025c14d01860bfc1f984c680670c344454025809600040128a7f00660374030ca8b043629c2012c0010072012c0bd814f03a2298c012810102a6049c0f981af03c606f4023404b8002012c019898b0e5e266c396843b13320d0c030835504fa0d14139825b0a290186000804b131600cc21d8365131e014e1c28ba711c5012e000805300960004019805300c229ec0388a9501de0192038c2e5170e01961af8aa080c32a2453d80dd152a0e145d3891c80a700cc000805300c217f40a981d1093203fc0658a5d06be0f1a030c0cb00c221e4038841906be2992030c35f03a204040a980ff09320fa2029c37900660004029835500c2019423f830d06be220a032c87b06fa0d7c53940618cde01641c0885e80a7000401980dd14da21f4543834300b210644f2835f150100ce0008039006626344c58053131e087c47140538002265c4cd8039131a114c0c44033800200e40198a7f00b227940008039150a093c52f81d10656126408081f300c20612026c385174e2462019c1ff000200cc0268a9b151611541a5404d86f200ce00081d1011e17f40e980ff03060854244839900a608b40d7806500662a6c4f48a9f1226298c4408043097a07ec2bc4033809600cc29a404b80b227ca019c05913c6217c47b89f1008612f41a1857c800300cc04f800113a20744025804d13b2092c07f81010a4e26d2026c9db03a20b8c220404b8002027c4e7809f006600044e8804d043e23ba000c09f0066013400080b300962da417281d1029e2cac17d8605170e2dbc0998b6b01360aec30b40b38002027c019804d009602cc17281d10202054c27e853c816720043ff81d1029e040458c815316ce049c0fd827b0521012e000809f0066013402582e50166074406f826711b1037e2968462816700040268033013e012c172824f0b0600f2025cb6505d2099c4664001813e00045b18033013e00045b4804d043e25ca000c09f0066013407d800103a2012c5b0814f02962c32025c4b70696012c586400180020134019809f01f6053c04f804d01be087c17580b312d9037e10f893880030134019809f01f6000406f821f096e25ba06fc117164d00060268033013e03ec175811d0002037a08ecb6d022f17f4173822681f72d5c0e885fd01fe054c0818b6701f6053c58c86050272258207dcb6504d208e416d828501ce0d3423a84868167013410f809f006625c4059867b00220e9416a40b392d60aa424881e50576086422e84510cea100a04fc0b3013e013407d826d070a11344ee40fb813e00cc0e8816d1366072447640b38a5e00cc04f804d0166016401e824f09e6239a059c9cd0bfa275c0a989d5068602cc2fe8171060226ca059c23913a5027e059841f013d02ce02680b3013e03ec279895e81f7087c1c2853712f5027e0598033013e0744302813912d1027e0598033013e053c59040b381f61334297811701f602cc026803300b200f420684fb051a0d7c58d411781f60d54019804d0d2e0a3c20440fb8a5e013401980b301f62c2c1c28ba7126903ee01980b3013e03ec02c803d009a045c0e885fd01fe040c1af8385028a0abc5d382bb127a24ec10c849108ba101208bc21f128103ee02680330166027c1bc8b1f06860d7c58d8419114902ce019816c813f027c14d8178813f074c01981d101fe126408e81e304760de2019c033016603ec08f809f02c600440b1811f022e07bc0cc41638da619dc4b6409f816603740e8802501fe040408e81cd03ce078c2168215035e099404f836d03d5052e1c4860481f700cc059814b01f62caa0a5c04d006602cc0a580fb03a203fc0818b2902c62c8c08b81ef127206642108b24833303741eb81ab05420b3c1094163851a1a8a07dc17106c2)) (q (ReplayFast.packedGroup 6 0x20b441f815704d60124065884080c7215423d883c80b70c340908287007e00d402781390d9602640918103012a054c20880970c29013e4228843108e05641aa811704d100fe41e8099006a236201bc01d054e00440758437007200bc1868889106206241f88884803b004401f801d006e01640e1804f02720d04318866100a307cc0868852809f259c141883a806f1ffc400896102721b2c1a0806b01d204140fb805b085d0076008803f006e007420f81570c620b945c8853d07d600c430b84a10c9a001409b813507660a2c14480d304560afc083871f09c5007600e88ef094623d201bc021003a00dc02c803d00a2018a01bc021006e007609c86cb09f20b0c00e801f174e0d0433080e9020a0b740278091073e084405d80b0806f12ec4b78037007a014441e40638946211201fc011007e2a2c0178059007a05e443f403f802200fc27983d9051e220201fc91b0946244a014c1570c62038c0784011805200bc01f80630022055c0514011805200fc031802f01aa0044318836f06ad0046017807d01aa047c2348011011d03560ab80eb02d203c203ec26b02ae18e445d4063805e26fc4e18063138e01f44e280d51392026447440d593960d5402c89830a1e059203ec02f053a23a2031c02f02761984428404982ae18c4078813902120dbc421403f805200bc01f8b371382055c261826b16862d14078812706de040c0f98b470376018a01fc02f007e012459c804909862cec1c2826b167a0ac408d82db077a053a024c4c304d6012420f8b4a8093107c5a48b4f06d603e45a6403f805e26fc39c873513860e1401f89c713960d5407683110d2e046c4e482db05c20a1c27f8049053a271201fc19911d100a601f802900fa2cfc04c8944814718e4459407d805201f42678153000a251203ec029023e03ac06a8b3f02b2077c0938a1503e6031c24a823101460ebc2a084df071e066c1e2807d030103560148b39166e251414e8b3b070a046c15882bb021e03f2014c02901aa00d40c181390132198445e418392a2253c1aa869702b212f424386f103c20a1c223848f020608cc4a540d581aa2d3404c894881ab133c0a980051291014608481a901aa03c2014c029128e132445a402980a200a408f80eb062203b402c82db143e150426f8235021900a60148050806723ec4a68183129500a6188805905b600f406384df00520f74120803280a3252409c80510dc62d32028cb41034a252414e8b49027201440d6840b00d628620d6c1bf09660e8a028c9490272195201fca71023e00fc0758051054e0c0c1fd8437057629e402c89e302ca06b453a405194e229bc18882db00b2278c0638029021a08142a083dd05e601441f6804706ba021410040d5837e03520d6c4d5083500fe01f8a6c82f305e41df860c81fb0b1c07e41ab838606ac161882e8357046c0e140a1840e02a2039c34300e500d605084d707f6133c1d58035047d06964a48199169500de0fd803682c70abc5d3816283330b1c18782ae80fb073c03e40a186060fec26b80a107b9062618184d707720c4c1e48240830b0374155885a80bb031c1d6830900b9060e01484c082db05b415a416582ca0ae20bdc3dd066215020bcc4ad04cd05c618183fb02db0b3c1ee4165871a13020a5c28d0295058e1608958829f0b941738b3e815702ac586414b851e22a208ac4f31282250c1a1826d04e20e5c49a410f85b60ec2086c495046202e40d2838e80c70e541ba806281ff2d7c5ad80d112a503ee02c887481c305341e980c281bf119424940d98de21b2c4ad40d582a60a92066c93f02be239a055c0dd164d02861f6832680ff00941e8405380722a12025ca53000f001c0124049863e0362019c3e701a900be0178991005e2664019898b005e012a019c02f0066263c4cc898d13160d0c425827300b2106415d897d13260ad415b82f905e20e2c0c980488097128c4c7802f13160c344254033805e014c4c5402f804a00bc529803300962a2c53f80dd1536057c53f80dd15362a7c038c11504d1012e0178a71004a294c025807107862a6a038c2a700ca00f418c891280cb081c278812f02a605d407a81bf047606ec00b404b805e00945298a6300962a6c440802f004a294c53181570c7a2a5c4898391153211a400880aa80970b9c0ee402f80e200bc0128033149e012c5288a5900b2277c2788a4d02a60192038c02f004a292c0198a4f14b2012c52880dd14ae057452680658686037452b823914b5012e0178025070a29345d38908805f00bc019804b14da015e279890e809700bc18882e705b6046c1c2804b00ca0a9c02c803d050a0d3419f830b05860b1c28c8a74809700bc1c2805706220b9c03282db0096046a032c04d14ed015e52e8ba71215012e15d802502ae03c402583b1021e0b0c0b4404b80fe015a017c033005e012c0328a9314c229bc0ab8343024e03c40f981030c9a2a540df81af09f606c4143823908722a44546839500e10196019804b014203745348aa902be2e2c318812700ca06fc09981f3035e033455540a18066012c06e80a101fe009453b8a5d066a1b8c1958b8b026607cc0df81af14f6033610e84bd09cd028606e80a1068603345338aa302ae03ea066c343078212a406880cd0d42242c38688310de20cac5c5810d036d0286012890d14ea297419a80a08097) (ReplayFast.packedGroup 6 0xc344304029806200ac0078343025e04cc05d827104e6016414382bb005203940dd83e50206218424b8297082627fa018c02b001e0d0c05d80db010e036c0978131032e054c099827301d20aec0d882b5077606bc16d8187039600c40318166805702ec323843f040e13c40998153032e03a406d81b1010e223c0dd83bb00e600ac02340bb823e00bc01a80bb012102f60bd82b4812b025423640bb803a007c05cc02d09e6242200ecabf155a013406e80b906f608241bd838713ee10fc278809d032e007205ccac901ba2b1402a82db015b09a418a85aa809b2ab40168abf00b227dc10380ad021a06ec026808702262b1205ac007149d02c6058825680ff046403f825300a102c601a802e815b2b0c34f811a8153094412f817f00a1028e468821f1089022615580a280ef0224493814315ca04cc03b8319005901de57580dd055604bc03c8ae700ee07cc242845881472afc0168927013e087c566409f957e026e04d802d124e0b0c18c86170cd627f404384a715cd026e186889480d7048c03584ef011d02660dd804680bb0174556805700b227d40a28ab701320b2c20d800e80bb2ab4016804f8586046c55940418916123423a849f067d003e52c8ac7001e2b4c497804115ee037410f802c801f2ba4563800f005a0c3444e400f958e003c0208af715f20d5434b833d08fe0a1c16d84ff15dd003e0208af7001e2b4c06e802d15e60bac563400f95f2027c55c8af302762ba4007802d083e016409180870956280a007cae90136010457b804f15d22bcc04f8ab902760bd42d9800f02a60b6c0f9845b01d208f428e404180ba280c52c809f157224bc09c80970146054c30a8041013e2ae452c8139024a07cc00c80ad0461028e04f8ab9000a296204fc0a315a6027c0168ac7043e24ba051cac7013e00b4574826d15f1027e5748ac7113a027c1868ad2813f028c57980dd0556016404f8a028147028c56980dd082e0aac10b81510135028e147869715f1026e02c8a02813309fc09d8254805b00b456f40978cbe021a016cad7005a025c565402d94a22af41a180590386249444980990136021c051802d06e22b6a016c19305da1074099802d060a02e426984690862008c11080a90142037c1f080c281472b8456e823902a613c40eb409b924a04340f9820706822ac204cc34308322b6204bcabd15ae224c147869715c1025604a8acb05ce2b4204ac2e905ca2b72048c039149d023e112818d1785021e4ce808f010e2682047c02f135a2674047899f13460e04426408f811e0dec01289a30686132c139408f81ba26a44d183b7004a12a402c89a712fe05144d2816b1099021e4d184f311c901260a18048804b00944d5802f010e26ec0c7885c810f009400889aa80fb016458c407b80b22bfa022c131008a134203cc2f9064901de043835900f101ce4ce8043124100ae0158063817a07e2030c07b06ee01da026c04d00bf04bc098814902cd017602c8ae880b7119c0124057800e292a029c05f053e026a028c0e1098e030a027c2ff071a0ae2026c1fd040612c201ac177099d00ce2f88acc805308bc15b401d8192061a008c01d0066004401a8029009a013c0ab826b098618c402c8639027220fc41781451081013e02680dd009e04241ce86cb11e5013e416809910b5013602681570c6218e409c883b097e2112026c04d02121b2c47a84bf11d90136429803f89e620b2014c035003a018c046866100520f5201ac011003a00cc01a803f01ba0bf4039804d02120e743658978809b211404c88e0807f00d402c803f02120e74365803d00ba25e425f8964807f00840d5803f09e601441a0403f907601740868385108e000c4214035804200fc41e80350132061201fc109073a06a404686cb01e225bc0df81b102a61424184833708b60f840d74035907a087c46640338022007401a8033007e04e4264863110a100fe41b863b11d100ce01f810900661b2c1ce894e806700fc08486cb075a0a1c184803f021201642a38407006500fe0758837027202643658125117a05a40fd83090cf60f744324035803a252426488b6803b004400e801f855600ba00ec01d003e00d45488b7303e600bc0ef810d038500d601f8035009900fe53b8035805e01645b9803d03e6043200fc011003a00bc02c805d007900760308011806a0074008801f007e016402780d9021220e404c88c6809f047c02781570c62130c078813302720c8c1838956809f047c02781090cc21b2c19188eb02e223f2027c43b107204e414e86cb068203a408181f3036206bc02488c303d22312024c2cb032a0b3201fc01d006a255409c86611181007e008801d006a00fc09c829d0d96026400f834101d2040c5ab80ff16b22d740f981b103d206ba01fc95d12aa1c5c38c895312be046c18884fb070a0aec15e82bf02c614541a9834f080214ac2908525007e256c1ce81e1053100fe16d843b07620bbc2618956803f04e423e83d9174e0b0c13982ad003e0cec1b1839b06360ed43f8851b173602d40924035803a00440178a7f007e01644f28035121e014c25a8159150605b42078a88807f015c53e403782120a3c12e401d8022007401b804900b60c3401f8035009e026402c887080b7016c024c0ef061a04841438063009204e436580990c62040c42d885710ba0e5406888588093))) (q (q (ReplayFast.packedGroup 6 0xa1c1ca82db02da0cd2027c0010092017c027846104e1013e000804900be0a3c0278355113d013e000804900f2017a013c0010092017c490893107020d5434b83a9000609f41438929010e0b6c27f8539125900760148aad01de01ba000c01d00be00040078027124220cc0b580591252051447c4027808224aa00ec00f005a007425f805e803b00044904019805a00a40274001801e017c000802900ba01bc014801d068610644464001800200b409c805f00d2006409281f3014e048c0d88153035e0924057401980be00040348019000a000401682b1004e1eac3d78063827204943658225031a0304053402785b60004016805f0886029c007828508560d3423b833e8033017c0008069005a0014158815d0f5e05540ad813900be009c09286cb055e01641628019014e08340ed80c480031b2c03182ab0001018e031806b01ba04e432f80a480d7037409c82ab010e04940fd865f028a2802031c0dd0272010457882ab012d017e007892700522acc09c879f0f461b2c09280a7036606d4035404180da105c02f8abf027601ec024812503e6018c564800f03620d5402081ae80f701ec016806d00be003c25c892080f701b402f813b0052037409182ab066901060df804080db00a4556805f80be00a448f813b0a8e01b402f800f02060d0c254842309f611e422e83ff050e123c20a892880db249c02fc02b001d00c6024830d0061012602f8007112201ec05a8abb00da012455781390f321e5c56680e90d96082c0ed8111000a023c112850d0a22147c0e28ad5037213ec383804105260a54164835307b501ee003806d0092017c55783410169017e008805f00922c3403684f315f5017e024805f161501b60248935000e0044491405f802201ec0248a5f114624d41e78b1100da01244d88a5f11460424075854300be2c4a03dc04914be228c58681a9021203c4114800b126a198409f80e703aa1efc0a085131776093428283cf162201b40c48b1302a6008402c8a09038e02fc25e80c709be0cbc26285c880db012449a8a5f114604243df800b161e0c5c07880e703aa08a43308141027e2e8428581b902d62bea024c04900da01ec019c029087e00cc278407b81b600ba036c66900860164433404994fe010c46040038062006c0018007113e00b4448826d111d00c6018801b8022006c453801b000622dc46088cd1102008441e84f909ea03cc16d88d9009223540bb814d11ad006e001801b00da01de02c803d040e0432036c0770022228c13688a48037000c46988bf09e6211a001c0030036004446e88b101b603ea00dc007113d000e0368003003600c4003835500f304740074031800e225200dc0071121000e03680110006228c4608035118e12f400d82db015a112c1c3815309e2219a00dc2b505761c1c4644003802201b403c88a7000601b403c83f9006a02c446c8031097a0dec15c82b706a2036c16d82bb107a21ac222809307060dfc15180f7003501e61aa805904fa0b6c15a810102f621ca036c06d116e01dc02c80db10c901de00888a080db001c447400380da001c00188bf054e10dc4478011021622cc45b835501e209f40a982db01ca04cc096805909be218a001c06d000e01dc001889107522252001c06d00ee004400188a3114e052c34b400380da001c153843700ee000c07788c0800700d408583a9118e036c072886702660e1c001812e80ef03bc465406d80da22a446a80db065901be0148ab480db0044003889680d30e140164017840e13c421f81bb02ea059c00b82f3016e08ec03a806f01420dcc036405b809e01cc034800d81d6003408a805b12660e141888b8505b62c0c45080eb0c72054c0a684df06690036006807709e624ea03bc07709e6250203bc3430e0e10641618834801b03ac02d8b0712662c04085811b06220b6c0728015114203ac02d810b0f72002c111837d001a19d457d404f809e001c556404f800e013c48f407395fe2c6449c82c304de087c586828f114d01a601e807b00fa016418c893880c72de456140018002021a02fc469015201fc0be405b949a004452e404d80d204e40a18b1c8087063c0144013805203ac10b8129030e004c0ce84328047072c022804703ea065c2198022806704cc0a980f5037e067c07440318052048405683b705b609dc15a82d7090e0aec0e0834904e500ae0a182cb06e203a423b84268053016c014809f005500a6007802b005200b41c284a317220164043803d067a00a4016802b05c60b6c26f8177158900ae0158031005200b408f804d097e003a018c02b023e00a4026802d043e249a015c029005a248c01582c7159e00cc10384f1021a06ec02f815315aa2b4404a8268805700a4016811b159900a6014805b124e00a402d802b15ca00c41658abe806300a402d802b15ca012c0a1809f159a0aac44a860f010d00ae014805b0056037404f8acc805700a402d800f157e2b9c01889fd124e012c04d8acd15d6225409e8077097a05ac04380e915c6010c0d8802b03260eec03c801909020e64067808b0ac500c6014805b00622b34025811f003a02240438927028a2b8c1fb8894806300a402d8895061a2afa011c023056d00ae167846b0046117a009c2b7002604ba014c05b0052081c015803100b2037450081f3140a126c2d54031805600a4103805913f2) (ReplayFast.packedGroup 5 0x4bc0dd8133028e052402380e903620eea00ac00d1102081c41e88db0056235c1d3843f0266051c07481b107760262006c00d002a006400d803f09e60e1400b834b1085006e014800d002a006400d885311a6005c05188cf0686057c11c401d805203ac11d83ef087e0644278401b840e00a401780eb087e03740988133032e03a40c381b107de08ea00cc015001a01644248875007a00a406e887102be01c200ac00d005e0164019887500920d542d982db007a0404439400d805201dc155801a801300140148043005e0024103843f09e2054c0b980f5037e06bc0f682d2801300241bc800c8013002402482ab001f010c017400d808600240248913001a087c545400d8012007c024400984ea0a3c004800d01622a2c059826e801b0a3c014810904b900261478271051e1182002c005001a01644f0805710f2242c017800909e629840bc800b009100360028a6280132974002c0050011002e17e80bc801300244da800b00920aac039400b800e000457f8009136a09d401b800280132bfc01080090092001c0008aff1272087c58c80ab034618e44534009800e00040b088a6800b01640038001000a00f4005800d009a1f1449b8b1f0e0e0d0c13888a5000e000408481a90c72198404682950452062c107801503aa2f0c0408008800b001c00080050032009c012801d001e0122002c007000900760138007003a0094002401d804e016401682db02da218c00e8a06805b001c002827d06720102013c02d106a22ac450802706e100b6003802d000a013602d8afc805b001c0008661005a016c026402d800e0004330810901e2009c13881d9050e012406e83f5019a0b642a183a0804f001c0008343166622bc33083cf03e1009600380010032009c1a18941000e00044578025061a0ccc0168048804f09cc15d8019056e0dec19f804100920374013802c808307641aa88b0805b03740168041028a2cb2020c543028a26da016c14501ad009e20c82b30c25006602c802713020064431402790c60076186813d0091006608481610a860d9a002c1a70002001402480dd126622841e7863916060cd4007c2fd02d900160008933114204241e781a90c72039c58181bf02a606c458482a5035e020c19a820500a22c02000c05f000201240078019005a03b420f801d0f221e4c490806300090076007802d0002012402f84f304da24c2007c041001e2b0c000804900be2bd434b828f1131003e000804900be009c027801d014e0d040d881f3035e06fc007805d09f617ec147889680bb2b042748ac8809f009c000804900be00a40278059155a27dc56486cb000a0d5434b810304fa)) (q (ReplayFast.packedGroup 3 0xf421a81bf01ea054c09581a1063a00ea007c00f001222d4007800910a2044c45e400f801e001200cc00507be0f9c0018019071e11c41bc809d014201d4033823a80330bc402a400d808622d2001c005000600bc0048043001a004c02c88b6801b00bc21f800d002b04cc2a2801c80270024432400d80ca00a2001c003000a01240068035008600e2006c003000a0024006804314e1003600180050092010c01c847300b2081c01e4009800a0024006801311ae220441e802b11b5004e006801510d600a4440883d0632233400c801b02de235410181fd0046004c022808500c1004e09480530025006e09e80308033) (q (ReplayFast.packedGroup 2 0x2406e8049061a21da004c007005e002c0484005800e140c001c01100120014001800d01ba016400b803c80130024002400d800a0034004c00914e2010c45b400d800a000c00682ab005e003c02180590025003e0028003001a0aac0178015087d00360028009001e0034537400f8032003c002802900b2) (ReplayFast.packedGroup 0 0xc0038001000e000c0258a4d017200140038003149a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17652 : (runProg 6 (evenMask 217) (s17652,get4 s17652 0) p17652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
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
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h53 h61 h66 h74 h75 h89 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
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
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u57 := (R u121 Z2893 121)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s17652 := ⟨⟨⟨⟨⟨⟨Z158,(R Z6603 u105 105),Z158,Z158⟩,⟨Z1500,Z7419,Z1500,Z1500⟩,Z2648,Z5376⟩,⟨⟨(R (R Z588 u10 10) u11 11),(R (R (R Z6799 u68 68) u82 82) u105 105),(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7533 u82 82),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z3006,Z5744⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z6939 u70 70) u105 105),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2018,(R Z7646 u98 98),Z2018,Z2018⟩,Z3460,(R (R Z6004 u68 68) u105 105)⟩,⟨⟨Z1196,Z7070,Z1196,Z1196⟩,(R u61 Z2307 61),Z4897,(R (R Z6374 u82 82) u105 105)⟩⟩,⟨⟨⟨Z300,Z6676,Z300,Z300⟩,⟨(R u96 Z1560 96),(R (R Z7450 u98 98) u122 122),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z5480⟩,⟨⟨Z648,(R (R Z6819 u68 68) u98 98),Z648,Z648⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R Z7555 u82 82) u123 123),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189),Z5787⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R Z6961 u70 70) u98 98),(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨(R u48 Z2044 48),(R Z7665 u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3654,(R (R Z6076 u70 70) u105 105)⟩,⟨⟨(R u96 Z1241 96),Z7099,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2359 48),Z5056,(R Z6422 u105 105)⟩⟩,⟨⟨⟨Z353,(R (R Z6726 u68 68) u70 70),Z353,Z353⟩,⟨(R u96 Z1607 96),(R (R Z7472 u105 105) u123 123),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2797,Z5569⟩,⟨⟨(R Z747 u11 11),(R (R Z6849 u68 68) u105 105),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1930,(R Z7591 u98 98),Z1930,Z1930⟩,(R u61 Z3224 61),Z5852⟩,⟨⟨Z1112,(R (R Z6979 u70 70) u122 122),Z1112,Z1112⟩,⟨Z2136,(R (R Z7741 u98 98) u105 105),Z2136,Z2136⟩,Z3859,(R Z6144 u105 105)⟩,⟨⟨Z1369,(R Z7129 u98 98),Z1369,Z1369⟩,(R u48 Z2410 48),Z5188,Z6460⟩⟩,⟨⟨⟨(R u74 (R u66 Z499 66) 74),(R Z6780 u68 68),(R u74 (R u66 Z499 66) 74),(R u74 (R u66 Z499 66) 74)⟩,⟨(R u96 Z1653 96),(R Z7504 u82 82),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2861,Z5669⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6878 u68 68) u122 122),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1988,(R Z7610 u123 123),Z1988,Z1988⟩,Z3335,Z5869⟩,⟨⟨Z1173,(R (R Z7009 u70 70) u105 105),Z1173,Z1173⟩,⟨(R u48 Z2248 48),(R Z7778 u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z4779,Z6319⟩,⟨⟨(R u32 Z1432 32),(R Z7399 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2475 112),Z5303,(R Z6540 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z6616,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R Z1516 u125 125),Z7425,(R Z1516 u125 125),(R Z1516 u125 125)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z5405⟩,⟨⟨Z618,(R (R (R Z6803 u68 68) u82 82) u122 122),Z618,Z618⟩,⟨Z1819,(R (R Z7537 u82 82) u123 123),Z1819,Z1819⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5748⟩,⟨⟨Z992,(R (R Z6946 u70 70) u82 82),Z992,Z992⟩,⟨Z2022,(R (R Z7650 u98 98) u123 123),Z2022,Z2022⟩,Z3536,(R (R Z6024 u68 68) u123 123)⟩,⟨⟨Z1200,(R Z7083 u82 82),Z1200,Z1200⟩,(R u61 Z2315 61),Z4905,(R (R Z6392 u82 82) u122 122)⟩⟩,⟨⟨⟨Z320,(R Z6696 u123 123),Z320,Z320⟩,⟨(R u32 Z1577 32),Z7457,(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2774,Z5508⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z6823 u68 68),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1873,(R (R Z7561 u82 82) u122 122),Z1873,Z1873⟩,(R u61 Z3163 61),Z5813⟩,⟨⟨Z1070,(R Z6965 u70 70),Z1070,Z1070⟩,⟨(R u112 Z2061 112),(R (R Z7670 u105 105) u122 122),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3758,(R (R Z6096 u70 70) u123 123)⟩,⟨⟨(R u89 Z1281 89),Z7103,(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u112 Z2375 112),Z5068,Z6432⟩⟩,⟨⟨⟨Z359,(R Z6733 u68 68),Z359,Z359⟩,⟨(R u32 Z1629 32),(R (R Z7486 u122 122) u123 123),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5576⟩,⟨⟨(R u75 Z762 75),(R (R Z6853 u68 68) u122 122),(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1942,(R (R Z7595 u98 98) u123 123),Z1942,Z1942⟩,(R Z3261 u125 125),Z5856⟩,⟨⟨Z1130,(R (R (R Z6994 u70 70) u98 98) u105 105),Z1130,Z1130⟩,⟨(R Z2159 u10 10),(R (R Z7748 u98 98) u105 105),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3875,(R Z6164 u123 123)⟩,⟨⟨(R u89 Z1388 89),(R Z7133 u98 98),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u112 Z2430 112),Z5207,(R Z6465 u105 105)⟩⟩,⟨⟨⟨(R u74 (R u66 Z503 66) 74),(R Z6785 u68 68),(R u74 (R u66 Z503 66) 74),(R u74 (R u66 Z503 66) 74)⟩,⟨(R u96 Z1657 96),(R (R Z7509 u82 82) u122 122),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2867,Z5702⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R Z6891 u70 70) u98 98),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1996,(R (R Z7615 u105 105) u122 122),Z1996,Z1996⟩,Z3397,(R Z5879 u70 70)⟩,⟨⟨Z1180,(R (R Z7014 u70 70) u123 123),Z1180,Z1180⟩,⟨(R u48 Z2260 48),(R (R Z7801 u105 105) u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z4805,Z6326⟩,⟨⟨(R u96 Z1446 96),(R (R Z7404 u82 82) u105 105),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2479 112),Z5308,(R Z6556 u98 98)⟩⟩⟩,⟨⟨⟨⟨Z261,(R Z6636 u105 105),Z261,Z261⟩,⟨(R u32 Z1531 32),(R Z7431 u122 122),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R (R Z2677 u114 114) u115 115),Z5414⟩,⟨⟨(R u9 Z624 9),(R Z6809 u68 68),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1828,(R Z7542 u82 82),Z1828,Z1828⟩,Z3054,Z5752⟩,⟨⟨Z1001,(R (R Z6951 u70 70) u82 82),Z1001,Z1001⟩,⟨Z2026,Z7655,Z2026,Z2026⟩,Z3575,(R Z6053 u70 70)⟩,⟨⟨(R u32 Z1215 32),(R (R Z7088 u82 82) u105 105),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R Z2343 u105 105),Z4932,(R Z6409 u98 98)⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z6717 u68 68) u70 70) u82 82),(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1582 32),Z7463,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z2781 u114 114) u117 117),Z5529⟩,⟨⟨(R Z694 u10 10),(R (R Z6827 u68 68) u123 123),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z7570,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R u61 Z3167 61),Z5826⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R Z6969 u70 70) u123 123),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R u112 Z2071 112),Z7678,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3763,Z6118⟩,⟨⟨Z1307,Z7109,Z1307,Z1307⟩,(R u112 Z2388 112),Z5146,(R Z6440 u122 122)⟩⟩,⟨⟨⟨Z389,(R (R Z6738 u68 68) u98 98),Z389,Z389⟩,⟨(R u96 Z1644 96),(R Z7493 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2823,Z5585⟩,⟨⟨Z777,(R (R Z6860 u68 68) u122 122),Z777,Z777⟩,⟨Z1958,Z7601,Z1958,Z1958⟩,(R u48 (R u32 Z3283 32) 48),Z5861⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R (R (R Z6999 u70 70) u98 98) u123 123),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z2197,(R Z7755 u98 98),Z2197,Z2197⟩,Z4734,Z6301⟩,⟨⟨(R u89 (R u75 Z1400 75) 89),(R Z7145 u105 105),(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,(R u112 Z2434 112),Z5253,Z6476⟩⟩,⟨⟨⟨(R u75 Z545 75),(R Z6789 u68 68),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R Z7524 u82 82) u98 98) u105 105),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,Z2958,Z5720⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z6896 u70 70),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z2004,Z7623,Z2004,Z2004⟩,Z3432,(R (R Z5956 u68 68) u70 70)⟩,⟨⟨Z1187,(R (R (R Z7019 u70 70) u105 105) u122 122),Z1187,Z1187⟩,(R u112 Z2274 112),Z4825,(R Z6338 u122 122)⟩,⟨⟨(R u96 Z1458 96),(R (R Z7408 u82 82) u122 122),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2483 112),Z5335,(R Z6575 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z6656,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1549 96),(R (R Z7446 u98 98) u105 105),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2748,Z5427⟩,⟨⟨(R u9 Z631 9),(R Z6813 u68 68),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1843,(R (R Z7547 u82 82) u105 105),Z1843,Z1843⟩,(R u61 Z3108 61),Z5776⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R (R Z6955 u70 70) u82 82),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R u48 Z2032 48),(R Z7660 u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3617,(R Z6067 u70 70)⟩,⟨⟨(R u96 Z1232 96),(R (R Z7092 u82 82) u122 122),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R (R Z2347 u105 105) u125 125),Z5011,Z6415⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z6722 u68 68) u70 70),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1603 96),(R Z7468 u105 105),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z2786 u114 114),Z5547⟩,⟨⟨(R u74 Z704 74),(R (R Z6842 u68 68) u98 98),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z7575 u122 122),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,(R Z3208 u125 125),Z5831⟩,⟨⟨Z1101,(R (R Z6975 u70 70) u105 105),Z1101,Z1101⟩,⟨(R u9 Z2087 9),(R (R Z7734 u98 98) u105 105),(R u9 Z2087 9),(R u9 Z2087 9)⟩,Z3828,(R Z6131 u98 98)⟩,⟨⟨(R (R Z1330 u10 10) u25 25),Z7113,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,(R u48 Z2405 48),Z5183,(R Z6455 u98 98)⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),(R Z6743 u68 68),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1649 96),(R (R Z7498 u82 82) u122 122),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2838 u115 115),Z5648⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6865 u68 68) u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1976 u70 70) u98 98),Z7606,(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,(R u112 (R u96 Z3309 96) 112),Z5865⟩,⟨⟨Z1161,(R Z7004 u70 70),Z1161,Z1161⟩,⟨(R u75 Z2224 75),Z7770,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z4754,Z6314⟩,⟨⟨(R u32 Z1420 32),(R Z7154 u105 105),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2457 48),Z5272,(R Z6484 u122 122)⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R (R Z6794 u68 68) u82 82),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R Z7528 u82 82) u98 98) u122 122),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5740⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z6933 u70 70),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z2014,(R (R Z7630 u122 122) u123 123),Z2014,Z2014⟩,Z3452,(R Z5981 u68 68)⟩,⟨⟨Z1191,(R (R Z7031 u70 70) u122 122),Z1191,Z1191⟩,(R u112 Z2287 112),Z4858,(R Z6353 u82 82)⟩,⟨⟨(R u61 Z1482 61),Z7414,(R u61 Z1482 61),(R u61 Z1482 61)⟩,Z2628,Z5339,Z6588⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,(R Z6604 u105 105),Z159,Z159⟩,⟨(R u89 Z1503 89),(R Z7420 u122 122),(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z5381⟩,⟨⟨(R Z590 u11 11),(R (R Z6800 u68 68) u82 82),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7534 u82 82),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z3009,Z5745⟩,⟨⟨Z989,(R Z6941 u70 70),Z989,Z989⟩,⟨Z2019,(R Z7647 u98 98),Z2019,Z2019⟩,Z3462,(R Z6008 u68 68)⟩,⟨⟨Z1197,(R Z7072 u98 98),Z1197,Z1197⟩,(R u61 Z2311 61),Z4900,(R (R Z6376 u82 82) u105 105)⟩⟩,⟨⟨⟨Z308,(R Z6680 u122 122),Z308,Z308⟩,⟨(R u32 Z1573 32),(R (R Z7451 u98 98) u123 123),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R (R Z2756 u50 50) u53 53) u182 182),Z5499⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z6820 u68 68),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R Z1869 u68 68),(R Z7557 u82 82),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189),Z5788⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R Z6962 u70 70),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u48 Z2045 48),(R Z7667 u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3675,(R Z6084 u70 70)⟩,⟨⟨(R u96 Z1244 96),(R Z7100 u105 105),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2360 48),Z5057,(R Z6423 u105 105)⟩⟩,⟨⟨⟨Z354,(R (R Z6727 u68 68) u70 70),Z354,Z354⟩,⟨(R u96 Z1608 96),Z7475,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2807,Z5570⟩,⟨⟨Z748,(R Z6850 u68 68),Z748,Z748⟩,⟨Z1931,(R Z7592 u98 98),Z1931,Z1931⟩,Z3236,Z5853⟩,⟨⟨Z1114,(R (R Z6980 u70 70) u123 123),Z1114,Z1114⟩,⟨Z2144,(R Z7742 u98 98),Z2144,Z2144⟩,Z3860,Z6148⟩,⟨⟨Z1378,(R (R Z7130 u98 98) u105 105),Z1378,Z1378⟩,(R u48 Z2411 48),Z5189,Z6461⟩⟩,⟨⟨⟨(R u74 (R u66 Z500 66) 74),(R Z6781 u68 68),(R u74 (R u66 Z500 66) 74),(R u74 (R u66 Z500 66) 74)⟩,⟨(R u96 Z1654 96),(R (R Z7505 u82 82) u105 105),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2864,Z5671⟩,⟨⟨Z894,(R (R Z6887 u70 70) u82 82),Z894,Z894⟩,⟨Z1989,(R Z7612 u105 105),Z1989,Z1989⟩,Z3339,Z5870⟩,⟨⟨Z1175,(R Z7011 u70 70),Z1175,Z1175⟩,⟨(R u48 Z2253 48),(R (R Z7780 u105 105) u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z4783,Z6320⟩,⟨⟨(R u96 Z1440 96),(R (R Z7401 u82 82) u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2476 112),Z5304,(R (R Z6544 u98 98) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),(R Z6620 u122 122),(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R u32 Z1520 32),(R Z7427 u105 105),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2673,Z5408⟩,⟨⟨(R u9 Z619 9),(R (R (R Z6804 u68 68) u82 82) u123 123),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1820,(R (R Z7539 u82 82) u105 105),Z1820,Z1820⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5749⟩,⟨⟨Z993,(R (R Z6947 u70 70) u82 82),Z993,Z993⟩,⟨Z2023,Z7652,Z2023,Z2023⟩,Z3564,(R Z6042 u70 70)⟩,⟨⟨(R u32 Z1203 32),(R (R Z7085 u82 82) u98 98),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2330,Z4916,(R (R Z6396 u82 82) u123 123)⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),(R (R Z6704 u122 122) u123 123),(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1578 32),(R Z7459 u123 123),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2775,Z5514⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6824 u68 68),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z7564 u82 82) u122 122) u123 123),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,(R u61 Z3164 61),Z5814⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z6966 u70 70),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u112 Z2064 112),(R (R Z7671 u105 105) u123 123),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3759,Z6110⟩,⟨⟨(R u121 (R u89 Z1287 89) 121),(R Z7104 u122 122),(R u121 (R u89 Z1287 89) 121),(R u121 (R u89 Z1287 89) 121)⟩,(R u112 Z2376 112),Z5072,Z6433⟩⟩,⟨⟨⟨Z360,(R (R Z6734 u68 68) u82 82),Z360,Z360⟩,⟨(R u32 Z1636 32),(R Z7489 u82 82),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5580⟩,⟨⟨Z765,(R (R Z6854 u68 68) u123 123),Z765,Z765⟩,⟨Z1943,Z7597,Z1943,Z1943⟩,Z3264,Z5857⟩,⟨⟨(R (R Z1142 u70 70) u82 82),(R (R Z6995 u70 70) u98 98),(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨(R (R (R Z2183 u98 98) u105 105) u122 122),(R (R Z7749 u98 98) u105 105),(R (R (R Z2183 u98 98) u105 105) u122 122),(R (R (R Z2183 u98 98) u105 105) u122 122)⟩,Z3881,(R Z6294 u82 82)⟩,⟨⟨(R u89 (R u75 Z1389 75) 89),(R (R Z7135 u98 98) u123 123),(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,(R u112 Z2431 112),Z5211,(R Z6466 u105 105)⟩⟩,⟨⟨⟨(R u74 Z504 74),(R (R Z6786 u68 68) u105 105),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1658 96),(R (R Z7510 u82 82) u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2878,Z5704⟩,⟨⟨Z936,(R Z6892 u70 70),Z936,Z936⟩,⟨Z1997,(R (R Z7616 u105 105) u123 123),Z1997,Z1997⟩,Z3401,Z5895⟩,⟨⟨Z1181,(R (R Z7016 u70 70) u105 105),Z1181,Z1181⟩,⟨(R u48 Z2261 48),(R (R Z7821 u105 105) u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z4808,Z6328⟩,⟨⟨(R u96 Z1450 96),(R Z7405 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2480 112),Z5309,(R (R Z6560 u98 98) u122 122)⟩⟩⟩,⟨⟨⟨⟨Z262,(R Z6640 u105 105),Z262,Z262⟩,⟨(R u32 Z1533 32),(R Z7432 u123 123),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R Z2678 u114 114) u115 115),Z5415⟩,⟨⟨(R u9 Z625 9),(R Z6810 u68 68),(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1831,(R (R Z7543 u82 82) u122 122),Z1831,Z1831⟩,Z3075,Z5757⟩,⟨⟨Z1005,(R (R (R Z6952 u70 70) u82 82) u105 105),Z1005,Z1005⟩,⟨Z2027,Z7656,Z2027,Z2027⟩,Z3614,(R (R Z6062 u70 70) u98 98)⟩,⟨⟨(R u32 Z1218 32),(R Z7089 u82 82),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R (R Z2344 u105 105) u125 125),Z4984,(R Z6411 u98 98)⟩⟩,⟨⟨⟨Z336,(R (R Z6718 u68 68) u70 70),Z336,Z336⟩,⟨(R u96 Z1599 96),Z7464,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R Z2782 u114 114) u117 117),Z5537⟩,⟨⟨Z695,(R (R Z6839 u68 68) u98 98),Z695,Z695⟩,⟨Z1899,(R Z7571 u105 105),Z1899,Z1899⟩,Z3184,Z5827⟩,⟨⟨Z1095,(R (R Z6972 u70 70) u98 98),Z1095,Z1095⟩,⟨(R u112 Z2073 112),(R Z7679 u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3764,Z6121⟩,⟨⟨Z1322,Z7110,Z1322,Z1322⟩,(R u48 Z2402 48),Z5147,(R Z6442 u123 123)⟩⟩,⟨⟨⟨(R Z403 u70 70),(R Z6740 u68 68),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1645 96),(R (R Z7494 u82 82) u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z2834 u115 115) u117 117),Z5586⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6861 u68 68) u123 123),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1971 u98 98),(R Z7602 u122 122),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u48 (R u32 Z3284 32) 48),Z5862⟩,⟨⟨Z1148,(R Z7001 u70 70),Z1148,Z1148⟩,⟨Z2201,(R (R Z7757 u98 98) u123 123),Z2201,Z2201⟩,Z4746,Z6302⟩,⟨⟨(R u75 Z1403 75),Z7148,(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u112 Z2435 112),Z5263,Z6477⟩⟩,⟨⟨⟨(R u75 Z548 75),(R (R Z6790 u68 68) u122 122),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R Z7525 u82 82) u98 98),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,Z2959,Z5723⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R Z6897 u70 70),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z2009,(R Z7624 u122 122),Z2009,Z2009⟩,Z3433,(R Z5958 u68 68)⟩,⟨⟨Z1188,(R (R (R Z7020 u70 70) u105 105) u123 123),Z1188,Z1188⟩,(R u112 Z2279 112),Z4848,(R Z6342 u123 123)⟩,⟨⟨Z1466,(R (R Z7409 u82 82) u123 123),Z1466,Z1466⟩,(R u112 Z2484 112),Z5336,(R Z6576 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z6660,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1556 96),(R Z7447 u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2749,Z5429⟩,⟨⟨Z634,(R Z6814 u68 68),Z634,Z634⟩,⟨Z1850,(R (R Z7548 u82 82) u105 105),Z1850,Z1850⟩,(R u61 Z3109 61),Z5779⟩,⟨⟨(R Z1037 u82 82),(R (R (R Z6956 u70 70) u82 82) u122 122),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u48 Z2035 48),Z7661,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3618,(R Z6072 u70 70)⟩,⟨⟨(R u96 Z1235 96),(R (R Z7093 u82 82) u123 123),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2349 48),Z5049,Z6416⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z6723 u68 68) u70 70),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1604 96),(R Z7469 u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2787,Z5548⟩,⟨⟨(R Z721 u70 70),(R (R Z6843 u68 68) u98 98),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1924,(R Z7588 u98 98),Z1924,Z1924⟩,Z3211,Z5837⟩,⟨⟨Z1102,(R Z6976 u70 70),Z1102,Z1102⟩,⟨(R u9 Z2090 9),(R Z7735 u98 98),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3829,(R Z6132 u98 98)⟩,⟨⟨(R u89 (R u74 Z1336 74) 89),(R Z7115 u122 122),(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,(R u48 Z2406 48),Z5184,(R Z6456 u98 98)⟩⟩,⟨⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),(R Z6744 u68 68),(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25)⟩,⟨(R u96 Z1650 96),(R (R Z7499 u82 82) u123 123),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z2839 u115 115) u117 117),Z5649⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z6866 u68 68) u105 105) u122 122),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1977,Z7607,Z1977,Z1977⟩,(R u112 (R u96 Z3310 96) 112),Z5866⟩,⟨⟨Z1162,(R Z7005 u70 70),Z1162,Z1162⟩,⟨(R u75 Z2233 75),Z7771,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z4768,Z6316⟩,⟨⟨(R u32 Z1424 32),(R (R Z7156 u105 105) u123 123),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2471 48),Z5280,(R Z6485 u123 123)⟩⟩,⟨⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R (R (R Z6796 u68 68) u82 82) u98 98),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R Z7529 u82 82) u98 98) u123 123),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5741⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z6936 u70 70) u98 98),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z2015,(R Z7643 u98 98),Z2015,Z2015⟩,Z3454,(R (R Z5992 u68 68) u98 98)⟩,⟨⟨Z1192,(R (R (R Z7034 u70 70) u122 122) u123 123),Z1192,Z1192⟩,Z2295,Z4875,(R (R Z6364 u82 82) u98 98)⟩,⟨⟨(R u61 Z1486 61),Z7415,(R u61 Z1486 61),(R u61 Z1486 61)⟩,Z2645,Z5353,(R Z6592 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z6608,Z160,Z160⟩,⟨(R u89 Z1504 89),(R Z7421 u123 123),(R u89 Z1504 89),(R u89 Z1504 89)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z5389⟩,⟨⟨(R u75 (R u74 Z594 74) 75),(R (R Z6801 u68 68) u82 82),(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7535 u82 82),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z3018,Z5746⟩,⟨⟨Z990,(R Z6942 u70 70),Z990,Z990⟩,⟨Z2020,(R Z7648 u98 98),Z2020,Z2020⟩,Z3465,(R Z6012 u68 68)⟩,⟨⟨Z1198,(R Z7075 u105 105),Z1198,Z1198⟩,(R u61 Z2312 61),Z4903,(R Z6380 u82 82)⟩⟩,⟨⟨⟨Z309,(R Z6684 u123 123),Z309,Z309⟩,⟨(R u32 Z1574 32),Z7453,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z5504⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6821 u68 68),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R Z7558 u82 82) u122 122),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189),Z5809⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R Z6963 u70 70),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u48 Z2050 48),(R Z7668 u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3684,(R Z6088 u70 70)⟩,⟨⟨(R u96 Z1245 96),Z7101,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2363 48),Z5058,(R Z6424 u105 105)⟩⟩,⟨⟨⟨Z356,(R (R (R Z6728 u68 68) u70 70) u122 122),Z356,Z356⟩,⟨(R u32 Z1627 32),(R Z7480 u122 122),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z5571⟩,⟨⟨(R Z749 u11 11),(R Z6851 u68 68),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1933,(R Z7593 u98 98),Z1933,Z1933⟩,(R (R Z3258 u123 123) u125 125),Z5854⟩,⟨⟨Z1119,(R (R Z6992 u70 70) u98 98),Z1119,Z1119⟩,⟨Z2150,(R Z7743 u98 98),Z2150,Z2150⟩,Z3861,Z6152⟩,⟨⟨(R (R Z1381 u11 11) u25 25),(R Z7131 u98 98),(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,(R u112 Z2428 112),Z5192,Z6463⟩⟩,⟨⟨⟨(R u74 Z501 74),(R (R Z6783 u68 68) u98 98),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1655 96),(R Z7506 u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2865,Z5679⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z6888 u70 70),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1990,(R Z7613 u105 105),Z1990,Z1990⟩,Z3341,Z5871⟩,⟨⟨Z1177,(R Z7012 u70 70),Z1177,Z1177⟩,⟨(R u48 Z2254 48),(R Z7799 u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z4799,(R Z6322 u105 105)⟩,⟨⟨(R u96 Z1444 96),(R Z7402 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2477 112),Z5305,(R Z6548 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),(R Z6624 u123 123),(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R u32 Z1522 32),Z7429,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R (R Z2675 u114 114) u115 115),Z5411⟩,⟨⟨Z621,(R Z6806 u68 68),Z621,Z621⟩,⟨Z1821,(R Z7540 u82 82),Z1821,Z1821⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5750⟩,⟨⟨Z995,(R (R (R Z6949 u70 70) u82 82) u98 98),Z995,Z995⟩,⟨Z2024,(R Z7653 u105 105),Z2024,Z2024⟩,Z3566,(R (R Z6045 u70 70) u82 82)⟩,⟨⟨(R u32 Z1206 32),(R Z7086 u82 82),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2336,Z4920,Z6401⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),(R (R Z6713 u68 68) u70 70),(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1580 32),(R Z7461 u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2776,Z5520⟩,⟨⟨Z671,(R Z6825 u68 68),Z671,Z671⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7568 u98 98),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R u61 Z3165 61),Z5816⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R Z6967 u70 70),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R u112 Z2065 112),Z7674,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3760,(R Z6113 u82 82)⟩,⟨⟨(R u121 (R u89 Z1293 89) 121),(R Z7105 u123 123),(R u121 (R u89 Z1293 89) 121),(R u121 (R u89 Z1293 89) 121)⟩,(R u112 Z2377 112),Z5137,Z6434⟩⟩,⟨⟨⟨Z377,(R Z6735 u68 68),Z377,Z377⟩,⟨(R u32 Z1642 32),(R (R Z7491 u82 82) u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2821,Z5581⟩,⟨⟨(R u75 Z768 75),(R (R Z6856 u68 68) u105 105),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1950,(R Z7598 u105 105),Z1950,Z1950⟩,(R u48 (R u32 Z3274 32) 48),Z5859⟩,⟨⟨(R Z1143 u82 82),(R (R Z6996 u70 70) u98 98),(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨Z2189,(R (R Z7750 u98 98) u105 105),Z2189,Z2189⟩,Z3885,Z6298⟩,⟨⟨(R u75 Z1394 75),Z7137,(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u112 Z2432 112),Z5217,(R Z6468 u105 105)⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),(R Z6787 u68 68),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1723,(R (R Z7522 u82 82) u98 98),Z1723,Z1723⟩,Z2891,Z5706⟩,⟨⟨Z941,(R Z6893 u70 70),Z941,Z941⟩,⟨Z2001,Z7619,Z2001,Z2001⟩,Z3403,(R Z5914 u98 98)⟩,⟨⟨Z1185,(R (R Z7017 u70 70) u105 105),Z1185,Z1185⟩,⟨(R u112 Z2269 112),(R Z7823 u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z4811,Z6330⟩,⟨⟨(R u96 Z1451 96),(R Z7406 u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2481 112),Z5312,(R (R Z6564 u98 98) u123 123)⟩⟩⟩,⟨⟨⟨⟨Z263,(R (R Z6644 u105 105) u122 122),Z263,Z263⟩,⟨(R u32 Z1535 32),(R Z7444 u98 98),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R Z2680 u114 114),Z5416⟩,⟨⟨Z628,(R (R Z6811 u68 68) u105 105),Z628,Z628⟩,⟨Z1833,(R (R Z7544 u82 82) u123 123),Z1833,Z1833⟩,Z3078,Z5759⟩,⟨⟨Z1022,(R (R Z6953 u70 70) u82 82),Z1022,Z1022⟩,⟨Z2028,(R Z7657 u122 122),Z2028,Z2028⟩,Z3615,(R (R Z6064 u70 70) u98 98)⟩,⟨⟨(R u32 Z1221 32),(R Z7090 u82 82),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R Z2345 u125 125),Z5001,(R Z6412 u98 98)⟩⟩,⟨⟨⟨Z346,(R (R Z6719 u68 68) u70 70),Z346,Z346⟩,⟨(R u96 Z1600 96),(R Z7465 u122 122),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R Z2783 u114 114) u117 117),Z5540⟩,⟨⟨(R Z697 u10 10),(R (R Z6840 u68 68) u98 98),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z7572,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z3204,Z5828⟩,⟨⟨Z1096,(R Z6973 u70 70),Z1096,Z1096⟩,⟨(R u112 Z2074 112),(R Z7682 u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3826,(R Z6129 u98 98)⟩,⟨⟨Z1325,(R Z7111 u105 105),Z1325,Z1325⟩,(R u48 Z2403 48),Z5160,(R Z6444 u123 123)⟩⟩,⟨⟨⟨(R Z404 u68 68),(R (R Z6741 u68 68) u105 105),(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1646 96),(R Z7495 u82 82),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z2835 u115 115) u117 117),Z5597⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6863 u68 68) u105 105),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1972 u70 70) u98 98),(R Z7603 u123 123),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,(R u112 (R u96 Z3300 96) 112),Z5863⟩,⟨⟨Z1151,(R (R Z7002 u70 70) u105 105),Z1151,Z1151⟩,⟨Z2203,(R (R Z7764 u98 98) u123 123),Z2203,Z2203⟩,Z4751,(R Z6310 u98 98)⟩,⟨⟨(R u32 Z1414 32),(R Z7149 u122 122),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2437 112),Z5266,Z6478⟩⟩,⟨⟨⟨(R u75 Z557 75),(R (R Z6791 u68 68) u123 123),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1765,(R (R Z7526 u82 82) u98 98),Z1765,Z1765⟩,Z2962,Z5726⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R Z6898 u70 70) u122 122),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z2010,(R Z7625 u123 123),Z2010,Z2010⟩,Z3434,(R Z5970 u68 68)⟩,⟨⟨Z1189,(R (R Z7028 u70 70) u122 122),Z1189,Z1189⟩,(R u112 Z2285 112),Z4854,(R Z6344 u123 123)⟩,⟨⟨(R u61 Z1475 61),Z7411,(R u61 Z1475 61),(R u61 Z1475 61)⟩,(R u112 Z2485 112),Z5337,Z6580⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),(R Z6664 u122 122),(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1558 96),(R Z7448 u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2750,Z5464⟩,⟨⟨(R u9 Z637 9),(R (R Z6815 u68 68) u122 122),(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1852,(R (R (R Z7549 u82 82) u105 105) u122 122),Z1852,Z1852⟩,(R u61 Z3115 61),Z5784⟩,⟨⟨(R (R Z1041 u68 68) u82 82),(R (R (R Z6957 u70 70) u82 82) u123 123),(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R u48 Z2039 48),Z7662,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3619,(R (R Z6074 u70 70) u105 105)⟩,⟨⟨(R u96 Z1236 96),(R Z7097 u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2350 48),Z5050,Z6420⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R (R Z6724 u68 68) u70 70) u105 105),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1605 96),(R Z7470 u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2795,Z5561⟩,⟨⟨Z724,(R (R Z6844 u68 68) u98 98),Z724,Z724⟩,⟨Z1925,(R Z7589 u98 98),Z1925,Z1925⟩,(R u61 Z3222 61),Z5848⟩,⟨⟨Z1105,(R Z6977 u70 70),Z1105,Z1105⟩,⟨(R u9 Z2096 9),(R Z7736 u98 98),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3830,Z6140⟩,⟨⟨(R u89 (R u74 Z1339 74) 89),(R Z7116 u123 123),(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,(R u48 Z2407 48),Z5185,Z6457⟩⟩,⟨⟨⟨(R u74 (R u66 Z496 66) 74),(R (R Z6745 u68 68) u122 122),(R u74 (R u66 Z496 66) 74),(R u74 (R u66 Z496 66) 74)⟩,⟨(R u96 Z1651 96),(R (R Z7502 u82 82) u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2840,Z5652⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z6867 u68 68) u105 105) u123 123),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1978,Z7608,Z1978,Z1978⟩,Z3331,Z5867⟩,⟨⟨Z1164,(R (R Z7006 u70 70) u122 122),Z1164,Z1164⟩,⟨(R (R Z2236 u105 105) u123 123),Z7772,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z4769,Z6317⟩,⟨⟨(R u32 Z1426 32),(R (R Z7170 u122 122) u123 123),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2472 112),Z5287,(R Z6486 u123 123)⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R (R Z6797 u68 68) u82 82),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z7531 u82 82),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5742⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6937 u70 70),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2016,(R Z7644 u98 98),Z2016,Z2016⟩,Z3455,(R Z6000 u68 68)⟩,⟨⟨Z1193,(R Z7068 u82 82),Z1193,Z1193⟩,(R u61 Z2301 61),Z4888,(R Z6368 u82 82)⟩,⟨⟨(R u89 Z1497 89),(R Z7416 u105 105),(R u89 Z1497 89),(R u89 Z1497 89)⟩,Z2646,Z5359,(R Z6596 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z6612,Z161,Z161⟩,⟨(R u89 Z1509 89),(R Z7424 u98 98),(R u89 Z1509 89),(R u89 Z1509 89)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z5404⟩,⟨⟨(R u75 (R u74 Z595 74) 75),(R (R Z6802 u68 68) u82 82),(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨Z1818,(R (R Z7536 u82 82) u122 122),Z1818,Z1818⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5747⟩,⟨⟨Z991,(R (R Z6944 u70 70) u123 123),Z991,Z991⟩,⟨Z2021,(R (R Z7649 u98 98) u122 122),Z2021,Z2021⟩,Z3528,(R (R Z6020 u68 68) u122 122)⟩,⟨⟨Z1199,Z7078,Z1199,Z1199⟩,(R u61 Z2314 61),Z4904,(R Z6384 u82 82)⟩⟩,⟨⟨⟨Z310,(R Z6692 u122 122),Z310,Z310⟩,⟨(R u32 Z1575 32),(R Z7454 u105 105),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z5505⟩,⟨⟨(R Z667 u73 73),(R (R Z6822 u68 68) u105 105),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1871,(R (R Z7559 u82 82) u123 123),Z1871,Z1871⟩,Z3158,Z5812⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R Z6964 u70 70) u105 105),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u112 Z2058 112),(R Z7669 u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3708,(R (R Z6092 u70 70) u122 122)⟩,⟨⟨(R u96 Z1247 96),Z7102,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2364 48),Z5062,Z6428⟩⟩,⟨⟨⟨Z357,(R (R (R Z6729 u68 68) u70 70) u123 123),Z357,Z357⟩,⟨(R u32 Z1628 32),(R Z7483 u122 122),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z5574⟩,⟨⟨(R u75 Z761 75),(R Z6852 u68 68),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1934,(R (R Z7594 u98 98) u122 122),Z1934,Z1934⟩,(R (R Z3260 u123 123) u125 125),Z5855⟩,⟨⟨Z1125,(R (R Z6993 u70 70) u98 98),Z1125,Z1125⟩,⟨Z2153,(R Z7744 u98 98),Z2153,Z2153⟩,Z3874,(R Z6160 u122 122)⟩,⟨⟨(R (R Z1383 u11 11) u25 25),(R Z7132 u98 98),(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,(R u112 Z2429 112),Z5203,Z6464⟩⟩,⟨⟨⟨(R u74 (R u66 Z502 66) 74),(R Z6784 u68 68),(R u74 (R u66 Z502 66) 74),(R u74 (R u66 Z502 66) 74)⟩,⟨(R u96 Z1656 96),(R Z7507 u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2866,Z5692⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z6889 u70 70),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1993,(R Z7614 u105 105),Z1993,Z1993⟩,Z3395,Z5872⟩,⟨⟨Z1178,(R (R Z7013 u70 70) u122 122),Z1178,Z1178⟩,⟨(R u48 Z2259 48),(R (R Z7800 u105 105) u122 122),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z4802,(R Z6324 u105 105)⟩,⟨⟨(R u96 Z1445 96),(R Z7403 u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2478 112),Z5306,(R Z6552 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),(R Z6632 u105 105),(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R u32 Z1530 32),Z7430,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R (R Z2676 u114 114) u115 115),Z5413⟩,⟨⟨Z622,(R (R Z6808 u68 68) u98 98),Z622,Z622⟩,⟨Z1822,(R Z7541 u82 82),Z1822,Z1822⟩,Z3052,Z5751⟩,⟨⟨Z999,(R (R Z6950 u70 70) u82 82),Z999,Z999⟩,⟨Z2025,Z7654,Z2025,Z2025⟩,Z3572,(R Z6050 u70 70)⟩,⟨⟨(R u32 Z1209 32),(R Z7087 u82 82),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R (R Z2342 u105 105) u125 125),Z4921,Z6402⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),(R (R Z6716 u68 68) u70 70),(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1581 32),Z7462,(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2780,Z5526⟩,⟨⟨(R Z692 u10 10),(R (R Z6826 u68 68) u122 122),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z7569,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R u61 Z3166 61),Z5823⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R Z6968 u70 70) u122 122),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R u112 Z2067 112),(R Z7675 u122 122),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3761,(R Z6115 u82 82)⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z7108 u98 98),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,(R u112 Z2378 112),Z5143,Z6435⟩⟩,⟨⟨⟨Z378,(R Z6736 u68 68),Z378,Z378⟩,⟨(R u96 Z1643 96),(R Z7492 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2822,Z5582⟩,⟨⟨Z774,(R Z6859 u68 68),Z774,Z774⟩,⟨Z1953,Z7600,Z1953,Z1953⟩,(R u48 (R u32 Z3280 32) 48),Z5860⟩,⟨⟨(R Z1145 u70 70),(R (R Z6997 u70 70) u98 98),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2192,(R (R (R Z7752 u98 98) u105 105) u123 123),Z2192,Z2192⟩,Z4733,Z6300⟩,⟨⟨(R u89 (R u75 Z1398 75) 89),(R Z7138 u105 105),(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,(R u112 Z2433 112),Z5230,Z6472⟩⟩,⟨⟨⟨(R u75 Z544 75),(R Z6788 u68 68),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R Z7523 u82 82) u98 98),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,Z2892,Z5707⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R (R Z6894 u70 70) u105 105),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z2002,(R Z7620 u122 122),Z2002,Z2002⟩,Z3405,Z5922⟩,⟨⟨Z1186,(R (R Z7018 u70 70) u105 105),Z1186,Z1186⟩,⟨(R u112 Z2273 112),(R (R Z7825 u105 105) u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z4815,Z6334⟩,⟨⟨(R u96 Z1456 96),(R Z7407 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2482 112),Z5330,Z6572⟩⟩⟩,⟨⟨⟨⟨Z267,(R (R Z6648 u105 105) u123 123),Z267,Z267⟩,⟨(R u96 Z1547 96),(R Z7445 u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2734,Z5417⟩,⟨⟨(R u9 Z630 9),(R Z6812 u68 68),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1834,(R (R Z7546 u82 82) u105 105),Z1834,Z1834⟩,(R (R Z3101 u122 122) u123 123),Z5775⟩,⟨⟨Z1024,(R (R Z6954 u70 70) u82 82),Z1024,Z1024⟩,⟨Z2029,(R Z7658 u123 123),Z2029,Z2029⟩,Z3616,(R Z6065 u70 70)⟩,⟨⟨(R u96 Z1229 96),(R Z7091 u82 82),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R (R Z2346 u105 105) u125 125),Z5010,Z6413⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R (R Z6721 u68 68) u70 70) u98 98),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1602 96),(R Z7466 u123 123),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R (R Z2785 u114 114) u117 117),Z5541⟩,⟨⟨(R u74 Z703 74),(R (R (R Z6841 u68 68) u98 98) u105 105),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z7573,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R (R Z3207 u122 122) u125 125),Z5829⟩,⟨⟨Z1100,(R Z6974 u70 70),Z1100,Z1100⟩,⟨(R u112 Z2076 112),(R Z7733 u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3827,(R Z6130 u98 98)⟩,⟨⟨(R (R Z1328 u10 10) u25 25),Z7112,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,(R u48 Z2404 48),Z5164,(R Z6453 u98 98)⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),(R Z6742 u68 68),(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u96 Z1647 96),(R Z7497 u82 82),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R Z2836 u115 115) u117 117),Z5624⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6864 u68 68) u105 105),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1974 u70 70),(R Z7605 u105 105),(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R u112 (R u96 Z3306 96) 112),Z5864⟩,⟨⟨Z1160,(R Z7003 u70 70),Z1160,Z1160⟩,⟨Z2206,(R Z7769 u105 105),Z2206,Z2206⟩,Z4752,(R Z6312 u98 98)⟩,⟨⟨(R u32 Z1419 32),(R Z7150 u123 123),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2456 48),Z5267,Z6480⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R (R Z6793 u68 68) u82 82),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1770,(R (R Z7527 u82 82) u98 98),Z1770,Z1770⟩,Z2965,Z5738⟩,⟨⟨Z967,(R (R Z6932 u70 70) u82 82),Z967,Z967⟩,⟨Z2013,(R Z7627 u122 122),Z2013,Z2013⟩,Z3437,(R Z5978 u68 68)⟩,⟨⟨Z1190,(R (R Z7029 u70 70) u123 123),Z1190,Z1190⟩,(R u112 Z2286 112),Z4857,(R Z6350 u82 82)⟩,⟨⟨(R u61 Z1481 61),(R Z7413 u98 98),(R u61 Z1481 61),(R u61 Z1481 61)⟩,(R u112 Z2487 112),Z5338,Z6584⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),(R Z6668 u123 123),(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1559 96),(R Z7449 u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2754,Z5478⟩,⟨⟨Z647,(R (R Z6816 u68 68) u123 123),Z647,Z647⟩,⟨(R Z1865 u98 98),(R (R (R Z7550 u82 82) u105 105) u123 123),(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u61 Z3121 61),Z5785⟩,⟨⟨Z1042,(R Z6959 u70 70),Z1042,Z1042⟩,⟨(R u48 Z2041 48),(R Z7664 u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3620,(R (R Z6075 u70 70) u105 105)⟩,⟨⟨(R u96 Z1238 96),Z7098,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2352 48),Z5053,(R Z6421 u105 105)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z6725 u68 68) u70 70),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1606 96),(R (R Z7471 u105 105) u122 122),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2796,Z5564⟩,⟨⟨(R Z745 u11 11),(R (R (R Z6846 u68 68) u98 98) u123 123),(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1929,(R (R Z7590 u98 98) u105 105),Z1929,Z1929⟩,(R u61 Z3223 61),Z5849⟩,⟨⟨Z1107,(R Z6978 u70 70),Z1107,Z1107⟩,⟨(R (R (R Z2104 u33 33) u57 57) u169 169),(R Z7737 u98 98),(R (R (R Z2104 u33 33) u57 57) u169 169),(R (R (R Z2104 u33 33) u57 57) u169 169)⟩,Z3831,(R Z6142 u105 105)⟩,⟨⟨Z1360,(R Z7128 u98 98),Z1360,Z1360⟩,(R u48 Z2408 48),Z5186,Z6459⟩⟩,⟨⟨⟨(R u74 Z497 74),(R (R Z6779 u68 68) u82 82),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1652 96),(R Z7503 u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2841,Z5668⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6870 u68 68),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1984,(R Z7609 u122 122),Z1984,Z1984⟩,Z3333,Z5868⟩,⟨⟨Z1167,(R (R Z7007 u70 70) u123 123),Z1167,Z1167⟩,⟨(R u48 Z2243 48),(R Z7773 u122 122),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z4770,Z6318⟩,⟨⟨(R u32 Z1430 32),(R Z7398 u82 82),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2474 112),Z5298,(R Z6488 u123 123)⟩⟩,⟨⟨⟨Z565,(R (R Z6798 u68 68) u82 82),Z565,Z565⟩,⟨Z1796,(R (R Z7532 u82 82) u105 105),Z1796,Z1796⟩,Z3005,Z5743⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6938 u70 70),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2017,(R (R Z7645 u98 98) u105 105),Z2017,Z2017⟩,Z3456,(R (R Z6002 u68 68) u105 105)⟩,⟨⟨Z1195,Z7069,Z1195,Z1195⟩,(R u61 Z2305 61),Z4896,(R Z6372 u82 82)⟩,⟨⟨(R u89 Z1498 89),Z7417,(R u89 Z1498 89),(R u89 Z1498 89)⟩,Z2647,Z5360,(R Z6601 u105 105)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17652 ok17652)
