import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s22582 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9372026953419035902006) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 74774173515784) (lf 1433647) (lf 1433647)) (node (lf 16443449557) (lf 9002920928561263624234) (lf 16443449557) (lf 16443449557)) (lf 3227941)) (node (node (lf 7527046286980976582794) (lf 88520081588236) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416622761) (lf 765694407004733462) (lf 12416622761) (lf 12416622761)) (lf 14832853205) (lf 3441009)) (node (node (lf 87421443301523) (lf 10805493798) (lf 87421443301523) (lf 87421443301523)) (node (lf 466993) (lf 765696606967513114) (lf 466993) (lf 466993)) (lf 7584194605) (lf 7600770212876601507868)) (node (node (lf 1319071) (lf 7231799291609604079624) (lf 1319071) (lf 1319071)) (node (lf 114912724082829) (lf 1062942977795899430) (lf 114912724082829) (lf 114912724082829)) (lf 68727731871803) (lf 9371765736944066543656))) (node (node (node (lf 319511) (lf 9372081006510169096264) (lf 319511) (lf 319511)) (node (lf 16174686381) (lf 765688909446594572) (lf 16174686381) (lf 16174686381)) (node (lf 999917878962176150) (lf 7748515314347014651954) (lf 999917878962176150) (lf 999917878962176150)) (lf 3277107)) (node (node (lf 10035389090458612408332) (lf 1062938032812687382) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 138001528610995) (lf 882787997719232534) (lf 138001528610995) (lf 138001528610995)) (lf 14967070927) (lf 3539321)) (node (node (lf 10268893321) (lf 1157536166854606898) (lf 10268893321) (lf 10268893321)) (node (lf 2105505) (lf 909811794506760218) (lf 2105505) (lf 2105505)) (lf 7584210991) (lf 8043600157037493141532)) (node (node (lf 3691372583) (lf 9002704737087451774984) (lf 3691372583) (lf 3691372583)) (node (lf 1712335) (lf 1062957271447273510) (lf 1712335) (lf 1712335)) (lf 9445872513900345000124) (lf 9371864818334892130348))) (node (node (node (lf 900812294115631236) (lf 9372062998708729348180) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 134702591025331) (lf 693636812966674454) (lf 134702591025331) (lf 134702591025331)) (node (lf 1794139) (lf 9224281871739832057924) (lf 1794139) (lf 1794139)) (lf 3260741)) (node (node (lf 14161240211) (lf 88521021702170) (lf 14161240211) (lf 14161240211)) (node (lf 4094074909) (lf 1098960780235964438) (lf 4094074909) (lf 4094074909)) (lf 1827025) (lf 6862891436130552741904)) (node (node (lf 120409073901723) (lf 1157554860163170378) (lf 120409073901723) (lf 120409073901723)) (node (lf 14430101705) (lf 1062939679260983332) (lf 14430101705) (lf 14430101705)) (lf 1153054011597390000) (lf 9372026939125384740892)) (node (node (lf 1400875) (lf 1098953083654029320) (lf 1400875) (lf 1400875)) (node (lf 16174948557) (lf 115456640434214) (lf 16174948557) (lf 16174948557)) (lf 2105593) (lf 9372062977818008420398))) (node (node (node (lf 42334217707533) (lf 141303082745889) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407757334) (lf 9224110709665224228886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855771) (lf 1062964968028962898) (lf 138003407855771) (lf 138003407855771)) (lf 3424597)) (node (node (lf 14295670941) (lf 141298653020198) (lf 14295670941) (lf 14295670941)) (node (lf 4228243487) (lf 738675008666370074) (lf 4228243487) (lf 4228243487)) (lf 1621361844068098120) (lf 7526974227183351070744)) (node (node (lf 1302559) (lf 141303082762348) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 7748515306650433257508) (lf 1663051) (lf 1663051)) (lf 69827109511223) (lf 9297996769550045495326)) (node (node (lf 90673421238059478307602444) (lf 801715507845021704) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 64327403610195) (lf 7453286339975785627690) (lf 64327403610195) (lf 64327403610195)) (lf 3490065) (lf 9371846809433940754486)))) (node (node (node (node (lf 9463472261) (lf 9371864826031473524794) (lf 9463472261) (lf 9463472261)) (node (lf 104465417232554) (lf 1125974681821495304) (lf 104465417232554) (lf 104465417232554)) (node (lf 16443416773) (lf 8707809052178392956970) (lf 16443416773) (lf 16443416773)) (lf 3162407)) (node (node (lf 13892968593) (lf 1157540562351046668) (lf 13892968593) (lf 13892968593)) (node (lf 16711622825) (lf 765694407944257558) (lf 16711622825) (lf 16711622825)) (lf 14832804045) (lf 3178869)) (node (node (lf 118208171548823) (lf 1157522972178006058) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564849) (lf 7748434236359582302234) (lf 1564849) (lf 1564849)) (lf 68726792233005) (lf 9150296715071022415900)) (node (node (lf 1351717) (lf 8707538817509052563464) (lf 1351717) (lf 1351717)) (node (lf 130306960629963) (lf 1125993373518610470) (lf 130306960629963) (lf 130306960629963)) (lf 139654890217658) (lf 9371846801737359360040))) (node (node (node (lf 40133852274697) (lf 9371927886321861476428) (lf 40133852274697) (lf 40133852274697)) (node (lf 168228903354419) (lf 765688910386118668) (lf 168228903354419) (lf 168228903354419)) (node (lf 8120901705) (lf 909824988243640370) (lf 8120901705) (lf 8120901705)) (lf 3424565)) (node (node (lf 11879456909) (lf 1157559254720086038) (lf 11879456909) (lf 11879456909)) (node (lf 102816351084699) (lf 909809595080851478) (lf 102816351084699) (lf 102816351084699)) (lf 17114587351) (lf 3416479)) (node (node (lf 14563877001) (lf 141299190448178) (lf 14563877001) (lf 14563877001)) (node (lf 1459212463857270853) (lf 945840591123136538) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 8523735119) (lf 8043618171436002656284)) (node (node (lf 57727112241189) (lf 7231862342004387381256) (lf 57727112241189) (lf 57727112241189)) (node (lf 1827023) (lf 1126007667169984550) (lf 1827023) (lf 1827023)) (lf 69827243729007) (lf 9372026947921477763116))) (node (node (node (lf 10403029131) (lf 9372081014206750490710) (lf 10403029131) (lf 10403029131)) (node (lf 134702322573477) (lf 9224065673668950442006) (lf 134702322573477) (lf 134702322573477)) (node (lf 50033349713947) (lf 9224434994127162933316) (lf 50033349713947) (lf 50033349713947)) (lf 3424585)) (node (node (lf 14295441555) (lf 1125988427864424474) (lf 14295441555) (lf 14295441555)) (node (lf 8389107741) (lf 1062931983351250966) (lf 8389107741) (lf 8389107741)) (lf 2105565) (lf 6862900443329807499280)) (node (node (lf 8043618172539944263818) (lf 1157562556744679498) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14362984648) (lf 1125990074983694372) (lf 14362984648) (lf 14362984648)) (lf 66528305913909) (lf 6862963501421172195358)) (node (node (lf 102816082665643) (lf 7231889363602151653384) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 134148204068902) (lf 1728595) (lf 1728595)) (lf 3252619) (lf 9371864822732938641460))) (node (node (node (lf 112710479093899) (lf 725162012505718792) (lf 112710479093899) (lf 112710479093899)) (node (lf 855785096552530070) (lf 909809593067290646) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 9224371956933029675162) (lf 115456640663634) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3375457)) (node (node (lf 954862087519273106) (lf 111061479538726) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12819325103) (lf 1062934181702844442) (lf 12819325103) (lf 12819325103)) (lf 909421) (lf 8855193843688383250456)) (node (node (lf 52231030431767) (lf 141303619682414) (lf 52231030431767) (lf 52231030431767)) (node (lf 119860593524939) (lf 909817292601770020) (lf 119860593524939) (lf 119860593524939)) (lf 1684412239320891446) (lf 8855419026968287068190)) (node (node (lf 95119232770189) (lf 8707745983091911983112) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308438262711230546) (lf 7453367404769078444074) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3473689) (lf 8043708257722201391158)))) (node (node (node (node (lf 1155205) (lf 9298140900131284402234) (lf 1155205) (lf 1155205)) (node (lf 7583703081) (lf 675616917301673996) (lf 7583703081) (lf 7583703081)) (node (lf 65427317907479) (lf 9224317886243199926314) (lf 65427317907479) (lf 65427317907479)) (lf 3457321)) (node (node (lf 113260302041226) (lf 1157515274254319638) (lf 113260302041226) (lf 113260302041226)) (node (lf 67623924949035) (lf 7748434234160559046678) (lf 67623924949035) (lf 67623924949035)) (lf 14832738461) (lf 3211639)) (node (node (lf 819742003801809042) (lf 141298653528106) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1548465) (lf 882790196339834906) (lf 1548465) (lf 1548465)) (lf 139104127393965) (lf 9371702679952213475356)) (node (node (lf 160532187676709) (lf 9224047651573859532808) (lf 160532187676709) (lf 160532187676709)) (node (lf 8707854109071898132676) (lf 1062947375842476070) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2072701) (lf 9371927866530652176424))) (node (node (node (lf 110510650499205) (lf 9371927887421373104206) (lf 110510650499205) (lf 110510650499205)) (node (lf 837769598330101906) (lf 945832894944395276) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16711885015) (lf 9224317890641246437426) (lf 16711885015) (lf 16711885015)) (lf 3408193)) (node (node (lf 1237139) (lf 765700457674129434) (lf 1237139) (lf 1237139)) (node (lf 7010609527555859234970) (lf 909809596020375574) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 17114587295) (lf 3539325)) (node (node (lf 32437673631771) (lf 1157540566109143108) (lf 32437673631771) (lf 32437673631771)) (node (lf 117111747322053) (lf 1062934181837635610) (lf 117111747322053) (lf 117111747322053)) (lf 1974385) (lf 9371783744745506291740)) (node (node (lf 97318121808009) (lf 738665113061720072) (lf 97318121808009) (lf 97318121808009)) (node (lf 7583965257) (lf 111058056986662) (lf 7583965257) (lf 7583965257)) (lf 140754602934462) (lf 8043618181331607306286))) (node (node (node (lf 1400971) (lf 9372063002007264231514) (lf 1400971) (lf 1400971)) (node (lf 12685058213) (lf 7231862349700968775702) (lf 12685058213) (lf 12685058213)) (node (lf 121510733439179) (lf 9224317903835385970762) (lf 121510733439179) (lf 121510733439179)) (lf 3391821)) (node (node (lf 10537345157) (lf 909817295487451172) (lf 10537345157) (lf 10537345157)) (node (lf 12685058221) (lf 1125982378402889750) (lf 12685058221) (lf 12685058221)) (lf 1777825) (lf 8043618164838932889616)) (node (node (lf 33537051025421) (lf 141301337997394) (lf 33537051025421) (lf 33537051025421)) (node (lf 99135754527527676485861384) (lf 765702103586127908) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136905641074869) (lf 6862972508620426952734)) (node (node (lf 102266125508746) (lf 8707628889501600137224) (lf 102266125508746) (lf 102266125508746)) (node (lf 185823505596499) (lf 129750291808294) (lf 185823505596499) (lf 185823505596499)) (lf 3449251) (lf 9372062981116543303732))) (node (node (node (lf 95118293082253) (lf 909815644542287880) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639543) (lf 82470754369558) (lf 8120639543) (lf 8120639543)) (lf 6241869909) (lf 3490145)) (node (node (lf 1237015) (lf 10805379110) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 6567806586843004485658) (lf 12819292319) (lf 12819292319)) (lf 1007727) (lf 9371864807339775852568)) (node (node (lf 14966579355) (lf 141303619698804) (lf 14966579355) (lf 14966579355)) (node (lf 1679437) (lf 90167336304676) (lf 1679437) (lf 1679437)) (lf 113643749955258445950812216) (lf 9372026940224896368670)) (node (node (lf 130304007577741) (lf 8707773004689676255240) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564368595) (lf 882798992835510314) (lf 14564368595) (lf 14564368595)) (lf 3293467) (lf 9371900852629469298742)))) (node (node (node (node (lf 1613957) (lf 9371864833728054919240) (lf 1613957) (lf 1613957)) (node (lf 11879702673) (lf 1098955282677284876) (lf 11879702673) (lf 11879702673)) (node (lf 14967038163) (lf 1098971775352291370) (lf 14967038163) (lf 14967038163)) (lf 3457325)) (node (node (lf 1187857) (lf 801729254424723478) (lf 1187857) (lf 1187857)) (node (lf 103916399583387) (lf 9002812831175090257942) (lf 103916399583387) (lf 103916399583387)) (lf 8523604055) (lf 3424633)) (node (node (lf 963870386419851410) (lf 141298653642794) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1515681) (lf 882790197279359002) (lf 1515681) (lf 1515681)) (lf 138554371571884) (lf 9371720694350722990108)) (node (node (lf 98967590600869) (lf 7453178234893030866952) (lf 98967590600869) (lf 98967590600869)) (node (lf 1695823) (lf 1125997771565187110) (lf 1695823) (lf 1695823)) (lf 114852675792889672121417788) (lf 9371765739143089799212))) (node (node (node (lf 110512261177481) (lf 9372062995410194464846) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482805) (lf 6567734527049943171094) (lf 1482805) (lf 1482805)) (node (lf 14564368537) (lf 1125997771565678642) (lf 14564368537) (lf 14564368537)) (lf 3522881)) (node (node (lf 10403111059) (lf 1157536165243994138) (lf 10403111059) (lf 10403111059)) (node (lf 4094124077) (lf 945838392502534166) (lf 4094124077) (lf 4094124077)) (lf 663585) (lf 5756068777307456864272)) (node (node (lf 1270064576834289691) (lf 1157559257807093828) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 116561924391109) (lf 882795691481808932) (lf 116561924391109) (lf 116561924391109)) (lf 111225898279994892218925104) (lf 8855419025868775440412)) (node (node (lf 96768365985928) (lf 945830694041731080) (lf 96768365985928) (lf 96768365985928)) (node (lf 14027448521) (lf 115455700910118) (lf 14027448521) (lf 14027448521)) (lf 1056889) (lf 9371927869829187059758))) (node (node (node (lf 13624500363) (lf 9372081028500401651824) (lf 13624500363) (lf 13624500363)) (node (lf 30239992635415) (lf 8707601875600417259542) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003676356819) (lf 1098989367538335818) (lf 138003676356819) (lf 138003676356819)) (lf 3277139)) (node (node (lf 14295441541) (lf 141298250924068) (lf 14295441541) (lf 14295441541)) (node (lf 16980091037) (lf 6272631660065350516762) (lf 16980091037) (lf 16980091037)) (lf 66528037642313) (lf 9372080975723843518480)) (node (node (lf 10478164998020239958028) (lf 141303619682408) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 14027399305) (lf 7231925407792333471780) (lf 14027399305) (lf 14027399305)) (lf 136355885252788) (lf 7600896314765679738910)) (node (node (lf 59926403964965) (lf 9224137723566407106568) (lf 59926403964965) (lf 59926403964965)) (node (lf 117661972979858) (lf 137447141654566) (lf 117661972979858) (lf 117661972979858)) (lf 3383707) (lf 9371783759039157452854))) (node (node (node (lf 112711552966797) (lf 1157559253780561928) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639157) (lf 6567806584643981230102) (lf 12416639157) (lf 12416639157)) (lf 8389369941) (lf 3211625)) (node (node (lf 3691241495) (lf 10805428262) (lf 3691241495) (lf 3691241495)) (node (lf 17114325151) (lf 765696606027989018) (lf 17114325151) (lf 17114325151)) (lf 1007659) (lf 6715326497336932417564)) (node (node (lf 1318945) (lf 6272523563778688778248) (lf 1318945) (lf 1318945)) (node (lf 59928551661581) (lf 882798990016725030) (lf 59928551661581) (lf 59928551661581)) (lf 140754200232120) (lf 7600878305864728363048)) (node (node (lf 6936768500368374268044) (lf 9224281838754483224584) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916741) (lf 7748542331546732412970) (lf 14295916741) (lf 14295916741)) (lf 3490077) (lf 9150566945342316298294))))) (node (node (node (node (node (lf 1204357) (lf 9372062982216054931510) (lf 1204357) (lf 1204357)) (node (lf 61026049810471) (lf 1062924286232985608) (lf 61026049810471) (lf 61026049810471)) (node (lf 134705007206597) (lf 909820591136653354) (lf 134705007206597) (lf 134705007206597)) (lf 3260709)) (node (node (lf 7527046286980775231620) (lf 1157518572118163468) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416622745) (lf 8707628897198181531670) (lf 12416622745) (lf 12416622745)) (lf 14832853197) (lf 3457393)) (node (node (lf 100615582834835) (lf 17247944742) (lf 100615582834835) (lf 100615582834835)) (node (lf 96718788214909369626001440) (lf 9224137733462011756570) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 68727060930637) (lf 7895918118056491204636)) (node (node (lf 1319069) (lf 7453160220494521352200) (lf 1319069) (lf 1319069)) (node (lf 121509793849541) (lf 93465870680102) (lf 121509793849541) (lf 121509793849541)) (lf 69827243499579) (lf 8043618178033072422952))) (node (node (node (lf 1122313) (lf 8855365009061525962828) (lf 1122313) (lf 1122313)) (node (lf 11879653521) (lf 8707628891700623392780) (lf 11879653521) (lf 11879653521)) (node (lf 8120901719) (lf 882803390882021426) (lf 8120901719) (lf 8120901719)) (lf 3309875)) (node (node (lf 10035389090458612408328) (lf 1157554856673509398) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 105015911211163) (lf 882787998256103446) (lf 105015911211163) (lf 105015911211163)) (lf 17114587355) (lf 3187075)) (node (node (lf 14563877015) (lf 1157540564901183538) (lf 14563877015) (lf 14563877015)) (node (lf 9445588753034933305504) (lf 9002920919765170602010) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 69826572574799) (lf 9371765730346996776988)) (node (node (lf 1324087980348211239) (lf 738665108229881864) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14966972619) (lf 107759522054182) (lf 14966972619) (lf 14966972619)) (lf 9445872513899808129212) (lf 9371900847131911159852))) (node (node (node (lf 900812294652502148) (lf 9372081013107238862932) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12685058227) (lf 8707556839604143472662) (lf 12685058227) (lf 12685058227)) (node (lf 52232909840411) (lf 945863681269973060) (lf 52232909840411) (lf 52232909840411)) (lf 3293509)) (node (node (lf 14161436819) (lf 141297579835418) (lf 14161436819) (lf 14161436819)) (node (lf 8389107765) (lf 82471291781142) (lf 8389107765) (lf 8389107765)) (lf 2105567) (lf 8043483056850111528976)) (node (node (lf 120409073868947) (lf 141300801060938) (lf 120409073868947) (lf 120409073868947)) (node (lf 1695945) (lf 90167335764004) (lf 1695945) (lf 1695945)) (lf 2007157) (lf 9372062967922403770396)) (node (node (lf 3154485291) (lf 74774709846024) (lf 3154485291) (lf 3154485291)) (node (lf 14027432081) (lf 1126015363751493670) (lf 14027432081) (lf 14027432081)) (lf 2105585) (lf 9372080992216517935150))) (node (node (node (lf 42334217805837) (lf 17247879201) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015642841239) (lf 765694402843951126) (lf 105015642841239) (lf 105015642841239)) (node (lf 138003407790235) (lf 115456103743570) (lf 138003407790235) (lf 138003407790235)) (lf 3473749)) (node (node (lf 14295670917) (lf 141299189956646) (lf 14295670917) (lf 14295670917)) (node (lf 8523341871) (lf 765696601867206682) (lf 8523341871) (lf 8523341871)) (lf 1621361844068098088) (lf 8043483061248158040088)) (node (node (lf 34636696870935) (lf 1157559260491448428) (lf 34636696870935) (lf 34636696870935)) (node (lf 1486237360290627659) (lf 882795694300626980) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 66528440148023) (lf 9371783745845017919518)) (node (node (lf 97318390292645) (lf 9002812823478508863496) (lf 97318390292645) (lf 97318390292645)) (node (lf 64327672045651) (lf 8707664936990316838954) (lf 64327672045651) (lf 64327672045651)) (lf 3522833) (lf 7896125297933001785398)))) (node (node (node (node (lf 1122437) (lf 8043735281518988918842) (lf 1122437) (lf 1122437)) (node (lf 3288702993) (lf 675616912469835788) (lf 3288702993) (lf 3288702993)) (node (lf 9003002018649834406084) (lf 945849387618811946) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211559)) (node (node (lf 13892837515) (lf 141296640262156) (lf 13892837515) (lf 13892837515)) (node (lf 16711622809) (lf 9224137731262988501014) (lf 16711622809) (lf 16711622809)) (lf 16980353237) (lf 3277173)) (node (node (lf 118209782161559) (lf 1157532867782803498) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564833) (lf 801725403449671706) (lf 1564833) (lf 1564833)) (lf 139104396091597) (lf 9297870667660967264284)) (node (node (lf 1315079681447624741) (lf 675614718278418440) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 121509793849485) (lf 882803388063301670) (lf 121509793849485) (lf 121509793849485)) (lf 1144052860663316666) (lf 9371864816135868874792))) (node (node (node (lf 40134926016521) (lf 9372026965513663807564) (lf 40134926016521) (lf 40134926016521)) (node (lf 168229171789875) (lf 9224137725765430362124) (lf 168229171789875) (lf 168229171789875)) (node (lf 8120901657) (lf 909824988646293554) (lf 8120901657) (lf 8120901657)) (lf 3522871)) (node (node (lf 11879456905) (lf 141297311465494) (lf 11879456905) (lf 11879456905)) (node (lf 138001260109995) (lf 8707773012386257649686) (lf 138001260109995) (lf 138001260109995)) (lf 14967038111) (lf 3441021)) (node (node (lf 14564139161) (lf 1157559256599134258) (lf 14564139161) (lf 14564139161)) (node (lf 178125984563269) (lf 945840591525789722) (lf 178125984563269) (lf 178125984563269)) (lf 8523735087) (lf 8855274910680699322396)) (node (node (lf 57727112241161) (lf 7453223270889304653832) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465225) (lf 945866977925742630) (lf 5436465225) (lf 5436465225)) (lf 115457138711704186634616894) (lf 9372062976718496792620))) (node (node (node (lf 11476770955) (lf 9150666044325327929434) (lf 11476770955) (lf 11476770955)) (node (lf 16443154611) (lf 738672804811276310) (lf 16443154611) (lf 16443154611)) (node (lf 67626072694811) (lf 1126007667170328644) (lf 67626072694811) (lf 67626072694811)) (lf 3457353)) (node (node (lf 12147990675) (lf 1157562553523453978) (lf 12147990675) (lf 12147990675)) (node (lf 12685107381) (lf 9224434968838395494422) (lf 12685107381) (lf 12685107381)) (lf 1810593) (lf 7526983229984559317008)) (node (node (lf 8043618171440365453450) (lf 141301337882706) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1646665) (lf 7231889378995314442276) (lf 1646665) (lf 1646665)) (lf 68727329169461) (lf 7527046288075924013086)) (node (node (lf 102815948431499) (lf 7453250292487068925960) (lf 102815948431499) (lf 102815948431499)) (node (lf 1522266157846528083) (lf 7919697958) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3318163) (lf 9150666023434607001652))) (node (node (node (lf 112711552835723) (lf 1157507576733286408) (lf 112711552835723) (lf 112711552835723)) (node (lf 101167352135830) (lf 945838390623125526) (lf 101167352135830) (lf 101167352135830)) (node (lf 9224371956933029609626) (lf 1126015363751723090) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3408225)) (node (node (lf 954862087250788484) (lf 141300800765990) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12819325087) (lf 84669777625114) (lf 12819325087) (lf 12819325087)) (lf 1007725) (lf 7527046284777389129752)) (node (node (lf 10551960966121102983190) (lf 17247944814) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 113263389532298) (lf 9224281854147646013476) (lf 113263389532298) (lf 113263389532298)) (lf 1684415537855774774) (lf 9150566932148176764958)) (node (node (lf 130303739125925) (lf 882780301137838088) (lf 130303739125925) (lf 130303739125925)) (node (lf 12544308438262711230532) (lf 7748515309948968140842) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3490073) (lf 8855364996966898057270)))) (node (node (node (node (lf 11074117765) (lf 9371927876426256826426) (lf 11074117765) (lf 11074117765)) (node (lf 7583703057) (lf 7231817308207136849932) (lf 7583703057) (lf 7583703057)) (node (lf 14564384979) (lf 93465871188010) (lf 14564384979) (lf 14564384979)) (lf 3522857)) (node (node (lf 113261375783050) (lf 88520752676886) (lf 113261375783050) (lf 113261375783050)) (node (lf 67623924949019) (lf 801723204023762966) (lf 67623924949019) (lf 67623924949019)) (lf 16980353181) (lf 3252619)) (node (node (lf 963857191877664914) (lf 1157554858015686698) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1548449) (lf 8707745992987516633114) (lf 1548449) (lf 1548449)) (lf 138554573168844) (lf 6862963500321660567580)) (node (node (lf 99517413531813) (lf 6051225685288554807304) (lf 99517413531813) (lf 99517413531813)) (node (lf 8117504253868195217548) (lf 97863917256742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727329366109) (lf 9372026945722454507560))) (node (node (node (lf 110511187370117) (lf 9150666037728258162766) (lf 110511187370117) (lf 110511187370117)) (node (lf 100067639189650) (lf 6051225692985136201750) (lf 100067639189650) (lf 100067639189650)) (node (lf 14564384921) (lf 97863917699122) (lf 14564384921) (lf 14564384921)) (lf 3440961)) (node (node (lf 1269907) (lf 1157518573057687578) (lf 1269907) (lf 1269907)) (node (lf 9224227824150620029098) (lf 9224281846451064619030) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 778333) (lf 3359103)) (node (node (lf 50029859676187) (lf 141300398358596) (lf 50029859676187) (lf 50029859676187)) (node (lf 112713432342661) (lf 1098962979259269146) (lf 112713432342661) (lf 112713432342661)) (lf 62129856946281) (lf 8043699236229295472668)) (node (node (lf 101716168319113) (lf 765686706262556680) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436416017) (lf 1098989367538040870) (lf 5436416017) (lf 5436416017)) (lf 2105473) (lf 9297996778346138517550))) (node (node (node (lf 1663115) (lf 9372081016405773746266) (lf 1663115) (lf 1663115)) (node (lf 16443154597) (lf 7453223278585886048278) (lf 16443154597) (lf 16443154597)) (node (lf 138003542139091) (lf 111058057232458) (lf 138003542139091) (lf 138003542139091)) (lf 3162451)) (node (node (lf 12147990681) (lf 1157536165915082788) (lf 12147990681) (lf 12147990681)) (node (lf 12685058205) (lf 1098960780370280470) (lf 12685058205) (lf 12685058205)) (lf 2105553) (lf 9371864802941729341456)) (node (node (lf 51129237069837) (lf 1157562557281550418) (lf 51129237069837) (lf 51129237069837)) (node (lf 14027399365) (lf 765702103988781092) (lf 14027399365) (lf 14027399365)) (lf 139104664330421) (lf 6863008537417445982238)) (node (node (lf 102266259726474) (lf 765686710825992200) (lf 102266259726474) (lf 102266259726474)) (node (lf 120410953392339) (lf 1126029657402867750) (lf 120410953392339) (lf 120410953392339)) (lf 3482023) (lf 9372080995515052818484))) (node (node (node (lf 112711552868493) (lf 1157540562082611208) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639541) (lf 1098960780235423766) (lf 8120639541) (lf 8120639541)) (lf 6241869901) (lf 3514795)) (node (node (lf 2080579607) (lf 17247830054) (lf 2080579607) (lf 2080579607)) (node (lf 17114325175) (lf 7231889373497756303386) (lf 17114325175) (lf 17114325175)) (lf 909387) (lf 9372026936926361485336)) (node (node (lf 12819095703) (lf 1157562559563251828) (lf 12819095703) (lf 12819095703)) (node (lf 42336231399437) (lf 1098968476817408036) (lf 42336231399437) (lf 42336231399437)) (lf 113643749955257345633878072) (lf 9372080983420424912926)) (node (node (lf 130304812884133) (lf 909801898902110216) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510330785989) (lf 9002893906963499352106) (lf 121510330785989) (lf 121510330785989)) (lf 3375389) (lf 8855401025763917086774)))) (node (node (node (node (lf 13221798021) (lf 9150566955237920948296) (lf 13221798021) (lf 13221798021)) (node (lf 16174686383) (lf 6567806579146423091212) (lf 16174686383) (lf 16174686383)) (node (lf 122609976631447) (lf 93466408108074) (lf 122609976631447) (lf 122609976631447)) (lf 3162419)) (node (node (lf 44531361882121) (lf 1157522970835828758) (lf 44531361882121) (lf 44531361882121)) (node (lf 138001394393259) (lf 9224173760060007530518) (lf 138001394393259) (lf 138001394393259)) (lf 6376054815) (lf 3449251)) (node (node (lf 10330573028833030774806) (lf 1157562554597195818) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 2105529) (lf 7748542322750639390746) (lf 2105529) (lf 2105529)) (lf 1135039063399170220) (lf 9371729701549977747484)) (node (node (lf 94569275629700) (lf 693629116385280008) (lf 94569275629700) (lf 94569275629700)) (node (lf 61029271330891) (lf 909834881834975270) (lf 61029271330891) (lf 61029271330891)) (lf 114852675792886373586534460) (lf 8043618180232095678508))) (node (node (node (lf 110512261243017) (lf 9372081009808703979598) (lf 110512261243017) (lf 110512261243017)) (node (lf 64324987412517) (lf 7231817313704694988822) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711885001) (lf 7748542345840383574084) (lf 16711885001) (lf 16711885001)) (lf 3547567)) (node (node (lf 12013723795) (lf 1157540563290570778) (lf 12013723795) (lf 12013723795)) (node (lf 4094124061) (lf 945838393039405078) (lf 4094124061) (lf 4094124061)) (lf 106390194915959185433296928) (lf 6346364587667236257808)) (node (node (lf 120407194837147) (lf 1157540566511796298) (lf 120407194837147) (lf 120407194837147)) (node (lf 112163609419908) (lf 909817289648685092) (lf 112163609419908) (lf 112163609419908)) (lf 140753663525072) (lf 9150566931048665137180)) (node (node (lf 101166412497032) (lf 74773770321928) (lf 101166412497032) (lf 101166412497032)) (node (lf 16174948559) (lf 1062964968028782630) (lf 16174948559) (lf 16174948559)) (lf 1056881) (lf 9150666020136072118318))) (node (node (node (lf 1155085) (lf 9372081032898448162936) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 738672809643114518) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003676356811) (lf 111058594152522) (lf 138003676356811) (lf 138003676356811)) (lf 3293523)) (node (node (lf 14295670937) (lf 1157559255659610148) (lf 14295670937) (lf 14295670937)) (node (lf 4228341791) (lf 7231862351899992031258) (lf 4228341791) (lf 4228341791)) (lf 66528037642281) (lf 5829873772398985314328)) (node (node (lf 10537361549) (lf 17247944808) (lf 10537361549) (lf 10537361549)) (node (lf 14564270217) (lf 7748434241857140441124) (lf 14564270217) (lf 14564270217)) (lf 138554908508340) (lf 8043618172535514284062)) (node (node (lf 59926403964941) (lf 7231925392399170682888) (lf 59926403964941) (lf 59926403964941)) (node (lf 119860996235410) (lf 134148338384934) (lf 119860996235410) (lf 119860996235410)) (lf 3408145) (lf 8043681236124437119030))) (node (node (node (lf 6346382602072256233604) (lf 141296371941384) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416639145) (lf 7231889371298733047830) (lf 12416639145) (lf 12416639145)) (lf 6241820701) (lf 3309929)) (node (node (lf 5838725143) (lf 17247879206) (lf 5838725143) (lf 5838725143)) (node (lf 516153) (lf 8707628899397204787226) (lf 516153) (lf 516153)) (lf 614443) (lf 6862900449926877265948)) (node (node (lf 270365) (lf 7453115184498247565320) (lf 270365) (lf 270365)) (node (lf 100344827939109294114947084) (lf 909820588183601190) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2056315) (lf 8043600163634562908200)) (node (node (lf 8707709976289488486564) (lf 945830695518486536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16443416787) (lf 909820590197129258) (lf 16443416787) (lf 16443416787)) (lf 3408159) (lf 9298140897932261146678))))) (node (node (node (node (node (lf 1204363) (lf 9372080996614564446262) (lf 1204363) (lf 1204363)) (node (lf 11879702699) (lf 9224434961141814099976) (lf 11879702699) (lf 11879702699)) (node (lf 14832804037) (lf 9224281857446180896810) (lf 14832804037) (lf 14832804037)) (lf 3309861)) (node (node (lf 7527046286980976582788) (lf 1157522970164740108) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16711622837) (lf 765694407407386646) (lf 16711622837) (lf 16711622837)) (lf 16980353243) (lf 3482023)) (node (node (lf 118207768879251) (lf 141304022384678) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564861) (lf 7231925402294775332890) (lf 1564861) (lf 1564861)) (lf 68727060930605) (lf 8043492070646436053020)) (node (node (lf 1319065) (lf 7748308125674411048968) (lf 1319065) (lf 1319065)) (node (lf 130305886871749) (lf 1098971775351734310) (lf 130305886871749) (lf 130305886871749)) (lf 139105067032763) (lf 7600959370658021179432))) (node (node (node (lf 1677860873) (lf 9298086866831360507980) (lf 1677860873) (lf 1677860873)) (node (lf 1466419) (lf 765688909849247756) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 9224254840246463135794) (lf 8120901717) (lf 8120901717)) (lf 3326259)) (node (node (lf 82209907429036952849055752) (lf 88520753266710) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 138001528610987) (lf 9224254824853300346902) (lf 138001528610987) (lf 138001528610987)) (lf 14967070879) (lf 3219847)) (node (node (lf 101715094462601) (lf 141299190399026) (lf 101715094462601) (lf 101715094462601)) (node (lf 1613893) (lf 909811795043631130) (lf 1613893) (lf 1613893)) (lf 69826572574767) (lf 7527109337371195686940)) (node (node (lf 1384489) (lf 6272631650169745866760) (lf 1384489) (lf 1384489)) (node (lf 1695947) (lf 1098986069003108390) (lf 1695947) (lf 1695947)) (lf 9445872510601273245884) (lf 9298140892434703007788))) (node (node (node (lf 900812294652559497) (lf 9150566962934502342742) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 134702859460787) (lf 693636813369327638) (lf 134702859460787) (lf 134702859460787)) (node (lf 67626341195803) (lf 9224317900536851087428) (lf 67626341195803) (lf 67626341195803)) (lf 3342661)) (node (node (lf 10537345171) (lf 1157559254988521498) (lf 10537345171) (lf 10537345171)) (node (lf 4094009373) (lf 1125982378402840598) (lf 4094009373) (lf 4094009373)) (lf 1826977) (lf 9371648630159615164432)) (node (node (lf 6862900449933387776138) (lf 1157559258209747018) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1761481) (lf 1098968476816818212) (lf 1761481) (lf 1761481)) (lf 68727597867093) (lf 9372080982320913285148)) (node (node (lf 3959808043) (lf 1125974681820905480) (lf 3959808043) (lf 3959808043)) (node (lf 16174948553) (lf 129749620686886) (lf 16174948553) (lf 16174948553)) (lf 3187075) (lf 9371765743541136310324))) (node (node (node (lf 112709673787531) (lf 141303619682337) (lf 112709673787531) (lf 112709673787531)) (node (lf 855785096552530070) (lf 801723200399786006) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 9224371956933029675210) (lf 1062964968163213394) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359067)) (node (node (lf 810733705035399300) (lf 107762944606246) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 8523341855) (lf 909811792090546202) (lf 8523341855) (lf 8523341855)) (lf 1621357445551554600) (lf 6862900447727854010392)) (node (node (lf 52228882915351) (lf 141303082827884) (lf 52228882915351) (lf 52228882915351)) (node (lf 120410416455883) (lf 7748542328248197529636) (lf 120410416455883) (lf 120410416455883)) (lf 69826975031351) (lf 8043699237328807100446)) (node (node (lf 130304007577771) (lf 7453367386077380771848) (lf 130304007577771) (lf 130304007577771)) (node (lf 64327135158341) (lf 801734199542693930) (lf 64327135158341) (lf 64327135158341)) (lf 3408153) (lf 9371864823832450269238)))) (node (node (node (node (lf 11074084997) (lf 8855419042361449857082) (lf 11074084997) (lf 11074084997)) (node (lf 7583703085) (lf 6272568601973985820684) (lf 7583703085) (lf 7583703085)) (node (lf 1761367) (lf 9002956957358282653738) (lf 1761367) (lf 1761367)) (lf 3309863)) (node (node (lf 13892968607) (lf 1157554856002420748) (lf 13892968607) (lf 13892968607)) (node (lf 1531963) (lf 7231925400095752077334) (lf 1531963) (lf 1531963)) (lf 14832803997) (lf 3309941)) (node (node (lf 118208171532435) (lf 1157536166317735978) (lf 118208171532435) (lf 118208171532435)) (node (lf 2105535) (lf 7453367395972985421850) (lf 2105535) (lf 2105535)) (lf 139104396091565) (lf 9371657643955939688476)) (node (node (lf 160531650773029) (lf 9002686722688942260232) (lf 160531650773029) (lf 160531650773029)) (node (lf 130305886871693) (lf 909824986230177830) (lf 130305886871693) (lf 130305886871693)) (lf 138555311210682) (lf 9371873823335123632168))) (node (node (node (lf 40134926082057) (lf 9372062994310682837068) (lf 40134926082057) (lf 40134926082057)) (node (lf 168229171806259) (lf 801717706868277260) (lf 168229171806259) (lf 168229171806259)) (node (lf 14564384981) (lf 8707809056576439468082) (lf 14564384981) (lf 14564384981)) (lf 3350935)) (node (node (lf 14026940553) (lf 1157562553255018518) (lf 14026940553) (lf 14026940553)) (node (lf 138001260109979) (lf 909809595483504662) (lf 138001260109979) (lf 138001260109979)) (lf 17114587343) (lf 3473789)) (node (node (lf 7969822190145161576584) (lf 141299190513714) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 178126521434181) (lf 1062934181703385114) (lf 178126521434181) (lf 178126521434181)) (lf 7449731119) (lf 9150422815860589019164)) (node (node (lf 57727112224777) (lf 7748371176069194350600) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465169) (lf 111057654333478) (lf 5436465169) (lf 5436465169)) (lf 115457138711704186097745982) (lf 9372080991117006307372))) (node (node (node (lf 13624254603) (lf 9298239996915272777818) (lf 13624254603) (lf 13624254603)) (node (lf 12416622757) (lf 6272631657866327261206) (lf 12416622757) (lf 12416622757)) (node (lf 67626072629275) (lf 8707809069770579001418) (lf 67626072629275) (lf 67626072629275)) (lf 3539273)) (node (node (lf 14295474323) (lf 141298250334244) (lf 14295474323) (lf 14295474323)) (node (lf 12685107373) (lf 1098960780236013590) (lf 12685107373) (lf 12685107373)) (lf 1777873) (lf 8043492064049366286352)) (node (node (lf 8043618172539877081226) (lf 141301337931858) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 57729259970569) (lf 7453250307880231714852) (lf 57729259970569) (lf 57729259970569)) (lf 1675407239156768820) (lf 8043555122140730982430)) (node (node (lf 102816082649227) (lf 7748398197666958622728) (lf 102816082649227) (lf 102816082649227)) (node (lf 185823237144659) (lf 129749754937382) (lf 185823237144659) (lf 185823237144659)) (lf 3350935) (lf 9298239976024551850036))) (node (node (node (lf 95117487743109) (lf 88519813152776) (lf 95117487743109) (lf 95117487743109)) (node (lf 104465954168982) (lf 82470351716374) (lf 104465954168982) (lf 104465954168982)) (node (lf 9224362949183415074970) (lf 129750291824748) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3440993)) (node (node (lf 954862087519223940) (lf 115459526115366) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 17114325179) (lf 1098962979258679322) (lf 17114325179) (lf 17114325179)) (lf 893003) (lf 9371765728147973521432)) (node (node (lf 10551960982613844549654) (lf 137449758998638) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 119860459298954) (lf 8707809048879858073636) (lf 119860459298954) (lf 119860459298954)) (lf 2039929) (lf 9298140884738121613342)) (node (node (lf 130304812884139) (lf 7748542312855034740744) (lf 130304812884139) (lf 130304812884139)) (node (lf 119311307530437) (lf 882798992432857130) (lf 119311307530437) (lf 119311307530437)) (lf 3522841) (lf 9150512902146787754038)))) (node (node (node (node (lf 13221601413) (lf 9372026955618059157562) (lf 13221601413) (lf 13221601413)) (node (lf 11879702701) (lf 1062926485121449996) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748119) (lf 1062942977930657834) (lf 119311441748119) (lf 119311441748119)) (lf 3244331)) (node (node (lf 113261375897744) (lf 141297310810134) (lf 113261375897744) (lf 113261375897744)) (node (lf 67623924883483) (lf 8707664925995200561174) (lf 67623924883483) (lf 67623924883483)) (lf 8523604059) (lf 3309943)) (node (node (lf 963870386017198226) (lf 141298653577258) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 2105533) (lf 882790196742488090) (lf 2105533) (lf 2105533)) (lf 138554573168812) (lf 8043555121041219354652)) (node (node (lf 99517145063557) (lf 6272586614173472079880) (lf 99517145063557) (lf 99517145063557)) (node (lf 8707854109071898132620) (lf 1098976173398310950) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 114852675792889672658419772) (lf 9372062974519473537064))) (node (node (node (lf 110512261111941) (lf 9298239990318203011150) (lf 110512261111941) (lf 110512261111941)) (node (lf 102266662445202) (lf 693636808537489430) (lf 102266662445202) (lf 102266662445202)) (node (lf 14564368585) (lf 1062947375977168946) (lf 14564368585) (lf 14564368585)) (lf 3473729)) (node (node (lf 1466515) (lf 1157522971104264218) (lf 1466515) (lf 1466515)) (node (lf 9224227824150620029082) (lf 945838392099880982) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 778329) (lf 3383707)) (node (node (lf 50031738724379) (lf 1157554859760517188) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111478853765) (lf 84670315085850) (lf 117111478853765) (lf 117111478853765)) (lf 62129722695761) (lf 9371864809538799108124)) (node (node (lf 828759099802157192) (lf 882780298319020040) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 7583965201) (lf 111058593857574) (lf 7583965201) (lf 7583965201)) (lf 1056895) (lf 9371783754641110941742))) (node (node (node (lf 11476885643) (lf 9298276037806919712880) (lf 11476885643) (lf 11476885643)) (node (lf 9002857885867424759972) (lf 7748371183765775745046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 138003542139083) (lf 1062960570116702282) (lf 138003542139083) (lf 138003542139083)) (lf 3195219)) (node (node (lf 14295474329) (lf 141298250874916) (lf 14295474329) (lf 14295474329)) (node (lf 12684992669) (lf 1125982378402955286) (lf 12684992669) (lf 12684992669)) (lf 1712289) (lf 9372026932528314974224)) (node (node (lf 10478164998020239958042) (lf 141303082745960) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14564270277) (lf 9002776810074652622884) (lf 14564270277) (lf 14564270277)) (lf 138555110105300) (lf 9371765731446508404766)) (node (node (lf 1417261) (lf 9002776794681489833992) (lf 1417261) (lf 1417261)) (node (lf 120410819158163) (lf 134148204118054) (lf 120410819158163) (lf 120410819158163)) (lf 3514795) (lf 8043618185729653817398))) (node (node (node (lf 112710479093893) (lf 141296371826696) (lf 112710479093893) (lf 112710479093893)) (node (lf 8120639529) (lf 82471291240470) (lf 8120639529) (lf 8120639529)) (lf 8389369947) (lf 3539297)) (node (node (lf 30238650343447) (lf 129753177489446) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226783) (lf 7453250302382673575962) (lf 12819226783) (lf 12819226783)) (lf 909355) (lf 9372080980121890029592)) (node (node (lf 14966579351) (lf 141304022384758) (lf 14966579351) (lf 14966579351)) (node (lf 59928551710733) (lf 90167873224740) (lf 59928551710733) (lf 59928551710733)) (lf 136905641107641) (lf 9371729708147047514152)) (node (node (lf 130303739076749) (lf 9002920909869565952008) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832804051) (lf 882798993372381226) (lf 14832804051) (lf 14832804051)) (lf 3391773) (lf 9371909859828724056118)))) (node (node (node (node (lf 188425) (lf 9372026963314640552008) (lf 188425) (lf 188425)) (node (lf 11879686313) (lf 7231889365801174908940) (lf 11879686313) (lf 11879686313)) (node (lf 14430134423) (lf 1125993373519167530) (lf 14430134423) (lf 14430134423)) (lf 3195187)) (node (node (lf 44533509398537) (lf 909815645481811990) (lf 44533509398537) (lf 44533509398537)) (node (lf 138001394393243) (lf 7453367393773962166294) (lf 138001394393243) (lf 138001394393243)) (lf 8523603999) (lf 3473785)) (node (node (lf 84628054252200188107210760) (lf 1157532868319674418) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1450145) (lf 909811794104107034) (lf 1450145) (lf 1450145)) (lf 8523751535) (lf 6862999529118679597084)) (node (node (lf 98967322140804) (lf 8707556831907562078216) (lf 98967322140804) (lf 98967322140804)) (node (lf 14027448523) (lf 945863679390810150) (lf 14027448523) (lf 14027448523)) (lf 139105067245805) (lf 9371783753541599313964))) (node (node (node (lf 756688309946753156) (lf 9298239993616737894484) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 93091568025198314593337380) (lf 7453178242589612261398) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564270233) (lf 8707773037675025088580) (lf 14564270233) (lf 14564270233)) (lf 3178821)) (node (node (lf 14161207443) (lf 141297579786266) (lf 14161207443) (lf 14161207443)) (node (lf 8389107771) (lf 1062931982680129558) (lf 8389107771) (lf 8389107771)) (lf 1827037) (lf 7526956208386795044880)) (node (node (lf 120409073885339) (lf 111061479784522) (lf 120409073885339) (lf 120409073885339)) (node (lf 116561655931012) (lf 945846087204519972) (lf 116561655931012) (lf 116561655931012)) (lf 140753663525040) (lf 9298140883638609985564)) (node (node (lf 101166882300040) (lf 1062924286098194440) (lf 101166882300040) (lf 101166882300040)) (node (lf 14027448465) (lf 115456103563302) (lf 14027448465) (lf 14027448465)) (lf 2105599) (lf 9298239972726016966702))) (node (node (node (lf 24740957921293) (lf 88520082333708) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258007) (lf 9002749780780306956310) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003407855819) (lf 1126010965705211978) (lf 138003407855819) (lf 138003407855819)) (lf 3342675)) (node (node (lf 12147990661) (lf 141298250989604) (lf 12147990661) (lf 12147990661)) (node (lf 8523341883) (lf 7453223280784909303834) (lf 8523341883) (lf 8523341883)) (lf 62129453998121) (lf 6346382606463792283672)) (node (node (lf 14832345243) (lf 137449758998632) (lf 14832345243) (lf 14832345243)) (node (lf 114912455598217) (lf 801730901007810596) (lf 114912455598217) (lf 114912455598217)) (lf 1135043461982617780) (lf 8855274911780210950174)) (node (node (lf 59926403915789) (lf 7453286321284087955464) (lf 59926403915789) (lf 59926403915789)) (node (lf 119861130453138) (lf 137447141720102) (lf 119861130453138) (lf 119861130453138)) (lf 3440913) (lf 8855337975369133785142))) (node (node (node (lf 7526974222789667537028) (lf 1157507577001721868) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416639129) (lf 7453250300183650320406) (lf 12416639129) (lf 12416639129)) (lf 8389369933) (lf 3285391)) (node (node (lf 47832447049751) (lf 134151224066086) (lf 47832447049751) (lf 47832447049751)) (node (lf 499769) (lf 765696606430642202) (lf 499769) (lf 499769)) (lf 1941613) (lf 7379409283991684235292)) (node (node (lf 270361) (lf 630578722004631560) (lf 270361) (lf 270361)) (node (lf 114912724082885) (lf 945849385739436070) (lf 114912724082885) (lf 114912724082885)) (lf 69827377979483) (lf 8855256902879259574312)) (node (node (lf 8707709976289488486540) (lf 945830695921139720) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 134704738771141) (lf 8707773023381373927466) (lf 134704738771141) (lf 134704738771141)) (lf 3178789) (lf 9371927874227233570870))))) (node (node (node (node (node (lf 9799024772) (lf 8043699252721969889338) (lf 9799024772) (lf 9799024772)) (node (lf 12819226795) (lf 1098953083654619144) (lf 12819226795) (lf 12819226795)) (node (lf 16443482325) (lf 945849387216158762) (lf 16443482325) (lf 16443482325)) (lf 3326245)) (node (node (lf 10671497355) (lf 882794047046451212) (lf 10671497355) (lf 10671497355)) (node (lf 12416524441) (lf 9002776802378071228438) (lf 12416524441) (lf 12416524441)) (lf 14832853149) (lf 3506545)) (node (node (lf 100615985504407) (lf 801734202965245994) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564857) (lf 7453286331179692605466) (lf 1564857) (lf 1564857)) (lf 62129722466349) (lf 8855148809891132719132)) (node (node (lf 1319057) (lf 675614717875765256) (lf 1319057) (lf 1319057)) (node (lf 112713566560397) (lf 93466407551014) (lf 112713566560397) (lf 112713566560397)) (lf 139654890217690) (lf 8855337967672552390696))) (node (node (node (lf 22541666230281) (lf 9371900864724097204300) (lf 22541666230281) (lf 22541666230281)) (node (lf 1378133375436881971) (lf 9002776796880513089548) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5973385241) (lf 7748542335944778924082) (lf 5973385241) (lf 5973385241)) (lf 3391797)) (node (node (lf 9731940489) (lf 141297311399958) (lf 9731940489) (lf 9731940489)) (node (lf 138001528610971) (lf 7748542320551616135190) (lf 138001528610971) (lf 138001528610971)) (lf 14967038159) (lf 3391869)) (node (node (lf 119307280507017) (lf 1157554858552557618) (lf 119307280507017) (lf 119307280507017)) (node (lf 46734412161093) (lf 9224281848650087874586) (lf 46734412161093) (lf 46734412161093)) (lf 62129856700463) (lf 7822257242551085383708)) (node (node (lf 22542605918217) (lf 6567779555349635563528) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972619) (lf 107760058925094) (lf 14966972619) (lf 14966972619)) (lf 2089087) (lf 9371927868729675431980))) (node (node (node (lf 1155211) (lf 9372026971011221946454) (lf 1155211) (lf 1155211)) (node (lf 12148170917) (lf 9002704744784033169430) (lf 12148170917) (lf 12148170917)) (node (lf 67626072694859) (lf 1062957271581818948) (lf 67626072694859) (lf 67626072694859)) (lf 3408201)) (node (node (lf 12147957907) (lf 141297579900954) (lf 12147957907) (lf 12147957907)) (node (lf 8389107757) (lf 1062931982814380054) (lf 8389107757) (lf 8389107757)) (lf 1810649) (lf 6346391609265000529936)) (node (node (lf 8043618172539944263826) (lf 141300801126474) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1761487) (lf 90167872634916) (lf 1761487) (lf 1761487)) (lf 68727597867061) (lf 8855193846986918133790)) (node (node (lf 1342104577880981547) (lf 6567806576947399835656) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14027399313) (lf 7382827046) (lf 14027399313) (lf 14027399313)) (lf 3219847) (lf 8043618184630142189620))) (node (node (node (lf 95118293049483) (lf 1157502079175065608) (lf 95118293049483) (lf 95118293049483)) (node (lf 104465954169010) (lf 882787994900414486) (lf 104465954169010) (lf 104465954169010)) (node (lf 8191345281055680184474) (lf 9224435001823744327762) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3318163)) (node (node (lf 954848893111255172) (lf 141300398063654) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12819325111) (lf 84669374971930) (lf 12819325111) (lf 12819325111)) (lf 1621361843598065704) (lf 8043492068447412797464)) (node (node (lf 52231030431771) (lf 1126029660020228204) (lf 52231030431771) (lf 52231030431771)) (node (lf 120410282221707) (lf 909817292064899108) (lf 120410282221707) (lf 120410282221707)) (lf 1684415537923153974) (lf 9371864810638310735902)) (node (node (lf 103915460059301) (lf 7748515291257270468616) (lf 103915460059301) (lf 103915460059301)) (node (lf 12544200349672429731908) (lf 9002812842170206535722) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3424537) (lf 7896134305132256542774)))) (node (node (node (node (lf 13221568645) (lf 9150566947541339553850) (lf 13221568645) (lf 13221568645)) (node (lf 3288670225) (lf 7453160222693544607756) (lf 3288670225) (lf 3288670225)) (node (lf 65426781003799) (lf 945849388155682858) (lf 65426781003799) (lf 65426781003799)) (lf 3424553)) (node (node (lf 95668115996810) (lf 1157559254048997388) (lf 95668115996810) (lf 95668115996810)) (node (lf 32439015923739) (lf 7453286328980669349910) (lf 32439015923739) (lf 32439015923739)) (lf 16980353229) (lf 3342709)) (node (node (lf 118209782210711) (lf 1157540564364312618) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548473) (lf 7748515301152875118618) (lf 1548473) (lf 1548473)) (lf 132507057627309) (lf 8043537106642709839900)) (node (node (lf 160532187643941) (lf 675614718815289352) (lf 160532187643941) (lf 160532187643941)) (node (lf 130306155323589) (lf 945853783786012710) (lf 130306155323589) (lf 130306155323589)) (lf 139654822838458) (lf 9150566937645734903848))) (node (node (node (lf 84122371432581) (lf 9372081008709192351820) (lf 84122371432581) (lf 84122371432581)) (node (lf 102816619602099) (lf 909804097925365772) (lf 102816619602099) (lf 102816619602099)) (node (lf 14564384969) (lf 945853785665323058) (lf 14564384969) (lf 14564384969)) (lf 3375425)) (node (node (lf 7674638256168252833928) (lf 141297579245594) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 138001260044443) (lf 9002920917566147346454) (lf 138001260044443) (lf 138001260044443)) (lf 14966972575) (lf 3506557)) (node (node (lf 1269787) (lf 1157562555134066738) (lf 1269787) (lf 1269787)) (node (lf 178126521466949) (lf 84669778165786) (lf 178126521466949) (lf 178126521466949)) (lf 69826438094895) (lf 9297996768450533867548)) (node (node (lf 89464347826477860678565896) (lf 8707601867903835865096) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5436448785) (lf 1062960569982205990) (lf 5436448785) (lf 5436448785)) (lf 1153061709118423230) (lf 6863008546213539004462))) (node (node (node (lf 1269899) (lf 9372026973210245202010) (lf 1269899) (lf 1269899)) (node (lf 16443187381) (lf 6567779563046216957974) (lf 16443187381) (lf 16443187381)) (node (lf 104576584825608357357895706) (lf 945866979804856394) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244363)) (node (node (lf 14295670931) (lf 1157518573728776228) (lf 14295670931) (lf 14295670931)) (node (lf 16980091067) (lf 82471291830294) (lf 16980091067) (lf 16980091067)) (lf 2105561) (lf 9371765723749927010320)) (node (node (lf 1286173) (lf 1157559258746617938) (lf 1286173) (lf 1286173)) (node (lf 12101532535098593321028) (lf 7748398213060121411620) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 1675405039931916340) (lf 9371720695450234617886)) (node (node (lf 95669055742090) (lf 765686710423339016) (lf 95669055742090) (lf 95669055742090)) (node (lf 185823505580115) (lf 1099008059235991590) (lf 185823505580115) (lf 185823505580115)) (lf 3416479) (lf 9372026952319524274228))) (node (node (node (lf 112709673787525) (lf 1157532865501102088) (lf 112709673787525) (lf 112709673787525)) (node (lf 104465887019158) (lf 1062931982679588886) (lf 104465887019158) (lf 104465887019158)) (node (lf 9224371956382669815962) (lf 1126029657402884204) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473761)) (node (node (lf 954862087519273092) (lf 141301337702438) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12819292335) (lf 1125984577425555482) (lf 12819292335) (lf 12819292335)) (lf 892971) (lf 8043618169236979400728)) (node (node (lf 10671579287) (lf 141304022384750) (lf 10671579287) (lf 10671579287)) (node (lf 119860593516682) (lf 945846089083928612) (lf 119860593516682) (lf 119860593516682)) (lf 66528440393833) (lf 9371927861033094037534)) (node (node (lf 130303739125901) (lf 909801898499457032) (lf 130303739125901) (lf 130303739125901)) (node (lf 134704738771155) (lf 8707746001783609655338) (lf 134704738771155) (lf 134704738771155)) (lf 3244315) (lf 9371873831031705026614)))) (node (node (node (node (lf 1351813) (lf 9372080998813587701818) (lf 1351813) (lf 1351813)) (node (lf 11879702697) (lf 76973196230668) (lf 11879702697) (lf 11879702697)) (node (lf 14564384919) (lf 9224434979833511772202) (lf 14564384919) (lf 14564384919)) (lf 3391789)) (node (node (lf 113261375897738) (lf 1157518572789252118) (lf 113261375897738) (lf 113261375897738)) (node (lf 138001394393267) (lf 801723204426416150) (lf 138001394393267) (lf 138001394393267)) (lf 6376087583) (lf 3408249)) (node (node (lf 963870386419859607) (lf 1157559256062263338) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1515697) (lf 9002893898167406329882) (lf 1515697) (lf 1515697)) (lf 131957301805228) (lf 9297933718055750565916)) (node (node (lf 810742502202318980) (lf 7231817306008113594376) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8707854109071898083468) (lf 97864454127654) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 114852675792889672658288700) (lf 9372080988917983051816))) (node (node (node (lf 110511187435657) (lf 9372026966613175435342) (lf 110511187435657) (lf 110511187435657)) (node (lf 102266796662930) (lf 6272586621870053474326) (lf 102266796662930) (lf 102266796662930)) (node (lf 16711885013) (lf 9224434984231558283314) (lf 16711885013) (lf 16711885013)) (lf 3506497)) (node (node (lf 1728659) (lf 909815645750247450) (lf 1728659) (lf 1728659)) (node (lf 9224227824150619963546) (lf 8707809041183276679190) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 761937) (lf 3539327)) (node (node (lf 50031738740763) (lf 141300398407748) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747289221) (lf 1125984577426145306) (lf 117111747289221) (lf 117111747289221)) (lf 111225898279995991998988336) (lf 8043708243428550230044)) (node (node (lf 101166882300068) (lf 909801896485896200) (lf 101166882300068) (lf 101166882300068)) (node (lf 14027448525) (lf 1126010965704917030) (lf 14027448525) (lf 14027448525)) (lf 1056893) (lf 8855355985369596788782))) (node (node (node (lf 13624369291) (lf 9372063014101892137072) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 738672809240461334) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 9224434997425697816650) (lf 122610245066955) (lf 122610245066955)) (lf 3227987)) (node (node (lf 12147957893) (lf 1157554857613033508) (lf 12147957893) (lf 12147957893)) (node (lf 16980091053) (lf 738675003834531866) (lf 16980091053) (lf 16980091053)) (lf 9445732885817342951584) (lf 9372062961325334003728)) (node (node (lf 85837127663781805736280076) (lf 17247879272) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13490495625) (lf 765702104525652004) (lf 13490495625) (lf 13490495625)) (lf 138555110105268) (lf 7527109338470707314718)) (node (node (lf 24741897609229) (lf 765686711362863112) (lf 24741897609229) (lf 24741897609229)) (node (lf 119861130461395) (lf 7919747110) (lf 119861130461395) (lf 119861130461395)) (lf 3547567) (lf 9297996782744185028662))) (node (node (node (lf 112711552835717) (lf 1157554855733985288) (lf 112711552835717) (lf 112711552835717)) (node (lf 8120639513) (lf 1125982378402299926) (lf 8120639513) (lf 8120639513)) (lf 6241869853) (lf 3178857)) (node (node (lf 47830836387863) (lf 141303082745894) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325167) (lf 7748398207562563272730) (lf 17114325167) (lf 17114325167)) (lf 1007691) (lf 6346391615862070296604)) (node (node (lf 8191210140627843104918) (lf 5682227753418909384712) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535388872717) (lf 801734195516096550) (lf 44535388872717) (lf 44535388872717)) (lf 1153058410180837560) (lf 7379517376979811090472)) (node (node (lf 130304812884109) (lf 909801899438981128) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704470319301) (lf 9224254835848416624682) (lf 134704470319301) (lf 134704470319301)) (lf 3440925) (lf 8855419040162426601526)))) (node (node (node (node (lf 319497) (lf 9372062992111659581512) (lf 319497) (lf 319497)) (node (lf 11879686289) (lf 7453250294686092181516) (lf 11879686289) (lf 11879686289)) (node (lf 14967038103) (lf 7453367409167124955186) (lf 14967038103) (lf 14967038103)) (lf 3227955)) (node (node (lf 10035244966473436856328) (lf 141297311350806) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 105015911276715) (lf 7748515298953851863062) (lf 105015911276715) (lf 105015911276715)) (lf 14967070935) (lf 3506553)) (node (node (lf 10330573028833030774792) (lf 909824992068845618) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105521) (lf 8707773014585280905242) (lf 2105521) (lf 2105521)) (lf 7584211023) (lf 6863008536317934354460)) (node (node (lf 98967590576260) (lf 693629116787933192) (lf 98967590576260) (lf 98967590576260)) (node (lf 14027448523) (lf 107759119400998) (lf 14027448523) (lf 14027448523)) (lf 139105067245789) (lf 7600977387255553949740))) (node (node (node (lf 900803498022609028) (lf 9372026969911710318676) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11363716799950966136868) (lf 7748326147769501958166) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16711884953) (lf 909834884250943556) (lf 16711884953) (lf 16711884953)) (lf 3195205)) (node (node (lf 12013756563) (lf 1062938033081122842) (lf 12013756563) (lf 12013756563)) (node (lf 4094074925) (lf 82470754910230) (lf 4094074925) (lf 4094074925)) (lf 1827033) (lf 5829873768000938803216)) (node (node (lf 120407194820755) (lf 141300801011786) (lf 120407194820755) (lf 120407194820755)) (node (lf 116561924366468) (lf 90166933110820) (lf 116561924366468) (lf 116561924366468)) (lf 140753663295664) (lf 9371927859933582409756)) (node (node (lf 828759099802157192) (lf 74774172975112) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14027432137) (lf 1098993765584617510) (lf 14027432137) (lf 14027432137)) (lf 2105597) (lf 9372026949020989390894))) (node (node (node (lf 42333143965709) (lf 17247830049) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633159703) (lf 738672810179985430) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410684874907) (lf 1126010965705277514) (lf 120410684874907) (lf 120410684874907)) (lf 3391829)) (node (node (lf 14295474309) (lf 93469293232166) (lf 14295474309) (lf 14295474309)) (node (lf 4228309023) (lf 7748371185964799000602) (lf 4228309023) (lf 4228309023)) (lf 66527500509225) (lf 6862891440528599253016)) (node (node (lf 8117414157133615939724) (lf 141304022384744) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 972891882211803272) (lf 7453367401470543560740) (lf 972891882211803272) (lf 972891882211803272)) (lf 69827109511255) (lf 9150422816960100646942)) (node (node (lf 90673421238059478307651596) (lf 7748434226463977652232) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1744981) (lf 7231925411090868355114) (lf 1744981) (lf 1744981)) (lf 3457297) (lf 9150485880549023481910))) (node (node (node (lf 7527046280383705464964) (lf 1157509776025010188) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711622839) (lf 7748398205363540017174) (lf 16711622839) (lf 16711622839)) (lf 8389369885) (lf 3408241)) (node (node (lf 5838921751) (lf 141303619682342) (lf 5838921751) (lf 5838921751)) (node (lf 499761) (lf 9002776804577094483994) (lf 499761) (lf 499761)) (lf 8389533805) (lf 7526983236581629083676)) (node (node (lf 270353) (lf 6272568599774962565128) (lf 270353) (lf 270353)) (node (lf 130306155323595) (lf 93465468026918) (lf 130306155323595) (lf 130306155323595)) (lf 69827377979451) (lf 9150404808059149271080)) (node (node (lf 8707709976289488437388) (lf 945830696458010632) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564368581) (lf 909820590599782442) (lf 14564368581) (lf 14564368581)) (lf 3195173) (lf 9150666024534118629430))))))
set_option maxRecDepth 524288 in
private def p22582 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aa432f46718baa19c425d462f8c5e1ace35a86b28d2710ec2bc45ef8d2617ba23dc42508f60fac32f86610b9e174434b85f70ae60bf40ac4cb3898e0d7a658c42507d532be10e82d1032607e264ac185123a133c1914c7182b208fc2fb869b0c5125c60c982d104a925a6198835e92c31294233494b9212241c191493191be2384191443988722472490c24701c924760c2812c91bb0b2446e490f8556074a46ec5b708fe0c0c0ac863111a71aa42fa487b86061a0c342863490c70fe41ed4855816a001a420c253033d04fe26484c306420c3409f8469017a05da41ec4c90986030c05f84689077134c2648007001e00241cb48398bfa18222e6c5cd0c8920d60d281ab035221ec46e800d033520ce007833a8fff003c00347eb802e001a3e8c5c30b82137426f87fe8c9f1a4c32740898b7e16f404485868f9b248422488b48f7b063c33bc5cd0c0d171e1b8832e8113234c2df85bd0b12022415585c7129a13d4487460b8b8616fc65545cb802a0e1c19f45c78b7e16f42c480890556132426188d308ce17042e385c98496155a2e3c4410b8e25a448a85c9079e194c2e2863d09de32c44b045c987ca13bc65945c78b8e13d448b45c7888231c42e185bf0a260dc41c284f51216159e1f28525879e126619783e198fe194a044c5bf0b7a162404484c90986234c2338441062a0c34491892905620f84495849907a2194c2e2863d0b8616fc27489270a260dc41c28caf123912664918499081a016429245358032001a292c0b109a6133c003801900160d7c28ec3a50691126644d840f12590f8e2e185bf196d0f8626484c311a6119c2df85bd0b120c5418682b100b217042aa85570653038c113c0cf000d022626484c311a6119c220857b0b7e16f418a830d044a162414682b101120f841f1894f044e096c4a842278b7e17042ab82390aaa016411285c306360c34113861b0c3a17142e3863d0c161a441338951065210344a5856b0ad20d1c1a284990346136c26f87dc893314bc29287ea86530f7c1d2836b06920dc41a58331065224c21f1c2250b8216fc1f183d1079e0f7c2aa84990b8616f418d830d04ce25c41d287ed0abe200428f87ee8933096c4b843e38b8216fc32d85cb0c4608b4115825b0472155c4b843e18b8216fc4a689690aaa155c1ef82390dad022626484c308ce089418a830d0562110404488c310c60a3402c85670b6614743e687bd07be0f841f183e5196624dc00c833d06961f441168ca90c36187c24c85c50b9219dc2f7813905ca16b435985d90cd212ec4ab853509c11f4612c8cad114d1f363e683cf0cb6172c311822d1926096446c88a7002e32b23e6c5490456188c2e5865b07a2157c4b5451d851a159c2a182250b8616fc2de831b062a14743dd88590f7a0f942a48cb30fa6140412a87ad03261e5c26d89568f7b0f3c32d85cb0c4608b412d896a8f77151c2a286d7845632441e7454b8cce196a28ec5430b8617042df85bd099e132442b885b09fe32cc19283e508162102044c4c90986119c1468225062a0c3415885670a8611042e185c10b7e16f418d87bb0c46172c32d83cf07ca13a428e87bd10ae216c28f85210a9620e43e087d106ca072404482550a2620b464a87ab0dae1f2e030888c8f7b147427483df0a86170c2df85bd06360c542a485450fa6216412a851f002e20ec1b287ca8a3b13a41ef85430b8616fc18d83150a3a14a43de85490a8a1f3441a825506ca005c3e5c513067e24d23dec3df0a86170c2e085bf06360c5442a88330a960d943e5851304aa24d400d833e8f77089418a830d05620a3426484c308ce08ac64987ba8cb319f432c47bb8472170c2e085bf0b7a13a43dd87bd0a3e148441e8cbb0f8120f611c85430b8616fc2de84cf099215242a3884310761f0c2058365039200642898cbc8f7b170c2e085bf0b7a215c2a388588f7713a411c85430b8616fc26784c90a3a14ac3dd85490a8e20f43de840b0392006428a8cbd833e235a3ddc2390b8617042df87bb1977072428a88d71973005c0cf45678ace253265bc1eb0a29159e11285c30b820c6c186826712a2096c116861d0b8e1a444a5856f0ace14743ff47ed8b8617042de88030ffe148c3f64cb58a461f9a659c5c30b7e258465589369963170c2df851306e20e1449b8caf87ca0cba656c0b1000d32ae1c2851299530f441168c918cb6199c3114c898352063a469c5bf0b7a162422e8c890556324446984f31241328600b8ca0994f005c07648d388ba16fc2de858919120aac64884e911a5329600b8ca380a2001a650c0070396067a64fc051039d327612c88aa99370fdc2aa494184b608b2469c28d0b8616fc27989410a2a07540f588d3191e251411d8c931933064464bc61b0bfb1a8c2fe4c958096004c0f4819f0106032c0034c93847608aa648cc89128632444a185c30b7e134c264832106360c5405b8c8f09da258428a81eb03de09540af839300320fe40764c918b8616fc28984ed12c1323e2e085bf07f61552310c67d0c413226644891509f6250a646c0470125322e0238082991313cc27a890c990f17042df82490aad321600a8c769907171c640c60b034531fe351863c98fb011c053809298f702ec0034c79801231de02380068c2b1a4c30a4c75883a0f72639c6a50c15225e4538203112d31c627484f51225) (ReplayFast.packedGroup 6 0x33740af815b03f9245e2de85c310021704401861109b61e0401c86cf00761bb43fe87d901a2134c264891719d60e5a48bc5bd0b8620041da85c1100610ac0be805b0eab0294323c5dd0ba2179c08f416981e216fc2de88050b66130c190830d08fe0b2425d8157060605a409781770ea9184606885bd0b8620042df880509a6132448b85050a061e643f289330c22191c1cb805b00e601e4367872302fe084c23f82c9047a176c2e785f502b124ce2de85c3100216fc40285030fca14143cc80d10b82200c267831f06360c5413a827704e61ff43c086ed0f8a064c48e80d703fe02c403580068c2316f42e088030fe216fc40285450c22155443c46118b7a170440187f1084a16fc40285450b6615cc34e85d30c221a642e885dd0b86200448b85030fca14143cc80d1063e0c543ec823d03fe06244ac81af0aba064c3c0423d80b601cc367817f0479245e06889548ffb09d413b878100761bb23ecc21104261e0401c86ce8c8f03442de85c3100216fc40283310c871f942818954847b0ed405240d18b7a170440185c30b7e133c2648513047a0344212842908561fc43f086ed0662102c06d855681a308f42e185bf0a26034427e85bd0b82200c40285b3099e132426186430a8615142a387f10f8a102c06d80e1064a0e1419886ed0e461f840be847f0592191c2e785f50d4e05542cc812f08ce1ff4225869f889a24ea323c5bd0b8620041d88647069d190e06884fd0b7a170440185c3100216fc40285b309a60c8418f86430e4605ec23f82c90c1e166c180827504ee1a9c35787810dda173c2ea867f0bf214e40ac83b1076a016c3f086cf007602ba321c5c30b7e144c28a80d109fa16f42e08803100216cc32185730d2e1a6434f85cf0ba2175435386810bd61f64376817d023e008c2f486cf11b7084c1da85388fb316fc2de88050b66035406987f10f8a11e435ac2c30b35190e13b82730dda034c3e2460f859211fc2b9859b0d2e12e635486a6847b16f42e08803047a1e0413a83c90b8616fc289851501a220142d986b50fe2190c46d89170ae6151c3e284b910ea17a4367802701b61bb22f4c4d306420c7c3ec44b98b7a170c40082110b82200c13a80d109fa16cc01181af0c1e18442e885d30d0217a429c84b907620ed408f87e10d9e00dc37649178b7a1704401842308521fd41a287e091b716f42e188010422170440182750b7e144c28a80d109fa16cc2698321063e1a6434e85d10ba61a043088539035e0ed401186cf0fb301cc05746b58a8a109423c857307d21ad434b46438b8616fc28983710a2a075406885bd0b82200c40287f107f60fe44ac89330a8e181e19786450cee064211ec5c30b7e144c1b8851503aa03442e081a5047a15542ab83df07ee08e40c5c1930315173630283e38cce190a11ec5bd0b82200c2e181a50b7e144c1b8851503aa0344402823d0f8a064c4ac85450fe20fe40c5c8d51266062c30385cd065d08f62de85c1100616fc06888050a8e2562068c5bd0b82200c2e188010b7e136c3c08ce50b7a170c40085c11006136c3c0831f063606f411e85bd0b82200c2df88050b86200426d8781063614544b887c50a8e034426c87e1006a00ec46d83e311fe336c66789170fb1236e2de85c1100616fc40287c50a8e02dc072800700ce335c46d423d81a216f42e188010b82200c26c87e109b61e0406182370466170c2df831f063614542898193037e00d400381cb00d632ba068c5bd0b8620042e0880309b21f8426d878109fa16fc40285b3063e0c6c6738ce9044a145428980d106621fc42a2847919d606fc0c481930f8a0b0c139823d0b3618a434d86aa99d716f42e088030b86200426c83570fc103462de85c31002170440184d90fc2136c3c085bf100a134c26784c9062a102c1af87f1006a00ec2a280b501ce034465b45ed8bae17b2674cce70b7a170c40085c1100613643f084db0f0213f42df88050b660c6c28a851312e21f142a382c319d20c9419887f1084a11e42cd86ab0ba219841f54ce98b7a170440185c3100213643f084db0f02134c26784c908160d7c01a803b01de03ac03c8cdc99cf16f42e188010b82200c26d87810b7e339628a85c10b7e0c7c18d8557032606da671c2530aad338609a89738b02232a495c47f02b1245e4b98917052224aa46bc913111a075c46b4cdf8b8616fc28a4cdd89920c8418a8cde99af16f42648321062a335c66e872319bf02cc0af4cdd8b7a130c190830d19ba1f6405988c502621d54058817699bb02cc05a8cd911fd335e66b8ca291b7245c44785bd063e0c5466e88da82b7015400340d18b7a056c66580d10dda16f42698321063e0c6c005801710f202bc3678027036a1e0266ec1f903ae1e6266dc8ff19ae333466cc315061a022415a4cd7802e23fc2de831f0636236c0058879036a069c3c04cd5855a02fc11b414d809e0532669c2ad0289334626984cf002a00241af4ccf8b7e16f42c38461011133360608ccb809e001a664c5c30b7e144a663c5bd095a135a38bccc7057a0ae438b4cc78e260b1c3974cc38c4e08fa0a4c3d908cd051e0a48005028d32fe2508cc3197d33161988489072515062e1854099871204241833e998318c41814cbf87720d5426b462f8c5e0c0a65ec193037d32ee2eb86748c2f1aa430b4cb78306124403c815e8d6b)) (q (ReplayFast.packedGroup 6 0x20ac01c881909b2256442f842900120d4400385bf105e16cc3e4855d058609cc2b98697019a173c39a85f5125500e66648315063e020c0ff85bd00b6008c2e0882d0b8620ac01c803b0da61bc40bf8213076a029421582770c8d00d60418cc90b7a170441685bf105e170c41584c906420c7c18d83150f4214144aa84d909b620643c581bf004600e401a86d3035e1cd403f88d719ba056c0af407f8b8616f441586d3076a33242df882f0f42141443082c7041a16cc02d807f0bd20294025804d0092176c1bd85cf0d4e1652041c1950026020c0cd819503d217042de882d0b8620ac041878b09b6332448884ef12a9020e0ca80130b7a170441685bf105e020c2a385450f92209c0c980e11915020e0ca801300b606242e085bd105a16fc41784ff0da6011c3408735010611fc16481930f9209cc341c17b18e11a060ca8013199216f42df882f0b8620ac03887a10a0a21044b144ff999216f42df882f0b8620ac27f81930f421414129896289ff170c2de882b076a084c0bf819500b606242e0882d0b7e20bc3e482c304e608fc31385cf0bb602820cac1890b8216f441685c3105613fc26c84db10321e2c32686d3032a05fc34081930f9217042de882d04e616fc41782c30b8620ac26d878b09b2206411f86270b9e17941cd802300761bc4215811e8d0306542de85c3105633242df882f0f4214144b1866f84a632e20cac5bd0b8220b42e1882b09fe136440c84db0f1619343698cc90b7e20bc2a385450f92209c0c981950f4206bc07087348c9b134c190831f007202ba321c8f70c27099c12d80d089ff33242de85c3105616fc41784ff12a91846195860f8b9a06322f4c5c10b7a20b42df882f0a8e15143e4882701c2036c39a86f102f611fc1648159085609dc08f85378bea1aa42f2437b8af616f42df882f0992130c18a830d056e11ac404858110510d4618f831503fe012c0fd41af829e0754282805d010a22320c5c5c30b7e14544b2825f11ed05a618f831b036e06f4006800681a3170c2e085bf0b7a16cc402880110060dec3f083b10852136430786ed02fa09dc0d78799041a141429c86810ba2179c08f80d100b616f430786ed06f61f842698321063e008c01480af0d9d03462de85c310020dec3f083b10b82200c26c85bf100a06bc3cc85050b66083429c86830ba619bc31a86810ba2179c33f85cf0bea062c06889630a8e1f1430786ed04ee05f429b842901c2046c0b48722835f16f42e188010b82200c1bd87e109b203442df8805035e190a11ec04b000d06be2de85c11006183c376827702fa0dec3f084290b8620041d885e9035e016c03c80730e461b3c109823d0bb617742ef85cf0ba2174c2fa85e70c6a19bc0b4811c835f17a42de85c1100616fc40286110a8e1f1430786ed04ee170c400837b0fc2136421483b101a2134c264831f062a0e5c0ff83250312064c1a887810c9a08440d785d70c2518462de85c11006183c37682770316170c400837b0fc2136421483b101a216fc40285b309a613244b185730a061a743f285d30c9617a41a88611064a0e5a2f4c5bd0c1e1bb41bd87e1004600a42f486ce8c1f14dc2de85c310021704401837b0fc2136421480d10b7e20142d9831f062a1a643f880db01aa1f1439182c304e615cc307869703fe173c0c48cc28fe314dc2de85c1100616fc402854701b61f1234cc5bd0b8620042e0880306f61f8426c80d10b7e20143cc850512a9184602d85bd0b8620042e0880306f61f8426c8429076216cc13b85730d321744307817d0bba1c8c03886cf04260292307c05b0b7a170c40085c110060dec3f084d9085216fc40285b30c1e184428186cf00e61f920c5c5430a6e0f7c2de85c310021704401837b0fc2136421480d10b7e201426984c912aa141428187990fca1fc41cb805b00e61b3c308827504e61e040c587c48fe3102429bc37b0a6e194600c833c8a6f16fc2de88050b82200c3f885450b8620041bd87e109b2034426984c9063614dc3f28391072e013402d87d912c614143cc807300ee1b3c328827504e61e043e2885512e114de281832712690dee06885bd0b8620042df88050a6e1f94281837b00461704401831f0636255426d81bd0f0114de1bd802309a6133c4b485368ffb004400345378b7a170c40085c1100614dc3c084db04ea0dec01180d10b7e20142d984d3099e132418d87f10a8a109423c85730d2e173c32f87fd0a0a1e642f486cf004e1bb448e80b107d60c941c88397009a01dc00347fd8b7e16f440285c110061fc42a280d10fb2258a3fac0b9000d1f662e085bf0aa91a1e02680068c2316f42e18801076a084c0bf85c1100616cc30846518b7e16f440285c310020ed4109817f0b82200c2d98545084a18462b986990ba21774050453786f6008c1cdc31f063606f21bdc0d10b7a170440185c3100216fc40284d3099e0c7c18d861109b61e041bd887706be06fc28285030f321f940c983310f8a15742a3887886f716f42e188010b82200c30884db0f0203442df88050b661f643fe803b007200d437686cf02fa10ac1da89170fca11f4281893300b602942ed85dd0bbe17842e785d10ba6175432885e70cde1a1c1bd811d097614dc1cd87ef06821fd42088964926716f42e188010b7e201428180d109920c8418f8315111a017c03087230f32) (q (ReplayFast.packedGroup 6 0x17c097802b072e10241fc8469129e112c427410b8b7a170c269831f0642027c05786d50d4e197c2fa85bf10b20b2423f817b0b82215c2d984c90a8a10942cd84fd0bbe0fac02f8325072e00aa083c5bd0b8616fc42c82c908fe05ec0ac40c58b7a170c0bd85c110ae179406286f3085609dc08d40c58b7a170c06287cf0b8216fc083810101b615544544107813e16f42e184d306420c7c08386d5024202ba083c5bd0b82170c42b810b108e17ec0bd816b05f609c406881070ee2126c0b6416b8d2e16f42e180c50f9e170442b810b108e108c1d986310bf616fc42c82c902f616cc18a830d0606031c08080d70ae2158c06881070ee2001c24d82e105b61efc40a822f039a0ac4097816a8767170c2de820f04161e4c3d481210a0d042e2de85c3018a1f3c31885bf10b20b240bd809f0b82215c2d984d306420c7c084810b0ee2034413882df0606048405786d5041e082c3c985070f5103162fd85e50b7e16f42e1885902f6170442b85470d9e1bcc06284b508461094423883f01920ecc084810b0ee2034416f816c8767027c45480d9005a10241d940c58b7a17042e1885704e616fc42c85470b661a5c2b985e50d9e1bcc33586830b7e16f42e188590b82215c2a38239013e0c7c18d8315061a031464a88a900161574016840901920ece3238006818b16f42e085c310ae09cc2df88590a8e08e4164847f02f6053c04f85b309a613242618321063e0c6c09080b1015e1b5402f802b0da6207406a83b3037e12ec0c48017194e001c11f86470c520fe42e885f70d5605542cb812f088a0312369c4d3099e0d7c00c833101d91a0e2de85c10b86215c13985bf10b2151c164847f013e0c7c18d887d0d0604840c48867037e06b43c946cf84e605ec215811a8d6b04cc4b946a98262205234ec5c10b7e326a319c303023a18cc2f3c69b0bcd1a6600886918166001a315c633060506d61498814813f027c0da8047195903162bd8469109d027e0da85bd0b860314379809f008e001c2e185bd09860c8418d830d016602d40bb82650ee203d406845d786360c5405a8254836b031418f831b002600240da8cd1032909862c0884e813f175c2de85c10b86215c06286f304ee10ac0be805b063e0c6c13080230012029c08e86d5007a179c2e881b70bba07a404f820b0f51098643588950b8616f418f831b113e06f413045d7912a170c2de82c3112e1efa161c31f061a0822130c1ab0f2504160be87548207179c34d85dc818b0b0c0628478820316fc2de85c310b2170442b85450a8e20fc06d87ce818b03c42e185bd0b7e21642e088570b6604040628105020602ec05e80b90ee21d0442380d10846158c13882df118e2544496813302621eec40a857119b21a8413085d70c5511e60088c7685870c7c18d8315061a3254004805b008e001c19085bf0b7a170c42c85c110ae16cc26484c3061a02cc05b80c9018e03140bb883f0f9e15743a0877108f2151416188650bbe23142fc81330baa213c357868188d215ec2cb464789a6132402983928c8713f41cb45eb8ce617aa2f4c053000d178e0598cca8bbf0b240ac45cd816e0f62284c5470d6903562e185bd01aa136428440d58b8616f406a881c8a0f0c7c18d8cbc8077136c01d45038ba6177a27fc019067d11ee30e82118d4a1a42016c02d0fb106be451892706360c34134896501c30974068402d873611ec06883fb0056170c2df84cf098603840168421042103862e085bf19c500b6041802d0162002c01585c30b7e144c0d780e1019911ee18d830d04cd08460ad82110a2606ba1a8c12101620452108c5c30b8216f41a840cd8b8616fc2de80cd042221621cdc5c10b7e17220d7c92712ca0c6c186864281a702bc36a402d8a8600ac2e085bf0b7a16cc26984cf063e0c6c18a830d06be33240168c9501a602c41cd84ff0a0e094c06b80db0b9a140c42d88210e8a06bc42184d902f6016c193847a8a0f17042df85bd0aba03640ce85cd0a06141c07087ac8b9b170c2df85bd10b2038406644ff89a6133c1af85c30b8216f427f895510ae2074284c4df0f2500b618f831b037a134c267835f0b8216fc2de819509fe140c42d88210dea1e5c26c802c89ff134c267835f0b8216f44aa893510ee0d3440f80d589b61e22069c5c10b7e0354069855c86f716fc2de85c110b6170c42c84d3099e0d7c41084d9005221d21a8c3510a06215c2b1884686a317042df85bd10b6158c42442118a0e1eb20d7c5bf0b7a170c42c84d306420c7c18a80af03fe1b643d680610a0e2232066c5c30b7a03320cac5c30b8216f442b86f30f26207426f802d805a21d20adc92d193a240a066c5030a121ea2065c5c10b7e0334065855c810710243ec407180720caa036c32f007317340c740358bae178a015c083199217042de882d0b8620ac18f8315006a07fc01c878b09b601c4668800900da206443a802b0da501c60388083199200d4070c351000d01c62e085bd105a170c41580390f16136c42f821104ea332418a831f010600d40ff805b0b7e20bc2618321061a000c05980b1117a227c0bb876702c6237439a8071018a1b4c01e86f10077009c43a4039806a020c18f831b037e00e4664831503fe00241a880070076031c03fc0a7007d00ee0418cc9062a0c7c01a81ff00b60c6c0df80230bd217042de882d0b86) (ReplayFast.packedGroup 6 0x15c069c00b000d026601b85c30b7a034c4278463008203c418f831b062a0c3464a86f301c620f409f877101ea026406840e38b8616f401b812f01ee038c41f40f78b7a17042e18857063e0c3418a831b008203c464a86f304ee10ac2698321013e02bc36a85bf10b20b2423f817b099e151408581550b9e17dc2f285d1023e198401483eb103a0c941af40e3806e015c00383df0b7a170c18f830d062a0c6c02080f1192a1bcc2698321013e02bc36a803701a6213c22f80e3103a00a4433887300be0f3c32980190b8a21bc31e832e81c717042df84cf09920cd420580e30aad034e220803700ae03261d2836e81330c6c1868264806f0d8402080f1013e170c2de84c306420c340bb8771006e213c099849710fe026437985bd0b82170c42b8277085616fc42c82c908fe05ec04f85b309a60c8418f81550bea173c2f2866b023e12ec011809b01a502662de85c3061a130c02080f1064205dc3b88497026616fc42c82c908fe05ec18a810102aa23142f985d90cca113c2bd8581102a0e6c15a40378b7e16f42e18859059211fc0bd809f0b66134c264803701921bcc0808155118a17e401685d50d5e166c04c8642819300dc2de85c3061a130c02080f1064205dc3b885bf10b2170442b84c901ee03d442380d1019206d441f83d30b1211a20dac5c10b7e0c6c18683df0a8a23142ae824b04d1032602085bd0b860c3426180f1064205dc3b880f501ee170442b842b006e11042df8859059211fc0bd828d02d620fc2a288c502aa157412585f7116a1744654809d8cc20fa201bc5bd0b860c34261804101e20c840bb8771062a05940988815019206d441f80370af60adc02c809d000d06d62de85c302d61bcc06c80530192001a0b5c5bd0b860c34261804101e20c840bb8771099e03dc423810787a61082064c5bd0b860c34261804101e20c840bb8771026220540b284cf062a02d415a857b08ba00dc41f80c90de603dc2108846806f16fc2de85c310b20b2423f817b013e170442b85b309a60c8418f8545084a165c35386ab0d5e173c2e885d50bca19ac33085f909760fac2ef837700560d9441b83ad07561b5440e80af0c9a00dc01187930de609d408f409d8b7a170c18684c3008203c419081770ee205940b18107107e16f42e085c310ae109402080f10b7e2164164847f02f6027c2d984d306420c7c18d8315061a002c0578c9502161b5437985cf04ee1794318866b023e0c0c04e84ba820f16f42e1830d098603c419081770ee217042df84cf0992036407180190de603dc42383d30aae102a062c315063e07e42e185bf0056146c06688d681330b2423f85b30992130c2a1869d0d0101062df85bd0b862164164847f02f6027c2e088570b660c7c18a80c50b9e17d43538041020e13f4284859b0b321f3c2a185450bae20fc0718155025e02643d481f9000e15ec2df85bd0b86216426484c300b2072c0b540998b7e16f42e1885908fe03142e780410b66170442b86a7020e13f428487cf0592166c2a18545107e038c2eb81b503aa02640034107818a173c2fa8107044e16f42e1809f062a0c7c02081ff0f52132426981b5072a0c8402e81db03ba1b544678891015e016441d81d1017202ec66c88cc844f16f42e1809f062a0c7c02081ff0f52132426981b5072a03142e786a70b7e2164164847f0b82215c2d983210a1222342cd88d70f9e01742a180590bae1b5441d80ae836b010404f85c30b7a0c7c18a802b199207fc3d480cd00c62232020c5bf0b8606d4020851282d7205423582608083170c2de85bf10b2170442b82c9018a173c353847f0b6606d427e859b0a8a20fc28487cf008205ac006809f0662191c11341b5808203142e7865f0b7e16f42e1885908fe027c2e0885709a613240da8397064a0cc441f8545196108fe02c8006836b16f42e185bf10b2170442b81b50a8e1f3c0b580c50b9e08fc015800d0bea11fc0bd809f063e0c542ef8063019e1ea465181fc836b05ac02080c50b9e08fc015800d0d4e17d42df85bd0b862164164847f013e16cc18f83150b2e166c06681fd036a017c36a864d00a2089c0ce41b58af616fc2de85c310b20b2423f817b013e0c541868157111e04bc64382b5036a221211fc02b0d4e16fc2de85c310b20b2423f85c110ae16cc41f8545084a166c32f85f508fe05ec2ef837907d501060b5800d018a173c353865f0b7e16f42e18859059211fc04f85c110ae16cc26984c9103a10a4020883f0a8a166c27e833d072e00ac19383ea839b0e54066802a832b013c3fa40998b7e170c04f84d30992014c28a8394808305ac0068189018a173c31385f50b7e16f42e18859059211fc0bd85c110ae0c5418685df02aa04bc0b687cf00821b5404c8247019e05a4028808705621aa43b8409981b6010a020c5c30b7a026402e80410f5105b62a38273047d01060068193008105ae06285cf0bea16fc2de85c310b211fc0bd809f0b82215c2698321063e02bc36a810b107e05ac2a387cf0bbe01743d4819302da036c0ca416d813e16f42e184d3063e0c8405786d50b7e216423f817b018a173c2fa85df00be00ac085883f099e25a20b5c5c30b7a03142e7810b107e1a9c2fa85bf10b20b2423f85b30b2e166c27e857b0b7a170c269831f0642027c05786d50b7e2164164847f02f6132426185df02aa)))) (q (q (ReplayFast.packedGroup 6 0x1c059809b816a0ac440b85890215010606785bf0b7a0c84264831f062a20bc66481fd0f5a026c0628063001a01043a240cf8b7e16f42e1832109a60c7c18a80af0db2033c07b851303f903de2de85bf105e1eb4030809a819f134c18f8321015e00ec264830d0726014c1d28209012500ee19285bf0b7a170442d80290b660c8426484c3062a00ec41083b109b210a41a7885f0c92192c34d86850cda198c07b80cf190a001c445804f00a622f40af893f0e8a054c25d844310a6119c1e483f907ce210a067c0b5019d03de007801b02b1033e01485bf0b7a170442d803b1042136407b80cf04ca00a42df85bd0b82216c41084d9035e336447941af917a24942df85bd102e0a4c4af808911e500ee2df85bd0b82216c014831f06360d5c01d84db035d00ee1ab85bf0b7a0c7c18d803b035f06f43cb40cf924a16fc2de8315061a013c02881ae8077056400d85bf0b7a170442d80290642134c18f81a5033a066c0df86f500761b640578073190a033c19f41bf8b7e16f418a830d00ca091c0278051124a06be15888bd12220a3c40b41598b7e16f42e0885b00520c7c18d8315037e1e5c26d88d501ee006405a8007190a014444581f91222075c3d641018c1e0cb207ec011047903de016895911aa16fc2de831b062a0954492823b0fa5035e33985e08197084c1da80a0809308e42ab402d805a0122063c4090ca100de232846906ce1a42016c02d006d019606380d7000d00b601685bf0b7a0c84261830d002201ac03280a5800e02dc05a80b100d305dc07e4065805a01ac34c4049805a00dc008805b0b7e16f402480cb009601340348065014a1eb4420810101ee24440ec88d4820303dc66f895481ef16fc2de85c110b600b401484d309920c7c18d84db09b21e5c41081bf06ae337c1c840a58a8600a42e085bd0b660c7c18d81010e861c64362820d058e14140bf83b501ee1a9c35685cf0ba6176c33f8619014a236c0f0802309b606240df8710820300b42a180290b8216f42d984d3099205ec23f82c902b209842fb84fd0a0a17441c887ab0cc20c942048cb10f45032e2a180370092004402d85bf0b7a16cc26484c306420c541868007019602dc05a80b102ee337c0d787ad0e320b240bd847f02b217e42ea86af0b2e15ec15a8469020106be18684c3064205dc01485bf0b7a06bc28280fd8ee616fc2de85c110b6133c261831b061a1084134884901a2158c07e88aa84c311fc2ef82610b350126024869884e71074089409b8b8616fc04d802a84e3003c1ab833a84cb02cc3f542618d5e19cc2fc422789a6133c0e6c35f069106d619b83968327170c2df8515032500de2e085bf0aaa155c01b8328832723ec479853311ed0336066873f0e6204dc38640cd819a1d8c099881282db0e941b5416b806202ba0aac24b0469053e05e8c748217042c0a78293052a24220a7c91b051e24ba01bc053006d042e45988cb052222d2080c5bf0b7a1eb43a787a70d6a1e7207bc5bf0b7a1d142d984c90986166c2ca84750af611ac39f40e390f614e2066c13502621dba04fc5bd0e3616fc2de87c30f7233843da408391e6256c12d8924806f134c264802d01060e4a014c5c30b7a13241908315013e00a43a08cdd02be00dc04ec00b199502661ab803e806f00dc2de85c309a60c7c190809f015e132418a80290e82057c027809900320e4c1d2836f0276024204cc5bd0b860c8404f84c9062a00a43a0804182be013c66e8006806f16f42e184d3063e0c8404f80af0daa00dc66484c9013e0c5419085bd0b8600a43a0815f009e337418f87eb03fd00de015809f0b8616fc2de87a90a3603343e54029813e16fc2de85c310b2170442b84d306420c7c18d8315061a01040788099015e325436a86f3005200ac02f8867004e1e4c016888f0a8e1f3c01b809b8a3603344464037863e0c540c98cc903fd00a62de85c10b86215c18f830d062a0c6c02080f10132325437982770856134c190809f015e1b5401b85bf10b20b2423f809b0a8a20fc04e8cc5103a00a4071409b8136134c04f803709920e4c00c85bd0b860c7c1868315063601040788099192a1bcc19080af0daa053c43c888f0052009c02e881d0f261ea4662850701dd026e269809f006e13241c9839509fa16f42e085c310ae0c7c1868315063601040788099192a1bcc13b842b064202bc36a85bf10b20b2423f817b0b66133c26185430d3a166c35385cf0cd61a5c2b88421108e103c208888910e6026c25d40998b7e16f42e18859059211fc2e088570046026441f809d02021bcc21580f681c705ec0714101813a00dc2df85bd0b862164164847f02f6027c2e088570b66134c264831f062a040406d87cf02aa17dc2fc85d10baa18a4357816d0b36062427e81ff0399027601b804101e2027c2e185bd09a613242618321061a04bc0bb87710266213c233816b0de6040464783f9111e24e44a2839306e600aa04cc037008203c42df85bd0b862164164847f0b82215c2d984c909860c841868545084a026409781770ee204cc427846b08ce15ec1e485970d56174404e40998b7a17042e18857084a16fc42c8545006e0b2423f817b013e16cc26984c902aa17dc2fc85d10baa198435783eb0b360c941c9802b005a0de44474037806e02cc04c40f782f609dc071c11f0a6e055204cc099006e) (q (ReplayFast.packedGroup 6 0x24412f806f01d20ccc1cb415b85861324261809f005a04b4235815b063e00ac26984cf06360c344818169074a08f4003836b0326089e136841d07b20d2419b800b06bd064e015800712b6170c2df832109860c3411b82330392145441a896501b614cc0bb88ab0efa1d1c04880f5005e1ba2014c15b05861324261809f005a04b4235831f0b5204b4015831b061a0e9411e800706d600a4136841d07b20cdc0c5c00b044d00a60148237046603440e4819301b6097c0c58533113d056e04f802d05860c7c01584c909860c6c18688fb12ae001c096846b074a08f41b5820106e2056c12b826d083a0f641a48337069624dc113832b001a18fc46c86a5035232020adc02b000e027c2e185bf046e08cc0e4851501b60bec1a28cd102b60f6206dc41d022a036c1ec431f8992130c234812d855204b217dc31b061a09b401588fb12d6255c453816904be03a2161c02b01920b0c17d84f312910bee27882c2858f0b1c34f88ba858f112c22388b8858725bc27b894284eb170c2e087f90fee136c3bd42618b8216f4014885109b61e42085c5c30b8215942b0884510961e3c1a284dd103500b605a802d02160e9405b802b02160dac00184c9098600da085c4c9098611ac0608464805b00ac064830d0636099c18a8261018202f415a813f005a0b0c482402d821600b4148426184c20c3418d826704ea02e409f80d1056e24142d48902856f0c3418d8267027e0adc161c02111590ade06885a9037d09d613085bd062a0c3415a8275120a238c457890311de0a4c2d4844b102509d618a830d056a098418d82670b86170413a895f12ea232c4a98949125e112412d80d10ff21fdc29184d90fd20d0c3ed4275861a0c6c1338275052202c409f42918b7e0344085857f0ff509d6016810b04ea096c463844d128d09d63e6892284c30c3418d8267062a25bc47d896b1252250c12d820d129a030415a88c30526042a106c0d10b8216fc22387fb0ff215fc2af8ca88407170c2df8029109a15fc406418b8b8616fc28a818b114506d62e085bf0c46199c32d83cf07be155447f84e907ca23dc30588e682d7072428a415b89a613240da402f80220c84269831f005d0566482895f01d224bc12c88ac813f027c0ac85bd0b7e161c2c4802b063e0c6c18a830d1262022415681410286252c104891102d22464133809704b60d0c07441598b7a16fc04f85870882162427a828d06360c3447d896b0112333c156894d04ce24a412d8ca9081a103c13288a6827f080c44a815b04ba238a06ac1590b8216f401480d5041a137440f409f84c2027c015832109a6133c261831f061a08241d2836f06d6078404b809308be04fc210816a81c303844ad4265817205bc08c4261863e0c34104809f047b00ac19084d30992130c18f830d074a0dbc1b58093012e11a40bb813f083a05ae003834900de05aa017c02f015d03a62e185c101d21f443ee84db0fbd080e0ad825b04be226a074c5c30b821df43bf84d90eed027e074809f1236245401585c30b7e134c264831f062a24642d48029122214cc48985130a2a080c05f800700ee0e4c00d81f88407246418f830d06360c5449886131295027e07484fb128623ac101831f061a08244a4802b0b8216f44a385a900521f0449f809f09b602fc0b48774841b17042de80d50f2903864ab889f124a16a407041e182de025a04fc31f061a082401585c10b7a1324261831b062a0acc13381e10b5200a43e0809f09b611943ba80c102d1078647d892904b60a443d741bf804222aa0d7c1d50a29056618d830d04ce020c068412d80560c6c1868235046e09b40b7800701ba0512085c5bf01a21f542be87d6805b160c2c0802c81ef004c0cd40e98992130c18f8315061a0adc23580f701d2246c48a820902162462074c4c9098611ac18a830d056e16fc27d894911720a5416180e9013d042e2d4809e81ef03dc48a84f3121903de27d8943040623aa077c0150675027e2de802d0f7216043da402b813e014c028802b09ea250a074c7b10afa1eca04fc05109f600aa045c79b0afe1e92015c8e109920c541908047009e057c45985c30b7e00ac489851301ee0e14486891509860c7c18680890412246c15b846b089a03a402785bd0052027c0668527011620c2015c04701ee00040298915063e0c5427e81fd1106134c264890d072a0dd419d80ef068600ac2e185bf0216208a077c0ef1221042e291879f0a0a209207bc0471216134c264831f06360c54186888300a624341c983730056245449889190b52246c027808881df170c2df8513122600ac18f830d122a14cc29782090f6d03a62d48918819f128c2d840c5877e120c26b40a58aa6122c2d0409b81860f72034c2c90b310196077800301d1010625e84c1072900ee21784a70772135a016c02d008201442df85bd0642130c186800b000e02c405b80b5016601a2016c4d3099e00ec1af809b0b7a16fc0208051005a170442d80291042136405286f500ca02c43e9800701b2210c2a48958813716f42df84d3063e0c8404d80af0db200ec267831b025a0dec37a40a58b7a16fc269831f0642026c05786d900760dea04dc04100a216fc2de832109860c340088699014901060208011008e16fc2de8315061a1a6404d80068083033c00584c909a600ec020839300a616fc2de8315061a) (ReplayFast.packedGroup 6 0xb9c2d444ad85ee12b200dc0590c4a006c19f836d0aca10d425084810772135a217c49f085d18be0f5851881ef004c0f480f70c5e18e40cf46438402073a31dc1d1039e066c0cf8637059618ea31cc2cb0c7118f6157858c8c770ba431cc217064518de0cf8281033518d61e785d5073518c600681b3033918be0f4801301ee0a040cf462d878a097a314c48909ad189e02881d08c4b01641b544ad895a080a311c45d07b910be21780c48c330e4c28b461783da0a6c0e8461387060d5426b460f84f6087416683228c17005c0c18185016a24822fdc01901cd17e61dd821b04bd17de28c85f58a2a0f0412f44a7885a129c26b429588ba0db20a0c2eb094a05040bb4219815e086464f41df88620782083c42d020d055e23f84b911a6185c1908157052a077a2f9c38506d510f6217843d022917c602581cf05d20742293c48309120f6a014c0290a4d108e0148422854f00a415340c58052031201dc029007517860148cbe89af00a426b432380520c8a03fc009024e01fa113c25f044e086c2efc1e5039d176e220815a8b8317043b645d982661cba2ebc3e30d1917562a5868c807300e419645d387ca0cd22e8c7330eca04c440345cf8dee1d3409a874887a70f4c23345c58e9603cc37545c3855e0742096c04f0259170640881310e7916fe05b88628b7b11241e745b387ca0cb22d8c621045116be05887fc8b5b15f43b145ab80b207422d4c05903a50226026808881ef07a407b45a5840214222d1c1ef072516861d285908b3707540c6459983de012c0e742c789720b1a2cbc055055e074a2cac2a903a51646026838d06d515e613f81e085a7057c16980ea8aef1204235457382ee02c42f44571816a15ae12382348acb006c19d4563803e1576010898089c715bc271454d812e02442a4c219015d151e2b685688a8b007c4f3453f803e265a29ec4b9198114ee00f89ea8a7300845c9453784ba08b2297c177012d149e1688215064514162c885048a3715bc273450984b6068a283c25b045114162b7854c89bb08842a044cf803e277a054c19f033602a426744db803e27f2269c62f02f9133e14081bc899310341a444c3849208ca25dc01f133d12d60598aea893702cc576444f802631da042c0c3046d02060428001010111362c6858905e6033a106c58f0b0e0b3c106426f818608d2135c26f060e09aa222c28f1281110e14689408853007c4d84425804229421fac0b707ea0f6a208c41107b5108e229845909ad1046001833e8817093c2ac44098b4e15aa1f5c25d07550fa600f89a887cf003c1ab833c866f0cdc34a43b382420ec60058042875708ec114439b8ade153a1bdc16f011d0a5e14b8234854f0a74153832284a309440cf437784760dd664c822886cf0f941e6435f8242039a1a7c2ad068b02fc11a43378a960f3219ac49907990ca622483d0806f120c01b402d816200b2017c057005d01a62db806882f716e42b9415782f6055a0bfc5b50b5505f62da85ac814305fc050411f82fa047a08dc17d023504760be811c864f16dc2cd43218b6e166218fc62d0c490c6e33385f0862b19f4345430d8d4a19e2181c6a30d110bee33a84ba858f19ac25d42c38cd212ea15bc63706050a4631a8302814705fc05140db89e2036a067c5bd019d02962df80a484eb1704349426580360cf2065c17f019509861df8cc4815f061c057415f8306057a0bbc18102ed097e2e1853e847b170c29e42278b8614ea106c5bf0b49080e2de85b083c317042bc41bf8b8215da0dac5bd0b5d064e2df85a2831716fc2d040d1809603420b4c2d5196d056e02c836e82b316442c6414d860612ec65d8638827f0c0c31d8638825b05bc048410b8ad6169c2c740e9817205bc0a640e189ee13e42758bfc81b713d42748c1681ab013c0f040d183de074204fc00b18f502261c3836a810715bc2b4402f88be0dba016c00701b2044a015c2a9046d00a604f85bf0b7a00a42c4858705560abc04488fb005600b422e84f311d500b622084c90986119c0da88ee8057238c14685c10b7e08b4115813f0472155c47f8c93119a02c4650402980561324261831b061a00b4014826702d2001c01780d107b20f7406a834901060e94132846a81070c3418d8267010503561a1833503150346186831b04ce0d1420e8083827e056407480e0805f00ac0038169061a0c6c13384c90986020c1d2836f06d611a406880d5120606fc0b7802e81ab0c3418d82670b8603542d4890512be24bc12d80e90fda0d142af8cb50fe50356186831b04ce23ec494895704b603a41a283330315020e015800702d20c3418d8267010603544b58903056e09940b78347005f0244017811081ab020c06884c909861194186831b04ce0354482896f12be24bc12d82b701d20d1413240d58b52036a068c30d0636099c06a80d1068a099409f40db91f624a44a6894304b60832041c4c9098611942e08315061a0ad4041897512b624b446382c704060a4c40784db0f05020e18a830d056a132426184650636099c041890512be232c4a98949125e112412d827481070c3418d8267058e0a44041810b04c100a6016809f0056134c26784c909860c6c18682c3063e04b4235815b005224140b483a5047a001c1b582270056001c4af85c30b7e0c8426984c909860c3411b82330392145406d8177115a))) (q (ReplayFast.packedGroup 6 0x82c38a8027028e1ca410985810a1e1ccc23e82ff09fa179425c80cb064104160c181870d86083c3878319063a008c0de4103885609dc31940d78306022c0c286e3030e1b0c01281510306061c04586c301ae060438281850dc60c64185810301eb03c407a826d0e41032e2bd84c5061606040c181470a82022c065872881af060c0458729030e1b0c0a3831d076a0eb42c0869f0e6d032e2bf81b50199022e0a380cb01ae041404581810306134a082c1870302051c06581310d9a009c0c185bb0b6e16043b6850b0a1a1d94040805f10b9035e0c38181028e032c09886cd04260b6c2c0408b828e032c23f82c1028e032c23f82c9011502862c7818a811705e406582bb1982041409f86b10522140c0c38181028e04c4366802709fa13140c1830b01ae0284259805d00be173c2e885110a820c842bd808a820b061c0c08147019604c436682bb004e13f40c183af076a17442c0850b0a1e15042e7805d02ad035e148814d0a06054c05040cb830a1bbc36a84dd085616e43678105030e1b440c0875b028e05e416d880d04260ed4065816305c20b7c08187b101ae14ca164c27702a10b0621581518daa1372082c147004e0bf417f82c502a20b04164879b0f8e2044286880d064e061c36883b5030a1bbc2688105084e10ac40581bf09b90c9e0c386d1030a009437742c7864e0ebc16340e384260ed407145938306061c3618729028e009c10582130e2a14342c0458b8a1615f22c0c18103061ce4098876889bb051c26e880e8a83051c0c081830b8113760c0818309b914ce0a3818103061f543a981330e3d059e12f8516828f059c0c08183028e232427888c085b7135418e825e856f01341c6836c814b030c13780a507b5059e0c9858e82370dc41b640278302060c0a38027117e046c27788b082cb131418581b482b308e42ad411b8302060c0a38027117e046c27688b682370164335408b836a022c2c0857f0edd022e2d6875a804f131418582030306009c0ac8137030204d435a87070116163c08d4159830e060426a831d02b21b240b380270b6a1b54356842b02f206040c181590df611dc0b28193019a125417d8277030e1b24012817b8bda047a0b2c18102b2135418e85bb02c9059e1da81658a821d720acc3130996064c0bd8183004e04cc35a872b0326022c2c5811b92ce25b4299895c804f056426a831d0da606140ac86ef0daa203c215827705b6060c39481870da206043ad831902f20c7410983b50236032c16082c502a21f1c3cd81050046009c65e87828237061437781870da206043ad816305c20b7c08187b10faa035e01180270cbe1e0a065c11b076a084c0a682b702a6035c065411b8426059c0b282b70bd6046a16dc15909aa0c742dd86d282b3060423f815902620b6c215859285b706040ac813108fe0b6c13b85938daa1daa16dc18103060b6c269c2dd093b064c06642db82b204c40c381810d9a135418e82db042615043b442db82f20564098849d057618ac2f3847f05b6047a24ec1810b761ad43b442db82b20604098847f030e0094366415982b2064e262830b040505660c181590e7a132c189817b8b1e064a0acc18103061c1416d847f057a1b5439d8277085605642db8183030e1b0c0c08705011613140bc84d5063a0c2c4b381b5019a12740bd85410e72084c29984d282f706040c18705093a16dc0c386c302f21ad439c8213076a04fc0a686a10b2605ea36ac4d106320782045c4c5061615ec0da808a8d8b061c0c086c904261d72356c18103061d7c099872c8bb306040c185d88b6b06040c181850dbe04cc37244dd8e7604c43b5447f8302060c0c286e702621b8a045c4cb062615ec0c981870302060c26a80cd0d5a15f4368847f0416084c04584dd101911fe0c1872909960c4c2bd8193102211fc16481810eb6127417285b509aa0c7436786c50da7150440646c582f2061437781870da2134418c83b5029a10ac36246cf830a1bbc268831904ee1b160f0880e8d6b135418e85408d5b06040c185830afe17022bec181030615f42ecc5d90ec11aae1c3801501120db42f0833a83ff08540ff43e1869610341f0455183ae063209dc13b090f121c0af410f821e12ac0bb41bf850a15440df46a9843e02ba201c3fd0806135a353c38506d91a961b683b706dd1a8e2ce858c8bff0c342ff469f8776097a27fc3f909fd15ae154856a8d3b0f941cd469b801a328a34cc207040a0c8a34bc0bf046a09e411b41cd897e13040e64693832208ac0ea828d03a1183e173819f0c1e0672345c3550679129e1db852707ba129c1ed46898be612841b646858b3a1a0e2c6858905ee033a340c0bf19a519ee0c3818306261354265831d0722020433d81fa8cff0a3436b467d8412023a33dc1870306004c03e467986320604185818504ce044233ac045007e00340db45298a52147c4234673881e32a2336c18703020242335c187030219a61d280908ccf069c30842738302061405e82728ccb06040c3808e8cc707540c8466184720192273c34d0ade0cb432884e687a7120424f83d2820709dc215811d0206028a32fc27b042e06f232dc44b079d03be1c380ee87c30f341f0832c8ca30f8c33d416d80a605b2326c04b03d20742325c3bd015d19261df8cb3072d17c60f481cf03a217c407b464783d207ac1cb463985de) (q (ReplayFast.packedGroup 6 0x186c32983cd01fe08a22c0c4f309f630522bfc46306d9055e256846302ad0b060108b7682a30b0422d845502a115f60108b8c866f103c12e8337010515ee2a58694897313bc25c42c186de0b041b6456b800a0f8c2a5811b865e046c1e7456189d22e0a2afc021175915460108b448a9f0f4465486550ca60a3410885fd18fe074426fc5690656075426f818c8a8702d40588a8c8a832a3c05e8c268a7b02c45474533951e02e458344158a6602ec20a4533951a02e4582446f88de030405e80c3147111ce05b84728a1f0a940e9450d816202dc53f450b816202dc54f4503816202dc53544b3816e12ca280c0b114f913860588aa889bb02c40598a3689b302c454344d381622a72268c0b315d112e62748bfe896f13a45d844b381622ad2257c0b701622a9a253c0b1155d127605880b31481126605980b11479125e05b80b114a9125605b80b1156d11fe0588a5888fb00845d944778162294a23ac3e50b7911ce05880b5152111c661680bb156d11be23780b901762c22237ca3f017e2a42236c4af02ed112e0d4855083670f940d940a7800a029c1b74439861a1382215c59b039d109e231836e882b02fc51d43cb89d213ac62543b5876a2fbc27a8c46876b13a42778bf085c702d452741b3816a0b8a0cbc1b3049a065a1d7c0b115010eb60588ac0871702c452743818162295a1a2c0b30162290a193c0b115790b76195863f061a0b74308432181622a4a181c0b114c90c060588a6e85ff02c454a42fd81622b3217dc0b1157d0b960588a5a85c702c454c42e18162297216fc34d035a18420d2c03f007a0d2c0d2861081f303e465442dd8a02139216dc2ab03a1029e00280a6859f13a427a8c08859313ac2788c64814f029c16384a501210b1e00280a718fa0244162c2f502ed0546026815109ae0e741b542c386de0dac24f848308d10b061d1815080730d340d6803880f7060c0c3807a857f09e41658254857b32441e642bb85de00a20a8c38102a10ae61ac803e85231614167818a84ef06b42734269830a060c0724219831e16c430141f783ee07c4191421383aa0a342d5420f8bfa31fc181818f065a137c2a7420b818608ca0e1c605031d06fe240848906d906ee11d8038837312641e541b5802203aa0c9c41507b105fe155826e82fb0754321417b88ba0a540bcc4a706dd05960e1818c82c70aa41a24157855e163a0a9c293089632a20a8c38b09ad05362348024828f17542a7413f885e0dba076c0e5087203b209bc36b06de0dc422085248237110408d4135809a1aaa07bc2e901ed04ce1a9861282630e14344411f817e15aa08ec0b101a5043e3548218820f06ec18b81b8820b014c3344103893e041a07ac0550b29038e178810e81af10dc0df40cd80a619aa065c0550b85029606183d881470d3419640a180b20db2045c38504e101a6001833c806b11bc25e846c804f004c0fa819a804b051c0c18181093a032c0a3808b006a04d40c08185030604dc36d82770856061c35f85b9004e13f40bc8583092a0b74012870b08ea0af419086af0d6219c409f83af076a082c37f87070a1e173a012c03505ba022c24a85830196051c09a8181030a060c09b86db04ee061c35f85b9004e13f40bc802508e61bfc28585110e0e173c10982b901c604fc26c86b70dfa05f40bf85230abe1c041a08702804b009c0a3808b006a04d409b80a105ba12542c185a7019606040c281830db609dc21581870d7e16e418c817906260c2c16182fb0d6617b40bf85610abe1be438180a3004a04740788068814706040c281830db6061c35f84d1098a10840788025023902860c1818703021afc1d783b50dfe142c383406984d2163c05240358116051c01a81330302060c01380690d460594066849508ee032c2da8277085616e426a831d0142097c0c081870d9205e43ae83b501e902860c08187004a1b2201ac147011616d40c381830d8200940c08183028e009c03486a302ca033404586fb092e061c3608543019616d413b842b0b7213f40bc80a301ae1cac01a82ff04161c4c287850d0e4a0b1c2ec4035830605e40c386c103021bec24b80d70e560b9401a83af0142162c39240d784260ed401a40a38302060c37d8147004e01a43518165019a0b9404581870d8216d406585b902f211d4239847101ae176439287270e5614442a982130e261c7415f80f3020501a6045814700d204cc2da8105028e022c034813303060b6c39580cb014616d2082c183030e009436040a3830e060c36083b5042609dc21580a30bba179c08f40d7830611d423985d90a161c9201ac2fb006a028a050c18703061b0427e8179096e0ebc392850f0a161c5c2ec813f0d620c82034c4d5063a035c045818103061bec23b81870d92032c0a385b504ee16e401384fd02f2064c066810500d20ebc1da83ad0eae1d743ac850f0a1617e42e785d90ea20b1419082e30a7901a60a3808b0302060c0668105092a1bec23b80cb0b6a10ac2dc802709fa05e418984cb0ce21abc03480a10bb1041618984cb0af6062c2be40f582f60bea06bc25f0d89032e0458147019604cc0c081350daa1d7a065c08b028e1b540c081830d5a04dc384408b89a20c6404581e109b9022e04580d70306041418081810e0a06143718319061610ac06580f50239032e04580d70b2615040c181870d86) (ReplayFast.packedGroup 6 0x3c42ce85b109e62ed40b5c005074a05b40ad837f0282089c0b580968b070a242c18b4716822d0c59f825d081e1ac40a984f3168a2d2437d85b1051a32a42f5c4410e3e056a2d8c0050d0a074a180c379071617ac36286cf0d5e13c421886df06021b8a218c3e504760e6c349868e86030a24180859d09e616c41d2816d02b60dfc1c4845b0862033426b8417069210ec21a85548863224c26b84010aaa10ec21883488a8f02c4569437986f203c414480050d121b545c08b870dd22e0c5bf840f09e21ac45c48b850b3a13cc5bd83a502da0dbc1b88441066a0f441ef86550aaa08442a346d5800a0a3c359825d081e32a4220844909ea03245d846b389ea2f5a344c6890969179e0588a4c8bcb02c4359438b8bca008438b838b0ce20a2400288f50be2179407883250bce1c422f2c717071619c419286d509e217941448325000a228456585f10bcf0e940b6815b0906116c1cb84cd077e179a36ac2890daa2b1a338c0cd05690e2e1c58289004219c238fc3a30bf119c600187270e3e13d45c38b7f0d621c4c5c282530b3a06742ad8557080219c2344c4f50d111c9e1128bcd17ae2f1c25a8b830166097420786b1051e13e45ea8ca917b219bc2ce844103e6161c2c682ed056117e62ce85f90d451c7e5e684f517010e2e058838a8df3105c392438b85121c7c1bc8717000a0e94066816d06de0dc4241837f09ba1be427a84f10db6116c00f84d712fe0d6c1a4840d085a10c419a83e50716094c2ac46f9888216d435b828f0df2096c00f845b19521aac26b840d0e4b0d6c1a444dd89ba13d434647238b3a156a1bcc37909ea1b3a38fca8309ea2b1a38bc18905121c5c38f80210e451c8660184f518b516562ca8bfc8e3f1c5c14484fb09e60084390471785121c7c28086190e2d1b4621b81e08a031b4427a85008e472ec45d784f50df62dea390cbcd0c322e0a38fc4f309f616d430c82890e351c760588a888e3702c4563471981622b2230cc005056a186426a82268cb70a4c32d8c9112811c5e0588aaa8c330c940018005056a07ac30c471588ce009230cc4cb09aa01ec30c4713971213c45c1471197a613c45e6470f89e22762385c70b0e1b30442788c0a8e1713e427a8c6a8e131c245fc84f718211c2627c84fb18a11c1e27c84f518dd1c1660284f117fd1c0e37e80e1182d1c0638084f709e631ba380cc5709e2315237ec4f909f6315a37dc8e9056a2cea31dc4f309e22c9a15ac003000a07ac31d414d8616132c18982b502991be627a84f90db11bd637a84f709e22ab237acab309e62b42379c4f509f62ab20acc159031d1bc6101858682fb05f40c646ef804229fa376c4e918b91ba6531825d170d1a4e0028677063e1a4a109c677063e0644109822a8d83096412e8bc085131b0414484e90dcf00842cf46e5816a2e32360c28909d2176a190c0b50641197e05a80b114f10a2605b82890cbe13a4309465f851213a42d2c0b70cbd0b7605b80b115750a2616e802105ba1b0412e840f09d213b42778bb117062f1c14480050a9f05b41d2837102b611042a742dd89d20a2436084ef09da1b94373825b000a16d417d81a902da0e941b8815b05ba11041a58349081a32a41e8828d0caa074c63985a48dcf13a436846e589d21b3a371c0b114ed1b7e0588a728db702c454546d981622b422ddc0b10b751ade0588ace8d6702cc524468981662b8a32cc0b315dd191e0598ae68c8302cc57242898512190401084e91685190627482e48bd702c4525428989d20a22181c0b506050a26144859f0042176e05880b5152d170635b832a8b3f02d45c9428989d20a221bcc0b114c50a2636082250bd60a24078840f04ba09ac27584ef004200141928b8317b21acc1bc8335003a0f7c1f289bf17aa19bc12985590ab618c40f081df0b3e133432387e28513170409785eb09fa001427584ef09da16d436886d50d120de4144832f0c8219641d285db079d0a26001800507be0f9414482fc8dab0c942f24289914a2b440f382530be206742ac855b0512078421f859f0da7057c03246d181622ab2367c0b114e11b0627486c08d9b02c456146c981622ac2362c0b114e91b065eb80b10d811b0e22083a502b51b060108ace8b8313a42e046b787a20d2c26445c1816212d401085c08d6b02c452f46b391f217c450b46b187ca0cda357c0b114d9094600e8a7083cf079c12846ad8162261a355c0b113151a8620782bd0a6d1a5605880b515351a3605885c08d1322942f88a10827f03341d2813f02d917060598a448a6714cc05d85c08a7b02d429e4671851207820f4c1e9033d19a60588a608b7302c42dc465f81622ae2321c01f139918ce00e89be8c57007401089b68bd713a405b85ea8c2700845de45eb977a02c42f545f98b0e17b61768202891f123c1cb446f804211ba2f5c0211571179e21083488bcb00141d280cd02da056c2f88483072e0efc1e18349021a04122eec55b0aaa176614281de8bab00845c145d194be00845a345cf86e205b22e1c68d07350e2e56684f5150d0b8e17180bb0715170651e80bf0a6516f654780c3154d16ee0598a468b7302cc51945b781622a0a2dac0b1150916c60588a688b5b0b2463345a789d231aa2cac4f518a912e627684b8896f13b425b459387520e8426b458b88c60ada2c1c0b315ad0f361f2823b041e))))) (q (q (q (ReplayFast.packedGroup 6 0x135a051c0a30bae0e6a24bc223015d1256005847e89270b540fc443b80161a420d8c1e30362066a124c24908750c061788300891b002c66642bb84f20b6c15d890e89171674351858909461204233447f81ca03ac246815e88fb007c4fc403588fa00d20bbc0bf017605da23ec46909061892236c08f08da024a23dc49302bd10ee30782348863156c2aa843b050a0782217c5170a260b5c0c5c48b031505e60bc836c88571204216849f09ad1026204833c884f1a94663836e84ff09e413f855688130cfc21783da83bf0cf419d842d0c51055e0ab81de879b094c0ce43af874a077a1d6c05700b22b621c5c2930b290e061b08326827f014c09f4379809a19aa1bbc4ef0df90cd6277870683cf005c0f3429389da16020cbc017032d0266007809883db015c2bf41df80ae109a0a9c05503d903e60ef815301f20a3c1498021064313cc5c1429382a6008407c8293051a03c40b58335068a0ddc35883cd003a0c842e8437789e613b402881d317aa1a145e6434589e62f6219ac02105d713cc5e34153866a157c0108bb516f6103c12e86b1051e054c23e86a1176e13bc1ef82eb175d0cd6028816b01a618aa194c2cd056103fe00e89b681f716742c340f9889203e409c85ef0c3e195c11680ff065103e607d80f883bf008419a8345003a0e94029816b06de11040ef828f01a626ca1a2c6b3170d0cd61d2815b088205b41b88335068a103c12e83d1003a1954329865d042231fc18f8569045215b411c832f02d60f7c1f285590aa21a6c4e0434580b205ac00e8344866b0e940ad844102da0dc402c816b066a00741a2840f04ba077c1e8828d0caa194c25a85aa868b034c4e1433581a600744dd411b87ca046a025c04b0be10c8634d89c286072474263815e8427002c651411b80b208ec109865d0c8a046a17fc4e917890bae2ce855b0aaa08e42b6822905c711ec2b442c18b3a146213ac4e917b1077e12e867282d70f240b541c3973213c45c9415782ae165a0d9c59d0a2505ae01b816b016a06cc010869509e2176a0d9c59f09e22e620b5c0b5006e0b0417f8289038606cc010803705820bfc14481c303662e5c207816b172a0f942e7833482d703c416085b10b3a05aa0d9c2eb000a0b8c1818321035206cc2b58605031a07540e883a502ca16140ad41b387be06cc2ce855b0aaa0a1413a81df0a390bae1448671016a070e17581c2864f18ec27b8b3685ff02d405882ff006e15f427986e685ff00dc54782e589e6176a14cc4f309ee30e20f6c1ed05320742160c0b505ca00dc16082e5006e13d429c42eb80422e42172c0370cbe13d42ed40cf8d4616242fb8309019d0b7627d84f315090af627d84f317c90ade0588898838702d417f4165839e08142fb41298aae18c43684037825200840e18037025205943098289177613cc2788bab17861b04002801d13720e940b682e502b60dfc5df822706ee07540e885850a2909ae0f780d1056e0e342c2851882cb0a2401b8129038600840b241c3825200dc010817d96fa13d45de416591da2eec15a8b3c82b313cc27d8c0a825300dc16e8129092e169428184b309ea06a40be850c825300dc14484950b4a13d428686710c3100de01b812902ca070c010817d0352069c1448159057a13c427986ad064e13841d2816d019a056c1b8837f07121104135845b05ca135c1d6835b07ca0d2420681b885cb05b41c4837f074a056c06685b10b3a116c0b586f909ad05f6002817d12820a340e881d303aa0804170c18d1072142215ec00505f610c40d482fd0e3605f44a0828d052616c436c417d8c3a186c63985fd02fa1422135c0b115890566002868d093a0d1421881a90b7613cc27884990bca16c42ce828d02b22504284861b040217f421541c3806e008401b81290d6e1b340d484f30d9209ac2a383e5047615ac0e1426b85121c6401b812902ca1adc278826b09e61b242d8859d016205aa0b2c02105c2096c15e822505ca14040b285b5075e13c40d486db05d613641f2823b0ad6170a175c2890b6e16d41728501000a16740ac81a304020e9404b836f094a0baa0acc60d0c1215ac2fe83df02b10bae00282010a5614b404b82f50b121e343f782eb060309ec13342f585f2080a0b2c25b088a13d430e861b05f631cc2fe81a902ca068a172c4fb09e616d2170c0210e3a13d435b42bd80421372135c0b115a904a601b838b0252008414485b908fe0b941c0812f09e219a4279847704d610340018005074a05b4066815b0b220d241bf845b018a0d6c087810501260bd42b9426b8d6a096c36186b507a232a432a828d042216c404182e0825300842f384f505c900de1bc838b044a0a240018005060203c413585830d120974207849b025e054c0948bd317b213cc5db83a502da056c161837f006e1f9c11384a30a5104a615e849b081204a215ec40f07ca0af41f54129825e103c1448005179e23f45ea861709e62ecc1d2816d02b616441b8837f0712110422d84870372135c1e883df003a19744e0869302521982204c4d1081e09742ce85b1051a14dc654861d08820844204858689a3103c12e8289000a2f345e284f30a9e2eba25ac2110bfa31fc26f449b881e097414484d1096a191c27886b10cb2126c2d8828d09e632a42f586408d13160c5eb8bcb079a2f6c34484f117b91a265eb828917a2) (q (ReplayFast.packedGroup 6 0xb041e0813d0612097a09ec72304960b2c2ce85550a2a0b0414280cd043610fc1e08483044e050c09e85fb0809089e15882270b32000400282d2887f078425f85f8844f097c1848227056110162418143027a118c073801107250ade2508455073a03ca154c0b5056d09160d2827302fd090602a82a901ea10140e840f78482091406640d181a203dc2cc4237817e0aa411b403f824200fa162c091058a024a01fc001007d0a2e21f828b03c1069e0d381a9139d12e65a78b5507ca2d2a25ac01f135912ae062845b00810d4e1d08353069108ce1be80f281af10dc06b857904650f6e1fb83da81470e7405142978e1e274a121c243052d127620c83f387e603ca22fc0b50032091c22f43b987720f1c048449b8242044224cc24b0465125e0b589b8892b13b44e84491848e08d422fc183046510ae4d584f31361009605a80248193014c0644151809a0542213c4a1076e03ca211c41f07460d22205c28918ed0f361558237846a098c11b43798aea1004205419387e2064a0bcc05708be05e2131c2790b5216ac31c802884ab09e4133830504a908be117844c846302ec131829f04610d0e00b81e7033a067c10e80cc856b005c1e6419b83d6066c0e881cf033e18dc10b837881330cc4090809907860ad420f801902420c4c01f8175015a0ad2047c08f0686025a208c0870625102602c817a85930b242d385ac80e30d340d6807085a70b4c07341b5836a1b4a202c0bf046a1a5c014416380aa3354139816285e70a842c782f3046d100e1f98410804b009426143bd87f617321d4c003067507361d481cc873702c423c4391883e07321c5c489077e03ca031c3c300c501d6248807502bd0de616582e9019907be2f986a702ce07ba1bbc3ed01e50d1e231863c86870ef424b433f8412025a191c16f02210b5605b82b780320fe415b40e589420732033c00500020484072806705aa1252089c16f02250c7625284ab01350c66134823e862702c4090811286170c3c140847e81c30ddc070870309da301215dcbf909da302215bc2b707b109260d584e6804b009412442b7804a10220efc02503bd0ad6012839a854f00942134179804a05e2139c025057509a601282b48097009402541f7804a164a0a8c02502a105ee012817a83b700940fb4187804a100a09ac0250269061601286988307009430740f7804a03da00dc025003504ce0128132805300940144181804a108a0b8c025054d031601280c48077009401d4167804a17820a6c025198d03ce01284d6819b009419140a386fa028c000836a81470d4c1be833a81030094029834908560dba03ec025070a0cfc19c800106aa0d4c09886a709ae12142898519044218b2035c3a50be5018e03986a880bb013c0b8854c804b009400e802100ba061c0c2809910d901861c285f300020cea02fc4b907150176066814d030e060402e80010809017626584d500ba0e4c03e804700d501760668167004a061c0c18185029a028c04081db110e03cc02e806100be018c35d4061830e060c0c2805d0dba018435c41db82ce061c0c1808103b6221a0fec24b08fd059e066816683b7076c139405d830606143708187030a1bac02e86bc83b7061c0c0818303b61bfc02e86ca83b7061c0c0818300c6018435f416783fa061c0c1814d01460204012802109aa0c7444088df06e609a40ed816711e909ce0c3818103061d2c37b805f0d8d09a60128181030a17120fec025004223a203ec1fd004901ae0c3818300d501ee00b823e804b0094066889d09e62292035c07d00d601ea0a6c0510299080e05f8cca833707ac0cd41fd804223920a6c319030e0c740c2814d0cda0d0c33a41fb847608620a6c14d004a07ec00e889283f7007c0a641cb855608da0d2c2ab0109053601281a4822f13b43804025804a00040c08185022e02ec1018112804b045c05d8ca30049045e08b80f1056e19e2012c31d061608240c08185039607ec088814d004a061c047800103fa08bc13441fd83fa072e0c38181063a0c2c0e5414d830e060418e830b029a072e029867c829b053426281810306132c139846708ca013c340414d839602e40fe845f08c605320fec117123e13ec48341cb84e6072a0f7c3850675045e0f78005044a0c640c381810616061413381fd022d080e0c3818103fb0d1c04841ef844a19e20e5c0cd039505360a6818103060c4c18581ef0566015c0a2414d898a05320fdc0bd03f507be262831309960c2c15984650049028e1bc80a30396013c24c41cb898a0c4c265830b0395028e18e830b0412061c0c0808f04e60c2c262820306f20c7410481ef0632061c0c08313099606140008005008e013c04a81fd05620d0c1a38025007e0f6423581bd07be16240ce859d0a2208e419d81a5003e240447e88e5014623c21bcc60b03dd07ee262831309960c2c05d80b9039507be18e831303f2011c24c41cb85621c52035c06b03de072c1b280590cd907be035832509aa132c2d18390839701ac01281cb0392199203bc3e500d901ae03584cb09aa0c94066839280d701ac03b81f5064a0de433d41a590da0084434407780ee07bc1b88313063a07ec1c681a483df132c26a832506c20e4c035839103de12660c38181080b0c74185867c834b07544688405030e06140d2440590e223444748667069a24f21cdc3ff080a) (ReplayFast.packedGroup 6 0x2d40fd822f0352030c07584f309da104459a82ab03960cc411a823907261ef434740c381860e0407541fb844203aa061c0eb018603de2798aea818703ac07b822f0442030c0d482c109e62cd412d8427059607ec59942c189e62c2a117c0eb09e62cba110c4f315c1030e0618328830302f40c040f7882203aa042c0c30b3a00a41ef80d70aae08e4117806d010a0dc415082c10a26088407b40498b3a00a41ef80d7009200e21c7c4f515c10cc6599819316610ca61c781ca85970fec014406780ce1462158c1930b3a0ac419482cb0a2a0cc42ab85310c7e15b421c43f588a60fd2139c2730395109e27984ed1661106611d83e50dad104627984fb15f90fe61ef83e500522bfa1f0c0b119450b5606184ff07f216fc29380a5083211aa01fc2d5007e034a1d9c01f13250e3e02882728687007c4cd432d804228da139c2ab04e608d218ec23b031d0bc61ef802884df08e423f426788be15c2075cae5071e09bc075809984e202641f34231823a088e1ab82f082ff091c118834281d72c34137831d161a2b745928ae504ce2c1c12d817f04de05ac58e81a9043208e400580d3004228f409080eb07be0edc01f834b065a18fc639830d1642142429084e4807f00fc11183b2876f05ac16a83e106a1099e1378267161a0c760bf816b0d362bd427a8b2084cf099c5918b2502fe2c3456e8b1d15ca06a415c834b04de05ac0698021147a0bc601f83b305aa088e111827b036d0b5606983b709350ae62d986510a35099e1338b2084db0484136426f84de2b92133c17f079218ec27484f5163e2bd41558192832f0d4418982f104ce09340338196810f005c105403d80160c4c090811d010e00f20c7c51b0bfe063a0bfc17f161a0b5458d417f82fe2c6c15c8ae48417091c10542b996420e3c05e801f13320034003805109ea2bd20bfcb1d16362b740bf8b0715ca0ae459281a904b60ef40fd8b2285732b9420e838e82ff2c6c0618add163a2b945908b25004228f420e814f07b20f7c0bf8481164609dc4cc8121023a0c4c05f800b08220c7415c80f282ff030c1ec84f50c7605fc57a442383ee0d22137c01f1331082e105818304dd106e20e83f786a20c4c1788267034b0934318417f82fe0aac0d2855308990a9e1b686a5091d04361cb839507ee0fb4153820c81230244162810d000d0eee010898a84b30964551439f804228fa1c7c02114790da60b58289006e30b21aac3d30902258408c42d985b211ea030c3bb078a018217cc39f05f106fe0df8c8486730ce41b4423d8d3e018411e433987da0d5419c436981460da414283a3071d0fce4f9801f17610dde24483768287032425281430bd10e7621683f28683106c20c841304660e741a0849d0671106e20c841304660da6051828506d1100e064838b02090c262c680fb81f6161a09fc0a300a603241d2816d027e020424f84630112067c1f380af858a02bc2a483090a5d08ce1c182328143189415b80a0871f100c079435d871e0d74419441582da120c064419f874a108c1be8349082e03ca0c0c0f30302106c1ee40b38166067a207c357018d0a1622b8284880b0e241bf80f285030a041438064857f02ec1e64263857e098a1f5cb8b07ab007c4ed4117822e1c0427586ec806300c40874367819a061402880ab08d9051e1f2814706cd0ee61b3857b01050ede043803e80130024343439384721414117413d886604f21c5c3c302790d9626684c108410b5e16b851103fd0cc62ad851907be171a0dfc0050b9603bc04481bf086a0be61d380f285ef172c1c383d501410bd600f89a485e7008429e42e38ade103c12e82e307d50bb612d81fa85cf13e427d8c4085a3008454e4291804210520b4c25b035207ea059c0eb00ca02cc0b4428b81020f9a142c45101e5089e2ab855b086e15e20e6c227066207320f8c017016a12420c9c48b005102061d2808080bb130402e4179816207c2060c0c102f102fe05b8192805702fc01541138172044a12fc05300d5045e1b08116836300340d84243816a090a113c4350715087e2428290842f12c417a416580a20592103c00d047d079617986f08287000c0028097012207940a1854883e302cc001800502b612940a08573040e074a0f2c005077215320f0c4fb176d076e0ee81d7182905c62008028829b085c104414387860cea067c18107b900a606780290e4616742aa8285028503ee25485ec81cf03ec25485f8812b0edc213814d01f501e6117844d05ce099a014c59d0a261c8c06782d10aaa0a140f0828b0bb210c425f81710052039c03c81db05ea02520edc21f019a014c17c809680f31c8c2ce8555050a033c06384cd098e01e41c982ed03b5039e2ce84310e4615542ec828b050a078428981e50b1a0d9403cc723019e16742aa8285018e097c00880790b9a039c059822683cb05c42ce85550e460a140f084bf0bd905c6391859d0aaa0a14067851303c21624218817103e20c240f2824b065107c6391859d0aaa0a1406785130bb2078426384bf0b1203ec218817105ee0b4406682a504a607e20b8c0fb0b3a162439180cf0aaa0a142318171018e07c412f42f7871a1734233425f898e13341c942278b1a16242518467098e078210dc22104bd00a617b80288287088412f84cd03c104f6241849f01e5033e2ce80cf0b3a1554145859d0a2a))) (q (ReplayFast.packedGroup 6 0x14c0b58173026e034c1ef801f134200a44ce4049819205b40298af9165a05940ff81ce808701bc0218053031e0532021c05300de0e9420a816d0192076422d8af316022bf457c80430bd213a40058afb132a0fe4024827715fd06fe00f8978829b007c27a899e81e707b42cb80cb05ae0d1a037c06f01e6054426681be80df0f240798151097e035c022814d00a604bc1e483a502da0b140378c77006e10920a6c0530b5e03ca081c617019a06142ef40f387920114081802101e613d452d40f38206011407984f50851040e099822b01ae0114097814d0192116c20a83a502da014c06282c5069202b40818421072e00a414084b916aa29345a8833716ad08ae079814d82da011417a81b506fe007c4d784e9136103ce029812f02da0e9420a80c90882116c0628349081a105c1c583d101e6100c0498657029a058410b81ff0bde16241468138818b0d6c06241ab886e08aa06bc053008a035c5ad813316b205ac069801f134d067e0998b6081af035c022812f033e0544099807f07d1067e06b8053008a04bc0b683a5082a032409981d908b6010c0aa83e881af011409780d702a2067c03f84b4833f05440298045025e05ac63c83cd04662dc40b683a5136206ac0cf423382d631e427a82f481af014c022812f01ae05b41d284150192076422d8043096a055602980d281af0c940298045025e05ac0aa83a502e6007c5b980d71361055602284f502a9035e064845b082a05b41e68053029a035c1cb415582d60f3402983a5019205cc5aa813707be092c0aa85850ab508ae11980a0841b27f408e8ab882f702f40bd41c9931613a44c440a7814e31e20dcc0b5079906de1368a26831f02d40694177816e102209fc37d09120e1422e813f000a043209fc45d07b6188c1ce84a90419042611c818e813f002c0bb4045825e027c09f8059008a0544135813500fe09f4084801f036d042601085af1541011609f804502da04cc08481b506fe007c4f581b789d227a20dac133019210541d2816d00b2043c1cb81050126085c0ff816503921622084c0c9088205b41b8813f00b207640998415074a011421b809f025e05ac0b981b7080a03cc25583c30692041404982c5081a058410b810903720f7c0ff85dd0b120a3414d8139036a17bc11c801f0c3e08ac4f141ff85ae16142d541b7899a043c1cb80af0126185c20b8123030a0d2408a8279086a06d2022c13f086e016404f812f02da0e9420a80c908820a0420280f309560f0c1a4810501260b1420681610212081402281b7061e07fc2d5828d027217bc32b83d0850301640998415074a05b4266835b072e02041a48617082e10cc0af836705020ec2131c05903dd04fe09f8151013e04bc131813500fe09f427a853a84fb05ac23c4263827e01340a8809f025e04d40b683a5071a01fc0d383b5033f0dc425f816b18ee01bc64682c50402105c1a4834b087a0cac12b8c830c7d01fe1d284bf00120d6c03f413f813e067c0b683a501920dc42208133027e098c00f827d09ea25f213ec44b09ea18144f583e30a961702131c01f09ea280209fc01f04c504ce064845b082a0e940b6813f02660d22136c0291445098e064844102da0dc41d2805313a613a44e8825f139205cc29282f113a9067e04f812f00a605b41d2841501920dc422d814d01e60d6c1a48081081a04fc20b83970052067c01081ef09ea2a820f7c16b01a5067e0108a7b0ba62a1a0bbc2430496055424c847f054209f413640d78052167406b85c882e70f9409b40ab801e07ba04fc33100a605cc0cf81d902da02ac0108ab9013e136a055c3b70192116c20a83a5025e0534079835b0692105c27a86ee8087000c05d82c5078602bc07980ab06b60d2409e8043036e0c1c0bb833e83b30b6c0b6419f82e6067c131813502da0dc41c682c71816310c632828903b2002416f89fc858f0e341674263980e16842778c60833f04d41e682bf04d6000c1128021153e102c238417380a60b1c0b6842d033e109c0b98a3118d2302c2258c97088905ce1db80c908b610541d2812f029a03cc1ad8349027e10e41c0414d874a0d641e18349020a0b14049810902e60534022419f833e00842d2801f01a627f20cfc437085a04bc218843f074a038c20a8545014604cc0cf80ae81c70e940838437006e038c1bf83890c2e101408780af0126105c0918185069204541bc843504c606d2071c325035219241d2841506920e5c26683c10806085c071844d04b6007c4ff444d8efa1de42918780887f10dc21c843f0517028c099828a887f008428580d2887300dc069436786ce061428744378746116c0ad44318042007c55a811d13f510b661784e9185a133c01083a501922a4422d86f908090b1e09a8151058e05b2213cc6309ea301a1dbc4f50c850e0662184f517d50b1e1c082c70a8a0e4e01b80110bd10b1e25f812f00120d6c1d2807f80fe0b1a1c0c38d18420da400484ce85b70aac16d890f05ae1a0a198c45d01910c9e05e8408858303ac0618326845f0a340e5c59b0c4d030e1108aeb0442072c5858221165e2b840d48b3505da2ccc0618b15081e12ea061c0eb04422cbc0618ae1166a096c0d48b2b05da2ccc10c823909da109c19880290b3a0a341ef82270d42007c52283b7133d088627980ea83f716740b241cb839603de07b80ea8397) (q (ReplayFast.packedGroup 6 0x10c000803b017601dc0288329000e007c00589dc80ef13d460180bb17f22f8453e841d07b20f7c0a7845305520fec05f8be91802033c0fb827706920d644e54043800200ec05d8c29065201da000c0210002010c06f80ef035205ac279801f036e1aac35b82ed081e0bf20dbc0b1154105361ef867e81df13cc17d40df80020b94021c0010076010c01084e1035205ac36482ed094e134c00f80b1081e260a021c03b05e600060218169000213ec06f819f0001037e02187ff0042000411182dc8003000402180df01de00ec0d0829b01df00ec3ff804f0042030c077828f09ea09bc22581d70c02180c30a8621029903be1118a7c81bf00ec03b80df003e13ec4e740df808600ec03b87ff0042088c27d8a8080ef069c5fd405b89da311a021c07700b6010c028801f01a613cc4f540778086016c010801f00a2034c03b84f3131501de021805b00a2007c010800701a611e403b84f3051101de00f8051000200ec1b984ed09e6280c03b80c3055e032c0b781d5028a0b3c06f8029140d01de224827d0a4a0bc4503406789e6280202dc04300b606a40288001079200ec00f8021000e034c02389f309d227c40338219047208ec4fa80290b3a03bc06c8227022a0d54073406784b627da02dc03b00a2007c06989ee8087010c27d806700b6287463c804480cf010c27d802100ee010c02d8479141a06fc00081a90076034c01f804f069613b45148a2304b60ae410c8a27036e08e42ce826100cd01de021805b09f601da021c05b008600ec0ed8479003e25ea0edc03b09ea09ba021c05b0076010a02dc02100b6076c27d819f803e067a079c3df01e5076e02d84fb03b62fc4279805a83b7016c0e381a906e613ec01d84f3150a002c01f85e30696030c308844903b6076629282f104c5071e27d84f31825016e010803b00b60a6c0d0c01f013d053611681a1038d016e0ec80010076016c22584f50c061bcc310803b00160654061844518b5016e0ec805b007629f45f48bff09d22ff401d80230352000411283c9007e0534090800b0696013c601825b05720864600823905620c1423f41d980762fec01d81a680030084000416980a214d2000c00100760ca400f8169042613cc4f041698652084c4ee412580a200a42ce80ef03260a94081812504fe04541aa8308800300040b484fb05ba007c118819f89e6274a0b4c001033e05a20d3c4f518a5067e01d86f30076007c27a823113e505a6000803b14fa00ec29a822302cd042627a8c2a813f13d44f94077944231e400f89ce8087287c63c8166800301dc000804309f62f7a021c4fb14f62fb45fa81a9008a2fb423c82430016048401f8195008611fc1a5810917e501de00f800100ee027c27d819e813f01dc01d809f0186013c27d80d3138d027e1b984490ace14941ef84fb17ce00a40b4407780ee027c27d804f08f2034c4bc409f89f601dc23c81d912f228a4510803f013e06a41a582b9144d01de1b981e5009e0d3c27d82390496034c0d3807713a907961b9803b0186112427d85250ace0f7c0f284ed01e5079627d805b0486002c04f8a8702420d7c169848705b212f40f24001807600040c8cbe909ea30fa000c01f0001011e0698982800300ec00080c3009e011c23c80d312f5011e027814d03ae011c06989dc808f0d3c11c824b0322180c18a80d313de27dc34e89f4800300ec000804709ea0b8423c897a85c300ec137cc79145d011e0a68047143d00060978001007630ac556805b00762ffc629844b0c0a0f8c4f9803f013e0d2c2d98c588003016c01d84f517c229f413783e3000109be01d826f05b713d44e5426f80b600ec04f803f069616cc27a8c008003181427a814d17c22fec4e5800104863224090826e85af13ec2798bf08177150405d85bc859f08ec1f2860706e613cc4be42c789e613b450142a1803e27b214dc03b02cd0a264be839b13150a0600f89f684fb112411d84750832194c14685fd0cc6189a136c01f13a909ae00f89d284c7306463c856706e62892119c9f309d227c2115c01f13c907fe00f89f483fb007c4f041d992fe31e450641b586e6159a0cfca1b18f2271a0b4c4ed17c5059e00f89ca829b034c4e5413f83520b82079c9d100522752077c2af0d0a165a071c3ed0301035e00f898280df10741894049955205a45574045803e2722021c24303f900ee1988042800711740028003052a0dbc09f838307ae00ec19e40438086011402484f516dd01260218045169e01241358b6d09d22dba024c0450086067c022804301e62b7c06b8059006e007c06989ac808b0ebc1988045008603bc022804300de01241c98049044a014c022804302da2cac594843901c501261d78331009103be0998b0e809301140218b09009201be57b84f5165501260228043057e0e7a021c3af008604d40244015802a059c077404980860544037804900fe14fa024c27d00870ebc024804300de0e3a024c133075e01bc02183ad15b605ac06983b2808704cc1d7806f0086284c0b5805301a6007c4bb404380a601bc021804909ea2c52024c16b01a60532021c0430192116c220816d06e20e94037804903b206a40c686050a960f44206834906960efc0628611036a2bca0ecc06f15f22c44131834280930e9403781d503ba01240d481d9160a2bcc58c8b1305da05942ce8b1683b3) (ReplayFast.packedGroup 6 0xbc20e80ff005a0292019c02f083a065408981270066108a07fc077007a03fc27b84f30303007c504414989ee13cc625402d82de013c01640ff86c202de03b8218810f071409c80778662021c02880ff00ee030c0a480b7044d052601780bd010e0ca401e4077810e014405b80ff066200bc20e80bd04462ecc5da8bad07b201dc043818106520f7c59d803d029106065cd80c316be1a6c11540ff810e014405b80ff018600bc05e8087065200f4279842881ff021c02880b7030200bc20e80bd01fe021c19483d907be00f42798b4317ae26fc5ea8277178d0606017841d017a0f641ee845307de06040fb8349078a0efc0d981c789e613b45e640ff810e014405b802f083a02f41ec8077010e0ca40dd80c3007a0fa202dc4f300b5021e01780bd083a0f6403b83df0662088c0438191038e03fc061822d041607fc14084f518a609244f9422d89ea2d9a07fc331038e021c07f41c7805e107405e833107b20f7c03b8223010e06446008bfb16f6300c12480c31396082c5a6408789f600bc20e80bd045a088c105808707b20f7c19084f3038e306c60c824913a508b627d83210186087e2798b52810f08c401780bd083a0f6403b821f0416021c1f5420b801a082c116421f843e08f2118c4fb045e08c4112822d033d08f65d184f516f108c6112822f018600f427d82f4807b00f4017422f89f60c8210fc0c3043d08b620d802e844f007c4d54223805e10741de421f96c613d45a541e9803a29a20f0c0210de9063e028818e839313e40f041c1938a13c44df41b789d630720d1cb7b01ff13d45d840c1974213a45d140a7815e0f0c1624013802607a2023cbaf09e62f32017c1c1036e011c0538051005e1bd2053c1c101fe06dc02380510dea0e940b680c9082a115c06082c503460f0c1cb80a7003e07220e0c02101ff06dc023805101fe07f401781e481ff06dc023805101fe0864017c3a5005e070210cc0bb041b2ec42788bb684032ea42788ba283fb1c44275827481ff06dc0288043003a01be4df84e91379011e0db8051066203fc010806f036e03fc01080c300a202dc023406f816e01ba0d3c1a7187d03fe0db833101fe079653884f314d103fe19881e5038a03fa0f2c4f3038a18ca0edc00d033507160288042837713cc5d141a380a60e9405181a3019204d422b80ae836f06ec0db8a8509f22b4419886f2836f06dc0dd81c509ea007c246897e838b06ec0eb41b7837613d40ed81c5036d076e19884f314f9075e27a8a62837706ec2ea8021037e0cc40e5c4f917b106fe27d8bb0837713d40dd8021037d07161d2805301b607061b580c90b220dfc22b8285015e104c39240b7816e1faa0dfc4f1171106ee010833109e62dea0dbc4f3029d06be2788bf683530d2422b80c4834f13a461e414f829e1c1427a8c5c83470ce41a080a3001e0d5c1a4833d07460dda0c6c05901a5042e146810a82c30084550414f89f21c120a4c277136d01be52980c314d100f620e806f06a20c0401e407980f2089a09fc4fb09ee2fda09cc4fb09e613dc60e410389f613dc5c4403f816200fa059c017016503d61c2842e81df0a1c18540e580a2040a018c3c70061038e316823c81bf127c07240d9870a1462067c0b10935030e0c4800080f309e403c40bf803a298a05dc4f7068900ae015824105de03d2042c00109e62dba036c00b0bc5019e000803b00ce008423b4067800202c4010804789e6296a021c0b701a5000601d8043008e00045fd8051003e00844f7811d15510006010801f008600040e380510966001c0058066808f00ec02184fb034d010e05d808500da06a4021803b008e0fd405f81810982007c0a7841d03ee11840a483bd06a60d241ef834b06b227940dd89f4808f030c042806d004200ec53e8051003e011a061c0bb010a01b401080430076070406183f5017e060400f841d03ee0d241ac82db07e5030e23c8a0f1562075c225813f0c06071431089408177000401d808500da02ec5fc805101a60a8205dc4f5189d021627d808500da06a4021803b0176007c0a7841d0882118422984590292030c05f83bd03ee06041a4834b06b20f1c0678051195a00b404980d902c2080408a825703461834304831b0bfa08bc09c40cf93aa0c744eb40bb89f6021403680210352010c00f80bb04b6086411d80cf01a6014416e40cf931a0b2c276898881772a24109898e810b01b401081a900860894000803b010a007c27d80bb04b6086411c823b01be273404e80ce81bf0144279820c819f273460684790242002c01f835708fe0d2c5f5830505620aea05dc4fb003e01b40008c0f042627fa042c06d0042000400f898501a6014427d8a7e80db0084000803b095e008400084f30b49010e010800108e6010c05d80cf00da2a5c20e814f07b230cc1ef807718460af40d48085145a31e40fe408586e613b41978c350c8a19dc0c681cb03aa16140b2406d80da13ec1948a8480db13ec20e83d900ee0f7c0a783291836304c5f881a900da289463c826a80db304c1b98293065e01b4042863f0c8a08e460c830d0cee08d4271818d043e14c40d740cf81760004617804309f60ca405d8001181502ee279804280ef053c229841d06a6038a021c001007602ec021801f00ee00ec556841d029e0f6422989f307e206041ac803e80ef000401d8c4e8087)))) (q (q (ReplayFast.packedGroup 6 0x642f18053195a01e2071c29f0469037e0f182a3019901de016807680f3028c03c409b8172026a06dc02d06d100de016803681b30e9c0a140c78912043205ec0b504e5018603e80f501c60184188818a810b021427a81ae812b13ac2748ad080c332ac030809480670af401940bb89f2282205bc0bd001102ae02c80aa815b13c427989f8813f13ac2748a0881130dc4038401589f6027a002c00501120e1c00a836c81431014050409d831a000204dc16f0289020e06d808281330b1c119406780521004203804108b6019a04ac0d9043632aa048c139029d021e250805c81070cd40418c14810b312c27c8bf081070cd40db4079874a014c0368135015d01de02883a5019205b416180350692073406f85cb0666050a007c361001d01b61ab83e70146020202dc05b01a9000e20482f7000501a6256858e80cf014c17c836e80b71524096404180a60be4202836a805f00bc27d805b008213cc5c1801d00a21b3c29a4041808200be00f84f706c2089401780c309e62822020c22f00b606ec016803700820bac0d6834d09da13cc5eb8bcd057203f45ea8a1706e613dc16f8bd903aa07ea02dc361044a00bc02ac4f3137d0106020801f005a0d84112802f09e627f2024c361044a00bc3214041805a13cc5de400180aa003c000805b00d20084299400f89f601b400780550082012415e404180da019c02a800100822bc2033c05500b601a4033829880db016c02a800100d201b40b5829080db000402a806908de016a034c00100aa02741108b0a80b7000403680f680ab0004017806d01d500be0178099005e015402d800109f6003c2f1804106590156017800100aa0b04007819480ab13ec02d802f00020b0400784f303c2030c5a9805500bf019c003405b800203dc017800f0bc5012602a8690807f00b45be403d805a00dc63b402f805a00bc01b803d001a001c027802d005e00dc01e800d000e00040288410807b000403682c0805f01b4000822116290006000803d005e2e340108099151d00f6017800f06ae0004097803d00f2016c0208ca300d20f7c02f80c3036601e4000803d005e04bc02d8041001e328c1ab806907be017c063803f0042012202fcb690cb6019c5b5405b805e000401e8357001e053c390805f06ba0cec19e83df00ee016c14784f50d420264556405b97f6300419b809900b501e6017800f06ae0004097803d0122010465183a900d22ed459d8bb109d208345d7835d00ee2ecc5d6818905c600fc534407789120ff404a859d030e0d2424f8308805f00bc000803d183e01dc000802f006704245f0402f806600bc0168037042500be0008033005e01e45af869b04d2069a03cc0c3188213c461f402f800201e45cd802f006501e60198085000200f407c8a69005a00dc5da820d096e2eb45d7812517660f9411d856f041e051c30d840d0756095c1a8402f805e2cea019c0010122064404d80790066020c0168037001a001c01e84f5000203e4097805b18a6316c12d80870771020e04880010322026c1168078806701e427a800116ce13d401e80f9005a00dc000812f010600cc0a7408380023162019c0330de501e601e800117f62d3403c8c01007a03e40008a7d1806020c1fb4079805a00dc5a680f914fa04bc0a78033805a017c019859d088201e41848587042e046204dc0010122030c0a740918002068a042c0011735020e12d840d0771016e55684f514f900f6000802d189e13c427484f518a231345fc8bab018602dc5b24001807a000409782bd009613cc14c80c300822d72025c4f3172500f601e8001009611240078357025e016c19e827107be13cc2768371079e195432b865d0422193c18f836307320d2420683d301060d740ef841f0952010427981e10186163c2218b748107045c636825b0216250202dc449001e0d5c097833d04e20f7c27980bb038e0dc41e78bc717ae0d7432b864f06c60e641a481df07a6107c0738a71066e2f52025c22f0892003c1ab812f005a0cf413883df09f613cc149813906e20f3c60d8c130186195432b825b16a60844327803306c630641cc84c9010500f6000812f007a026c020c35704ca1594244800f00a202dc025839500820e841a980ad012100f6016803d005a13cc042402f805a1a6c05b8368800300bc02d800100ef05ac109400180020af202dc001005a13cc617402f800213cc6114001800200bc224802d00b600dc63c869b09f613cc1498139144a0dcc0ec405b80020b5c05b805a806701dc014859d047204a2000c02d006600dc10984fb09e604e45a98001170500ce2798149174600045b1402f806600bc0168159016f09a434d40a589f23112017c0a5005d02160428bbc814b00b401b8213013700b40ac402f805a310c01784f1188900ce0168032810f10340cb4077805205340c9403d89ee13cc635403389e613b4632402f973a030c5b0402d805e107401e80a5005a0e940b680ff039a0d22016c02f083a00f4052802d006600bc01e841d014a026c03b8126806700bc01e841d013602942408077006615dc0ba8312807b00bc05e841d007a021c1d2816d069207341ec4087807a02dc0438077035106ce62d84f118bd06a600f811393e613c44fc40ff805e10741d280c9035205b2043c077005e10741b080ff013602940438113024f0b5406f85768227) (q (ReplayFast.packedGroup 6 0x2d3202dc02d00b61c34048806900e20192034c09100ca0214045808280b700b4048833500ca13d427c805b04be312a02dc32500b60552032c29709ea02ea01fc06500d22e0c27984e916f62e0401f808b16f100fe01f8b8309e601c45bd406980ca13d427d8bb1005a2ef40348ba300e305ac0aa406989ea13bc5e684fb01162ec2032c9b309ea26fa02ec05d09e6001c061822506c20004214405d89e613dc112836100020602015c02b00ed00e601d82ab00b200445a18b3d026605b4064843716720dc42208567168a13a40438b40805f16a4034815a80270794017825f002500be0178a6e8027299c02e806514c600e41128012807301c401c8a7680e30194531805d14ce00b4535807514d201c406881eb1416032c1b98a350892159c3378a7280eb299c0168a6b02d601ea009c0170632004a038ca6900e213ec531407180ba299c1128013802e004a02ec05d1495019627a8a7080bb29c4112801103ad012e1128010807313dc534402f89d229c2008c02f0022012c5c6402f802212dc10c8001005e26dc5d781e9005e26dc058803902d22e6a01cc02d175601745d9823b07ca00e45d6405d8b3a00a41ef8bad035a0d3408081d502c9000e0018080808305dc01ecbbd09d22eea008c0111726070c2748b9100e200b45c7805900d605c45c58073172900460168011177a13c42748bc3177600b4038805900d605c45ce8bbf006e08ec04e89b902da02245dc4011808204d400885a1007a0302020c05d026601740ab805900822e8c2748ba10c2e01c4263815f00e206245cf8ba702e22e94064823b05c6110453386350162105c09183df00ca095408a4071886e0282020c11b00ba10dc02c8041142e286427480871429010601b809d023601740ab843700b2328c1d2816d082a01c41bf804101e202ba038c3710312041c037807d072e19240d6834d05be0f043c2878703ba147c5e6404180b20e9409b83df02da0dc420a84370c2e021c020807517922704539807102461982043c0290bf20f7c20082b7026d01f617f8bc680bb01640fe805d0402018605180610262061c03e405d83fa016401b811b013a01dc0a983a502da032409b805d009210141bf83df021e04140498141027606142d5812b03aa019411c824f06ea2f6c12e8a728103016414a845d0d4a0a9c2c680c701f60f5a03fc287033101ce1d2817280db05ac103405f8042003a02dc08502d61c2a026c3a50093015c1b5837f00b5003e04a8ac709e22b2a003c02d001e001c00c8049048e02d40714049800e003c0f381a5030a014404e8001074a05e404b400f802e001c028800f195a0202022c3cb188e13c4624400f808a02d40078007048e038c00c400f800e011405a800e808b005c00380510336004e06d8ca2801f005c1238013023e079c022817f001e11fa022c017049a03bc0ce4025830a01440e980df039d001e00a8045004a2fac00a8007014900960228025002e01340398024808b001c00a8085004a05ac0364025802e01140128007008a19bc02481f501c1012602484fb009213dc00080868093001c38480cd09f201143378253056a033403f816b000e005c0108ab300be013c024816f03060b3415982e9019e023a02fc21d002e017c09080e103e611fa022c0070e12029c022816b089d029e0538015000e04fa053c01500fe2fa2043c00701b1020600a8562808b07c4022808109f6001c27c80f481030204000826c8103020400086428103001c066808109ee28aa040c007002e06d422384490bc62c0a022c04500ff005400382e6808b00540008044809303a4027816f01360574232849f0626021a007c30301d9001e01681f1001e001c00b8049009b008423985e88093003c0038001099d003e024800f055615c2007c049000e005c00a80511946066c06d800e809307c4024816b000e005c2f48032809307c40248361000e005400083d48093001c00b801503e2307c2f4800f8042150a003c04d000e005c02480150102003a026c04d009200dc652404d8092001c00b801518760084285823e8093013427d800700920132007c225001e1512026c007044a005c02680370bd20004150404d802a0e02003c007009a005c03f8081806e328a03fc225001e005c00a801f07c21572026c04d00fe00dc227407f809a001c27d80170bc60894007807f09fa007c4bc899506e611240da80f30a4901fe112800f003e1252026c225000e003c27d80150089001e003804d00e7005c01b85e8809b001c07b8017010201340a884bf02da0ebc1d2807f058a01cc0544081800e03dc00a80a702da03241d2844108b603141a483650102103409e80b307a208e432e831f0452141c12c40a782da014c1d780c9074a116c053400781ee005c00a82d1006e08940008007009e03ac07c80d681ef005c1f080b1002e17a4112800103420894066c00102cd01b600b85e880bf03bc0de401983ce06c40d280cc802b01b400a801901ee014402f40f7802a01b4061807900da030c01d8099845a2d3203cc4fb043d00560368015013206ac03c409980320ffc3454079802a099c00c800100a2066c00f8098802b01b4099807904ce000400f801480f301b413381330002067c0b3406d80da078400c83e100f103d6000847c81cf00844c840d9803e276203cc09100db0064036813501b2) (ReplayFast.packedGroup 5 0x6659d84f3168500560108025002a058c10c401584320024010801500e22dea00ac009004213cc02d8024801b005400680030041003600080150032003400c801b002a01740124015875e006400a401b8032006c1d780158006005200dc019012200cc1a782ad0035009e010802586422dea010c4f5037d006e101804f01ba026a006c01f00190066065800f800a0004011800f0b420132007c001003e0862004c009001e006400383af002b00543894019800a054c012400f800e001400781eb01960862007c0070346001c1174009809e002413d8287001d005627a81ca801f02e4191400d820607245bd40098002001401383170046002406a864b06f500260048317060e0822004c005017207ac0cc827905060c8a002c005000600340048133018100260048005002a05ac02c87eb000600240028325001a00541e480750022003c2748b40802b0034001800900820012006c00303f9002600484ef09ea001419a803b179900260028083007615845c04005808e000e00f800180020014001800704310016004800500060702004c03f001a0024000400d800a000c0fe400b83d617d43174009801a0c62002c0070003001400d800100310016002802b003600fc028800b01a60f84004800f80222d0a004c01502c205ac01085a4800b00ac01f8051087613c400d803f000600140088b48800b13a4278802b003600fc0288003000a30dc0558c2501a6010c0b58c30800b00ac001800f001200142d0816b059202dc02f400f800600fc028802b0042003c05584f1007e0144001802d074a03241618035069212940828031047e00dc08e8aa4801f008408e800e8057000c04f802b09e2271450285a1000600fc04f8a05074a01dc02480e68057000c01f809f137e280c2d083a500ee01241dd401b807e000c017801b005500be00c801b831e00fa002c0030b4200140224019800602b408984f71411000e02a803b007e019403d806f00060a9400c400380761934001803d00da030400d802f08b60a2a03dc03f00aa00ec0dc807b00b7016c5a1407b807e01540dc803b00ca13a40088b4080eb00ec1e6803d02d6030201dc0070075019601f805500ca01d40dc802d015601640088b3903de2cf203ac03f00aa019402c89a300ea01ac4da4075802201641e68245092d019601f8055002e0c6202ac03f00a20194003803f008e076c02a4065807e01940348071044a1b94194407180222cea034c4f300a22d0c05e805a80cb00fc0618051017a0004215405580aa26da02dc0c30021011e25b8046807f00fc02d80070076030c04c803f00b6001c061807880bb030c003803b00ba))) (q (ReplayFast.packedGroup 3 0x5c028819a8013014c016800b002200240028001004605b41c480c9001a11a2008c00b00c20012007c001004601da006c3a30721002e006803b057e0c9c02c80050022002c0f58b3d00d6019c59c80731689002e006832700b200140e781d105d200e4072800f001609ec13c8198801f0a0c03f400b801a01640e78005064e074401c820504d20444046815b0b0a002a006c053007600140bd817d074a17cc1b5836f047a0dc422081370ace0f7c0148b8509ea2f52004c00501720024006801500ae003c23181570b16006c0fc8493053a052a00dc00d0002008c00a800f03da018c02b821506f50056000801f0029) (q (ReplayFast.packedGroup 2 0x1c53840018002002c00481b90016002411b800f001500060018005000202fc0018005000213d4128400b800600140f480008013001c001800500262992003c01d0001001600480050122009c061800700f20262002c003001208640588009000a012c00583291719002e002818900d1001600480050032) (ReplayFast.packedGroup 0 0x400184f3000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22582 : (runProg 6 (evenMask 217) (s22582,get4 s22582 0) p22582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h71 h74 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u99 Z2604 99) 113) 115)
  have u119 := (R u115 (R u113 (R u99 Z2613 99) 113) 115)
  have u123 := (R u115 (R u113 (R u99 Z2615 99) 113) 115)
  have u83 := (R u115 (R u113 (R u99 Z2617 99) 113) 115)
  have good : Claims4 f s22582 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5704,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,(R (R Z6870 u116 116) u119 119),Z1148,Z1148⟩,⟨(R u74 Z2178 74),Z7664,(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3491⟩,⟨⟨Z297,(R Z6050 u83 83),Z297,Z297⟩,⟨(R u96 Z1450 96),(R Z7337 u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2375 112),Z3828⟩,⟨⟨Z539,(R (R Z6442 u83 83) u123 123),Z539,Z539⟩,⟨(R u32 Z1636 32),(R Z7432 u123 123),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u53 Z2738 53),Z5065⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6769,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1954,(R Z7573 u83 83),Z1954,Z1954⟩,Z3115,Z5362⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5788,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u96 Z1242 96),(R Z6976 u116 116),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2238 u123 123),Z7690,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3559⟩,⟨⟨(R Z377 u7 7),Z6274,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨Z1505,(R Z7358 u119 119),Z1505,Z1505⟩,(R u112 Z2429 112),Z3864⟩,⟨⟨(R u74 Z593 74),Z6504,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1657 96),(R Z7464 u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u53 Z2791 53),Z5133⟩,⟨⟨(R u3 Z953 3),Z6790,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z7592 u83 83),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3207,Z5480⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5851,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1337,(R Z7301 u116 116),Z1337,Z1337⟩,⟨Z2295,Z7747,Z2295,Z2295⟩,Z3637⟩,⟨⟨(R u65 Z450 65),(R Z6334 u119 119),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1531 32),(R Z7385 u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2474 112),Z4757⟩,⟨⟨Z660,Z6612,Z660,Z660⟩,⟨(R u99 Z1796 99),(R Z7496 u83 83),(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R Z2892 u116 116),Z5189⟩,⟨⟨Z1042,(R Z6815 u83 83),Z1042,Z1042⟩,⟨(R u112 Z2070 112),(R (R Z7616 u83 83) u123 123),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u112 (R u96 Z3309 96) 112),Z5585⟩⟩,⟨⟨⟨Z263,Z5934,Z263,Z263⟩,⟨Z1385,Z7319,Z1385,Z1385⟩,⟨Z2340,(R Z7818 u116 116),Z2340,Z2340⟩,Z3710⟩,⟨⟨(R u74 Z504 74),(R Z6404 u83 83),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1580 32),(R Z7407 u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R Z2649 u50 50) u51 51),Z4912⟩,⟨⟨Z724,(R Z6676 u119 119),Z724,Z724⟩,⟨Z1871,Z7524,Z1871,Z1871⟩,Z3006,Z5266⟩,⟨⟨Z1121,(R Z6835 u119 119),Z1121,Z1121⟩,⟨Z2139,Z7635,Z2139,Z2139⟩,Z3397,Z5671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5724,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1196 u83 83) u119 119),(R Z6880 u119 119),(R (R Z1196 u83 83) u119 119),(R (R Z1196 u83 83) u119 119)⟩,⟨(R u74 Z2182 74),Z7668,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3498⟩,⟨⟨(R u71 Z336 71),Z6076,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u96 Z1457 96),(R Z7341 u123 123),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2385 112),Z3842⟩,⟨⟨Z545,Z6452,Z545,Z545⟩,⟨(R u96 Z1645 96),Z7437,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2754,Z5070⟩,⟨⟨Z883,Z6774,Z883,Z883⟩,⟨Z1958,(R Z7577 u83 83),Z1958,Z1958⟩,(R (R Z3153 u117 117) u121 121),Z5381⟩⟩,⟨⟨⟨Z159,Z5810,Z159,Z159⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6980 u123 123),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2259 48),(R Z7706 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3566⟩,⟨⟨(R u71 Z382 71),Z6284,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1509,(R Z7371 u116 116),Z1509,Z1509⟩,(R u112 Z2433 112),Z3875⟩,⟨⟨(R u74 Z606 74),(R Z6520 u119 119),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7468 u116 116),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u53 Z2801 53),Z5143⟩,⟨⟨Z993,Z6796,Z993,Z993⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z7596 u83 83),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3222,Z5505⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5862,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1342,Z7306,Z1342,Z1342⟩,⟨Z2313,Z7762,Z2313,Z2313⟩,Z3654⟩,⟨⟨(R u74 Z489 74),Z6346,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 Z1535 32),(R Z7390 u123 123),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2479 112),Z4773⟩,⟨⟨Z668,Z6628,Z668,Z668⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),(R Z7500 u83 83),(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,Z2962,Z5211⟩,⟨⟨Z1070,Z6819,Z1070,Z1070⟩,⟨Z2083,(R (R Z7620 u83 83) u116 116),Z2083,Z2083⟩,Z3322,Z5624⟩⟩,⟨⟨⟨Z282,Z5966,Z282,Z282⟩,⟨(R Z1409 u123 123),(R Z7324 u83 83),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2344,(R (R Z7828 u119 119) u123 123),Z2344,Z2344⟩,Z3758⟩,⟨⟨(R u74 Z508 74),(R Z6418 u83 83),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u96 Z1600 96),(R Z7418 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u53 (R u49 Z2682 49) 53),Z4948⟩,⟨⟨Z743,(R Z6692 u119 119),Z743,Z743⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z7544 u123 123),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R (R Z3023 u51 51) u57 57),Z5303⟩,⟨⟨Z1127,Z6843,Z1127,Z1127⟩,⟨(R Z2159 u10 10),Z7644,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3436,Z5682⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5745,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u32 Z1219 32),(R Z6928 u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2208,Z7672,Z2208,Z2208⟩,Z3512⟩,⟨⟨(R u71 (R Z348 u67 67) 71),Z6240,(R u71 (R Z348 u67 67) 71),(R u71 (R Z348 u67 67) 71)⟩,⟨Z1484,Z7346,Z1484,Z1484⟩,(R u112 Z2389 112),Z3852⟩,⟨⟨(R Z559 u67 67),(R Z6472 u116 116),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1649 96),(R Z7447 u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2780,Z5087⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6778,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1971,(R Z7583 u83 83),Z1971,Z1971⟩,Z3158,Z5411⟩⟩,⟨⟨⟨Z180,Z5831,Z180,Z180⟩,⟨(R Z1301 u81 81),(R Z7018 u119 119),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u112 Z2274 112),Z7717,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3615⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z6302,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1513,(R Z7375 u123 123),Z1513,Z1513⟩,(R u112 Z2437 112),Z3879⟩,⟨⟨Z621,Z6544,Z621,Z621⟩,⟨Z1749,(R Z7479 u119 119),Z1749,Z1749⟩,Z2840,Z5147⟩,⟨⟨Z1027,(R Z6802 u119 119),Z1027,Z1027⟩,⟨(R u48 Z2047 48),(R (R Z7608 u83 83) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3262 u119 119) u123 123),Z5537⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5867,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u74 Z1350 74),Z7310,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2326,Z7802,Z2326,Z2326⟩,Z3672⟩,⟨⟨(R u74 Z496 74),Z6370,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u96 Z1556 96),(R Z7394 u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2483 112),Z4854⟩,⟨⟨Z679,(R Z6648 u123 123),Z679,Z679⟩,⟨Z1844,(R Z7506 u116 116),Z1844,Z1844⟩,Z2988,Z5224⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z6824,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7625 u83 83) u123 123),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3333,Z5651⟩⟩,⟨⟨⟨Z287,Z5998,Z287,Z287⟩,⟨(R u32 Z1420 32),(R (R Z7328 u83 83) u119 119),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2349 48),Z3762⟩,⟨⟨Z512,(R (R Z6426 u83 83) u116 116),Z512,Z512⟩,⟨(R u96 Z1604 96),Z7423,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u53 (R u49 Z2692 49) 53),Z5028⟩,⟨⟨(R u71 Z765 71),(R Z6704 u123 123),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1924,(R (R Z7553 u116 116) u119 119),Z1924,Z1924⟩,Z3075,Z5309⟩,⟨⟨Z1137,Z6858,Z1137,Z1137⟩,⟨(R u74 Z2166 74),(R Z7648 u119 119),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3447,Z5692⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5760,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u96 Z1235 96),(R Z6968 u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u99 Z2226 99),(R Z7682 u119 119),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3531⟩,⟨⟨Z353,Z6250,Z353,Z353⟩,⟨Z1500,Z7350,Z1500,Z1500⟩,(R u48 Z2407 48),Z3860⟩,⟨⟨(R Z564 u67 67),(R Z6488 u123 123),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1653 96),(R Z7451 u123 123),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2785 u114 114) u117 117),Z5101⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6785,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1977,(R Z7587 u83 83),Z1977,Z1977⟩,Z3182,Z5453⟩⟩,⟨⟨⟨Z186,Z5836,Z186,Z186⟩,⟨Z1307,Z7296,Z1307,Z1307⟩,⟨(R u112 Z2281 112),(R Z7729 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3619⟩,⟨⟨(R u65 Z443 65),Z6320,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1521 32),(R Z7379 u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2469 48),Z4733⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z6560,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z7491 u83 83),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2866,Z5183⟩,⟨⟨(R (R Z1038 u83 83) u116 116),(R Z6811 u83 83),(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨(R u112 Z2061 112),(R (R Z7612 u83 83) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u48 (R u32 Z3283 32) 48),Z5580⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5871,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1374,Z7315,Z1374,Z1374⟩,⟨Z2333,(R Z7812 u119 119),Z2333,Z2333⟩,Z3703⟩,⟨⟨(R u74 Z500 74),(R Z6388 u119 119),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1561 96),Z7399,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2645,Z4903⟩,⟨⟨(R Z697 u10 10),(R Z6664 u116 116),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u99 Z1851 99),Z7512,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R (R Z2996 u114 114) u121 121),Z5260⟩,⟨⟨Z1102,Z6828,Z1102,Z1102⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R Z7629 u83 83) u119 119),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3341,Z5662⟩⟩,⟨⟨⟨Z293,Z6020,Z293,Z293⟩,⟨(R u96 Z1440 96),Z7332,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2360 48),Z3794⟩,⟨⟨(R u3 Z529 3),(R (R Z6434 u83 83) u119 119),(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1608 96),(R Z7428 u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u53 (R u49 Z2699 49) 53),Z5061⟩,⟨⟨Z777,Z6719,Z777,Z777⟩,⟨Z1943,(R Z7568 u83 83),Z1943,Z1943⟩,(R (R Z3103 u116 116) u123 123),Z5355⟩,⟨⟨Z1142,Z6862,Z1142,Z1142⟩,⟨(R u74 Z2171 74),Z7660,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3456,Z5699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5706,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1161,(R Z6874 u119 119),Z1161,Z1161⟩,⟨Z2179,(R Z7665 u123 123),Z2179,Z2179⟩,Z3493⟩,⟨⟨Z298,Z6056,Z298,Z298⟩,⟨(R u96 Z1451 96),Z7338,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2376 112),Z3829⟩,⟨⟨Z541,(R (R Z6444 u83 83) u123 123),Z541,Z541⟩,⟨(R u32 Z1642 32),Z7433,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2748,Z5067⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6771,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1955,(R (R Z7574 u83 83) u119 119),Z1955,Z1955⟩,Z3121,Z5368⟩⟩,⟨⟨⟨Z141,Z5792,Z141,Z141⟩,⟨(R u96 Z1244 96),Z6977,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2248 48),(R Z7693 u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3560⟩,⟨⟨(R Z378 u7 7),Z6276,(R Z378 u7 7),(R Z378 u7 7)⟩,⟨Z1506,(R Z7360 u123 123),Z1506,Z1506⟩,(R u112 Z2430 112),Z3866⟩,⟨⟨(R u74 Z595 74),Z6508,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1658 96),Z7465,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2795,Z5137⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6793 u83 83),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u99 Z2014 99),(R (R Z7593 u83 83) u119 119),(R u99 Z2014 99),(R u99 Z2014 99)⟩,Z3208,Z5493⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5852,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u74 Z1339 74),Z7302,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2310,(R Z7750 u119 119),Z2310,Z2310⟩,Z3639⟩,⟨⟨(R u65 Z452 65),(R Z6336 u119 119),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1532 32),(R (R Z7386 u116 116) u123 123),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2475 112),Z4763⟩,⟨⟨Z663,(R Z6616 u119 119),Z663,Z663⟩,⟨(R u115 (R u99 Z1797 99) 115),(R (R Z7497 u83 83) u119 119),(R u115 (R u99 Z1797 99) 115),(R u115 (R u99 Z1797 99) 115)⟩,Z2946,Z5191⟩,⟨⟨(R u53 Z1046 53),(R (R Z6816 u83 83) u123 123),(R u53 Z1046 53),(R u53 Z1046 53)⟩,⟨(R u112 Z2071 112),(R Z7617 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u112 (R u96 Z3310 96) 112),Z5586⟩⟩,⟨⟨⟨Z267,(R Z5938 u119 119),Z267,Z267⟩,⟨Z1398,(R Z7320 u83 83),Z1398,Z1398⟩,⟨Z2341,(R (R Z7819 u116 116) u119 119),Z2341,Z2341⟩,Z3712⟩,⟨⟨(R u74 Z505 74),(R Z6408 u83 83),(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1581 32),(R Z7411 u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R Z2650 u50 50) u51 51),Z4916⟩,⟨⟨Z736,Z6680,Z736,Z736⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z7527 u119 119),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,Z3009,Z5267⟩,⟨⟨Z1122,Z6836,Z1122,Z1122⟩,⟨Z2142,Z7638,Z2142,Z2142⟩,Z3399,Z5674⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5733,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u32 Z1215 32),(R Z6919 u83 83),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2183,(R Z7669 u119 119),Z2183,Z2183⟩,Z3500⟩,⟨⟨(R u71 Z341 71),(R Z6080 u116 116),(R u71 Z341 71),(R u71 Z341 71)⟩,⟨(R u96 Z1458 96),Z7342,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2386 112),Z3847⟩,⟨⟨Z548,Z6456,Z548,Z548⟩,⟨(R u96 Z1646 96),(R Z7440 u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2774,Z5071⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6775 u119 119),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1959,(R Z7578 u83 83),Z1959,Z1959⟩,(R Z3155 u117 117),Z5389⟩⟩,⟨⟨⟨Z160,Z5813,Z160,Z160⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6981,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2261 48),(R Z7708 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3579⟩,⟨⟨(R u71 Z385 71),(R Z6288 u123 123),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1510,Z7372,Z1510,Z1510⟩,(R u112 Z2434 112),Z3876⟩,⟨⟨(R u74 Z607 74),Z6524,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7470 u119 119),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u53 Z2802 53),Z5144⟩,⟨⟨Z999,Z6798,Z999,Z999⟩,⟨(R u48 Z2035 48),(R Z7605 u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3234,Z5507⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5863,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u74 Z1343 74),(R Z7307 u83 83),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2314,(R Z7765 u119 119),Z2314,Z2314⟩,Z3656⟩,⟨⟨(R u74 Z491 74),Z6348,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1546 96),Z7391,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2480 112),Z4775⟩,⟨⟨Z669,(R Z6632 u116 116),Z669,Z669⟩,⟨Z1818,Z7502,Z1818,Z1818⟩,Z2965,Z5213⟩,⟨⟨Z1076,Z6821,Z1076,Z1076⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R (R Z7621 u83 83) u116 116) u123 123),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3326,Z5647⟩⟩,⟨⟨⟨Z283,Z5968,Z283,Z283⟩,⟨(R (R Z1410 u83 83) u123 123),(R Z7325 u83 83),(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨Z2345,(R Z7829 u119 119),Z2345,Z2345⟩,Z3759⟩,⟨⟨(R u74 Z509 74),(R Z6420 u83 83),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u96 Z1601 96),(R (R Z7419 u83 83) u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u53 (R u49 Z2686 49) 53),Z4957⟩,⟨⟨(R Z746 u7 7),(R (R Z6696 u119 119) u123 123),(R Z746 u7 7),(R Z746 u7 7)⟩,⟨(R (R Z1920 u97 97) u117 117),Z7545,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R (R Z3025 u51 51) u57 57),Z5304⟩,⟨⟨Z1128,(R Z6844 u119 119),Z1128,Z1128⟩,⟨(R Z2162 u10 10),Z7645,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3437,Z5683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5746,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1221 32),Z6936,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u99 Z2217 99),(R (R Z7674 u116 116) u119 119),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3515⟩,⟨⟨(R u71 (R Z349 u67 67) 71),(R Z6242 u83 83),(R u71 (R Z349 u67 67) 71),(R u71 (R Z349 u67 67) 71)⟩,⟨Z1485,(R Z7347 u116 116),Z1485,Z1485⟩,(R u112 Z2390 112),Z3854⟩,⟨⟨(R Z560 u67 67),Z6476,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1650 96),Z7448,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z2781 u114 114) u117 117),Z5091⟩,⟨⟨Z920,Z6779,Z920,Z920⟩,⟨Z1972,(R (R Z7584 u83 83) u119 119),Z1972,Z1972⟩,Z3175,Z5414⟩⟩,⟨⟨⟨Z182,Z5832,Z182,Z182⟩,⟨(R (R Z1304 u81 81) u121 121),Z7293,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u112 Z2275 112),(R (R Z7719 u116 116) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3616⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z6304,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1514,Z7376,Z1514,Z1514⟩,(R u48 Z2456 48),Z3880⟩,⟨⟨Z622,(R Z6548 u116 116),Z622,Z622⟩,⟨Z1751,(R Z7483 u119 119),Z1751,Z1751⟩,Z2841,Z5160⟩,⟨⟨Z1029,(R Z6806 u83 83),Z1029,Z1029⟩,⟨(R u48 Z2048 48),(R Z7609 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3264,Z5540⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5868,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u74 Z1353 74),Z7312,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2327,(R (R Z7804 u116 116) u119 119),Z2327,Z2327⟩,Z3697⟩,⟨⟨(R u74 Z497 74),Z6372,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1557 96),(R Z7395 u123 123),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2484 112),Z4875⟩,⟨⟨Z680,Z6652,Z680,Z680⟩,⟨(R u99 Z1845 99),(R Z7508 u119 119),(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z2991,Z5247⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R Z6825 u119 119),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z2110,(R Z7626 u83 83),Z2110,Z2110⟩,Z3335,Z5652⟩⟩,⟨⟨⟨Z289,Z6004,Z289,Z289⟩,⟨(R u32 Z1426 32),(R Z7329 u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2350 48),Z3763⟩,⟨⟨(R u3 Z517 3),(R (R Z6428 u83 83) u116 116),(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u96 Z1605 96),Z7424,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u53 (R u49 Z2693 49) 53),Z5053⟩,⟨⟨(R u71 Z767 71),Z6708,(R u71 Z767 71),(R u71 Z767 71)⟩,⟨Z1931,(R Z7561 u119 119),Z1931,Z1931⟩,Z3078,Z5312⟩,⟨⟨Z1139,(R Z6859 u119 119),Z1139,Z1139⟩,⟨Z2167,Z7649,Z2167,Z2167⟩,Z3451,Z5694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5780,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1236 96),Z6971,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2228,(R (R Z7683 u119 119) u123 123),Z2228,Z2228⟩,Z3553⟩,⟨⟨Z366,Z6252,Z366,Z366⟩,⟨Z1501,Z7352,Z1501,Z1501⟩,(R u48 Z2408 48),Z3861⟩,⟨⟨(R Z588 u10 10),Z6492,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1654 96),Z7461,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R Z2786 u114 114),Z5114⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z6787 u116 116),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1991,(R Z7589 u83 83),Z1991,Z1991⟩,Z3184,Z5459⟩⟩,⟨⟨⟨Z187,Z5837,Z187,Z187⟩,⟨Z1316,Z7297,Z1316,Z1316⟩,⟨(R u112 Z2285 112),Z7741,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3620⟩,⟨⟨(R u65 Z446 65),Z6324,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1522 32),(R Z7381 u123 123),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2471 48),Z4736⟩,⟨⟨Z648,Z6604,Z648,Z648⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z7493 u83 83),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,(R (R Z2887 u116 116) u119 119),Z5184⟩,⟨⟨(R (R Z1039 u83 83) u116 116),(R (R Z6812 u83 83) u116 116),(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨(R u112 Z2064 112),(R Z7613 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u48 (R u32 Z3284 32) 48),Z5581⟩⟩,⟨⟨⟨Z247,Z5872,Z247,Z247⟩,⟨Z1375,(R Z7316 u119 119),Z1375,Z1375⟩,⟨Z2335,(R (R Z7813 u119 119) u123 123),Z2335,Z2335⟩,Z3704⟩,⟨⟨(R u74 Z501 74),Z6392,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1575 32),Z7401,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2646,Z4904⟩,⟨⟨(R u74 Z702 74),(R (R Z6668 u116 116) u123 123),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u99 Z1853 99),Z7515,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R (R Z2997 u114 114) u121 121),Z5263⟩,⟨⟨Z1105,Z6829,Z1105,Z1105⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z7630 u83 83) u123 123),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3393,Z5667⟩⟩,⟨⟨⟨Z294,(R Z6024 u123 123),Z294,Z294⟩,⟨(R u96 Z1444 96),Z7333,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2361 48),Z3799⟩,⟨⟨(R u3 Z530 3),(R (R Z6436 u83 83) u119 119),(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u32 Z1628 32),Z7429,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u53 (R u49 Z2700 49) 53),Z5062⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6723,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1948,(R Z7570 u83 83),Z1948,Z1948⟩,Z3105,Z5358⟩,⟨⟨Z1143,(R Z6863 u116 116),Z1143,Z1143⟩,⟨(R u74 Z2172 74),(R Z7661 u116 116),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3462,Z5700⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5707,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1177 71),Z6877,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨(R u74 Z2180 74),Z7666,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3495⟩,⟨⟨Z299,Z6060,Z299,Z299⟩,⟨(R u96 Z1452 96),(R Z7339 u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2377 112),Z3830⟩,⟨⟨Z542,(R Z6448 u83 83),Z542,Z542⟩,⟨(R u96 Z1643 96),Z7434,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2749,Z5068⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6772,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1956,(R Z7575 u83 83),Z1956,Z1956⟩,Z3141,Z5374⟩⟩,⟨⟨⟨(R u3 Z146 3),Z5794,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1254,(R Z6978 u119 119),Z1254,Z1254⟩,⟨(R u48 Z2254 48),Z7696,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3561⟩,⟨⟨Z379,(R Z6278 u119 119),Z379,Z379⟩,⟨Z1507,Z7361,Z1507,Z1507⟩,(R u112 Z2431 112),Z3868⟩,⟨⟨Z599,(R Z6512 u116 116),Z599,Z599⟩,⟨Z1712,(R Z7466 u123 123),Z1712,Z1712⟩,Z2796,Z5139⟩,⟨⟨Z989,Z6794,Z989,Z989⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7594 u83 83),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3210,Z5501⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5854,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1340,(R Z7303 u119 119),Z1340,Z1340⟩,⟨Z2311,Z7753,Z2311,Z2311⟩,Z3641⟩,⟨⟨(R u74 Z486 74),Z6340,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u32 Z1533 32),(R Z7387 u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2476 112),Z4767⟩,⟨⟨Z665,Z6620,Z665,Z665⟩,⟨(R u115 (R u99 Z1799 99) 115),(R Z7498 u83 83),(R u115 (R u99 Z1799 99) 115),(R u115 (R u99 Z1799 99) 115)⟩,Z2958,Z5192⟩,⟨⟨(R u53 Z1057 53),(R Z6817 u83 83),(R u53 Z1057 53),(R u53 Z1057 53)⟩,⟨(R u112 Z2073 112),(R (R Z7618 u83 83) u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3318,Z5597⟩⟩,⟨⟨⟨Z277,Z5942,Z277,Z277⟩,⟨(R Z1407 u83 83),(R Z7321 u83 83),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2342,(R Z7823 u119 119),Z2342,Z2342⟩,Z3733⟩,⟨⟨(R u74 Z506 74),(R Z6410 u83 83),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u32 Z1582 32),(R Z7415 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z2651 u50 50) u51 51),Z4926⟩,⟨⟨Z737,(R Z6684 u123 123),Z737,Z737⟩,⟨Z1899,Z7539,Z1899,Z1899⟩,Z3018,Z5280⟩,⟨⟨Z1125,Z6840,Z1125,Z1125⟩,⟨Z2144,(R Z7639 u119 119),Z2144,Z2144⟩,Z3433,Z5679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5743,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1216 32),Z6920,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2189,Z7670,Z2189,Z2189⟩,Z3505⟩,⟨⟨(R u71 Z346 71),Z6084,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1466,Z7343,Z1466,Z1466⟩,(R u112 Z2387 112),Z3848⟩,⟨⟨Z551,Z6464,Z551,Z551⟩,⟨(R u96 Z1647 96),Z7445,(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2775,Z5072⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6776,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1960,(R Z7580 u83 83),Z1960,Z1960⟩,(R (R Z3156 u117 117) u121 121),Z5396⟩⟩,⟨⟨⟨Z161,Z5815,Z161,Z161⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6988 u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2269 112),Z7713,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3613⟩,⟨⟨(R u71 Z386 71),Z6292,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨Z1511,(R Z7373 u119 119),Z1511,Z1511⟩,(R u112 Z2435 112),Z3877⟩,⟨⟨Z616,(R Z6528 u123 123),Z616,Z616⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7474 u116 116),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u53 Z2803 53),Z5145⟩,⟨⟨Z1005,Z6799,Z1005,Z1005⟩,⟨(R u48 Z2039 48),(R (R Z7606 u83 83) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3235,Z5508⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5864,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u74 Z1347 74),Z7308,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2315,Z7798,Z2315,Z2315⟩,Z3660⟩,⟨⟨(R u74 Z492 74),(R Z6352 u83 83),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1547 96),(R Z7392 u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2481 112),Z4779⟩,⟨⟨Z670,(R Z6640 u119 119),Z670,Z670⟩,⟨Z1834,Z7504,Z1834,Z1834⟩,(R (R Z2968 u50 50) u57 57),Z5217⟩,⟨⟨Z1082,Z6822,Z1082,Z1082⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7623 u83 83) u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3328,Z5648⟩⟩,⟨⟨⟨Z285,(R Z5978 u83 83),Z285,Z285⟩,⟨(R (R Z1411 u83 83) u123 123),(R (R Z7326 u83 83) u116 116),(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨Z2346,(R (R Z7844 u119 119) u123 123),Z2346,Z2346⟩,Z3760⟩,⟨⟨(R u74 Z510 74),(R Z6422 u83 83),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u96 Z1602 96),(R Z7420 u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u53 (R u49 Z2687 49) 53),Z5001⟩,⟨⟨(R Z749 u7 7),(R Z6698 u119 119),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R (R Z1922 u97 97) u117 117),Z7547,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z3052,Z5305⟩,⟨⟨Z1130,Z6856,Z1130,Z1130⟩,⟨Z2164,(R Z7646 u116 116),Z2164,Z2164⟩,Z3439,Z5684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5749,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1229 96),(R Z6966 u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2219,(R Z7678 u119 119),Z2219,Z2219⟩,Z3521⟩,⟨⟨(R u71 (R Z351 u67 67) 71),(R Z6244 u83 83),(R u71 (R Z351 u67 67) 71),(R u71 (R Z351 u67 67) 71)⟩,⟨Z1486,Z7348,Z1486,Z1486⟩,(R u48 Z2404 48),Z3856⟩,⟨⟨(R Z562 u67 67),(R Z6480 u119 119),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1651 96),(R Z7449 u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z2782 u114 114) u117 117),Z5097⟩,⟨⟨Z923,Z6781,Z923,Z923⟩,⟨Z1974,(R Z7585 u83 83),Z1974,Z1974⟩,Z3180,Z5416⟩⟩,⟨⟨⟨Z183,Z5833,Z183,Z183⟩,⟨(R (R Z1305 u81 81) u121 121),(R Z7294 u83 83),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u112 Z2279 112),(R Z7723 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3617⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z6308,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1515,(R Z7377 u116 116),Z1515,Z1515⟩,(R u48 Z2457 48),Z3881⟩,⟨⟨Z628,Z6552,Z628,Z628⟩,⟨Z1753,(R (R Z7484 u119 119) u123 123),Z1753,Z1753⟩,Z2852,Z5164⟩,⟨⟨(R Z1036 u83 83),(R Z6808 u83 83),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u48 Z2050 48),(R (R Z7610 u83 83) u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u48 (R u32 Z3274 32) 48),Z5541⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5869,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1355,Z7313,Z1355,Z1355⟩,⟨Z2329,(R Z7808 u119 119),Z2329,Z2329⟩,Z3699⟩,⟨⟨(R u74 Z498 74),(R Z6380 u116 116),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1559 96),(R Z7397 u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2485 112),Z4900⟩,⟨⟨(R Z694 u10 10),(R Z6656 u116 116),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u99 Z1846 99),Z7509,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R (R Z2993 u114 114) u121 121),Z5257⟩,⟨⟨Z1095,Z6826,Z1095,Z1095⟩,⟨Z2116,(R (R Z7627 u83 83) u119 119),Z2116,Z2116⟩,Z3337,Z5658⟩⟩,⟨⟨⟨Z291,(R Z6008 u116 116),Z291,Z291⟩,⟨(R u32 Z1431 32),(R (R Z7330 u83 83) u123 123),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2351 48),Z3764⟩,⟨⟨Z518,(R Z6430 u83 83),Z518,Z518⟩,⟨(R u96 Z1606 96),Z7426,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u53 (R u49 Z2694 49) 53),Z5056⟩,⟨⟨(R u71 Z768 71),(R Z6712 u123 123),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1934,(R (R Z7562 u119 119) u123 123),Z1934,Z1934⟩,Z3094,Z5339⟩,⟨⟨Z1140,Z6860,Z1140,Z1140⟩,⟨(R u74 Z2169 74),(R Z7650 u123 123),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3452,Z5697⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5785,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u96 Z1238 96),Z6972,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u99 Z2230 99),(R Z7684 u119 119),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3555⟩,⟨⟨Z372,Z6262,Z372,Z372⟩,⟨Z1502,Z7354,Z1502,Z1502⟩,(R u48 Z2411 48),Z3862⟩,⟨⟨Z590,Z6496,Z590,Z590⟩,⟨(R u96 Z1655 96),(R Z7462 u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u53 Z2789 53),Z5116⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z6788,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u99 Z2004 99),(R Z7590 u83 83),(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z3189,Z5463⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5848,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1329,Z7299,Z1329,Z1329⟩,⟨(R u112 Z2286 112),Z7743,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3632⟩,⟨⟨(R u65 Z447 65),(R Z6328 u116 116),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1523 32),(R Z7383 u116 116),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2472 112),Z4742⟩,⟨⟨Z654,(R Z6606 u116 116),Z654,Z654⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z7494 u83 83),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,(R (R Z2888 u116 116) u119 119),Z5185⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R Z6813 u83 83),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u112 Z2065 112),(R (R Z7614 u83 83) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u112 (R u96 Z3300 96) 112),Z5582⟩⟩,⟨⟨⟨Z261,Z5879,Z261,Z261⟩,⟨Z1376,Z7317,Z1376,Z1376⟩,⟨Z2338,(R Z7814 u119 119),Z2338,Z2338⟩,Z3706⟩,⟨⟨(R u74 Z502 74),(R Z6396 u123 123),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1576 32),Z7403,(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2647,Z4906⟩,⟨⟨(R u74 Z704 74),(R Z6670 u116 116),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1857,(R Z7518 u119 119),Z1857,Z1857⟩,(R Z2998 u114 114),Z5264⟩,⟨⟨Z1114,Z6831,Z1114,Z1114⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7632 u83 83) u123 123),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3394,Z5668⟩⟩,⟨⟨⟨Z295,Z6040,Z295,Z295⟩,⟨(R u96 Z1445 96),Z7335,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2362 48),Z3823⟩,⟨⟨Z531,(R Z6438 u83 83),Z531,Z531⟩,⟨(R u32 Z1632 32),(R Z7430 u119 119),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2734,Z5063⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6727 u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1951,(R Z7571 u83 83),Z1951,Z1951⟩,Z3108,Z5359⟩,⟨⟨Z1145,(R Z6865 u119 119),Z1145,Z1145⟩,⟨Z2176,Z7662,Z2176,Z2176⟩,Z3488,Z5701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5720,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u71 Z1188 71),(R Z6878 u119 119),(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨(R u74 Z2181 74),(R Z7667 u116 116),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3496⟩,⟨⟨(R u71 Z328 71),Z6062,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 Z1456 96),Z7340,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2378 112),Z3831⟩,⟨⟨Z544,Z6450,Z544,Z544⟩,⟨(R u96 Z1644 96),Z7436,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2750,Z5069⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6773 u116 116),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1957,(R (R Z7576 u83 83) u123 123),Z1957,Z1957⟩,(R (R Z3152 u117 117) u121 121),Z5378⟩⟩,⟨⟨⟨Z158,Z5801,Z158,Z158⟩,⟨(R (R Z1275 u9 9) u17 17),Z6979,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2255 48),Z7705,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3564⟩,⟨⟨(R u71 Z380 71),(R Z6280 u119 119),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1508,Z7370,Z1508,Z1508⟩,(R u112 Z2432 112),Z3874⟩,⟨⟨Z600,Z6516,Z600,Z600⟩,⟨Z1723,Z7467,Z1723,Z1723⟩,Z2797,Z5141⟩,⟨⟨Z992,Z6795,Z992,Z992⟩,⟨(R u71 Z2018 71),(R (R Z7595 u83 83) u123 123),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3211,Z5502⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5859,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u74 Z1341 74),Z7304,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2312,(R Z7759 u119 119),Z2312,Z2312⟩,Z3653⟩,⟨⟨(R u74 Z488 74),(R Z6344 u123 123),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u32 Z1534 32),(R Z7388 u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2477 112),Z4769⟩,⟨⟨Z667,(R Z6624 u123 123),Z667,Z667⟩,⟨(R u115 (R u99 Z1808 99) 115),(R (R Z7499 u83 83) u123 123),(R u115 (R u99 Z1808 99) 115),(R u115 (R u99 Z1808 99) 115)⟩,Z2959,Z5204⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z6818,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u112 Z2074 112),(R (R (R Z7619 u83 83) u116 116) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3320,Z5603⟩⟩,⟨⟨⟨Z281,Z5956,Z281,Z281⟩,⟨(R (R Z1408 u83 83) u123 123),(R Z7322 u83 83),(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨Z2343,Z7826,Z2343,Z2343⟩,Z3756⟩,⟨⟨(R u74 Z507 74),(R Z6412 u83 83),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u96 Z1599 96),(R (R Z7417 u83 83) u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R Z2652 u50 50) u51 51),Z4932⟩,⟨⟨Z740,Z6686,Z740,Z740⟩,⟨Z1906,(R Z7542 u119 119),Z1906,Z1906⟩,(R (R Z3021 u51 51) u57 57),Z5284⟩,⟨⟨Z1126,Z6841,Z1126,Z1126⟩,⟨(R Z2158 u10 10),Z7640,(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3434,Z5681⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5744,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1218 32),Z6924,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2205,(R Z7671 u123 123),Z2205,Z2205⟩,Z3510⟩,⟨⟨(R u71 (R Z347 u67 67) 71),Z6092,(R u71 (R Z347 u67 67) 71),(R u71 (R Z347 u67 67) 71)⟩,⟨Z1483,Z7345,Z1483,Z1483⟩,(R u112 Z2388 112),Z3849⟩,⟨⟨Z557,Z6468,Z557,Z557⟩,⟨(R u96 Z1648 96),Z7446,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2776,Z5083⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6777 u123 123),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1962,(R Z7581 u83 83),Z1962,Z1962⟩,(R (R Z3157 u117 117) u121 121),Z5409⟩⟩,⟨⟨⟨Z178,Z5816,Z178,Z178⟩,⟨Z1281,(R Z7012 u119 119),Z1281,Z1281⟩,⟨(R u112 Z2273 112),(R Z7714 u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3614⟩,⟨⟨Z405,(R Z6300 u83 83),Z405,Z405⟩,⟨Z1512,Z7374,Z1512,Z1512⟩,(R u112 Z2436 112),Z3878⟩,⟨⟨Z618,Z6532,Z618,Z618⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7475 u116 116) u119 119),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2807,Z5146⟩,⟨⟨Z1015,Z6801,Z1015,Z1015⟩,⟨(R u48 Z2045 48),(R Z7607 u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3260 u123 123),Z5521⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5865,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u74 Z1349 74),Z7309,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2319,(R Z7799 u119 119),Z2319,Z2319⟩,Z3665⟩,⟨⟨(R u74 Z495 74),Z6356,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1549 96),(R (R Z7393 u119 119) u123 123),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2482 112),Z4848⟩,⟨⟨Z671,Z6644,Z671,Z671⟩,⟨(R Z1839 u35 35),Z7505,(R Z1839 u35 35),(R Z1839 u35 35)⟩,(R (R Z2970 u50 50) u57 57),Z5221⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R Z6823 u116 116),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7624 u83 83),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3331,Z5649⟩⟩,⟨⟨⟨Z286,Z5992,Z286,Z286⟩,⟨(R (R Z1412 u83 83) u123 123),(R Z7327 u83 83),(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨Z2347,(R Z7845 u119 119),Z2347,Z2347⟩,Z3761⟩,⟨⟨(R u74 Z511 74),(R Z6424 u83 83),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u96 Z1603 96),(R Z7422 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u53 (R u49 Z2688 49) 53),Z5007⟩,⟨⟨(R u71 Z761 71),(R Z6700 u119 119),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7548 u119 119),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z3054,Z5306⟩,⟨⟨Z1131,(R Z6857 u116 116),Z1131,Z1131⟩,⟨Z2165,Z7647,Z2165,Z2165⟩,Z3445,Z5686⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5752,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u96 Z1232 96),(R (R Z6967 u83 83) u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u99 Z2224 99),Z7681,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3528⟩,⟨⟨(R u71 (R Z352 u67 67) 71),Z6248,(R u71 (R Z352 u67 67) 71),(R u71 (R Z352 u67 67) 71)⟩,⟨Z1499,(R Z7349 u119 119),Z1499,Z1499⟩,(R u48 Z2405 48),Z3859⟩,⟨⟨(R Z563 u67 67),Z6484,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1652 96),Z7450,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2783 u114 114) u117 117),Z5100⟩,⟨⟨(R Z930 u81 81),Z6783,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1976,(R (R Z7586 u83 83) u123 123),Z1976,Z1976⟩,Z3181,Z5417⟩⟩,⟨⟨⟨Z185,Z5834,Z185,Z185⟩,⟨(R (R Z1306 u81 81) u121 121),Z7295,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u112 Z2280 112),Z7726,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3618⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z6318,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1516,Z7378,Z1516,Z1516⟩,(R u48 Z2462 48),Z3886⟩,⟨⟨Z634,(R Z6556 u119 119),Z634,Z634⟩,⟨Z1756,(R Z7485 u119 119),Z1756,Z1756⟩,Z2864,Z5167⟩,⟨⟨(R (R Z1037 u83 83) u116 116),(R Z6810 u83 83),(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R u112 Z2058 112),(R Z7611 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5555⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5870,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1360,(R Z7314 u116 116),Z1360,Z1360⟩,⟨Z2332,Z7811,Z2332,Z2332⟩,Z3701⟩,⟨⟨(R u74 Z499 74),Z6384,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u96 Z1560 96),(R Z7398 u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2487 112),Z4902⟩,⟨⟨Z695,(R (R Z6660 u116 116) u119 119),Z695,Z695⟩,⟨(R u99 Z1848 99),(R Z7510 u123 123),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R (R Z2994 u114 114) u121 121),Z5259⟩,⟨⟨Z1101,(R Z6827 u123 123),Z1101,Z1101⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R (R Z7628 u83 83) u119 119) u123 123),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3339,Z5661⟩⟩,⟨⟨⟨Z292,Z6012,Z292,Z292⟩,⟨(R u32 Z1432 32),(R Z7331 u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2352 48),Z3793⟩,⟨⟨Z519,(R Z6432 u83 83),Z519,Z519⟩,⟨(R u96 Z1607 96),Z7427,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u53 (R u49 Z2698 49) 53),Z5058⟩,⟨⟨Z773,Z6716,Z773,Z773⟩,⟨Z1937,(R Z7567 u83 83),Z1937,Z1937⟩,(R Z3101 u123 123),Z5353⟩,⟨⟨Z1141,(R Z6861 u123 123),Z1141,Z1141⟩,⟨Z2170,Z7651,Z2170,Z2170⟩,Z3454,Z5698⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5787,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u96 Z1241 96),Z6974,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u99 Z2233 99),Z7689,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3557⟩,⟨⟨(R Z374 u7 7),(R Z6272 u116 116),(R Z374 u7 7),(R Z374 u7 7)⟩,⟨Z1503,Z7355,Z1503,Z1503⟩,(R u112 Z2428 112),Z3863⟩,⟨⟨(R Z591 u10 10),Z6502,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1656 96),Z7463,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u53 Z2790 53),Z5127⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6789 u119 119),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u71 Z2007 71),(R (R Z7591 u83 83) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3190,Z5473⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5849,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1333 u10 10),Z7300,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2287 112),(R Z7744 u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3633⟩,⟨⟨(R u65 Z449 65),Z6330,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1530 32),(R (R Z7384 u116 116) u119 119),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2473 112),Z4751⟩,⟨⟨Z657,(R Z6608 u116 116),Z657,Z657⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R Z7495 u83 83) u116 116),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,(R (R Z2891 u116 116) u119 119),Z5186⟩,⟨⟨(R Z1041 u116 116),(R (R Z6814 u83 83) u119 119),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u112 Z2067 112),(R Z7615 u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u112 (R u96 Z3306 96) 112),Z5583⟩⟩,⟨⟨⟨Z262,(R Z5930 u116 116),Z262,Z262⟩,⟨Z1380,(R Z7318 u123 123),Z1380,Z1380⟩,⟨Z2339,(R Z7817 u123 123),Z2339,Z2339⟩,Z3708⟩,⟨⟨(R u74 Z503 74),(R Z6402 u83 83),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1578 32),Z7404,(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2648,Z4910⟩,⟨⟨Z721,(R Z6672 u116 116),Z721,Z721⟩,⟨(R Z1870 u116 116),Z7523,(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z3005,Z5265⟩,⟨⟨Z1119,Z6832,Z1119,Z1119⟩,⟨Z2136,Z7633,Z2136,Z2136⟩,Z3395,Z5669⟩⟩,⟨⟨⟨Z296,Z6044,Z296,Z296⟩,⟨(R u96 Z1446 96),Z7336,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2364 48),Z3827⟩,⟨⟨(R u3 Z532 3),(R Z6440 u83 83),(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u32 Z1633 32),Z7431,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u53 Z2736 53),Z5064⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6767,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1953,(R (R Z7572 u83 83) u116 116),Z1953,Z1953⟩,Z3109,Z5360⟩,⟨⟨Z1147,(R Z6867 u123 123),Z1147,Z1147⟩,⟨(R u74 Z2177 74),(R Z7663 u119 119),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3489,Z5702⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22582 ok22582)
