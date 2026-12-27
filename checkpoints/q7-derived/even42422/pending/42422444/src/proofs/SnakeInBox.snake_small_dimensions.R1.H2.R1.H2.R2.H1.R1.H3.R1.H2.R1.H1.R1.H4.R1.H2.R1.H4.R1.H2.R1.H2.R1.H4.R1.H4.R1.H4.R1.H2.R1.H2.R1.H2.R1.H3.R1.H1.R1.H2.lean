import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s30975 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 101716168335525) (lf 7895963154052764991516) (lf 101716168335525) (lf 101716168335525)) (node (lf 1564833) (lf 7896161326730020814902) (lf 1564833) (lf 1564833)) (node (lf 761945) (lf 9224065669270903930894) (lf 761945) (lf 761945))) (node (node (lf 1171471) (lf 8043465042451602014224) (lf 1171471) (lf 1171471)) (node (lf 61026049810471) (lf 7527046288075924013086) (lf 61026049810471) (lf 61026049810471)) (node (lf 981897982156300426) (lf 1071945231127920648) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056437) (lf 13288128534) (lf 2056437) (lf 2056437))) (node (node (lf 117110136316053) (lf 5829873772398985314328) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 7379535391378320605224) (lf 99517816152213) (lf 99517816152213)) (node (lf 8781650092566125265038) (lf 882795691481792545) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104664527037) (lf 8781451911086266007590) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386137229) (lf 810731504266543128) (lf 103914386137229) (lf 103914386137229)) (node (lf 138001394393259) (lf 7822257252446690033710) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384921) (lf 76974940848136) (lf 14564384921) (lf 14564384921)) (node (lf 3211559) (lf 111063962566726) (lf 3211559) (lf 3211559)))) (node (node (node (lf 84122371432583) (lf 3514795) (lf 84122371432583) (lf 84122371432583)) (node (lf 8560118009301034123400) (lf 7379508363183486566428) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 116561924391109) (lf 8043699252721969889338) (lf 116561924391109) (lf 116561924391109)) (node (lf 1777825) (lf 134149948997646) (lf 1777825) (lf 1777825))) (node (node (lf 113810124972175) (lf 702640715162943504) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403384971407) (lf 7379517371482252951582) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082829) (lf 725160913396727822) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443416757) (lf 91269800181786) (lf 16443416757) (lf 16443416757))) (node (node (lf 13745439023113) (lf 6198817661073102192664) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123407855654) (lf 963862687690440744) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1712329) (lf 1098969576328445985) (lf 1712329) (lf 1712329)) (node (lf 1056889) (lf 135251071254566) (lf 1056889) (lf 1056889))) (node (node (lf 999903581619609754) (lf 9297996766251510611992) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1548349) (lf 9297978767246163886132) (lf 1548349) (lf 1548349)) (node (lf 138003407790235) (lf 107761266884616) (lf 138003407790235) (lf 138003407790235)) (node (lf 3506477) (lf 135253487173706) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11476770955) (lf 3473785) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964965) (lf 7896044218846057807900) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259987013) (lf 9298113886230101524552) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016073) (lf 7231925398996240449556) (lf 16712016073) (lf 16712016073))) (node (node (lf 26939175854093) (lf 6641602564839673528336) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879702701) (lf 8043699237328807100446) (lf 11879702701) (lf 11879702701)) (node (lf 8707800064226900869260) (lf 88520618328084) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136356019486902) (lf 9076843004048964386842) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 3959660571) (lf 6715371531134182948888) (lf 3959660571) (lf 3959660571)) (node (lf 3825655849) (lf 7379517379178834346028) (lf 3825655849) (lf 3825655849)) (node (lf 1098999269854716100) (lf 13154656324) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3326221) (lf 137450362978346) (lf 3326221) (lf 3326221))) (node (node (lf 160532187676709) (lf 9298086838244058185752) (lf 160532187676709) (lf 160532187676709)) (node (lf 12685058205) (lf 918833288486420532) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 8560027917512914272268) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 137455463252086) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1207006484530069517) (lf 3408255) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 97318390243469) (lf 8043735265026314502172) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 954876379156611150) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 135249863294996) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252850316) (lf 8043618164838932889616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550840499) (lf 7895981175048344272936) (lf 12550840499) (lf 12550840499)) (node (lf 131405666967751) (lf 270358) (lf 131405666967751) (lf 131405666967751)) (node (lf 69827377979451) (lf 130852890460196) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 981871590655615114) (lf 774702707247513624) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16711622825) (lf 7896125292435443646508) (lf 16711622825) (lf 16711622825)) (node (lf 135254427492550) (lf 1062960573539254346) (lf 135254427492550) (lf 135254427492550)) (node (lf 3440925) (lf 137450899849266) (lf 3440925) (lf 3440925))) (node (node (lf 100617059360903) (lf 6862900449926877265948) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819325087) (lf 7822257256844736544822) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 134149814779916) (lf 6376087583) (lf 6376087583)) (lf 3457353)))) (node (node (node (node (lf 13355786375) (lf 3424599) (lf 13355786375) (lf 13355786375)) (node (lf 128104984289447) (lf 6715389547731715719196) (lf 128104984289447) (lf 128104984289447)) (node (lf 1515697) (lf 9298122883533751631926) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 7305712371992677990414) (lf 1056857) (lf 1056857))) (node (node (lf 43433863667727) (lf 5829873768000938803216) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943850287122169894) (lf 9297933719155262193694) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 693631310643806220) (lf 1679437) (lf 1679437)) (node (lf 2056371) (lf 1126008766681628694) (lf 2056371) (lf 2056371))) (node (node (lf 954862087519273109) (lf 6641530511643681980440) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 134702591025301) (lf 7822320299542938452008) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436465225) (lf 11007172644) (lf 5436465225) (lf 5436465225)) (node (lf 1139548161054572732) (lf 107763280150566) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8117288054694580748428) (lf 7600878297068635340824) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105015911211163) (lf 7896161322331974303790) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885001) (lf 9002677715489687502856) (lf 16711885001) (lf 16711885001)) (node (lf 3457321) (lf 134153707094086) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110511187370119) (lf 3309933) (lf 110511187370119) (lf 110511187370119)) (node (lf 1342104577880981547) (lf 8043591149838238384156) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1630279) (lf 7896161328929044070458) (lf 1630279) (lf 1630279)) (node (lf 974953) (lf 9076842997451894620174) (lf 974953) (lf 974953))) (node (node (lf 113811198697611) (lf 6641539514444890226704) (lf 113811198697611) (lf 113811198697611)) (node (lf 131404458745999) (lf 9297978755151535980574) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629963) (lf 738668406630522894) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104664330421) (lf 93468823470106) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 101715094446217) (lf 6862900447727854010392) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669479) (lf 7600842279266732589100) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 11408850977) (lf 64327135043605) (lf 64327135043605)) (node (lf 3449251) (lf 9076870032243798425638) (lf 3449251) (lf 3449251))) (node (node (lf 270367) (lf 7896107267041817853976) (lf 270367) (lf 270367)) (node (lf 8389107771) (lf 8043618184630142189620) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029609626) (lf 111059801817096) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277107) (lf 9076870052035007725642) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13624270987) (lf 3277179) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307651620) (lf 7527172387765978988572) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120437257) (lf 981894678385999944) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355079848104) (lf 107762072190996) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 82209907429036952849072136) (lf 7600833256674315042832) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11879686313) (lf 8043735266125826129950) (lf 11879686313) (lf 11879686313)) (node (lf 1695823) (lf 882786895388745748) (lf 1695823) (lf 1695823)) (node (lf 113643749955257345633878072) (lf 93469494558756) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6107160603) (lf 7895963151853741735960) (lf 6107160603) (lf 6107160603)) (node (lf 3825639449) (lf 8043600165833586163756) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269653250196) (lf 1126007667169984545) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3293455) (lf 107764085456946) (lf 3293455) (lf 3293455))) (node (node (lf 11544101029) (lf 9298113859841822457880) (lf 11544101029) (lf 11544101029)) (node (lf 16980091037) (lf 7896161325630509187124) (lf 16980091037) (lf 16980091037)) (node (lf 16980353243) (lf 8707610877302113878028) (lf 16980353243) (lf 16980353243)) (lf 3473729))) (node (node (node (lf 112709673787531) (lf 3539327) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304812884133) (lf 9150566931048665137180) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443769540) (lf 9298122900026426048596) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040706222) (lf 9224416953340374351892) (lf 16040706222) (lf 16040706222))) (node (node (lf 221205) (lf 7822320286348798918672) (lf 221205) (lf 221205)) (node (lf 29140480991253) (lf 7379508369780556333096) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405532717255) (lf 738678859909857306) (lf 131405532717255) (lf 131405532717255)) (node (lf 1702429936633724986) (lf 9076843009546522525732) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1286173) (lf 7600842268271616311320) (lf 1286173) (lf 1286173)) (node (lf 67624193450035) (lf 8043735273822407524396) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973401673) (lf 15839010924) (lf 5973401673) (lf 5973401673)) (node (lf 3359007) (lf 9076870038840868192306) (lf 3359007) (lf 3359007))) (node (node (lf 100066833784966) (lf 7822131141761518780444) (lf 100066833784966) (lf 100066833784966)) (node (lf 860289795624386718) (lf 7822320307239519846454) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8523603999) (lf 9076842996352382992396) (lf 8523603999) (lf 8523603999)) (lf 3195211)))) (node (node (node (node (lf 891803995215036551) (lf 3490139) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 97318121808009) (lf 7895981168451274506268) (lf 97318121808009) (lf 97318121808009)) (node (lf 1613893) (lf 1135007170112225334) (lf 1613893) (lf 1613893)) (node (lf 1827037) (lf 108861181181966) (lf 1827037) (lf 1827037))) (node (node (lf 1216014783430770703) (lf 6862891436130552741904) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 131403519221931) (lf 9297942726354516951070) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535388872717) (lf 882782497342234636) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528305913909) (lf 15972810774) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3691192343) (lf 7526974227183351070744) (lf 3691192343) (lf 3691192343)) (node (lf 6936804533563976614036) (lf 7822338313941447966760) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436416017) (lf 1125990074983677985) (lf 5436416017) (lf 5436416017)) (node (lf 69827243663455) (lf 8781541983078813581350) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 17044242358287) (lf 9297978751853001097240) (lf 17044242358287) (lf 17044242358287)) (node (lf 138001260109979) (lf 9298122879135705120814) (lf 138001260109979) (lf 138001260109979)) (node (lf 1794139) (lf 6567779555349635563528) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 9076843028238220197958) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110512261243017) (lf 3178869) (lf 110512261243017) (lf 110512261243017)) (node (lf 102816082665643) (lf 7379517370382741323804) (lf 102816082665643) (lf 102816082665643)) (node (lf 118211393167559) (lf 8043744288718243676218) (lf 118211393167559) (lf 118211393167559)) (node (lf 909383) (lf 891794094777614356) (lf 909383) (lf 909383))) (node (node (lf 6420178585566483398790) (lf 7600770206279531741200) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 8043618172535514284062) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724033677) (lf 891790796242821134) (lf 114912724033677) (lf 114912724033677)) (node (lf 69827109511223) (lf 108861986488346) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 972865490711117960) (lf 7822131139562495524888) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 855785096552530086) (lf 7527082324569524437036) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 102762974726248130400518164) (lf 882803388063301665) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3178761) (lf 108863060230186) (lf 3178761) (lf 3178761))) (node (node (lf 1319071) (lf 7600977376260437671960) (lf 1319071) (lf 1319071)) (node (lf 4094009373) (lf 7896107282434980642868) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 135249057988616) (lf 6241869909) (lf 6241869909)) (node (lf 3506485) (lf 130857722298476) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 900805695837372444) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614661) (lf 9298113888429124780108) (lf 114912455614661) (lf 114912455614661)) (node (lf 200119438647340) (lf 108861583835156) (lf 200119438647340) (lf 200119438647340))) (node (node (lf 114908697059469) (lf 7527055287578597376016) (lf 114908697059469) (lf 114908697059469)) (node (lf 1450153) (lf 9150566932148176764958) (lf 1450153) (lf 1450153)) (node (lf 61028197523471) (lf 9933168660) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905641238745) (lf 9002812838871671652388) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 102815008792731) (lf 6715389545532692463640) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416639157) (lf 7896044227642150830124) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856315822150) (lf 13288874054) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 3375385) (lf 8781541989675883348018) (lf 3375385) (lf 3375385))) (node (node (lf 30239724216359) (lf 963853891597418520) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228341791) (lf 8043744285419708792884) (lf 4228341791) (lf 4228341791)) (node (lf 14832803997) (lf 97865930522636) (lf 14832803997) (lf 14832803997)) (lf 3178821))) (node (node (node (lf 112710479126669) (lf 6346364587667236257808) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486564) (lf 6715371534432717832222) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 1135023662786642004) (lf 1663051) (lf 1663051)) (node (lf 16040927441) (lf 11006148630) (lf 16040927441) (lf 16040927441))) (node (node (lf 417819) (lf 7822338300747308433424) (lf 417819) (lf 417819)) (node (lf 64324987297813) (lf 8043591156435308150824) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405532717199) (lf 882794047985975322) (lf 131405532717199) (lf 131405532717199)) (node (lf 138555311210682) (lf 8560054953404329705510) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 85837127663781805736280084) (lf 6715425574329711493144) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 67623924949035) (lf 9298122878036193493036) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901717) (lf 16778535034) (lf 8120901717) (lf 8120901717)) (node (lf 3490079) (lf 111063828348996) (lf 3490079) (lf 3490079))) (node (node (lf 57727112241189) (lf 711654511487467548) (lf 57727112241189) (lf 57727112241189)) (node (lf 499745) (lf 900819989488533558) (lf 499745) (lf 499745)) (node (lf 14967038159) (lf 693632409685639182) (lf 14967038159) (lf 14967038159)) (lf 3391821)))) (node (node (node (node (lf 40134926016521) (lf 3408225) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447385737) (lf 7527055294175667142684) (lf 128104447385737) (lf 128104447385737)) (node (lf 178126521434181) (lf 9298059835337991585850) (lf 178126521434181) (lf 178126521434181)) (node (lf 1810649) (lf 111060204470286) (lf 1810649) (lf 1810649))) (node (node (lf 87420906365063) (lf 7822122127965194256400) (lf 87420906365063) (lf 87420906365063)) (node (lf 96218744414351) (lf 7527082316872943042590) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 10805673996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980582645) (lf 90170288537626) (lf 16980582645) (lf 16980582645))) (node (node (lf 47832447000599) (lf 8043483061248158040088) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 7896161319033439420456) (lf 1499191) (lf 1499191)) (node (lf 14027448465) (lf 909818389160312865) (lf 14027448465) (lf 14027448465)) (node (lf 115457138711704186097745982) (lf 127554489745446) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 122606218076303) (lf 7600896311467144855576) (lf 122606218076303) (lf 122606218076303)) (node (lf 9224227824150620029082) (lf 7527091336166825705524) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733373595) (lf 93467615510536) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326251) (lf 127556905664586) (lf 3326251) (lf 3326251)))) (node (node (node (lf 900812294652502150) (lf 3375481) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 102266125508746) (lf 9297978754052024352796) (lf 102266125508746) (lf 102266125508746)) (node (lf 117661167575174) (lf 981886981804605498) (lf 117661167575174) (lf 117661167575174)) (node (lf 581671) (lf 90169885884436) (lf 581671) (lf 581671))) (node (node (lf 7600842271574581174406) (lf 9150296708473952649232) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3288719377) (lf 8043681222930297585694) (lf 3288719377) (lf 3288719377)) (node (lf 130305886822541) (lf 1071945231530573838) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130775) (lf 130852219371546) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 9297870665461944008728) (lf 1269787) (lf 1269787)) (node (lf 1107989974287311014) (lf 8043591158634331406380) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134705007206597) (lf 1107983372787269665) (lf 134705007206597) (lf 134705007206597)) (node (lf 3326217) (lf 129753781469226) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 9298077831044803428376) (lf 1351717) (lf 1351717)) (node (lf 12685107373) (lf 7822338320538517733428) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 9395421196) (lf 6241820749) (lf 6241820749)) (node (lf 3359035) (lf 134156391448686) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42334217707533) (lf 3506557) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125925) (lf 8043699236229295472668) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035271) (lf 963882478899740748) (lf 128107132035271) (lf 128107132035271)) (node (lf 16980484269) (lf 127553281785876) (lf 16980484269) (lf 16980484269))) (node (node (lf 114908697043081) (lf 8043591143241168617488) (lf 114908697043081) (lf 114908697043081)) (node (lf 3691421747) (lf 6641602578033813061672) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929432590) (lf 107756703195158) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1121531562716496056) (lf 9076689887159191650340) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 120409073885339) (lf 7822194189957278826520) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416622761) (lf 7896107278036934131756) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415303) (lf 1126008766681628705) (lf 135804250415303) (lf 135804250415303)) (node (lf 3490073) (lf 129754318340146) (lf 3490073) (lf 3490073))) (node (node (lf 1324087980348211239) (lf 6198817663272125448220) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8523341871) (lf 981883683269722164) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 111060070252556) (lf 1826911) (lf 1826911)) (lf 3293509))) (node (node (node (lf 918820095555379338) (lf 7526956208386795044880) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8707709976289488437388) (lf 6420241643651337650206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 181425459019851) (lf 88520082333708) (lf 181425459019851) (lf 181425459019851)) (node (lf 130857723101360) (lf 1125991174495322134) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 46732801155093) (lf 954842294296150032) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740197) (lf 7527091329569755938856) (lf 101716973740197) (lf 101716973740197)) (node (lf 131406606491791) (lf 10805788698) (lf 131406606491791) (lf 131406606491791)) (node (lf 114852675792889672121417788) (lf 7305712385186817523750) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386186389) (lf 7822230218754297856024) (lf 103914386186389) (lf 103914386186389)) (node (lf 94905178124558541550600218) (lf 7527082325669036064814) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901657) (lf 1126034055449444385) (lf 8120901657) (lf 8120901657)) (node (lf 3227941) (lf 134153572876356) (lf 3227941) (lf 3227941))) (node (node (lf 89462576903014139050622984) (lf 7379454319987958022172) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 96718788214909369626001440) (lf 9298077847537477845046) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778333) (lf 1044913185855029262) (lf 778333) (lf 778333)) (lf 3359055))))) (node (node (node (node (node (lf 1130630) (lf 3424597) (lf 1130630) (lf 1130630)) (node (lf 92919941079177) (lf 8043537106642709839900) (lf 92919941079177) (lf 92919941079177)) (node (lf 1548473) (lf 9298113876334496874550) (lf 1548473) (lf 1548473)) (node (lf 761937) (lf 90169483231246) (lf 761937) (lf 761937))) (node (node (lf 25840603766799) (lf 9150269686876188377104) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637770743823) (lf 7600833264370896437278) (lf 34637770743823) (lf 34637770743823)) (node (lf 113263389532298) (lf 1107974028146950152) (lf 113263389532298) (lf 113263389532298)) (node (lf 2007219) (lf 1044943972181000214) (lf 2007219) (lf 2007219))) (node (node (lf 117110136348821) (lf 6198808653873847435288) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322573461) (lf 7896044225443127574568) (lf 134702322573461) (lf 134702322573461)) (node (lf 8781650092016033906830) (lf 891802890870751265) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127525053) (lf 9076599816266155704358) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506572181645) (lf 6863008534118911098904) (lf 121506572181645) (lf 121506572181645)) (node (lf 138001394393243) (lf 8043618181331607306286) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564368585) (lf 6051198663690790535176) (lf 14564368585) (lf 14564368585)) (node (lf 3375401) (lf 127556637229126) (lf 3375401) (lf 3375401)))) (node (node (node (lf 92918464454791) (lf 3539297) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560118009301034107016) (lf 7527082315773431414812) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13691846853) (lf 9298077849736501100602) (lf 13691846853) (lf 13691846853)) (node (lf 1712289) (lf 135249460641806) (lf 1712289) (lf 1712289))) (node (node (lf 113811198713999) (lf 6198817656675055681552) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015105872015) (lf 7527091324072197799966) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793849541) (lf 78067540344846) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104933028053) (lf 8560036932408750424090) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 84628054252200188107210772) (lf 6346391613663047041048) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 93696104730989123407855638) (lf 981877086199955496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027399313) (lf 1125991174495322145) (lf 14027399313) (lf 14027399313)) (node (lf 3187075) (lf 137450094542886) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627843104910) (lf 837753102030815256) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4094124085) (lf 819754096684089396) (lf 4094124085) (lf 4094124085)) (node (lf 1126021967399051466) (lf 108860778528776) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3359023) (lf 137452510462026) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 8043618171436002656284) (lf 59926403964941) (lf 59926403964941)) (node (lf 40136939708425) (lf 954873080621727816) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016041) (lf 97866467393556) (lf 16712016041) (lf 16712016041))) (node (node (lf 44531361898509) (lf 6715389541134645952528) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879702697) (lf 9298077834343338311710) (lf 11879702697) (lf 11879702697)) (node (lf 8707854109071898132620) (lf 725164212334313492) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2039929) (lf 91270471270436) (lf 2039929) (lf 2039929))) (node (node (lf 6107144219) (lf 6862945483724127797272) (lf 6107144219) (lf 6107144219)) (node (lf 3825655833) (lf 7527091331768779194412) (lf 3825655833) (lf 3825655833)) (node (lf 990910679573102740) (lf 13154394180) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3162383) (lf 9076843012845057409066) (lf 3162383) (lf 3162383))) (node (node (lf 99517413531813) (lf 927825094578389016) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091061) (lf 7896134304032744914996) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 6272640659568023879692) (lf 8389369885) (lf 8389369885)) (node (lf 3375425) (lf 9076870068527682142312) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1207006484530167821) (lf 3441023) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 130304007577765) (lf 9298113862040845713436) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906181) (lf 9298122896727891165262) (lf 128107668906181) (lf 128107668906181)) (node (lf 8523735119) (lf 137448886583316) (lf 8523735119) (lf 8523735119))) (node (node (lf 7674638256168252850312) (lf 9297996761853464100880) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12550856883) (lf 774711503340535848) (lf 12550856883) (lf 12550856883)) (node (lf 114912858267791) (lf 1318934) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727731871803) (lf 134151425392676) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 981886983952629915) (lf 6641611576436974796824) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622809) (lf 918828890439909420) (lf 16711622809) (lf 16711622809)) (node (lf 135254830145734) (lf 1098989367538040865) (lf 135254830145734) (lf 135254830145734)) (node (lf 3473693) (lf 8781695112063214223410) (lf 3473693) (lf 3473693))) (node (node (lf 819750800968704134) (lf 7379409283991684235292) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12819292335) (lf 7896044233139708969014) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 135249326424076) (lf 6376054863) (lf 6376054863)) (lf 3490121)))) (node (node (node (node (lf 11208351879) (lf 3473751) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335497) (lf 7379472334386467536924) (lf 101716168335497) (lf 101716168335497)) (node (lf 1515681) (lf 963870384271835190) (lf 1515681) (lf 1515681)) (node (lf 729121) (lf 97866064740366) (lf 729121) (lf 729121))) (node (node (lf 1215997190170869775) (lf 6198808649475800924176) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 91277957943850287122137102) (lf 7379481342685233922078) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551710789) (lf 725164211797442572) (lf 59928551710789) (lf 59928551710789)) (node (lf 137455464251570) (lf 13556596758) (lf 137455464251570) (lf 137455464251570))) (node (node (lf 116560313385109) (lf 6715317487938654404632) (lf 116560313385109) (lf 116560313385109)) (node (lf 103915996881045) (lf 7896107275837910876200) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436465169) (lf 1062939679260966945) (lf 5436465169) (lf 5436465169)) (node (lf 1139548160517701820) (lf 7453376409769309945894) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8117414157133615939732) (lf 7822239225953552613400) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138001528610987) (lf 8043735274921919152174) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564270233) (lf 9126985736) (lf 14564270233) (lf 14564270233)) (node (lf 3506473) (lf 135253218738246) (lf 3506473) (lf 3506473)))) (node (node (node (lf 92919001391241) (lf 3342701) (lf 92919001391241) (lf 92919001391241)) (node (lf 163830319906859) (lf 9297969746852769595420) (lf 163830319906859) (lf 163830319906859)) (node (lf 47834058006599) (lf 8043735281518988918842) (lf 47834058006599) (lf 47834058006599)) (node (lf 860231) (lf 9076870019049658892302) (lf 860231) (lf 860231))) (node (node (lf 96217938911367) (lf 6862900443329807499280) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010555477762724118670) (lf 7379535385880762466334) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793849485) (lf 738678859104550926) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135043461982617780) (lf 97866870046746) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 119307280490633) (lf 7379409281792660979736) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015642841255) (lf 6715425585324827770924) (lf 105015642841255) (lf 105015642841255)) (node (lf 12544308438262711230532) (lf 11409825834) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 3482023) (lf 7305712387385840779306) (lf 3482023) (lf 3482023))) (node (node (lf 270365) (lf 8043681219631762702360) (lf 270365) (lf 270365)) (node (lf 4094074925) (lf 9297996781644673400884) (lf 4094074925) (lf 4094074925)) (node (lf 1126020867820175514) (lf 127552476479496) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3326259) (lf 129757942218856) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11476885643) (lf 3309947) (lf 11476885643) (lf 11476885643)) (node (lf 90673421238059478307651596) (lf 7822320292945868685340) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 1135017065716875336) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 8781532965983954173972) (lf 1941613) (lf 1941613))) (node (node (lf 82209907429036952849055752) (lf 7895981161854204739600) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879686289) (lf 9298113863140357341214) (lf 11879686289) (lf 11879686289)) (node (lf 61028197556295) (lf 909815645347594260) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905775554793) (lf 7231925407792333471780) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 50031738740763) (lf 756688308737998872) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825541145) (lf 819749698637578284) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 909835981346619425) (lf 1761367) (lf 1761367)) (node (lf 3440913) (lf 9076680887656518287410) (lf 3440913) (lf 3440913))) (node (node (lf 12080971941) (lf 954846692342661144) (lf 12080971941) (lf 12080971941)) (node (lf 1564735) (lf 8043735278220454035508) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 8781397853597086302220) (lf 14832853149) (lf 14832853149)) (lf 3506497))) (node (node (node (lf 95118293049483) (lf 5756068777307456864272) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739076749) (lf 9298140883638609985564) (lf 130303739076749) (lf 130303739076749)) (node (lf 7969930299079227113608) (lf 963886876946251860) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960233) (lf 9224480003735157653524) (lf 16040960233) (lf 16040960233))) (node (node (lf 417813) (lf 8043681215233716191248) (lf 417813) (lf 417813)) (node (lf 64324987412517) (lf 7527082322370501181480) (lf 64324987412517) (lf 64324987412517)) (node (lf 113813078204559) (lf 765700457674129434) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980599003) (lf 6567806593440074252326) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944730714125) (lf 7895990173451506008088) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 9298113870836938735660) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901719) (lf 16375513121) (lf 8120901719) (lf 8120901719)) (node (lf 3408159) (lf 108864805060676) (lf 3408159) (lf 3408159))) (node (node (lf 100067236438150) (lf 7895918118056491204636) (lf 100067236438150) (lf 100067236438150)) (node (lf 516129) (lf 7896107283534492270646) (lf 516129) (lf 516129)) (node (lf 14967070935) (lf 9076870017950147264524) (lf 14967070935) (lf 14967070935)) (lf 3260747)))) (node (node (node (node (lf 1122313) (lf 3539291) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 774704906270769180) (lf 128104984289445) (lf 128104984289445)) (node (lf 46734412161093) (lf 7822320309438543102010) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827033) (lf 8560181040999756775438) (lf 1827033) (lf 1827033))) (node (node (lf 87420906365067) (lf 7379400270195359711248) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524477583) (lf 6715425577628246376478) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132458639373) (lf 882782501436162060) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727329169461) (lf 16375513110) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838675991) (lf 7600761203478323494936) (lf 5838675991) (lf 5838675991)) (node (lf 9002857885867424759972) (lf 7896125290236420390952) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448525) (lf 882796790993436705) (lf 14027448525) (lf 14027448525)) (node (lf 115457138711704186634747998) (lf 9076689888258703278118) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 86441664369572614550798358) (lf 819738703521300504) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 138001260044443) (lf 9298140893534214635566) (lf 138001260044443) (lf 138001260044443)) (node (lf 67626072629275) (lf 90169080578056) (lf 67626072629275) (lf 67626072629275)) (node (lf 3244331) (lf 9076861042636729712710) (lf 3244331) (lf 3244331)))) (node (node (node (lf 756688309946753158) (lf 3277173) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 837765199746654346) (lf 7527091322972686172188) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 113812943986823) (lf 9298122885732774887482) (lf 113812943986823) (lf 113812943986823)) (node (lf 909351) (lf 9932292116) (lf 909351) (lf 909351))) (node (node (lf 7600770206283894702214) (lf 7822131135164449013776) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781505959233624260750) (lf 9297996769550045495326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 909815644944941070) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147447) (lf 111061009776666) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878685320454292) (lf 7895918115857467949080) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 9076653869361651925158) (lf 7600869300864496861228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771141) (lf 11945787425) (lf 134704738771141) (lf 134704738771141)) (node (lf 3211529) (lf 9076689890457726533674) (lf 3211529) (lf 3211529))) (node (node (lf 1319069) (lf 7822338305145354944536) (lf 1319069) (lf 1319069)) (node (lf 8389107757) (lf 8043681235024925491252) (lf 8389107757) (lf 8389107757)) (node (lf 6241869901) (lf 137448081276936) (lf 6241869901) (lf 6241869901)) (node (lf 3359031) (lf 134156257230956) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 130304007577771) (lf 7600977378459460927516) (lf 130304007577771) (lf 130304007577771)) (node (lf 119310502125765) (lf 954875279644983372) (lf 119310502125765) (lf 119310502125765)) (node (lf 200118431744044) (lf 8560181044298291658772) (lf 200118431744044) (lf 200118431744044))) (node (node (lf 97316511015049) (lf 6862999522521609830416) (lf 97316511015049) (lf 97316511015049)) (node (lf 1450129) (lf 9298140884738121613342) (lf 1450129) (lf 1450129)) (node (lf 61029271330831) (lf 88521021014038) (lf 61029271330831) (lf 61029271330831)) (node (lf 1121531563521933528) (lf 107763145932836) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 120407194837147) (lf 7379472332187444281368) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639145) (lf 9297996777246626889772) (lf 12416639145) (lf 12416639145)) (node (lf 12617996333166656798742) (lf 1044943972181000225) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3408153) (lf 9076689894855773044786) (lf 3408153) (lf 3408153))) (node (node (lf 3154452519) (lf 9298140881439586730008) (lf 3154452519) (lf 3154452519)) (node (lf 8523341883) (lf 9298122882434240004148) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 8707664920497642422284) (lf 16980353229) (lf 16980353229)) (lf 3195205))) (node (node (node (lf 112711552868493) (lf 6420151563962208682000) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 7379454321087469649950) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 50033081294923) (lf 9298140915524447191126) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040927409) (lf 1071946878649925654) (lf 16040927409) (lf 16040927409))) (node (node (lf 1220629) (lf 8043699229632225706000) (lf 1220629) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 810740300359565352) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 131406606491847) (lf 891797393312587802) (lf 131406606491847) (lf 131406606491847)) (node (lf 68727732084845) (lf 8707628905994274553894) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736280076) (lf 6862999526919656341528) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 67623924949019) (lf 963864886713696300) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385241) (lf 1071984265468428392) (lf 5973385241) (lf 5973385241)) (node (lf 3522847) (lf 127556503011396) (lf 3522847) (lf 3522847))) (node (node (lf 57727112241161) (lf 6346436651858344083484) (lf 57727112241161) (lf 57727112241161)) (node (lf 466977) (lf 7600977392753112088630) (lf 466977) (lf 466977)) (node (lf 14967038111) (lf 801718802353143822) (lf 14967038111) (lf 14967038111)) (lf 3457357)))) (node (node (node (node (lf 40134926082057) (lf 3440993) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160329) (lf 7600842270470639566876) (lf 128105521160329) (lf 128105521160329)) (node (lf 178126521466949) (lf 900822188511789114) (lf 178126521466949) (lf 178126521466949)) (node (lf 1810641) (lf 127552879132686) (lf 1810641) (lf 1810641))) (node (node (lf 96216999387271) (lf 7895909104260166680592) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384971431) (lf 7822230222052832739358) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114897932) (lf 1062926485121409036) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712114389) (lf 6272640667264605274138) (lf 16712114389) (lf 16712114389))) (node (node (lf 3691241495) (lf 9150287705672744402968) (lf 3691241495) (lf 3691241495)) (node (lf 30239992635415) (lf 8043735271623384268840) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027432137) (lf 909818394999078950) (lf 14027432137) (lf 14027432137)) (node (lf 115457138711701987074490430) (lf 129753513033766) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 122608365592731) (lf 7822257240352062128152) (lf 122608365592731) (lf 122608365592731)) (node (lf 9224227824150619963546) (lf 7600878312461798129716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003542139035) (lf 7305712368694143107080) (lf 138003542139035) (lf 138003542139035)) (node (lf 3391789) (lf 129755928952906) (lf 3391789) (lf 3391789)))) (node (node (node (lf 900812294652559497) (lf 3408249) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 102266259726474) (lf 819740902544556060) (lf 102266259726474) (lf 102266259726474)) (node (lf 117661570228358) (lf 9298077857433082495048) (lf 117661570228358) (lf 117661570228358)) (node (lf 1908841) (lf 91269397528596) (lf 1908841) (lf 1908841))) (node (node (lf 7600842271574514024582) (lf 9297870661063897497616) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3288703017) (lf 7600977379558972555294) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629901) (lf 1107974028549603342) (lf 130306960629901) (lf 130306960629901)) (node (lf 16712130743) (lf 135250265948186) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080612379) (lf 711652312464211992) (lf 2080612379) (lf 2080612379)) (node (lf 1107989974220161190) (lf 9150395803058917769260) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 121510330671253) (lf 1125997771565187105) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 130853293113386) (lf 3178765) (lf 3178765))) (node (node (lf 29140078370853) (lf 918817895323631640) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685107357) (lf 7896125296833490157620) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 84671790792716) (lf 8389369941) (lf 8389369941)) (node (lf 3391803) (lf 135255903092846) (lf 3391803) (lf 3391803)))) (node (node (node (lf 42334217805837) (lf 3539325) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460059277) (lf 9298077833243826683932) (lf 103915460059277) (lf 103915460059277)) (node (lf 128107668906183) (lf 9298140910026889052236) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906480301) (lf 129752305074196) (lf 15906480301) (lf 15906480301))) (node (node (lf 114910844559497) (lf 810727106220032016) (lf 114910844559497) (lf 114910844559497)) (node (lf 1378133375436881971) (lf 6715389554328785485864) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 114912858300615) (lf 107762944606230) (lf 114912858300615) (lf 114912858300615)) (node (lf 1121530463204868280) (lf 111061680865316) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 102815008776331) (lf 7895981166252251250712) (lf 102815008776331) (lf 102815008776331)) (node (lf 12416622745) (lf 9298059827641410191404) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068487) (lf 13556596769) (lf 135804653068487) (lf 135804653068487)) (node (lf 3522841) (lf 130853829984306) (lf 3522841) (lf 3522841))) (node (node (lf 100617059377319) (lf 6346391615862070296604) (lf 100617059377319) (lf 100617059377319)) (node (lf 8523341855) (lf 1135006070600597556) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 127552744914956) (lf 6376087639) (lf 6376087639)) (lf 3342661))) (node (node (node (lf 918828891648401546) (lf 7600743184681767469072) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1433647) (lf 6641602572536254922782) (lf 1433647) (lf 1433647)) (node (lf 120410416455883) (lf 137449759055994) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857454665904) (lf 11408850966) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 46732801187861) (lf 9298122862643030704144) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740181) (lf 7822239234749645635624) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191291231262545068174) (lf 747687700647411745) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 114852675792886373586534460) (lf 97867675353126) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572230805) (lf 7896017195049270280216) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916399648939) (lf 7896017207143898185774) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564384981) (lf 5460866824533992112136) (lf 14564384981) (lf 14564384981)) (node (lf 3260709) (lf 135253084520516) (lf 3260709) (lf 3260709))) (node (node (lf 89464347826477860678582280) (lf 7527028272577902870556) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1564861) (lf 918834387998048310) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 6272586617472006963214) (lf 778329) (lf 778329)) (lf 3440975))))) (node (node (node (node (node (lf 9597689991) (lf 3539285) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402149) (lf 756690507761254428) (lf 128104447402149) (lf 128104447402149)) (node (lf 1548465) (lf 954863185017077814) (lf 1548465) (lf 1548465)) (node (lf 761889) (lf 91268994875406) (lf 761889) (lf 761889))) (node (node (lf 43432789811215) (lf 9297843639466133225488) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026049810447) (lf 7822194193255813709854) (lf 61026049810447) (lf 61026049810447)) (node (lf 119860459298954) (lf 1125988426656464904) (lf 119860459298954) (lf 119860459298954)) (node (lf 2056439) (lf 1098987168514752534) (lf 2056439) (lf 2056439))) (node (node (lf 98966516727957) (lf 6346382606463792283672) (lf 98966516727957) (lf 98966516727957)) (node (lf 101716973625493) (lf 8043618178033072422952) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712209) (lf 909817295487451172) (lf 1712209) (lf 1712209)) (node (lf 1139548161054703836) (lf 9224173768856100552742) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 121508719730837) (lf 7379517368183718068248) (lf 121508719730837) (lf 121508719730837)) (node (lf 105015911276715) (lf 7822338317239982850094) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885013) (lf 6567707497755597504520) (lf 16711885013) (lf 16711885013)) (node (lf 3408169) (lf 129755660517446) (lf 3408169) (lf 3408169)))) (node (node (node (lf 110510650499207) (lf 3178861) (lf 110510650499207) (lf 110510650499207)) (node (lf 1400875) (lf 7822230220953321111580) (lf 1400875) (lf 1400875)) (node (lf 14228717765) (lf 918836587021303866) (lf 14228717765) (lf 14228717765)) (node (lf 999920078052524192) (lf 137448483930126) (lf 999920078052524192) (lf 999920078052524192))) (node (node (lf 96217938911371) (lf 6346391609265000529936) (lf 96217938911371) (lf 96217938911371)) (node (lf 131404458746023) (lf 7822239229252087496734) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871749) (lf 88520215674894) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104933028021) (lf 8781397861293667696666) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84628054252200188107210760) (lf 6420178589958019465240) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 93696104730989123407757334) (lf 6641611587432091074604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1712273) (lf 882798996258062378) (lf 1712273) (lf 1712273)) (node (lf 3252619) (lf 8781695105466144456742) (lf 3252619) (lf 3252619))) (node (node (lf 999903581619609742) (lf 7527172385566955733016) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4094124077) (lf 7379535397975390371892) (lf 4094124077) (lf 4094124077)) (node (lf 999920078253801626) (lf 9002902895471056437256) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3457327) (lf 8781695125257353756746) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10403045515) (lf 3219847) (lf 10403045515) (lf 10403045515)) (node (lf 26941055082509) (lf 9297996768450533867548) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874311) (lf 9298122893429356281928) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638012073) (lf 8560090972305744085012) (lf 15638012073) (lf 15638012073))) (node (node (lf 26939175837705) (lf 7379472327789397770256) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879702673) (lf 918821193858514974) (lf 11879702673) (lf 11879702673)) (node (lf 8707854107422429315212) (lf 738678859507204116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 113643749955258445950943320) (lf 8560036937906308562980) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 50031738724379) (lf 7527028270378879615000) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639543) (lf 7822239236948668891180) (lf 8120639543) (lf 8120639543)) (node (lf 1098999269854716052) (lf 1062957271447273505) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 3211535) (lf 9076861027243566923818) (lf 3211535) (lf 3211535))) (node (node (lf 98967590600869) (lf 7896161310237346398232) (lf 98967590600869) (lf 98967590600869)) (node (lf 12684992669) (lf 9298086853637220974644) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 91268860657676) (lf 14832853205) (lf 14832853205)) (node (lf 3408193) (lf 9224480049914646020200) (lf 3408193) (lf 3408193)))) (node (node (node (lf 86321394720907) (lf 3473791) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304007577741) (lf 954848891365916700) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502109321) (lf 1135020364251758670) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438094895) (lf 9003056024455457079316) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7674638256168252833928) (lf 837748703984304144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 102266796671155) (lf 7527055300772736909352) (lf 102266796671155) (lf 102266796671155)) (node (lf 131405666967695) (lf 137447141023766) (lf 131405666967695) (lf 131405666967695)) (node (lf 69827243499579) (lf 135250937036836) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 981886983818403978) (lf 7379481339386699038744) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1531963) (lf 9298086849239174463532) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 1126010965704917025) (lf 1777753) (lf 1777753)) (node (lf 3490077) (lf 9003056040948131495986) (lf 3490077) (lf 3490077))) (node (node (lf 100067236446375) (lf 7526983236581629083676) (lf 100067236446375) (lf 100067236446375)) (node (lf 12819292319) (lf 8043618185729653817398) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 137448349712396) (lf 8523604055) (lf 8523604055)) (lf 3539273)))) (node (node (node (node (lf 13355835527) (lf 3359067) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160359) (lf 7527046286976412385308) (lf 128105521160359) (lf 128105521160359)) (node (lf 1450145) (lf 9298140897932261146678) (lf 1450145) (lf 1450145)) (node (lf 663585) (lf 8560090969007209201678) (lf 663585) (lf 663585))) (node (node (lf 1216014782356914191) (lf 6346382602065745772560) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 97318524510375) (lf 7527055295275178770462) (lf 97318524510375) (lf 97318524510375)) (node (lf 42336231399437) (lf 738667307118895116) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 15570108438) (lf 2007157) (lf 2007157))) (node (node (lf 116560313417877) (lf 6862891440528599253016) (lf 116560313417877) (lf 116560313417877)) (node (lf 134702859460773) (lf 900812292907139112) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436448841) (lf 1098968476816801825) (lf 5436448841) (lf 5436448841)) (node (lf 1139544861982818492) (lf 108862791794726) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 8117414157133615939724) (lf 7896026202248525037592) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 138001528610971) (lf 9298113871936450363438) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711884953) (lf 84671522357256) (lf 16711884953) (lf 16711884953)) (node (lf 3522857) (lf 137452242026566) (lf 3522857) (lf 3522857)))) (node (node (node (lf 110511187435657) (lf 3285391) (lf 110511187435657) (lf 110511187435657)) (node (lf 163831125213227) (lf 810733703289798684) (lf 163831125213227) (lf 163831125213227)) (node (lf 5302198343) (lf 9298113878533520130106) (lf 5302198343) (lf 5302198343)) (node (lf 860199) (lf 9224480000436622770190) (lf 860199) (lf 860199))) (node (node (lf 113810124955783) (lf 7379409277394614468624) (lf 113810124955783) (lf 113810124955783)) (node (lf 8781442908838841073806) (lf 7527109338470707314718) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886871693) (lf 747686058359308302) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023543) (lf 9224173762259030786074) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007061) (lf 7526983234382605828120) (lf 119309428007061) (lf 119309428007061)) (node (lf 135801968418983) (lf 6862999537914772619308) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544200349672429617172) (lf 1062942981353209898) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3514795) (lf 97867943788586) (lf 3514795) (lf 3514795))) (node (node (lf 270361) (lf 9298059816646293913624) (lf 270361) (lf 270361)) (node (lf 4094074909) (lf 837768495193604148) (lf 4094074909) (lf 4094074909)) (node (lf 1126021967331803290) (lf 129751499767816) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3391797) (lf 130857453863016) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13624369291) (lf 3342715) (lf 13624369291) (lf 13624369291)) (node (lf 90673421238059478307602444) (lf 7896107269240841109532) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 99135754527527676485877828) (lf 7896161338824648720460) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 68726792233005) (lf 9076680871163843870740) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 79724190736521) (lf 9297933711458680799248) (lf 79724190736521) (lf 79724190736521)) (node (lf 1450157) (lf 8043744273325080887326) (lf 1450157) (lf 1450157)) (node (lf 43435743043599) (lf 9932382228) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905775554777) (lf 97867541135396) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6107389979) (lf 6420241640352802766872) (lf 6107389979) (lf 6107389979)) (node (lf 8120639529) (lf 7379535393577343860780) (lf 8120639529) (lf 8120639529)) (node (lf 65426915254295) (lf 909835987185123398) (lf 65426915254295) (lf 65426915254295)) (node (lf 3457297) (lf 108863597101106) (lf 3457297) (lf 3457297))) (node (node (lf 12081004709) (lf 8043744270026546003992) (lf 12081004709) (lf 12081004709)) (node (lf 4228341815) (lf 9298113875234985246772) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 93467883945996) (lf 14832804045) (lf 14832804045)) (lf 3522881))) (node (node (node (lf 112710479093899) (lf 5829855753602429288464) (lf 112710479093899) (lf 112710479093899)) (node (lf 130304812884109) (lf 981870489130188828) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560262142083443769480) (lf 9298140914424935563348) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960209) (lf 10334978070) (lf 16040960209) (lf 16040960209))) (node (node (lf 221207) (lf 9298059812248247402512) (lf 221207) (lf 221207)) (node (lf 64324987412501) (lf 7822230227550390878248) (lf 64324987412501) (lf 64324987412501)) (node (lf 131406606491851) (lf 801729254693158938) (lf 131406606491851) (lf 131406606491851)) (node (lf 16980598971) (lf 7305676356389798494246) (lf 16980598971) (lf 16980598971))) (node (node (lf 85835946946058649289785356) (lf 8043564126041450856472) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 67624193450027) (lf 954857687458938924) (lf 67624193450027) (lf 67624193450027)) (node (lf 5973401625) (lf 16375881844) (lf 5973401625) (lf 5973401625)) (node (lf 3440927) (lf 8560181070686570725444) (lf 3440927) (lf 3440927))) (node (node (lf 1384489) (lf 8043492070646436053020) (lf 1384489) (lf 1384489)) (node (lf 499769) (lf 8043681236124437119030) (lf 499769) (lf 499769)) (node (lf 14967070927) (lf 666610811652964366) (lf 14967070927) (lf 14967070927)) (lf 3293515)))) (node (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168319113) (lf 6862972507520915324956) (lf 101716168319113) (lf 101716168319113)) (node (lf 1459212463857270853) (lf 7896107285733515526202) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827025) (lf 8781541969884674048014) (lf 1827025) (lf 1827025))) (node (node (lf 96216999387275) (lf 7526974222785304559632) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221927) (lf 6862999530218191224862) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 891789696731193356) (lf 59928551661581) (lf 59928551661581)) (node (lf 1675405039931916340) (lf 16509747222) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 30238650343447) (lf 7822122132363240767512) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759956) (lf 8043699242826365239336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027448521) (lf 891803990382395425) (lf 14027448521) (lf 14027448521)) (node (lf 115457138711704186634747966) (lf 111061815083046) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 86441664369572614550798350) (lf 7379535382582227583000) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 7010609527555859234970) (lf 6863008549512073887796) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12765696389844770185242) (lf 9002749773083725561864) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3260715) (lf 9076870049835984470086) (lf 3260715) (lf 3260715)))) (node (node (node (lf 900803498022609030) (lf 3309941) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 102266259734699) (lf 7822239228152575868956) (lf 102266259734699) (lf 102266259734699)) (node (lf 117661570236615) (lf 9150566947541339553850) (lf 117661570236615) (lf 117661570236615)) (node (lf 974919) (lf 1044916484389912596) (lf 974919) (lf 974919))) (node (node (lf 7600842263877932630150) (lf 7895918111459421437968) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3288719405) (lf 837756400565698590) (lf 3288719405) (lf 3288719405)) (node (lf 130306960629957) (lf 10805690382) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523800663) (lf 127553684439066) (lf 8523800663) (lf 8523800663))) (node (node (lf 972878685320454280) (lf 8043492068447412797464) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1107989974287311026) (lf 7822230229749414133804) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 119311307415701) (lf 11946696754) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227913) (lf 111062083518506) (lf 3227913) (lf 3227913))) (node (node (lf 1319065) (lf 7896125281440327368728) (lf 1319065) (lf 1319065)) (node (lf 8389107741) (lf 9298059832039456702516) (lf 8389107741) (lf 8389107741)) (node (lf 8389369947) (lf 78074720927756) (lf 8389369947) (lf 8389369947)) (node (lf 3424567) (lf 135255768875116) (lf 3424567) (lf 3424567)))) (node (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460059301) (lf 7822338307344378200092) (lf 103915460059301) (lf 103915460059301)) (node (lf 128106595147973) (lf 8043744298613848326220) (lf 128106595147973) (lf 128106595147973)) (node (lf 1639378441399271468) (lf 9076689878363098628116) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 114908697059465) (lf 7379508356586416799760) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 981871588641816606) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 90170758299670) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1121531563521933496) (lf 108862657576996) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 102814874558603) (lf 7527046284777389129752) (lf 102814874558603) (lf 102814874558603)) (node (lf 12416639129) (lf 837764097147093036) (lf 12416639129) (lf 12416639129)) (node (lf 12618104422856315822102) (lf 1071965573770756166) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3424537) (lf 111062620389426) (lf 3424537) (lf 3424537))) (node (node (lf 3691323431) (lf 981868290106933272) (lf 3691323431) (lf 3691323431)) (node (lf 4228309023) (lf 963869284760207412) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 107761535320076) (lf 14832738461) (lf 14832738461)) (lf 3227973))) (node (node (node (lf 112711552966797) (lf 6641512492847125954576) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 7895963155152276619294) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 181424653697099) (lf 1135024762298269782) (lf 181424653697099) (lf 181424653697099)) (node (lf 16040730801) (lf 765703198936973334) (lf 16040730801) (lf 16040730801))) (node (node (lf 29139004497941) (lf 7896161305839299887120) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 6863008542915004121128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609439662223) (lf 909811792090505242) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727732084829) (lf 8781415882289246978086) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 85837127663781805736230924) (lf 7379508360984463310872) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 67623924883483) (lf 9298140892434703007788) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901705) (lf 1108016361022341230) (lf 8120901705) (lf 8120901705)) (node (lf 3178789) (lf 129755526299716) (lf 3178789) (lf 3178789))) (node (node (lf 57727649128485) (lf 6420223628153316507676) (lf 57727649128485) (lf 57727649128485)) (node (lf 401441) (lf 7822338321638029361206) (lf 401441) (lf 401441)) (node (lf 14966972575) (lf 891790796242731022) (lf 14966972575) (lf 14966972575)) (lf 3490125)))) (node (node (node (node (lf 1188989885655154697) (lf 3473761) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 6789194545579406164104) (lf 6715425576528734748700) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117111747322053) (lf 7822338323837052616762) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810593) (lf 129751902421006) (lf 1810593) (lf 1810593))) (node (node (lf 113809185431687) (lf 8043483056850111528976) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015105904783) (lf 7896017198347805163550) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724082885) (lf 1125976880844120076) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980549845) (lf 6567788572444494970906) (lf 16980549845) (lf 16980549845))) (node (node (lf 5838725143) (lf 9297861658262689251352) (lf 5838725143) (lf 5838725143)) (node (lf 65424633258023) (lf 954855488435683368) (lf 65424633258023) (lf 65424633258023)) (node (lf 1712333) (lf 11141390374) (lf 1712333) (lf 1712333)) (node (lf 1056895) (lf 130853024677926) (lf 1056895) (lf 1056895))) (node (node (lf 855771900802187406) (lf 7896044216647034552344) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 9224218816401005428890) (lf 7822239241346715402292) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245001371) (lf 97865662087176) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440941) (lf 130855440597066) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 7379535384781250838556) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 7822347338732888768584) (lf 1646665) (lf 1646665)) (node (lf 8121032745) (lf 9224119715764967358484) (lf 8121032745) (lf 8121032745))) (node (node (lf 1187857) (lf 7527028265980833103888) (lf 1187857) (lf 1187857)) (node (lf 3288702993) (lf 7822338308443889827870) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132676) (lf 1125977980355747854) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905775308983) (lf 137449289236506) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 32437673631771) (lf 6346436649659320827928) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515577) (lf 9297969755648862617644) (lf 1515577) (lf 1515577)) (node (lf 134705007206549) (lf 1125997774183022642) (lf 134705007206549) (lf 134705007206549)) (node (lf 3244301) (lf 134151828045866) (lf 3244301) (lf 3244301))) (node (node (lf 160531650773029) (lf 7822347312344609701912) (lf 160531650773029) (lf 160531650773029)) (node (lf 16980091067) (lf 8043699249423435006004) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 6125057699778824273932) (lf 6241820701) (lf 6241820701)) (node (lf 3506491) (lf 137454926381166) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1206988891270283277) (lf 3359103) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 130304812884139) (lf 918820094346887196) (lf 130304812884139) (lf 130304812884139)) (node (lf 128106595147913) (lf 1135019264740130892) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127393965) (lf 130851816718356) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 6493974569610265067656) (lf 7379517363785671557136) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 102816619602099) (lf 7527046293573482151976) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405666967755) (lf 108856349040662) (lf 131405666967755) (lf 131405666967755)) (node (lf 2056315) (lf 127554355527716) (lf 2056315) (lf 2056315))) (node (node (lf 120409073901723) (lf 8043555118842196099096) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622837) (lf 900814491930394668) (lf 16711622837) (lf 16711622837)) (node (lf 122060287959238) (lf 1044946175029739594) (lf 122060287959238) (lf 122060287959238)) (node (lf 3375389) (lf 134152364916786) (lf 3375389) (lf 3375389))) (node (node (lf 96218610196615) (lf 6420178592157042720796) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819325111) (lf 7379535399074901999670) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 129751768203276) (lf 6376087631) (lf 6376087631)) (lf 3408201))) (node (node (node (lf 918828892453707914) (lf 7822104113566684741648) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 26941189349391) (lf 6862963501421172195358) (lf 26941189349391) (lf 26941189349391)) (node (lf 120410282221707) (lf 909815644542287880) (lf 120410282221707) (lf 120410282221707)) (node (lf 129757943038128) (lf 11945787414) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 99516339658901) (lf 9298140877041540218896) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996995749) (lf 7896026211044618059816) (lf 103915996995749) (lf 103915996995749)) (node (lf 8781587041621250719886) (lf 801730896981164065) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139105067245805) (lf 8560090982201348735014) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914386186381) (lf 8043591147639215128600) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399648923) (lf 8043591159733843034158) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384969) (lf 630578716099051528) (lf 14564384969) (lf 14564384969)) (node (lf 3309861) (lf 137452107808836) (lf 3309861) (lf 3309861))) (node (node (lf 89464347826477860678565896) (lf 7600815248872875294748) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1564857) (lf 7822347328837284118582) (lf 1564857) (lf 1564857)) (node (lf 778321) (lf 6567734522651896659982) (lf 778321) (lf 778321)) (lf 3457359))))) (node (node (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824393) (lf 6641602571436743295004) (lf 97318121824393) (lf 97318121824393)) (node (lf 1548449) (lf 8043744286519220420662) (lf 1548449) (lf 1548449)) (node (lf 729169) (lf 93468018163726) (lf 729169) (lf 729169))) (node (node (lf 43433863553039) (lf 684626316653428752) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026049777679) (lf 8043555122140730982430) (lf 61026049777679) (lf 61026049777679)) (node (lf 119860593516682) (lf 76968028717068) (lf 119860593516682) (lf 119860593516682)) (node (lf 2023603) (lf 1107994367903711254) (lf 2023603) (lf 2023603))) (node (node (lf 116558702772373) (lf 6420169582758764707864) (lf 116558702772373) (lf 116558702772373)) (node (lf 134702591025317) (lf 837761898123837480) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436465229) (lf 11006148641) (lf 5436465229) (lf 5436465229)) (node (lf 1139548161054703804) (lf 7305793449980110340134) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6936696433977169445004) (lf 7527091320773662916632) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105015911276699) (lf 8043699246124900122670) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368537) (lf 81372987424776) (lf 14564368537) (lf 14564368537)) (node (lf 3424553) (lf 130855172161606) (lf 3424553) (lf 3424553)))) (node (node (node (lf 92919001325703) (lf 3244397) (lf 92919001325703) (lf 92919001325703)) (node (lf 32438747504683) (lf 7896017197248293535772) (lf 32438747504683) (lf 32438747504683)) (node (lf 14228750533) (lf 8043708259921224646714) (lf 14228750533) (lf 14228750533)) (node (lf 909417) (lf 8781695092272004923406) (lf 909417) (lf 909417))) (node (node (lf 113810124955787) (lf 6420178585559972954128) (lf 113810124955787) (lf 113810124955787)) (node (lf 131403384938639) (lf 8043600158137004769310) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 693632410155433998) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905641074869) (lf 9224119719063502241818) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 84628054252200188107194376) (lf 6641539518842936737816) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 101717107957927) (lf 7527055302971760164908) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 909820594022334506) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 9076843010646034153510) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 7822320290746845429784) (lf 1318945) (lf 1318945)) (node (lf 4094124061) (lf 7896044232040197341236) (lf 4094124061) (lf 4094124061)) (node (lf 1126021967399051418) (lf 9224263824355973709832) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3506479) (lf 9076843030437243453514) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11476787339) (lf 3244411) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 837755301054070812) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 963880279876485192) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835670185) (lf 9076599806370551054356) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 44531361882121) (lf 7527046280379342618640) (lf 44531361882121) (lf 44531361882121)) (node (lf 1450159) (lf 7896161313535881281566) (lf 1450159) (lf 1450159)) (node (lf 8707854109071898083468) (lf 765700457271476244) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 113643749955258445145505848) (lf 9076545771971115532324) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3959676955) (lf 7822176175558769311768) (lf 3959676955) (lf 3959676955)) (node (lf 3825639465) (lf 7896026213243641315372) (lf 3825639465) (lf 3825639465)) (node (lf 1098997070629994644) (lf 1107993268392067105) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3244303) (lf 7305793456577180106802) (lf 3244303) (lf 3244303))) (node (node (lf 98967590600869) (lf 8043735262827291246616) (lf 98967590600869) (lf 98967590600869)) (node (lf 16980091053) (lf 927840487741177908) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 8560036924712169029644) (lf 14832853197) (lf 14832853197)) (node (lf 3440961) (lf 9224480053213180903534) (lf 3440961) (lf 3440961)))) (node (node (node (lf 95117487743115) (lf 3506559) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915460010125) (lf 9298122869240100470812) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595131529) (lf 8043744303011894837332) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040714415) (lf 9076843000750429503508) (lf 16040714415) (lf 16040714415))) (node (node (lf 188437) (lf 7527172381168909221904) (lf 188437) (lf 188437)) (node (lf 1482805) (lf 6715425583125804515368) (lf 1482805) (lf 1482805)) (node (lf 122609439695047) (lf 738675003700289562) (lf 122609439695047) (lf 122609439695047)) (node (lf 1702428837122097210) (lf 137449960325156) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 981886983952621706) (lf 7527055291976643887128) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 34638576115755) (lf 7896161321232462676012) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973401685) (lf 15570108449) (lf 5973401685) (lf 5973401685)) (node (lf 3522845) (lf 9076843017243103920178) (lf 3522845) (lf 3522845))) (node (node (lf 95668787273862) (lf 7600770212876601507868) (lf 95668787273862) (lf 95668787273862)) (node (lf 12819226783) (lf 7527172402059630149686) (lf 12819226783) (lf 12819226783)) (node (lf 8523604047) (lf 8781695091172493295628) (lf 8523604047) (lf 8523604047)) (lf 3162443)))) (node (node (node (node (lf 13356032135) (lf 3391835) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 7822194192156302082076) (lf 128104447402121) (lf 128104447402121)) (node (lf 855787295642878112) (lf 981884782781349942) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 106390194915959185433296928) (lf 107761669537806) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1216014783430656015) (lf 6420169578360718196752) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 97318524510351) (lf 7822203200455068467230) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551710733) (lf 765700456734605324) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867061) (lf 15838576662) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 2080579607) (lf 7379400274593406222360) (lf 2080579607) (lf 2080579607)) (node (lf 134702322458773) (lf 7600977385056530694184) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436448785) (lf 1107975676205760545) (lf 5436448785) (lf 5436448785)) (node (lf 69827243729007) (lf 8560181054193896308774) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 8117414157133615890572) (lf 8043600154838469885976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 102816351084699) (lf 954858786970566702) (lf 102816351084699) (lf 102816351084699)) (node (lf 9150562459341049888920) (lf 6125057697579801018376) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3162411) (lf 8781695123058330501190) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110512261177481) (lf 3482023) (lf 110512261177481) (lf 110512261177481)) (node (lf 163831125229611) (lf 6863008536317934354460) (lf 163831125229611) (lf 163831125229611)) (node (lf 5839069255) (lf 954865384040333370) (lf 5839069255) (lf 5839069255)) (node (lf 974959) (lf 801722100888027156) (lf 974959) (lf 974959))) (node (node (lf 113811198828687) (lf 7526983229984559317008) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715651726) (lf 7822257243650597011486) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323589) (lf 882783596853862414) (lf 130306155323589) (lf 130306155323589)) (node (lf 69827109511255) (lf 107762474844186) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 828750302635262088) (lf 7600770210677578252312) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 135802505322663) (lf 7379508371979579588652) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544308438262711230484) (lf 1125993376136511530) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 3547567) (lf 107763548586026) (lf 3547567) (lf 3547567))) (node (node (lf 270353) (lf 900803496814116888) (lf 270353) (lf 270353)) (node (lf 8389107765) (lf 7822320306140008218676) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 130851011411976) (lf 1810525) (lf 1810525)) (node (lf 3424565) (lf 135255500439656) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13624500363) (lf 3375485) (lf 13624500363) (lf 13624500363)) (node (lf 97318390292645) (lf 9298059818845317169180) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754527527676485877768) (lf 8043735291414593568844) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 200119438647372) (lf 9224254823753788719124) (lf 200119438647372) (lf 200119438647372))) (node (node (lf 97316511015053) (lf 774698309201002512) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879653521) (lf 9298122870339612098590) (lf 11879653521) (lf 11879653521)) (node (lf 61028197556239) (lf 10805739540) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905775456473) (lf 8781451909986754379812) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 87421711769739) (lf 6641602569237720039448) (lf 87421711769739) (lf 87421711769739)) (node (lf 8120639513) (lf 7527109346167288709164) (lf 8120639513) (lf 8120639513)) (node (lf 65426780905495) (lf 13288128545) (lf 65426780905495) (lf 65426780905495)) (node (lf 3490065) (lf 8560181060790966075442) (lf 3490065) (lf 3490065))) (node (node (lf 1368103) (lf 9298122867041077215256) (lf 1368103) (lf 1368103)) (node (lf 4228341807) (lf 954862085505450036) (lf 4228341807) (lf 4228341807)) (node (lf 16980353237) (lf 9076563773175485513740) (lf 16980353237) (lf 16980353237)) (lf 3547567))) (node (node (node (lf 95118293082253) (lf 6198790635077291409424) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 1134992876461064220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262142083443753096) (lf 981901275455766612) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960177) (lf 891802890870751254) (lf 16040960177) (lf 16040960177))) (node (node (lf 417815) (lf 7600977371862391160848) (lf 417815) (lf 417815)) (node (lf 64325524299813) (lf 7896017203845363302440) (lf 64325524299813) (lf 64325524299813)) (node (lf 122609439694991) (lf 882790193923629082) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846119099) (lf 93469628776486) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127537679366701088780) (lf 9297942723055982067736) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 32439015923739) (lf 8043744281021662281772) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385289) (lf 16778215457) (lf 5973385289) (lf 5973385289)) (node (lf 3473695) (lf 9076689904751377694788) (lf 3473695) (lf 3473695))) (node (node (lf 22542605918217) (lf 9150296715071022415900) (lf 22542605918217) (lf 22542605918217)) (node (lf 499761) (lf 9298059833138968330294) (lf 499761) (lf 499761)) (node (lf 14967070879) (lf 6567707501054132387854) (lf 14967070879) (lf 14967070879)) (lf 3342667)))) (node (node (node (node (lf 40133852274697) (lf 3375457) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521160357) (lf 7379481341585722294300) (lf 128105521160357) (lf 128105521160357)) (node (lf 178125984563269) (lf 8043681238323460374586) (lf 178125984563269) (lf 178125984563269)) (node (lf 1826977) (lf 9076689875064563744782) (lf 1826977) (lf 1826977))) (node (node (lf 113809185431691) (lf 7600761199080276983824) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015105904807) (lf 7379508364282998194206) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827939109294114947140) (lf 9395511308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1675407238955171892) (lf 16778215446) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 47830836387863) (lf 7895909108658213191704) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 918826691416653864) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712335) (lf 891803996489564198) (lf 1712335) (lf 1712335)) (node (lf 115457138711704186634616894) (lf 8781559997477323096102) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 105014032031887) (lf 7527109335172172431384) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150620029098) (lf 7379517383576880857140) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357895706) (lf 91268592222216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3309867) (lf 9224480031222948347974) (lf 3309867) (lf 3309867)))) (node (node (node (lf 900812294115631238) (lf 3252619) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 95669055742090) (lf 7896026204447548293148) (lf 95669055742090) (lf 95669055742090)) (node (lf 113263121064070) (lf 9298140900131284402234) (lf 113263121064070) (lf 113263121064070)) (node (lf 974887) (lf 84672327663636) (lf 974887) (lf 974887))) (node (node (lf 7600842271574581174410) (lf 8043492064049366286352) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3288719401) (lf 7896107270340352737310) (lf 3288719401) (lf 3288719401)) (node (lf 121509793800333) (lf 1062938032275816462) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826975031351) (lf 129752707727386) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7969822190145161560200) (lf 9150296712871999160344) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1107986675685277862) (lf 7896017206044386557996) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 134704738771093) (lf 11946434610) (lf 134704738771093) (lf 134704738771093)) (node (lf 3293449) (lf 127554758180906) (lf 3293449) (lf 3293449))) (node (node (lf 1319057) (lf 8043699234030272217112) (lf 1319057) (lf 1319057)) (node (lf 12685107381) (lf 900818889976905780) (lf 12685107381) (lf 12685107381)) (node (lf 6241869853) (lf 81373255860236) (lf 6241869853) (lf 6241869853)) (node (lf 3522871) (lf 137454792163436) (lf 3522871) (lf 3522871)))) (node (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (node (lf 95119232770189) (lf 7896125283639350624284) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514274869385) (lf 9298122895628379537484) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980484301) (lf 111060607123476) (lf 16980484301) (lf 16980484301))) (node (node (lf 97316510998665) (lf 7527082309176361648144) (lf 97316510998665) (lf 97316510998665)) (node (lf 32439284441139) (lf 1134993975972691998) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465358) (lf 93469293232150) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1121531563521802424) (lf 8560181053094384680996) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120407060603019) (lf 7600833261072361553944) (lf 120407060603019) (lf 120407060603019)) (node (lf 16711622839) (lf 7527172396562072010796) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215052822) (lf 1098987168514752545) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3473689) (lf 127555295051826) (lf 3473689) (lf 3473689))) (node (node (lf 3691372583) (lf 1134990677437808664) (lf 3691372583) (lf 3691372583)) (node (lf 8523341879) (lf 9298140896832749518900) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 108861046964236) (lf 16980353181) (lf 16980353181)) (lf 3260741))) (node (node (node (lf 774704907479523466) (lf 6862873421732043227152) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707709974640019669132) (lf 8043537107742221467678) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 181425459003467) (lf 1135026961321525338) (lf 181425459003467) (lf 181425459003467)) (node (lf 130857723297968) (lf 11140382742) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 46731190542357) (lf 9298113855443775946768) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593222676) (lf 7379517376979811090472) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131405532684431) (lf 909815645750247450) (lf 131405532684431) (lf 131405532684431)) (node (lf 114852675792889672658288700) (lf 9076563787469136674854) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86322065875085) (lf 7527082313574408159256) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550665754) (lf 1135001672554086444) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973286937) (lf 1108019656671526945) (lf 5973286937) (lf 5973286937)) (node (lf 3195173) (lf 130855037943876) (lf 3195173) (lf 3195173))) (node (node (lf 57727112224777) (lf 6641584557038233780252) (lf 57727112224777) (lf 57727112224777)) (node (lf 1056817) (lf 7896125297933001785398) (lf 1056817) (lf 1056817)) (node (lf 1004422578034032798) (lf 9529638926) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3539277)))) (node (node (node (node (lf 1188989886728896521) (lf 3490145) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8560118009301034123428) (lf 6862999529118679597084) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 116561924391109) (lf 7896125300132025040954) (lf 116561924391109) (lf 116561924391109)) (node (lf 1777873) (lf 130851414065166) (lf 1777873) (lf 1777873))) (node (node (lf 96217938927759) (lf 9150287701274697891856) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458746027) (lf 8043591150937750011934) (lf 131404458746027) (lf 131404458746027)) (node (lf 130306155323595) (lf 1125988426924900364) (lf 130306155323595) (lf 130306155323595)) (node (lf 16980549813) (lf 7305658335394219212826) (lf 16980549813) (lf 16980549813))) (node (node (lf 47832447049751) (lf 702645113209454616) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633258007) (lf 8043744278822639026216) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027432081) (lf 1071947981584711718) (lf 14027432081) (lf 14027432081)) (node (lf 1056893) (lf 134151559610406) (lf 1056893) (lf 1056893))) (node (node (lf 999887088878043278) (lf 8043618169236979400728) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 9224227823600260169882) (lf 7896026217641687826484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003676356763) (lf 9002812823478508863496) (lf 138003676356763) (lf 138003676356763)) (node (lf 3457325) (lf 134153975529546) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 24741897609229) (lf 7822257242551085383708) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453701) (lf 7896161336625625464904) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 93468420816916) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9346855575561) (lf 6420241635954756255760) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288670225) (lf 7896125284738862252062) (lf 3288670225) (lf 3288670225)) (node (lf 8117504253868195217548) (lf 1125988427059118094) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577650871) (lf 8781695098869074690074) (lf 16577650871) (lf 16577650871))) (node (node (lf 50029859676187) (lf 6641584554839210524696) (lf 50029859676187) (lf 50029859676187)) (node (lf 3825655861) (lf 810742499382820908) (lf 3825655861) (lf 3825655861)) (node (lf 134704470204565) (lf 13153894433) (lf 134704470204565) (lf 134704470204565)) (node (lf 3293453) (lf 135251339690026) (lf 3293453) (lf 3293453))) (node (node (lf 160532187643941) (lf 7896134288639582126104) (lf 160532187643941) (lf 160532187643941)) (node (lf 12685058221) (lf 9298077846437966217268) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 90169349013516) (lf 8389369933) (lf 8389369933)) (node (lf 3522875) (lf 135256305746036) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1207006483456327693) (lf 3383707) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 130303739125901) (lf 7896161312436369653788) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 7896161339924160348238) (lf 128107132035269) (lf 128107132035269)) (node (lf 138554371571884) (lf 134150351650836) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 7674566190327676371080) (lf 7527091316375616405520) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12282405043) (lf 7822194198753371848744) (lf 12282405043) (lf 12282405043)) (node (lf 114912858300559) (lf 111055640731670) (lf 114912858300559) (lf 114912858300559)) (node (lf 69827377979483) (lf 129753378816036) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 837756402579759242) (lf 9297933715856727310360) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12416524441) (lf 7600977387255553949740) (lf 12416524441) (lf 12416524441)) (node (lf 135254830153943) (lf 1062960569982205985) (lf 135254830153943) (lf 135254830153943)) (node (lf 3391773) (lf 135251876560946) (lf 3391773) (lf 3391773))) (node (node (lf 100616656707719) (lf 6641539521041959993372) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819325103) (lf 7527109351664846848054) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 130851279847436) (lf 8523604059) (lf 8523604059)) (lf 3424585))) (node (node (node (lf 918828892453732493) (lf 7895891089861657165840) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 25841409253391) (lf 7379472335485979164702) (lf 25841409253391) (lf 25841409253391)) (node (lf 119860593524939) (lf 10805641224) (lf 119860593524939) (lf 119860593524939)) (node (lf 2023669) (lf 13153894422) (lf 2023669) (lf 2023669))) (node (node (lf 117108525703317) (lf 1134986279391297552) (lf 117108525703317) (lf 117108525703317)) (node (lf 103915996995733) (lf 819747499614322728) (lf 103915996995733) (lf 103915996995733)) (node (lf 8781650092566125297806) (lf 801730902282879012) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139105067180221) (lf 8707664934791293583398) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506572230797) (lf 9297969744653746339864) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399583387) (lf 9297969756748374245422) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885015) (lf 6567671468958578475016) (lf 16711885015) (lf 16711885015)) (node (lf 3326245) (lf 9076843027138708570180) (lf 3326245) (lf 3326245))) (node (node (lf 97318121824421) (lf 7822176177757792567324) (lf 97318121824421) (lf 97318121824421)) (node (lf 1564849) (lf 9298086854736732602422) (lf 1564849) (lf 1564849)) (node (lf 778273) (lf 84671925010446) (lf 778273) (lf 778273)) (lf 3490127))))))
set_option maxRecDepth 524288 in
private def p30975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6d486a50d7875e435a858c5b7216141662c19058a0df06cc837506b86b241aa826c51b209940861ac902081cb06dc07240df836e037a06ec1b701b9038e0db80e2831706cc0c540e1836e03820c4c1b30311061e0d98186831b06cc0c641a5836206920d0c1b1034104de0da8136826306d40984133836a04ca0cfc1b1033d068e0d881a2a21b010488650fd836e43f281bc3c5206d40ee02784868f0f20fc3c347cd87f2183c81d87cc8f870fe41bb87b90f8544663e183f8a22f0fe43e787cc8a0713dc006843a89fb00f4066807a8567140c30a84fc855b0ab41ff82b2a22b0b7408247a390be1e8a889c0470532002c05d50d3808e434a888c04b221f0e3c11d484b8dd21fb642587eca21b097c11c510b8532002c0f551098532002c17181ea8e9320543a44849905a2122883c00900054416120822ca2071c3c374484d8b2611e23ccc7990dd21f0442648d191a223bc04488aea20306ac07b834b024d1d2e00b82bd00aa1d2a0c7c6210c320f040c750ff8596038209ac027026943f629282d301c543ee1e4870aa1f3146c2e38624a1ef06d40d250f58a460382354c6a921e7173c38450f186ba1a9436b50ef8366063a876c2cb04e943ae20782f904dd43a61da86f8a1cf184430a84c2a1cb15f42f890e38a2a1892870c4130a1a126a858c1ab074e05140b84773832616548588772a1bf197421350dd8ada045c09150db835e015c2e08174a1b306ac1d8805502e9435e38f85bb0d261bea859c60f2166048a240c043090143562c08132a1a70a6411d50d18082000a867c4a7219b010c03c50cb81ee16f4855474f90421d3a864c53f0849421e2d1847d000530e62e1908718721bea863c4570845430e2e183b50df605c461cc8590ecb20843b24a6d987229b4523814b13e130e68618ab5027e30e2862c41d098d1cbe3978772a187051409e8ad4a1830dd411648cfa182228402d88cea183015c02c8a129fb701147ed50bd835642f285fc57103560d3c07b90bd824e1d7c0b850bb85ba0e6285cc049000542de0d685c301ea421a3c4c82f0f1142ae0d690aa8eab20fc3aa47c78f8e0fe23a5c1ad024e032c3aa883f0e951ede39787b68f67217c3d95039a07205ca3acc8210eb1424e0249092a10f0ed40ba468f8d1e421a85ac60f21671d5441f881a8e9b149c083472b8e561d32858c72f10251da642f8768a0ff41fc40150af812e000a856c04f000542ae093875f02e942a610181ca8f5f1ebc17a406780ce000a853c043000542068408418a14b0c3c08280270395428e29f8426a143119c211509f8836427684081bea137011c7e9509986220c5e3418316a12f088c10f9095800e000a849c00b0005424620b908103791d7e3af88530ea5423e04e8002a11b21043f0c82f0fc11e36397878ca11708640e45089809a000a843c3af0df5421641d885190a621423bad08308351c8e39187750381420e3ed877f038142063be87d9902a1f623d7c7af20ff20fc42a475b8e5e1d6a83ec047000541ee1c782e4a0f3012c0015077808a059a83ac39102bd41ce01f80028e63210c3985071808a000a837c5cb02ae0632836c6430db541ae16481c30439416628d9058a0d340e40ba506782aa000a832c03f00f5207e307881f0a61418638e85b10dca183c8308716a0c7183c7fd90618f5a205a82bc1b30b96415a42ec85d10be213a82fc1b3077641761ee840e907b0f8c0ed90411079416e1608274a0b3107423550578bda189282ac5830a89411628a85ed20964114312847b20a7160c21350518a4219f2827c617081d413620e85cd097d412e2e285c7084d1f163e283f8a08b14548228624a09311ec26150478002013421c84faa05f40bc1fc504588a613ea821c433000541063438338a07f00fc03b503d8f5a1d7281dc72f104520f60ed83308e531ca441e50398c1e1d7c4298818a06b16c481a479b90a61e6a81ac5db20690bce1e682f2a06f06cc2ea8075031940d62b3860f0a5a207e40c880190a62002396c72d103e183a819c61309f51fd641087f4a0630cfc35b83f91ff640be3e187ad90be2172179c3a3067e0b5c1fc82f30f5a214c3e2502d8b121b62815c6470db540a649c868f126d409e25c8270a04b0bdc3b09023907e1eba810c1c3203f0efc189501d877e0b24207412f836a04ba0cec1b10339406e2c1851b083a11ba80cc76507f21cb43e55017854a19a280ac3dd0729404e0078002a0230c14807c2010395402e082900b021940361af900b8b0e4002804c3010209401e663840ea00b11d47f0cfe10459400e0da858b026940060da81348e8b1d1442287e8909720544254747906e1d1a38dc71d0bca1c6a3dcc85f0f713ffe3f9882f0ec53ff638e85e70e353fee38e871a9ff3214c3af4847906e211a7fbc45508693fd6020825700ed201e42f88068ff3217c3fc4825908620923c9c30f03991c9639287929fe709fc11747278e4e1e627f8c799082e1c9c3ed4fef88f23fb67f0822e9fd721143a2477f8e4e1dfa7f4c4a7084d3f9e0e08fe58f1e3f8e42187748e77210c39d47a9905a1ea27ebcfd7082d3f863cb8fdf902a1fb27eec03d1fb700340014fd988ee106c7ebc7e70fa3210c3e84fd5807a3f4e00280029fa300f40014fcf8916106a3c9c79304593f3641b87928f0321143c04fcb850208ba7e4c1db043d) (ReplayFast.packedGroup 6 0x150a354c3c30cae1aa4213526b8a2e199c163867aa4d3147433d5267853608ec00081eaa26319a489881e6a4cb0f842f7815d0341463635e918ca4c715fc36c502b86c240aa930c0f50ada048a92fc3cd067e1f1292ec5c310a23fe43cd86f902e60dd4125416f80ae05ba8f7c0b9016a17cc1f291eea4b712942415259878e197438548c5a4b2015c02d88c4a4b3282c02c8892a4af0b4c07252558b1a04ca929c6810e1949460c08104a49f1d7c091512d84864674896822aa49b163436d524b927e2bb407b89f6a49312e42115247808208dc1ef8238a48b1864308800f0ab9490e03e80790596038a920c10d020e0d6c800523f808612ac241439f841a0ca40f4439d873a0fec1cf511f84a608da114d11f045148f65358ad2a4772f344bf80f7145548e66368bd701f2274a522c13f148920d63ec8834a13b427420c52378f5a1c62610c11717ed2a1e52c8ac1027a308253ec9db150e051453e5235810a020c8b05233819a00d2918c393047148be0738170a45b0dd41174a6b986e04f4535522b8096059a914c04100f5489e3948818a44b003c0f452238fb21062910c03f02ee01f290fc2e7203948764118652a4370014838516b845e45ac0484ab58dbe2ad290cc04f0471485e027823aa42b010c2538482a427003c21c521184ae072281cc0572071483e41c87ad0e2d48360068436a417064c397860ea4130dc411752079fda11d2902c2f1037d480e3e8878ea4030e4c8865161a2c211d2841d083082d47fe35f855e8f331e6411751fd90921e528fdc009087147e612f8041046d47de88f822ca3eb214440b51f380960e4c11d51f188f6168a8f7c045034147b60058fd0a3d7080c8f251e98d0e0e5a8f3c043095a120a8f2c00703cd478e1ab86d8a3c30b1483980e0a3bf000407080df059e00e28eec189031a0f0408551db8ba20eec0c651d9878a09d28ebc2c70cf1475600781eaa3a70f9c0d151d180620d7c09b51cf8b0615ec21a51cd858a039205dc197054602ea8e5c7410fdd47260bc8162a38f068405d51c5877e0b0420751c3840607226f0cdb70a5237828e0c243045546fe67c840ea37b468c16884232377147433e51b9836a18740d986210a82041a8dbc587026546d61668678a36703bc74851b1860246be10c81caa35b03c46e851ab899a11d28d4c0f11d5d469e28b8436a34b08140f3502fa05e1c628d1d05105a20b340e451a18a3e43fa8cfc5291f9d46761218060a337090c8995161a2c21fba8ccc00f001a38128cbc46708494656270915ea3270f8c15751918c523e3a8c7c3c30e1946361ab86d6a317138422c8436a3133a648c3c0ed1ce146167a6877381de3a02392c7250ef10cee75a80ed1d190cde19d83fd066d17862f08772a3071e5c891c7d91fbe105c8918474a30303bc77d517f8c6a18dc786517d8c6a18a4787517b8c523c628bcc0cf00ed446e01f817720c20584083810d07060e340d8911aa2ef147433c51758a2e19e28b9c33503c945c62bf855ea2df0a5410481e6a2db05840d9817f0c4945ae3a48796a2d311542115167801e45428b2c41700c2458e3a087daa2c31c9c115515f88a210da8aec455086d456e0f781bca2b30a1411551578c6a18bc7885155813206928a9c72910c51ef63b887bca2a3115421c514f8afe1b5a8a6cfcd0455452e13f822aa29341a438c514788de18542af5145840607128a0c3530669403e1c19140860f0c1c80751438a3e038a8a0c38d081d44fe18581cca27b20ec42886f6a2770a540ff81e6a27312dc213513787ca069289ac48f226702fc03051318a2e0b4433e512f83ee06f2896c73f0f2d44ae15381e6a2530f1c38651278af6157a892c1eb03d209ec0f69120a24710f42648436a24308ac88fcfe50379447610381e6a1971df43cb90caa2370d6c207510189163f5e7eb8474a1d70904870c48b21c211d2874c7d510461952870c7e70fde3f8c86ec727219706f4861c22b217f07b413d81e6a10f0ee413a50698e5a219a830c03f02ee0592823c457001200d2818c48f08e940760bb810c9873171c843485f87ae40c23b9c1a90ee5214e1df90ea908b06ac834484387a641823a5c5110e9520fe0d58c38907b0d4c41e48378ae6432a419c5bd217d20c60d590c2905f0114823482d8ae6440209ac35f026920860d690dc902b16e487048118e3e43a2347c7210d1d1f3e1ac901c8d931c8436446c78e421b1a362c7210d8905ce0d5817282e306ac0b8416d835605b20b7c1ab02dd05d60d581748e2f1c7438b47198e3a1c62389c71d0e251c5638e8714819706bc0654127835a049a091c1ad024504960d681248def1c7c37b46fb8e3e1bea37cc71f0df11efe3e787be8ecf1f3c3b347ff904220423f1c8210ffd1f0641087e28ee320843b847ab8f821eaa3a0c7c10e811ce63e087388e7f205439f4737902a1cda3fec82f0ff91fce41787f28f4b20bc3d2479f905e1e7a404c83f1011200e41f88028fbf20fc3ef47b5907e1ed2407c853101d1fc642987f08f77214c3dd480d90be2032413c82d1065208e41b88268e7b20dc39e4733908a1cca40ec8431061183e411860e9037207430748199036183a40bc8190c1d1f2e40b860e87f31f2c1fc47c98f920fe20c9c1a9032506560d48194819306bc06450f78be643da87fc1b721fd43d60db90f4a1ab)) (q (ReplayFast.packedGroup 6 0x5040db81b50cd6190c320803b140630d400a801b11d5280e0d881b3140604f453b4c35990a320c3878c8094d329ac5348c34a47b29ac0d881b32479494e12c8234a37f04f45144a69836206cc5344c7b80861212613c4f1090d305e08a8343064923fe02184ad09092396341870891c7238c37186df11c9238e47186e511fd2e0e08a9320960b16d4371859694d706c40d9816314d52b561a5931e828306c40d98163028229aa55ac4cf050a4582535c401080e102c20691be948b291455a8ab0948b1b8c3708ad491c303cc0b8414191c205340a048e1828206c40d988e102862782470c149028306c40d9814115624d940d98141148606c45588623081a19e463d8a6b076a170c33081b5133e2c1461a8579069e305c0db88e1148a069c53685e90e32219c434872d222e142c15c8c270cce2e0a89ed13d0d9131ee203861d24a61c2a582cc17028206d44cf8b0506964daa60bc14103622ac452281b3080e187438f8c7b24a629aa582c14126e24d849b681b5133e06cc52181b711c206c45588a450c42102c0d383f90f8a1d643a78851182e4d5c5828015105a30ac9b786410db54dc60d88ab103664d961ed8a6ca6c306cc0a08a4303622ac4203861d075a0ed45d4936514d51d3e3ac874f0aee4d829b7c68d0d4629ac2e186f6a6db06dc47082bf26d74d5c58253698c4206c41a5834914ee2a7c353902aa6c7188420581b110d2216c38b86ad0dae1a343519362a6cf06c40d983d314d905ae1a582bf002a0fe498f874f02d54d96352870ca6c71bdc5695361802e1444093816b82d6032a0a0c14126c14c7e00a82bf263e049a9b0c1b1036627b60a389eca6bf1ecc191535d90322b46404855494d329a409e8ad0a6b704f42e18ad2a6b306c40d981b5126a04f448c52278e420d3c2bc92270d8d4d5e311840d26ab190c33e4a45836206cc536861d080e1b743858ab3148a06c455881b30276290a559c1b103661b94370923c948b06c40d986df148a2aca9a9d3050c494d461608278a69f08fc0de4f8f8c6618e43168f8ea5df4cd497749e3835606bc0d48889005a278a9a6c5eb0ab94d2e1ad81010b0e04da69cc29903cd343e69c82eb1a1d4d260a993478b9606329a2c5f303414d0e2b485e30c1d4d0603a92c6a67f0b2c072533d8b0e150299dc5330a72189299cc4a509094cde150823aa66b10e428a843aa4f30f1c160826e8d531aa432f51fb88ae47ea887c38f00960c04172910f0472072c16083e304aa49e2999c52702194cc61c79218853b0a74147840ea5130f740e6928903954cbe2298424a65b496c2f68484a657091c0de53298c663552993c00908754c960db81b1001a13ac05953238de614a417886969fc33f8423b532182e2064c3b4875ca63f1d543e3531da49e05d298dc5e907b60652365c6cb0c91427607b80f521394c6616e8310a62f0d540f452e18a324b8298ac35906a207a2989c3bf0786197a988c26b039902e618081ca816f02dc00080b8a61f103c1be8334a61b057c2e590eea6171174004843684ef00cc01c852321fd09ce139840504ed45962469164a6130d440e54563807200cc2be85230c4915862b186130ac14c1e1a982c303b60882982c5830af610e2981c5cb0b4d4c061348263081d4bfe1308267081d4bf602484eb09054b5621892d50846173421251a7a56e469c33d5051a0a2469c33e52fb801e4aec21d857d08dd44ae005912aa1bf437c35552f989e2120a97bd2f321f94bd62f68500a5e7080c00391a50396470c978c1e907c60d448e252ef88de10e2973c24f25cd4bb611c823b04aa093c975c297081d4ba6102835d03954b9e12a8205046207941ee81cb06a2103a971c25725c54b9628b926b046e093c12c867ca5c708dc11c924725794b8616280a301c14b7e12b8259098d4b762c4858508494b6e1f183dd242d438e02790e30e854b6633482c70cf94b5e2f586250afa15ec21252d5a1ca17c4212857b0c49438e21384850846160c2f685c521c54b4e3a1903b25a310dc21d92998bd64a62964c2590cbd4af612b9211257a4b240e652cf809608e2965c001047208dc0e481cd25860edc96552c9876e4b22966c39302c94b2e1ef92c98586103a963c5d521dd4b162e890eea58707341ac81c88e831d0441552c1842a072a95fc44b082d4af612b921106b2073295dc00f086d4ae605f801ea56f148433d52b584064ab2959c00b054e07aa958c739003d4abe2e68624a4a30c2c92852ad83924aae1df81caa55308140e452a7801e10ea3a1c04f0905131628984fe8983131430d84c08e731ce43ed47318e621d0a952c443082d4a36023829900164a3486952a384760ee411b52a1851a0b44166929f83ce000411b529d853608da94dc20f23c94a662be90f8a52f0a6c8f9528b801e4a2a94ac6bb23c50e061c08238a517079c945823aa527097c91452918946114c312528f809e003c90b928d83ce4a2e11b83dd25130d4c93d5287847649ec11b528587ca4a0e2f981a4a5030f9493fc5f50349499e14d927f24ce49f61f081a4a4cf0a6c93f926704760f9493e527f8bea19a293ec04b034549ee16483b9081d49e61a9840ea4ef14a420c5275840a1922938c1b7036a001c9385273836206cc1c7815ea4e3080c019526f836e06c49375009836606d4804526f853202c2936c5410f26) (ReplayFast.packedGroup 6 0x448a9ebd367262a0c429ead3b3038113d62ad84f508754f4e891877ca7a3168447f53cf8ab64f36279843aa7971684242420b851a082a501c5c11405082e14b820a9d7f3afc31686271d493afe75f86331d454e6628184f7054e4acc89593c9273247ba9e4c50309ee0a9c959912b23de00bc21b5375890e4dd424253c787c60aaa9ddcc8327754f162758c8325a5406680c90daa787121c23d8482a783189c3168f1088f711ec95d9299254d4efe22d93bd8ab210e29ddd2fd09d64aec93992a6a7731fcc40d53b78c2606929dac8030a5d4ece39f877ca2c7458c03153b18bea06829d7c18707764eb61e28238a75700cc87a8038a7531ffc42c53a78eb6216a861c23f21864d3a6e1cef3048e370a9d2c2411e354e8e2a08108a7431684243539f8c7218c4792539d817a00da865c24121954e6e0f5835303cd4e661679392842b085418281c4a72f18ac77e5395865207aa9c9c1e703d60d4c1115091889607dc84853918a6a11942105277888649da098c58102613ece2948fb2a71f18e43158ec4a71b4e04019521da43a1f529c5c1f103ee365a9c4c2c5081d4e1e1f381a0a70b0c9c0f55383853607aa9c0c12f0266162c01b537f80ee01ec2ea818aa6fb05dc083537b80862ea431284db09054de630d85cd24854dde24384830bd6171c2d3537589ce2ea28a1c077228601f29b9c3bf04e14dc61ae86daa6df06cc0db8076a6470a540f24835906a4c8a9b6c8270d2d1cde39b877ca6d7120c2f685a6a6d308340f25367877e0edc90c46e78de61b9a9b2c1c10caa4d8e4118778897712ec0c1807ca6c3060412d8076a51b0a940f551bf897a490a5d4c4a125192a7e0f5914103cd2a561ee936082972a540a589df028a2a7a0a5c14b237d2a5650f8ba9027e2a529b0c3df23a94d6e1dd818a9c1303bc704535987be07aa105c40f0652082a9abc00703d1082e10581e8a68b2e7c549811712e14d0e9a18a9d022a25ea9a1c11f0232249a715c13112f138a61f381a49c4f38a431786291c4d38a671486271c554d060da81b3020937f616280e2994b3294650c0e7194137c66fe80ef01e237c26fecdf301da37f21c0c041070137b607780eb1bd94cde2e48704a65b0a6c9514e13a65a385c3148e12a65b18d43158e28a64b09b4132840ea63f042c08281830a814c3e0778e0aa6134a8c20752f79c164bce0778df6a5d70a6c0f352d189d2121c96884829f970dd47e552cb8502381a95ec5c50b9a1212706c5810215137602184dd0942120a2a4c00908ba10e22a3c5490c32151a6fcce0d01de37e2948c37122094a3e1b8822ca20b09047f391048703096c1c0528d89561892945c5a7028149ce94c8486a4df473c2a05261a002400c92fc5810869497641187d4a4b309441488236940706bc501485f8e3a217a56ac1af15a9495e1ee930ea2db00fc8b648438bbe210a913c1ad244d49562849342a49b06dc97b523d8746497a918c3df257948ae2289290982f4a2c8ea474b8aee1d2a41fc3b5107d290e2898a4287ab0f5460b51d186a64c228c6c4a5265905be2e0816ea2fb0d249305157852e079a4f0d28f23a920c638f88308d4b1a944f0474f86c21d3a0a1c579028534e60058d38a24f096496550fb86aa04ca878d28d256543662f59126a16f011c937509d853619a2836c38f245540ae31b91569f9318dc8be4135836a04d2408c5c3102134f61b0906c9a5f0f949a24c9f878a4d02642c047266d320e024932498f349c49794ad3809649ca566c58920552b261b1924c958315fc8c64ab38a4a495a558c04b24612a9e1b19254950f174c92c4a7d8b164742535c5d721f529a60f481eb040207fc9754a45809e1212521c515084516b61ff8409066116ae2d686110b5527b620184051f9127861e1835d11d71c2430c86da8f931724384475385820aaa3a7c58520d91bb61de86ed0e1117ee13581c8862f0b0c1f181db0555050e1a786c6828329ac0a0814d028229ac0a18316893720043a9431794d605040d881b3029227820b5d0b5024905060d98141148629ac0d889ec828329ac558831702824d9c0b54141836e06c45358ab1027a22dc0a081b30e3e2b4c32b8659158201fc02b8c78862f06dc0d88a6b156204f445b814103660af453e865b1582015c32c935b247a0e9c9ac864b0816101c3788a451022327c42c910d04d61d9469790db216e0dbc0798a9f062e34f20b5c1b114d62ac409e83a726b2069c0d984070c3a05ac2fd86010ae615e42bb8ac914d22ae49b48a6d222e4d8c36e8ab30d461c220b5c1b114d62ac409e93590282192c0d9816b06860d3c1a48aa714d22a7c536849b247a4d6c3788ab31022213c3d6874f0bca2b3435e88ea8e9f2ac438b86ad11d5126e31084070c3a43c435286850e1105ae0db81b114d62ac409e88b7074e4d640a081a703661f2488b87c507f21e7c3f9885b1ff21d3c641816b09361f349ad85c10cae2a1a24dca6b156204f40d883a70282192c2fc8c85036e06c45358ab1027a22dc1d393590282192c0d986590cae29f45608055049a436484e849a990b48f452286f8990706dc0d88a6b156204f445b83a70282192c0d9850f150e195c32d923d14fa015492e4c358b861bea558ca6b036204ec5584a77900614c2501c50f00ae205c3f8849891d706c40d98a6b14da188420586d926b2))) (q (q (ReplayFast.packedGroup 6 0x22dc2ea85d711c622bc45d86f11aca1a4c64e848d0a6241fc37b4ab9834e34a469f8355035606bc0d490d315722224a3f83c5059a103aa3fc311035e069c69f81a903562ae444480fd06aa522ca4681c5042251fc207548d835e06a40d383111a7e22940d5888901fa22a41aa948d046a523e168905ea91b06a40d7946d1145522e0d781a9114a22a4a43c83d290b228ca37c1c528db06ec6834ab9808e01046644a97991203b46434a73882651ba4efca9714fe29cc4ef8ab8a8a3079c198531985964c261628236a50f08ec11c82c5078a103a69fc3e51a7e067402590d3a12a0d548204d3f87ca0d5400280471a7e4a1c05a85f521a54a1e14c904086230d5418883e521f6184c0d290d3834241048699287071e0cd2820d041066134fe023809f01a64c22188c355236e0c42664c52528a127a62098d3e862306bc0d48311199222cc010802d2632000c025804713d14c660d48cc9035e22cc01090d099930c446648041199a1094014800299930c446668425084e00b4014948493d306ac0d781a91992186c0c4888913d2147c2108ccc999333242128ccd9a7e33342948d6a999306ac0d781a9116627a40708405030d0c460d581af03520c4466488890042000c0d581a9035e22242028041008e14940704cc9862210141fd8355035e06a41e283c107760f240e692190d561a0c33f86810b1a478c11c8333041e012c02080470b56062430d80e11152228c45b88a513bf06eca364311a632521c1aa83112916277c87786190265277e0d581af035222244f189e913ca277c01584130396332468082e90d0634c2a45c1ab035e06a4020948b28ee2222a45c3552632523482f948aa91b094406b9228a91701041aa86830cfe08ec84a83e306650c463418310a913093c8abc21103910c461aa831122ae19fc19b5319a90e1a34a44948b06aa182c1fa83f3035606bc0d480130002009c0108aa71146222445688b9193e18fc0e488a50d9221043c481fd037622a41e093190471522e86894850a3e426ca285485835606bc0d4888900061754a425489887a00a428d89e30baa000c856806d097d521e2128427087a00a44f185d5000601b4a42c04b031151ee1e2840f059251eaa41c2c923b152062e88544a8ff0f140e6547d82a20eec80a547b859600caa3cc3c500d6061a814c1ad035240a449354778042000aa3ac1ad0356246448e86df123d41761a8905ca68b041408585d103194d0e9a19344a8e70a5410481e4a8e304040994291853e0a42a37ceaf1efa164c7b8546d9d3251ae77385931db5442688490d2a6a74d4c2805469809e0e1414b823aa5db013c97654679e463a842c98f14a3af145c33391d6a8cb013c11b53ad80964eb40af54639e12518671d85291e3d517e82585a6a8bb15842af857d086d516e165806f04f1516612a8238a53f07fc94f53b181624ec405a54538746514a3dbc7b710d1515e1e28234a8ab17540c65453868e4462a28c2d301c14a7e127828d253d513e1f182c7081d51362c486d2a89701e428c809d248551262e2857b288f17ac31254458c563bc2a21c48d08ed51061cb83e102c150fe2f884fea55f1094211857b255d39d677580ef1ce950f62538422a87709fc1428f1ca8730c3c0e5540782ee450a42fc5e510bd4dd601f9374a2af001c8ab53f9809a4fe28f5c00723d520fe38f883ea50f011c94354058c72501a9e0c62b278113d600684f4a73f18ac9cf536180824d8292cc04124b148ce0029232a79701349e553a1809a4e82878c04b280942de878800b216d50de1ac821ca6f70f9c1585375a6f616749ba525f8b16497a87cc45b21f150d60bb815ea8670d6c189537ba6ea16649bd54318b424182a17c00b20f945068858d3921a64a1c1ee914085230a4420753c9801e44ac9e4942d85a241429f0c00f216e011c9f0542b89d210daa14c44b03ee4ae2943c00b053242dc9ca9286a84f09643c9542589d210eaa11c45d0c91508629091b4a83f14842be846aa2e34c2c2a4845d041e17c48b88648a3274c2c10791e5283a13a42759192a83b083c9ab52e380824b8aa0dd0010c320632943cd39053250449435273809213ac0069272a78b00349e254198a1a21129ddc04927751bf637e865ea82f30a452f813d158d455e95a92710406470c12791568f731ee41bc5415840a07a2a09c1cb039a080497f5411865e0a8c0f5540d8a3a50328abd157081d503e324940d85a219e2a05c8510df540f681e8ffaa81340ac78994078c6618dc7ca540584ba0dfc11c540384d61e4aa00c2cf01c53da63148f68a79313dc28193c9086e15f4336846e8f331c3c3cc53ff9dca18a476e53fd88b619229ccc66b27314fee9f69011081d38ae0798013024238aa9fcc4db09ce1894254859909094a2e200861d080e0e6494553f78c523eb29fac6370c663eea9f9c31b063e3c82939c43724e610ea948c2eb25214fc609393ef8eb621a29b3d367030a4af408453ed84aa44fa8f5d27123d54bf614d8c16a4e7320c275927325f905fe0bf9242a7d7095c3c953e984ae07329f3c59308ed47ae95a91eb0406470c0f481cb05820f8c98a840ea7cb13dc98552f1a34a08140e592f103914f8e98a91c4a5c74b8c12b936ea7c30a6460b47578fe61d5a846c6c7211a113a9efd3d921954f76120822aa7b714a471f53d98916) (ReplayFast.packedGroup 6 0x229418b948480f7060c244807b000206bc0d488a503f209241128227114e0c5c45180370b1643ec07e946f11511e1e0d3944e830707e41aa8249035e06a411e83c5206e1e1c45787af00d621d44418619030604ca441c1af035222ac457818b01fe000c4598029115a10842098cef06de0dd469886891a9121d60fc8355059a417a3d7c2250c0a0fcc1f881af0352061c9a3818d01e603f407f88b70bae22a445988bb0d2621d445583dd07360e5436e82d50f5e1bda43ac6930c1618141f983f10bfe06bc37186f7109e2154406902310060bd4298836f082632248b28b0483f306b40d781a910da07e43c3c3c500de1e7430d818c83f306bc0d481ad10da092411283f507e60fac2ff81a70026248c43a8929044e249418b83e3058a0abc15589210cc2073c441840f0782249c0dd81f90f0e4514673886306ea1c6449d4883835206b4491824906a20c9c8e189270376339c1b78cfc90eb06a40d68923035e21b4124822507ba0eec1ca82dd124e1a4403280d70006425401182ab1242071449287b9837632a413f8cfa8f3b01bc87f46c9844e2492348c79d030d0c460389454849334a418882490082011c34881a9035a06bc664886c8d231a446948249008e0104025804f00020c440d681af07ca068c30886150bde17d48ee818d23b610141e480e1110a1bc401a888110f621dc371904d1aca11cc43c46919a520924023804106220a3e0d681ab035e332443542499a52426c3488311051e092436483e51a524a140d281ad035618442f785f502ca244c81d839306fe1c2ca3a8cbd1aca13349938d588d231b241f28d2921360672147c8750d221b241f283111a52069c3dc828f0776061c0c693450c22417406981a28f731b2443a8691019a1ee243ac6910d9234a40a8828f00de08e2147c3e504760b1404f828f01c11a4669486c907ca1a440018005033a054411c46918d920f941888d29035a069c0d783c510ea09443c2840f000a0d5c0ce888302a61a444404875878a1b241f28311034e4d243c28007000a06b40d7888107ca1a444418357208121be2398d648f0b00cc1a9947a8d230f941f883eb0bfe06b40d79285033a21fc09c8151110e21dc37286af06f21a3e42b871684931b241f283111a520fc41f585ff035a069c0d78249221a08ec11c82c104ba103c1ab835106a61e149a4868f10ee22043488033000e00149a282b10272198444386e506f21c6442bc7bf10d11a469a481ad035e22044418875193e43bc43c8a450c2217442eb81a50d5621f4057869110f611cc6b1478587ca06b40d581af10d61a3e04f868e849334a43648311035a06ac0d381af0492097412f825320ba215c3c2886a90af05449d7879da3b6042a3c2c6c907ca34a4124825f21361a3e87f828f8c2a0692124cd290c961b241f2831107ea0fcc1f881ad0356069c0098237051e1a3c04f8785120a1ee4878905d081e24241ab83531236240c0dd82490f3a1e1c0fe863f121e009400147b987ca06723c2c09f07ca1e12347c64b062234a430283f507e206b40d581a7035e21ac43881510776417c82e835706a621d4441886f037609243cf88570d1e22142eb865724520632147c1ad035606bc162828f10d61e160a8819c8d930c4469481ad035e06a443687b914d64c6464d864b035a0c440d581a912020eec0d7886d1a52069c82f905d06ae0d4c49389371242327449182590f0a1b2431d863f03e224ac01290f5256e1964833912b2052476c3558d208d9306b40d48937124e192c305860507e6196449c90290d1e42143644785835a06a449b89270c9618141fa83f30026342c0fe878510a21a3c32c89389a1706b40d48937035e21b40d589010c7e24ac012865920ce40a48ed86ab1a1932760d681ab035224041dd81af10da18141fa83f307e2004c0dd82490f3a1e7c3c3885703fa1a3c31f89391256175c01290670319326e32581ad062206ac0d48901077606bc43683f507e60fc40d3801300a6035c037905f20ba248c1a98927049624843ce81bb0f0e07f431681f894d706b418881ab035224043dc83bb035e21b469481a71936175c535870d072606340c580d700de4fac82f905d12460d4c493946d1241326e0d68311035606a448087b9077606bc4368d291272327464d892d0a3e17540c6838f213642542d680e099370c443dc81a9035a06ac48083bb035e21b40d38c9b12460b2ca2d905f20ba4b0264dc48906221ee40d481ad127232740d58901035e21b4694823d0c9a08dc97087431936357a64ec1ad035606a448083bb035e21b40d380d700e201bc82f905d125a248c1a98927038a193449081bb1a15326e64d848d1a8a108c213802520ce476a3dcc1af062206a40d6886d034e34a40d5890111c608ec1628929127632748868239250e09641ab8351126e249c3dc8659035206b41a9892106ae24dc1a881af10da182c30283f307e224e481486e1227a35e4688863f03e21a0c4958d23228243d23dcc1ad035606a448083c50c9624a430283f107d61b7432c89390de21a3c9a3884f02721ee264ec1ad03520c440d38d29035624040d7886d11c608e494383c528b62ae61a892c091c70f8c1ee823a862334a40d383111a7e2ae41fd92db07c60f7411d804b0082011c66480f30c1618141f881ab035e06a444480fd01fe41bc0c688a91166)) (q (ReplayFast.packedGroup 6 0x21c44308075101e21e42398596815300240d6806f00e200940e2848101aa02a44b3896912d625b4069896481ab06b44ae895712b625544a980d388e610ac6a540a9835a089c4ca894312e626744cc81bb01f901ee1248225035a069c0d781a900f6034c43680d502fa01bc06680d7124602a400393c7124a089c494905d004606a40d68927124624840e287b8815302a406ac1af035206b4069886d00f603548e880ff12460b2c82f81f9035a06a406980d5049247440d7886d01fe248c16581a7078a24ec82f89290312249403d80230406055c49a86e502aa1a2483b8d2304fe32f20aac3370d0a33940778d3a81ff06bc0d481ad01a621b403d8249044a03fc01190671252063c36440ff847a072406ac1af035206b4069886d00f6092411280d501fe248c10383bb1252089c492818f1242055449580250305063e011818f062d05560f68154840f01ec06981a9035a03540d7886d040e417c8338353004a05544954207849201ec06981a9035a089406a80ff124606bc43681a71252089c492818906a607e60aa892b004a43d40c7c15720ed05560d481ad035e21b421e8039000a332207fc3c504dd03f62158d0281ab06bc0d481ad01a60b4c43640d380f6034c06a80d301fa063c0e583f10c0a034c07e81a9035e22a40aa88bb01fe22cc34983f301e6063c0dc82f72046215437d864b00f605dc1248225004e084483391d903f222920c7c0d301fa06a40d788a902aa22ec07f88b30d2601ec0bc817701e60924112818f004e419c0fc88a5059209ba0c7c2490c0a0fcc1f881af0352228c0c788a5040e06ec18886fa831f092411285ca82ab034c07e807b02f205dc1aa8249044a06bc0d4818f02aa229434880310052072c93c826f07fe1932348c1af0352063c0aa88a501a603fc45980fd00f605e40bb8249044a22b42e584250396009c164820300064764022883d0cba229c44188ae8b970b34137415581a6063c03d817902f60d540fc83dd02aa425419883390d1219fc38441f9847a06bc06981a901fa22a412488ab044e521c453418f81a6035403d418987c64e2206ac02102ee0622069c0d50042034c03d81898006011466441838776055c83b8cc881ab0d5403d81af035203540c188a70f0e0eec1e483c1115646dc0d481af115222ec09c860507e222cc3498157116e1b8c0c493a90ded055e0ab8002831318142ff86e30b29060e06a80d300f609240d481af027218141f885ff20ce22ac1138003114a01340ab83c5193e22dc87788af0bae22ec3718c971ab61654247880d109e1be206ac1a9035e034c1aa8029154e04cc30c8587031e43bc45983c9084a1aac66640d3835e06a40548029004e008455388ad114622e431f86491acd02a6839807b81523f4c03d40a980f609240d681a7035e06a401e8183015221b40698095124a089c49483bb20ba1a42054c183047a01ec024803d049206a41aa80a901a6035404a802b005a417c0fc85cb110a061c0c483c10ba2071421087af10de104c5558227151522160d48249030601ec054809506aa034c82f803d0092035401681f90b9600ac11e800501fa03fc0e284210c9a0fec837818d0bae1bc43d7886f0826277a437cc91047e34023d7caaf044e2a3a326d4510d0e079c19c45cb951a089c55642078482090c64640a9830608f403d803d049206bc0d4820707760f241e088ab1176089c45380a9115e17540c487af107a090412181c5191902a60d481af00f6060c124803d040e0eec4558227114e02a445883c911760f04024864d0f5e06242e588b708e6356a3d7c1a9035e09244558227114e22a41f983f101e603fc41e88b311461a4c86b81bb0623215481182f6840f182c30283f307e206bc0d48187031a03cc07e80ff0baa175c45488b3115e22ec326869321ae2154811880305ee14c40dd8413114600c4456418380f600f412481ad035e06a40c1886d114a0f1481b87af115d060e03d8049007a092411281ad0352034c04b8183078a40dca3c826f20de06348e885d720be1bc4103892f125a24d449c89290dc621ba103c02b01fa072a0c1c07b01aa012401e81ad0352248c016818303f317540c484bf01fe10920c1c1a900f6012401e8a8103f203b40c141f9991233d4246842319dd060e6438cdf091a108c66c407b849206a40fc818300f600ac016820701fa03fc0e2888500ca246c53f8a8506221084540841319b203b467743118a3e0c4420280e09237341c11f8a96910b07e4a3b807a840f07e403d820700ca51da103c1870312101430d80e080f706bc0d4807b040e061c0c483bb07920f042e885cb115622ec45488b3116e1a4c3718d6f0d0235aa103c07b035e06a40c188a503f20d54124822501fa03fc4428317114e089c45583bb20be063410385d5115d22160d481af11525214452407b835e06a40c188a503f201ec457806d110a03f44548003004e5212442c1af035201ec457806d0baa060c4528249044a4dfc9ad83fb080a22ac11388a710eb4254155407b835e06a40c188a503f20d54124822500f622ac1ee83bb072a417c16e88a910ea4d6c3c385d1110921d60d481af00f622ac1ee8249044a0eec1ca82dd115207e41aa905f0306229407f8875110b229ca428207835e06a445984890062081c45684211107104c657827f1a2521d60d481af1152) (ReplayFast.packedGroup 6 0x54407e86ad02aa035406941558102113c3f2878d03f60a0426c80d2829f10ac26c40fd835206ac0328027000a06bc44480d301fe218c03281ab0352277405481af111200ac4ec89e30492183430583f507e60fac2ff801302aa210436389ef01fa1f943c6814e81fb113c07e842b0d7a27aa0aac789029f07ec1408ffb13e103fe0d481ab00ca009c002814f13ce03fc4f8414f835606a40d790af111103fe3ef872900ca06ac0d489dd015206bc444802b13b2009c4f1808106aa183430583f307d617fc009866501fa1ab47fd88650ffa136421589eb030e1af436389ee81fb0354227863b0c7e27bc2c691e281ab10a4215856113d5034e85789e6804f01940d581af035203540138cc91111009e06a80a900ca092411283f507e60fac2ff81ab035e004c1f281a5033a18542f7802701a6053c44988a1113a00c401480031116056c44886e502aa0b1c15793c70cc2073c38c81fb0f1a21a2069c0d5199210f401383e5034a4a142fa932701aa019412482250c1a182c1fa83f3035606bc009889b112e10ac64a8cb11aa6113c3f2878d01a6222c01b80ff03fa001c447823f0ea62232069ccb100ca092411281ab035e0c5c10780d3111d009e05483e5034a4a142fa93270bde18540ce8065049208940d581af0c7603f4013802b00620c5c44d8897113a224c44780030856056c0268d4b112211cc11382d1112a223432d867c81fb18ec05483e5033a069409c85ef0c2a035403282490c0a0fac2ff81ab035e03f40a7889311422274014800302b622443728155058e19ec330871910c2203c2ca415586aa19320a7c021005a038487f82c51416000c50b822702b628f207ed28507ca06942fa93270c2a03540328249035606bc07e888b140227f4070842b058a32c407f89f481fb10f431d80a907ca06740d2861321f64a142fa93270bde0d5406a80650356069c0d7863f1992226c44b8037113e10ac000800701fa2b240b28d1506064a240f88d0281ab053c94080a900ca06ac0d781a91112278c01589d901aa054631d863f13de163494a40d5835601940d480a9035e222401589d901ae278c06a8249044a004c0a881cf278e074c4ee4151835606a44ec860d0c160fd41f981fb0f161f04217844e81ab053c054835500ca0924306860b07ea0fcc0d581af0352004c0aa80210056035c06a89e313b227ac0c385810be241cc0a881fb0f161f0422784290ab905460d581a9044a073c9e389dd04fe05f20a7c0a900ca06ac0d781a902a2055401080d5005a278c21b8151029e06ac0d48065015206bc0aa802101aa279c4f585810056276406b80d906aa092411283f507e60fac2ff8013030e055c0e791e503f60f8c0c182ae830f18ec31f89ef0d7a498a0c1c6610f061eb44f88ffb0d5a15820abc1a9035641cc4f58225278e27740ab817d994e03b46514157834e133413f8d19008648fca238486829f06ac03280a9035206bc0aa8021029d05564449285113505460548065049208940d581af0352152c99381510002001c014802700422224449889700ee0f942158753196203fc44741518a964c9c0548065035606a406a89e313ce10ac0a7ccdd20e603b467940ff84f609fc8f28d1481ab0f94839819c815306b403281ab0352240405483e5033a09249428917034a17d4147803f035e21ac06b8913044a035443a890681ab06b40d581af10d6000c84a8009004a243c2158cb101a709fc68a40a980ca06ac0d681a9120206bc435807b81263f4a032c07b07ca069c05483510782103c1698249044a01ec06a83e50782069c1a8840f01a606b40d7806501fa51ec01982c301fd03f6003833080cb034c03d806507824d240d681af1102092411280d507ca069c1a883f107d617fc16a944f10ee03fc439947b000a06940ce85f5110e04e443d86e50cca1c6442b837681ab0b74a3e40a981a601ec12481ad035e03f40a8817d0776053c05480d501fd02a60aa814f02fa100c0a8807b07ca02a20aac14f02fa0eec0ab815101fa034c03d8249035a06bc0ed815501fd053e0be83bb080a03f40a880d300ca01ec1f28249044a06b40d78183062e03fc07086150006053c0d1418381a601949d5417d80ca034c03d815102fa053c001415782ae01ec1f2904082af0544069806500f610241a98157275505f69a2818682af00cc0aac0930005054607e80d300ca01ec1f28249044a06b40d78007000a06940ce861502a2410420493c701c203fe4398871044e21da07ec1a70492089403d83e500ca0f1407e9041078a103c1608007223903f62048ab904dd034e03d80d3029e0f9486940d380f60f940ce800501a60356052800281a701ec1f2835500ca0684308818d208210142fa8615033a0014326820f0cd219ea054c09f0c99019603d83e500ca3f540d2406580f601941f2861321f605dc7ea819c80cb02a47e880d300ca02a400140d3815201ec1f28249044a06b40d381af0f0a00cc4388353062e21cc113948f10ed02a603d83e507e20fac2ff81ad035e001c00281a5033a184c2f7813902a205dc87d80a90812035c2d68339110221dc44382d50d5a1b943478376815301ec1f28005033a05dc0d2861321f605f40a881390bea17bc94280070492089430283eb0bfe06b40d793c7209e0d441a980a9110221ec43b888710e61b9433282270e32)))) (q (q (q (ReplayFast.packedGroup 6 0x31f2240c2250b520b0424687350dc6120432646e3836e06c426487470dc602dc2c8827b1fda510a3a3c23f19c632ac8048ca08e6b338c0d881b512aa043c540464d836e06cc4778b5f00aa294a240c2250b520b0467184c90f0e401412184810f5e039c08882dd268207346624481880e187439a8cb681130cb42ff8225058221bc3fd86170c460204240827b04fe022427d864d044a0b0431086231a36003c0f381ed0e4a341493891a518fa3574237844b0f051c9611f8725269d120667182250582014c24080e70992193466590091a0a21d4400464d836206cc24687e28903338c0d981b5045e45ac3c8810f1fd6023c2408059101d12060d981b5120a015c4aa432d90de014c11287fb0bfe338c2068401036a1204196822f0f223fac43984c90c9a45ac04785ad021e02fc0738747009a1e9463f823f212a0aac4a64873890611fc0268872865b09ec240886f0bfe0cb402985ad011232d2196c86f00a617fc3108623065a13a4326827f0b5a34746a88747009a4254235860b18fd1d1e112840708020e6c43981408e6b239432f464d890232d2305c4430f0516b61128407081a1932196c4c904f6120443787fb0bfe185c31185010c160a141408cbf195a47541968cbb0e1e16b40298225036e06cc203840d04de32ac467823f16c5182e13d8225081a32e413f8d1f23aa003c0f3832d03da35d43058c81232618a46b9460b8c42185c05f860b003e10f42af92128c17338c0db81b3036a1cd43a38fcd011a08b4305810f00b621aa240c86f00a608943fd85ff0c4206dc0d884070c4610340248c8310ee09ec05b80b109e2002c002846b09020a046408d5508861e0c326c64d04dd12062408d1690ef08bc3c78fe319c6039c18887a5047e070443ac2e7268121ce30b861d0b4d21be11281b703661f94160885780fe32623f2c7e519311f8e30587e30c16338c0d981b5021e48d4407c0551221182e67181b7036206d4457810f10f1152e0d981b51a4a323c693848d08ee1f9c3e8854b0c152006203840d037208fc13781c101121de413d914c8ff70d9408d474d81ce338a08dc1410c2e06c40d9861d0b4e1d342d1411199c606c40da81111546043c4c3411199c606c40da811b022224b23f2c1b7036643323e0c1b703661f023f1c9e500aa2a022d2c1b1036601342d281608f8301e41f9936e8f731bcc9b247af836206cc022815e8f4f09640e447a59a124024667478d83de06fa371c1b103661b8a3c3c23f200902260db81b1036602244688787164e015450c47878106021c55d45a58b4216923c2ca07120a03e45074783836e06cc4628a4911ce01545ab4753894a108a26cc04b09b1120621486310902347a347c4550849169634781b10366101c20085a5072e1d36026815e8d1f185c9454089836e06c4347874d0ea6016c4528089117d1d4e0db81b10366223c04488888e9b06c40d98059010a015c4ed468f8e9a015c347474d836e06cc464805b112d1bde37b8beb022e2a8237bc119022a2ada371c04502c11b2610281e48d2312247f0460b8c16335a347c1b10366286c04189e68ccb1e443c081d88b53185c203861d080216a2160c2c10bfe193680483108c17039c66345ff99c6172e0778d348b530e6c2d481408b5b402465245a58c2e101c30e8401072e168c0a043918c2e18742d283910b450b06160840d080e09bc0db81b3055f01e401f828f8c2e187414785a5055d158667880ed19b5136630b81b1036618740b0815f0726168a1fac3f50ac213646744561836606d42b043f3847a12240d981b507e60c442b0d341020e0b9c293877487eb0fd466080ed19850fce20886230c3a0fcc96f8d088a9f013c00181cf0021152e3a6841a8a5b03b467144d981da335226bc2e726c9120631c932888e70c4431081b30c3a06d434182e127450fd607380e919a50fce1608411062218840d9861d036a4d04083830f0a810e56007942a8623338c0738cce8583101c206865b04e10abe31086170362101c3118401028245b41ca428f8c42185c0d884070c46187420086890b4605048b6839a84933f948a54211840e44e49978624840f14d429d862483fb175c87741f9859208820e2c0052171069e2e68544831f080417c81ca830f17c42af418382ae07ac1f3840e82fb072c93d81cc82b707ac003822282af07a416181ea82ab003c14a82d103cd05462c3947081ff08140e540fd884e11a206ac2cf01c9034e1fe86410db219fc36d40a98af6173c31240a787fa0fec84c40a587861c22049c4230a8501ee7c08f8d0b263ac2032c4730b66205c4078596804f06bc0d580650152009c00280d300f6024c01880031126029405391ef112e4c9c44d842b1a9d024e06983e501520d5401380d5035e01940d5824900f63f5419c86ad000a0204306860b0c0a0fac2ff8003006e4e0405280a7008a012404980f3111e225c0d082810c2218542f7889d11423fec430886510021ff426b8473112a413425f8899082214b206ac065004e034c0e780050006024e040860d07ea0fac2ff81ab035e029405380450126223c697889b112e2284332828b0f4e1e943f1886509b23fec2a78ce081a7009c0028065035606bc0d4888901a6025400140d3835601940d480a9035e222401589d9004e278c00282490c1a182c1fa83f30bfe004c4ee80ff0ff6) (ReplayFast.packedGroup 6 0x4f40d483a10106144459288171ff205cc06087cd069a20f456c49d98a1a205c7fc817300a6015c4ccc0e1118126564b4894f01ee2cd24b4c0fb01ea25624b2c96512d229542d88a5892d316cc2dc8a6092cb16f42e085b7189d255e08a8343024925360af8163009a168a4a1c5db26b924ee1b1858d200124de0149002926b173428d83f4836b147c0da492f859a196c13a92ab04e524b62c683630dad24ae35b8716924324844958949023e2502495c115022e2bf2490ca7512420464538414f8bc6053a494c42b0232155a492d0d701f216ec3498a7710a90dae1a4836a9247144c824491b822e0492489c67f0db1241e2da86fa92033814a1d8eee91df0edc1ef83f291cf07340e582e526b216a2472c4f723de140a468c00f03ce48940e581c9119f0f8c02c48c980961e92462d25b2672101c3a948c38b420e4c3784853a53e0fcc1c48852886710cc28a846c917f00042418407090922ee28c80d49173156c21d48b381ee42f2458c3a707620eb459648af963216e458948ab840e1092270c4e107e922a625c8426914f42040e048a59a8640d2451ced31dc614a471c48a1a7b63cba1b6c0eb02e10ba61b682e905e23d921b6ce6505d639121b5c0f9024d0d9e1b3836b06da3ab244fc23f1b912276330871891370fe43b28170912f176c2b393b5103117762ee850700c922462b68816911f038c44780a1014629e2447ca83013e2ca2446c1452179222e2028409062922261ad812e910b1f6c3bf87d51f9a00048614883a54e4cd42f683f491030e3c90b8473266121ee0b083bb072d21de1bf93ac8317175c1e4818a85db21dc6c88d9505da360a43bc8771b3e0bc46c2487785d60ba46c448758a2621ce22f842280cf0024845821900ce21c622e8009006d21be20183592689016602c93e2831301640c4429180b20a42436c059255d081e02c820681530164054485780b2513a108c0590421214e02c92ec901f0164a24480180b241720bec05902f91fee02c9352830701640c147e580b243e23f1c05926e91f3e02c94128f8301649fd47af80b24bc23d2c05925f91e1e02c93f888f7016423d478380b24f0a105c05904151d3602c8ba88e8f0164968473580b24c9237ec05926751b8e02c8a688c9b0164887462580b24bfa311c05924ad188602c93008c3b0164893456380b2158a14ec0590539185e02c92988bff016494445cb80b24b522d6c05925cd16a602c927a8b4b016496b456180b248c22a5c05921c514b602c922a89b3016496944cb80b22782240c059182d11ce02c91c4881f0164807440d80b24392205c05910a5101e02c9044880301643e743f580b218921f9c059081d0cb602c839122ba3fdc000832c8723114424e8422865b51242434311894a000492d904308450b062528426855f012461341b78e3a0f5c3e341b580e64cfa0d9cc6d18de1b8461541b18392196c211414184c60b440e4410f80924632044c0e121fe4c2202cc1b3036e01640a08089219e00fc03b832d058102262ff8ce301ce050404480450096000464c810f091201640db81b3036a0c443d28d2b196a0414083823f05ce107401a8c7f023b070408dd3b32265022664c810f0912050402c8ce3036206cc0da80e702c2057c2ff838f20ea0c441c887a51ae20414252808905ce0c0c6b493650de635b2087cc990236188430b81b7036206cc2ae810f023a0abc55f89eb00ae22d208ec1b7036206cc0da8560821f06dc0da810f023a21fc0d981b5122e015c4da410f821e338a08dc42902350abe0898ce2823b0474671411b9aa20fcc0a082af009a01640d981b7219e338c0da9047190632d42008c7f07ea02fc09085a50282338c0db81b10366101c20681b520ea046c6958ccf0f4a0414804823f05ba09bc46181151149100602c81b3036e433c64c43f5990632d405f83f51a6a06cc0da81b710d601648678d2b0b5a21c4121805b1ad2129443c43f582820b542d243f382820cb66718ad30b950abe0a084d9055e05040228003001a3542157c74d1aa201640db81b5208e0b040a08ce3036e06c40d981b5207e34ac65a8c9918fe02fc2ff87a5047e21c408788a4851f000401a411189962132044c23f048e34b202cc059036206cc0a0804d0bfe41d4239811a80b318743118059097e35043e081b3008206dc1f9903f051d01666a0808900b24f2c0a04059836e06cc29680590222322c03f84010581044602c84d9058206dc0d9885680b30abc26c83110a5a338c67b848d01de33b480483f5047a044402c42af99c60b04157832d0223043c088432d85820c44044848d092a358437e91b8855f01641964111836606d448881b7036a255402a887880b306dc0d881b300b2279402a88ae80b306dc0d881b300b6016444440898a5a04443f28111090202242ff82af15a6322c200c0410f810abe0db81b3055e323a088c111028314b467c41118bfe02242d48ad31a4e120424681110b2202242d485ff15a6014c2a5411195a6338c20581b3080e103420081b50282039c0889115200d16a604485ff0b522b4c695460b80924be22d4c0890c2e18742968ceb0b4e29122b0c92d10da015c48044818bfe02246928ad30ac10cb60db81b103662a044ed8057114902266a082250ff617fc437832d058216a40448481196641c43108623001a00146a6846b0c16)) (q (ReplayFast.packedGroup 6 0x2cfc59983d30b2d031e3ae880d0ed22cb4503863f0bb215ac53d85ef018b2ce459f86e50b2900561e183c7005a230409b83c9140e0ef459683a1080a0fec30985650b1215f42c5860116762cdc4a7834f018a0054855805300ae2cc432b867d08c6131a062c0c502e21d843aa8821034a29ea062c139034500561e183c70b16253c2c48b3b069e1c842be8b370792281c30085650c2606ac1de8b2d08060e8420283fb0102005406280c7033a150c0b8419d8ec21d947fc875507f2205c41083cf0bc629ec59280af166500562c5894f002a2b64009858916760d3c2be8b370c0215940ba875d0ec21e8c3aa812302322cac322930704424adc59281cf0cc20f3c15c828a805b0f241e383c3140e06ac1de8b2d074210141fd802d129e067430985650b1215f43008b3b166e1c841a785dd00260394071805302ea1d843b287670eaa208453d809f01422c9459983cf0bc60fe430782b70a0e2b6459886450cae46ea2eec34f217a150e09c813d034229ea0cec3c3078e00b44a781370792281c1de83a1080a0fd40ce90f501ca0204009802f15b20d2c2ee80f30a8626522eecb2d140e18fc85e81710ada1d7459b87690bb918fe09e814514f617bc59c4543880a06740728137080a150c82a841d21421c0433e419d826e0fd41e183c7005a253c029863f0026009401780cd15b20d2c83983c707860e841e48a07106e2cd41de8b2d07f6068c0b9875d0f5a1da4406876b033a29ea3b5c5d9078e0ef41e18b2d07a2064c0ca8117166e17c43f08b328c7f04dc1fa85d907860f1c016894f0792281c1de8b2d08060e8420283fb01c600f47e8800b0132003403e904114f64164595813d07a226545c145dd8bb22cb42f985eb14f6052c2b5c3d1032900b6201802d200504de1e483c70786281c1de8b2d08060e8420286190ba6173c2e48b31167205142b587610ec61d5439585dd0c7e00b408681368c7f281c59a894f0c7e0394071803d00f918fe009802f105a2b622eeca071662177403f88c100ae143c31f81091b6d18fe80180130062032c15f8ad88bbb03cc4ca813714fa004c0168ad91182015c28782bf019515ae0b9817100ae03cc4ca88c1005a04da1a6c579078e0f0c2b580c116660ef459683d10792281c09e81ab07421dac3b88ff910ce05cc0b889df0bba2cbc30083f50ba6173c5988b3500ae0d3446046018b06162c4ca45dd874215e41e383bd07862cb41e48a07027a1dac7fc817300a61cbc2b580c116661c840d584050aea183c288850d11822cc407085d30cae19e427884c28af30f1c1e1856b01822ccc1de8b2d07a20f24503813d080a16bc30085bd0b8216dc59a8b31167217b440783f5166e161c2c1894f165e045c1a781930eda1d5448d8013002e230407280e300d2423a2b5c3c707860f24503856b0b821474598456b8a0a0f1c1de83c3165a0f24503813d0e4206ac20183a10bba1dac3b48ff90f9605c42b5857901e61f7459b45dd8a0a186c59683d1027a1c840d581950bba3fe440b85750ad62cbc59b840d0a462ccc04288c08bbb2cb41e8813d03260e849174571965a04f439081ab07422cd42b888170c1e3fe4397817101e6020c4ca40c1878e0ef41e18b2d07a20f24503813d0e4206ac1d0840501822cdc31f85dd0eba3fe43d68769101a065404080851182038c00987e1166a15c44198817129e14240168b2e8fc30f1c1de83c3165a0f441e48a07027a203c59c8b3f0b2f1b9438c84cf0b2d18fe1e183c701822cdc1e48a070b7a18fc2bd8b348bbb0f0c1e380c1166e0ef459683c9140e04f420183a102e203cc2ee90d5132917761e183c701822cdc3908403101e2ce459f85dd0af21f7686a894e8bbb0f1c1de83c3165a1b941e883c9140e04f40d583a1080a26642ee8719166205b633086570cf103061e383bd07862cb41e883c9140e04f439081ab08060e84202856b02da1dac3b4872f1ff203040b992550f96014c597850b0a0e230459880e5107a195c2e990c4818310141d0840307860f1c1e48a07077a2cb409e83d102da1db4404856b0b7a2cd431f85870b06253c5978117085603042ab463f878e0f0c1e48a070b6e2ce42d788e107e905b62b58721035606540c98081010a045c460894f01c2038c0158053002600b456c8b2f0c7e1424215844f0fba1f847fc881b02da16f407991b7166926660d5886110ce3fe43b8872d02e60654285805301022662470c3c7077a0f0c59683d10792281c09e83a1080a17ac59b8b3f0ad61abc4708ffd10c2219c7fc8771032a064c0408085023e045c4608b2b129e038487d805301e605b2470c3c7077a0f0c59683c9140e04f439081ab0742101433086790cf6195c31d8b310b82141c3e58817244e1da47fc894f11c2020a4efc5d90bda17c459f8b39166e1b94357871693bb1a8c36b41a3827a051453d8b390bde068a1a6c3a10ed63fe40b980530e5e1da41e383c301f6149c4ca80f3080610141a6813293b70f1c1e184050a0a1434598883d8ba6195c8dd9197098d0d3630f858d0b1616040728b3b165e2cdc015872115b249541a68b3322324b8415b8b2481072cb41e8813d08060e842028193032a0204099812f154e435430f85650b162cec59b8b2f023e2cac04188c10056038456c8053069a18fc0b987610e521b1c060c6af167d020e3908b2d07a2) (ReplayFast.packedGroup 6 0x46ec032863b0dba483c0a140658cae1a7499b402d8026223a00ac3c707862cfc1e383c300ca2cec01683bd165a10141e980c107ea030c59886570cfa19e431d8661002a02a42c38b37129e17943578ffb22a6050a00ac405078e0f0c0618b310cae19e4330867d0c7600b406083f501060ef459683d3002a2cbc0328b3b0aea100c1fd80c5166e17943578ffb10c61ca436386c5068a1a3459587050d120cd2062c3c707862cd432b83bd165a0f4c1e48a0708060e841fd8581129e265406486b11656031453d813d0bd20d3441981950026005c04090fd1181031694280c50672002ca2e40c987a6050c41c883b0f5a3fe47fe90b102ea2ccc59c80531245030e01680c107ea020c1e383c300ca2cec00a8b2f0792281c1d08489018617a42f385e514f62ccc59b80a90b022cd44a789950212104c0628b2b0d62107c72640c5a50a34bc05081391182005c41940c3878e0f0c00a8b2f0a1a00b406083f5077a2cb41e98065167615d406283c9140e06ac1d0860f0f961d9c3d680c30cc23fec35786b1166e2cac05485810ae2265453d8171027234ba061c13707920f1c1e18a07035600b40628015165e019459d85750a1a1f2c3d6848901820fd41de8b2d07a6101433d863b01923fec35780c281930f1c1e186dd0792281c0d580c5002a2cbc2ba850d10321f7c244870f244e03244a78b370b0e2cd4209842f089904de1e483c70786281c0d5802d018a00545978065167615d428687cb0f5a122406083f5077a2cb41e984050e2e1c643578661166e19e405485810dfe2cd44ca8109083e031e2098e4e81830f1c1de83c3165a0f4c00a8b2f00ca2cec2ba80c50792281c0d584050ba61c0c2e48b310cf22ce428686610dca02162ef914881070f1c1e18015165e019459d8575005a0f2450381ab077a2cb4356808507ea174c2e785c90105021604280c70cfe0302063c0850c76186435683c7077a0f0c59683d3002a2cbc0328b3b0aea00b406283c9140e06ac20286790c961bfc32b8b310a1a031c0648b370bca1f2c40d92270f5a1fcc4a787170b0e1b9459a8b390826168c238849681930f1c1e18015165e2cc4286802d0792281c0548581166a107c4a789950212104c91387111c9d031e1e383c3002a2cbc598850d077a2cb41e9802d018a0f2450381ab20c61794061cb370152160459a841f132a04242098e4a8183186433586850e09021630c86ad078e0ef41e18b2d07a600545978065167615d401680c50792281c0d5840507f619ec33e86610dfe195c598850d20c617a42f385df14f62ccc59c85a309e20692032c0c5078e0f0c00a8b2f0792281c0d58403080a019433e87010cae2cfc36d8ac90daa2cc42b285850afe253c4ca86bb0a1a2cdc59585e5068604648594065878e0f0c0168b3f0c862b640628015165e0f2450381ab077a2cb434c80650d5a1b3c35c83f5166e174c2e785c90ad2020e5988b35167214344214065878e0ef41e18b2d07a60f2450381ab08060e848a786d7125a2cdc2b28585129e26542f28b3500360d2c56a8837024e230402987551566276c40c402d878e0f0c00a8b2f0792281c1de8b2d074210140168b310106030c03240838c2618441e383c3080615bc2ba8577166a2cec4a786a30db64004850854080cb143431f85d90356276430780810e5e15ac53d85ef0bea2ce459f8b330dca0192016c3c3078e0ef459683c9140e18fc2ec8015165e06ac1d08405005a23040418a7b07a2021443480c1018a183c2848b330bda195c59f8b390cf21b9444e40c587860f1c061c71d167d030630985d9078e0ef41e18b2d080615bc2ba8569166a2cec59b89dd0bd61ab459c8b3f0dca1c5a042c3a1080a1d9c39781730ad6014c04080e0810718fc0d585ef0bea17cc59c8b3f16662cdc372871d07a649543df876706da0dda016c3c3078e0ef459683c9140e18fc2ec8015165e06ac2018511005a020c4a78577010a29ec2f785f50be62ce459f8b33166e1b9438e83d30856206439687df10ce113c3148716810b17641e880c1010a2ccc2f88b3f166e1c7408b920a818306543b787690e561f2c1fb80c881070e841e483c70786281c1de8b2d0c7e005459780c102e203cc201802d0a2217640d58405018a29ec04180c30ede0d343958b3b01920afc32b935515b1031630985d90bde17cc87d8b39167e2cdc59586e50e3a0f4c2b490691255030e28885d9035602140418b330ed217c459f8b370e3a15a43e540c18a222cb4503863f0bb206ac3ae8767018e1eb4406819d14f6021459985f1167e2cdc38e85690c1d00b63098013002e40044a7401587860f1c59f83a107860f1c1de8b2d0792281c0d58137005a230400a83f50c7e03140b8817300ae2cc406185d90e3a05b42f785ed0c2e29ec5998b3726360304285876916761f2c2b3856d166a253c3518641159105b61d083c3078e0ef459683c9140e04dc01688c1002a0fd431f80c502e6015c59885d916721b942ca83c7077a0f0c59683d3080a1ffc433816d0e31030e1fa85d90186068c53d85ef16722cfc1e986e50b2a204c3df80eb06ed068e1fa85d907a20214599840d0bda2cdc59f8b390e3a1b942ca8813101a1ffc39787cb10ce064c2a68716818b2cb450383f50c7e17643ae87ad101a031c0ce8a7b010a2ccc2f680c4833b17642f785f51672))) (q (q (ReplayFast.packedGroup 6 0x2e9c2ef85b30a1a06b41e983a50f99021638e8afd162622bc4a48b1f07ae14340d6808491630eac15d81bb11622f8c603898d07a6177c0d6834c91631c741eb88b11862307c4ce85df0b6614340d687cc91630b5c76648198e3a20645f58bb1187e26a460a8b0b035a03e415d81bb05e5206638e85e510322e5c5d28ae912ea0f5c1d282bb035a40ba40cc8191602277457b481987560aec0dd881917da26ac446c1ad10bd20662f28ee51a0e1adc5ee83d3069907f64f181fd12ca24ac4ec8995116206ac40c895b15c22dbc5a8801b1119206638e85e513be14344f0881912b22b7c3aa801b024d278e5a58b3f16c62d545ae8b6d05ae104c7a441fd83fa27665a08b2f16b227745a641fd8e3a07f44ad8b6715c22d845b78b37035a006c2dc850d0bbe42d41b541fd8e3a17944ef850d03fa03cc4ec89e18a1a1c7420985b913b625445a481ad2069276e2f2871d07ae1adc6a3906283fb07f402989da93bf2d0c5a78b3113bb1adc16b8f5e93b7179438e850d133227665a2895916d20f5c35b81ad0b66418a4ccc50d199a20542dc93b8925728245068a0b0212284c4b28a11141e0f5c2868ccd0e3a179435b90629247185430f855c91df12741fa46fd8c920b4410e410f821e012437e84df24b5055e0ab81eb262a23ba48dc17702092396a128001086a24d424148e187fa100c17d8396919f156490948c1887210dc43ac8750ed1061e21c8187086d02be2fa80af1c51227628e886c91231274103488f8a86120a270c4f309c1028e28c80a28ba317442a0466584fe19947f941818302402a0f0c1e90396079c0f081c8910340840f248538016504241cd0111071210e1ee83e502bd20f647783e702bd20ee152913090731f3c18583f29067080440fc32903c9206e03f865f20ca062a409c03d22f1084e10981c890230cd41fd8314901b03b473d480181d203b471947ff8c3e40ca04ac20f01291eee17d888086ef0e8c16b923d0f760dda3f0c3430232048a09fc13f02e11f7e1ef85a88fbb06b444847bf876e20023b7c50f2071154e2f1856d035a142421587cb100e154a3afc0f5075a45f43af81708edb17b428983f48ed7162436b47698be221b20cac549232e431c985857b0b9a17c443a83f4812b47940038467214200dc28f9095012a01a40ca473787f61014155472f892a090c32a472ba2a2457422a85f10c0d1ca624a92a48147028c6fe472191fe479c2f684ad0ea6290c213858320960fd238bc23f04551c4627484d88e032acc47246ff899e123423a4039839600e40a8842483c3078446746c5859e0372358c04b0d5f09643d38239046e073496182c311dd19d696c867523751a8e1af82208d3b40449f688528c774b0c1488236803f02fc39b801e8c2f129473f45799012218a21dc60301d603bc31686290c56189c71985791cee3a547408e9111924f3c73d90730d0a36e474b83710d3a0ca435f843908764cd4a12843d09923a2c31d8e7f23f6114c10390010c2d1a768398db9119239ec8ea922502ae09ec15281ed045e1e3c7f1934f1ce247ac80883f3061605e4805463f817e123c896463b891a3f5a30bd33507ea05ec083460981de39b2303c423084a144c10345cba576484c28985ca8c0703bc300c0f11cd917e60b0927d02c911a601f817720c23f7493e816081b708fc9474033807200cc9d580db08d117763168f908adf012c11c823707120dfc2b745d9880a102418945b7892a16da2e4c3710e4916de12390828b2b01342d092cc888311042ca45979f720bac77045958896368a2bcc62b0c5a3a040078e768aef03bc745457181a201e22b7c28d07e515ae8ee81068ad30a6c898454d8b02041a2a1c17728951496075850b81de38ca282c2e5080208e2227c6070c064c72226c75f02e910361de91e887ef0b441a983f2827b0e9c09e811726410eee07b85bd249e05c21b6c3b707ba42ea1a7c523004a038a0a7c509029d082e003820a869b1c741d186e5205d0d161af821c857f170c1da81728347005c1a185770249067630f857f242614020cac2c501c105b61cc839d07be08da0a1c3dd0b5104de02b80f51af5032e1ce839907be47e2064c3bb02b206348f385aa818b0ed461a40c38bce0306284872c817b06ac2e191f5102102a61688645256d024e2b78413103d020e320902c80cb118c2124015878e0f0c00a80650a4a2302032c3a107920f0c1e3801500ca02a4041851701262cca041c083017a281c59a85bd0a0a148428e8b2f166201fc2098057108a108464940a98806281c30f80f302662652041cb350ade14845974065802a0f241e383c3140e06ac1de8b2d08060e8429085250a3a2cbc4608b3100ca18242ba85690aee2cec59b894f0d462b043a791b716562b6407983cd057e0d0480c406587920f1c1e18a07002a147459885c10a2e2ccc29288c10a0a06ac1d0806501e6436c3b187670e56020c30780938bce2cfa041c3c9078e0f0c50380150a3a2cc429288c100ae148459785050e420fdc59d80cb0d461d3c00c8ad880cb005428e85210c3e186c049401587860f1c1e48a07080600542de85c10b6e2cd45988b3900ca2cec2c286a313ba195c342933680cb0f1c1de83c3165a2cfc1e983c9140e00542db8b390b7a2cd44078b370b822cc42fc85af080a15e43578a7b0bde0fd42c3894f0cae) (ReplayFast.packedGroup 6 0x2eec513897b176216e402d80f7102a3ffc0ba40fd8212198407e81d1179103f633080fd146a297c5328915147e04fe19f81bb07ae046416b88630f6a0c8a07ec66101fa05cc07a813f049505ce0d589a7139626cc4cd850d0e3a17942e083d320c504fe33080f5027e314c0db8bf4827f03d41a485c100b605d4855876100261d5411087e110424acc0d28aa481fb2d9c62689c5187e300461485c100b60d2407a82d7215639142258e408037107c1e48109038e03f400d8bc914be05cc4e2401b87920ef400d813f16262bf45008b03161603ec122401b87920e8400a8bbb15de2e7c513897b00362ec207ec3c902120ef41d080fd002a074466682e900ab28b45118a210e3a1794458805485d309345e08af313022e8c5db801b80b60d0400d8836849b16f438e85e511623fec43088631ff21d5412680f703ee05d402d8b98849b25dc4ba805b133107de07b87e083a325e45dc8a25173a2f3c5d781ad0b820f5c019c71d0bca00ca07ec10901fa074451a8a6513fe245451f81bb07ae1c740d687ad141e0aeca2941d1999a04fc4fd8a0513f216e438e85e50c1a00ca07ec10901fa074407d88a30b7a04fc12681f7067e0d244a0424d962e2c1c57f8b0d048b0b5c2098e4083ef06ac38e85e50c1a3fec43088691ff2445c122817483a307445888b1d128e2c242e0805b0e3a179407a941883a306ac15d81731396217c4c5417381ea05ca07ec1ab021207444ca80fd049604fe45182e903e207dca31935705d903f64a8896112aa25644a9871d0bca0f5c02ac5b900671434831402d864219ec33081fd0cb2195c56486a50d5a1c243e485af0c32173c2eb8d3d0db604240e3833d006601540e8802d120a09344a7402d835a03f45b98a11166e2d9c5b78b470e3a0f5c1d689950ae6177c7fd906315aa218443188690a0e232c7fc8755222e04fc41682b7005903f62b68377167e281c59581bb132a03f21bbc109049a1e140b9424d932a05ca125cb45036e2db20fad3ef0375074656c8ae315b62b844f9893d15be25a42b381b7837603f69f787e080ab07f432b86590f921c242d786190b9e175c019833d07fa071c08486110d5a015407e8af313ee2bbc5738aed249624fc38e83b100b617942b38119036d03f607e89ff120603e40b9ce391cbe0bac72140fd87561984325805b02e603ec0ba875d0ec21d8c3d687550fe6205407e89411292252c0ddc3d70e3503f62b981231242069428180fd16161f8457b417383562c6c57d8b19163a251c2ef83d7023215b438e80f5089e418a02ac1fd0cae19643e487090b5e18642e785d700660cf40e381090cc2192c15d80550e3a05cc1d581bb03a206ac02d824d0f421e6c3b287c502ea0f5c07d80f5131507460dd83ab0576198421388a3146a24544468a5e82e71ab40b98a29144e28944848a1d0bbe159c1eb81191ff615e42aa41738e3a0cf41fe86ad03560ec402d81d102e605d409c8399116207d488b80f710d22f2c2ef8ffa83eb25f40a2897283a31c7419e83fd0ec61d943cf83f9049622c4112840c80ab042402a8bd9179e2f5451689811746159c2ed83b100b603dc08c8cd1036f113c4224055857606ec02a8a65123e03e471c40558756016c12687a10eca05d407d80f5139500ce0e3810900662c5c52e8bc116c6314c0dd860480670cf40e381090cc207d40db8c7b090a11fc30584e9000249ac664842700664e541dd837707de1a6402a86eb16f22e645dc81d128c51bae0dd82ed1b8207cc6de469991e2235c0dd88a287770aec15e88bc83eb04245988a0d15ba25a45b08b4303560eb442f8e3903ea39620dbc10907760fbc0db8a2314ae244451983ab111906de0d583b10d322eec5cc8bb912ee06dc2b380f70da71d543f04699876206ac38e81bb0d322fdc6268c5507ae03eca35889a8d3306ac42f8bf50c0b03ec71c43ef96262bac57c89fb075606ac42f43bb82120fbc15d8b1315d62be458a8b1113f6251408c80fb0ace0eec72b85931cc50dde511889514ae28cc1d581af10bd0c86202840911d507f633e84050e0d062e16b8320810b021434c86d4810b1024201833d06c60d741b083570cfa19ec32586570cb219840e38699289a1b4c30c85650afe161438486ed083e1b7434486eb03fa0214302818b175a2bcc5db8bc117b22e8c5e78bd5074a0f3415d850d0b66104c2ed8d430f99062e1bb818b17e22fec6078c0513260bcc6054377962e2c8c58e8b0d1642252c179c50d082603e4452418b857606ec40c818b185e306c61284131da5062e16b83cd19fe3b2c768837705e614a409c80f301ea062c5324819935e26ec4d189cb05ae104c7654605835a264c4c0894b134606ec16b8cfc810b20640428605115e24ac35b8d0f1aed24ae0d6946d128122be1d585e50e3a22bc15d885f12562f945ef8be11306143420980f9206924ae38e83d3246e514a457c71d0c1a1c644338869222e0ad4457892b0b6616e458d492b962a16c458848af8e3a1cb4061850d161e49ac572460d87a60f5c57a46058bca1c74458871910ce18144578af115d616cc286872c8c0b06b4302860d12e225dc4bc841313b522be15d85e511621c64434871d222e0e944b9801b115d22c61e983d7172922be2f2871d0e32218c4348755222e04941d281191729021638e8085057622c45e88bbb12f6)) (q (ReplayFast.packedGroup 6 0x4920b5c3c507e60f2c330864b02d6313c6298c51177216d42ef86df1ff60ebc42e86f882d70f141f983cb00261984325824502d60eec283850d0f3a008c8578c3c82d705ac6348c6718d6271438f85df035a418a0b5c2a918de31c44e58c05179e176c38f81ad067e04640b542a98bca0fbc7fd81ad07e221844e389c910a21b7c37c42458b6616fc636413f835206b4498402d85a219f433d865b0c32184c06383c90026107c330864b12ca0424016813f0b520f841e58363048a093652a8a5f14ca00cc52542458646113c2f283ef1ff6218c3aa814b0a1a28cc488895713c9052e48781fd144104fe084814b199a0c8c227813f048a288c2868a20829708a448a8a5514be299452581ad006500b608482d10cfa19ec32d86190c26031c1e4841f02960f2c39a86210b52087c95980e1005a08a611483cd07a63012114cc2f07ae2f82016c3cb0b52188410f8007051e05940f5827b07e6097411e81ed114600b41b3822882970b4433e865b0c32184c063867b0792052c01181a321fe4acc1268621055242bc33442b992ee25d4019898083ef0eb424b41a3a6221cd4946821e8297042432d896505a20f24009841f0c2619840fb81a3006a04e40d589650026001c002824d033e4b241ce814b14da505c15c85e5069203d49f88ffa83ef196c16883c90026184c330864b03ee04e401a8009000e00141269463033e4b241ce814b01f618e472843c98442088c90992b30c420a9433481eb0ffe000424241f78ace07dc1d680fb0af205c42f2903c83ef07dc1de83c912ed07de0d5856d07de2f645ed88db0bb61c7c1da876e818f0b4433e865b083e19ec330864b0b4e168c09c84710c160134241926b018e0934110826b04d2188400990ff0796042c8778377034633341b5856707aa15cc2bc81f7089915e620683ad01f6125c4eb45738e3a17941f78a030a1a15b420688ec87ab0f541de456d8a1a11322b3c56717a62e7c4bd83b5068622ca2b3c40d075a03ec4e78497869242f21b5c32306d6113e5138a5714ce245c0e88a4c86d717941f78ffb10c221441b583bd21ae288a1b5c50d0a1e224a191ca5d123e29445168a6f03a3104c49241a386ee068c0e88a5514be29941dd83ee83a30ddc0e88c69179227141da832283a3068c0e883ad05720c8e1a480f521790ae64e5887d134e14441f741a3835e06ac44c40c78c96073c0f580070216088c071826b04d2188487783cb018e06bc0d58ccd1131031e1bb81390346057415c80c706460dac6344323826e0c8c09f8a6686470eb407d81711c861d8c3f9818b18320b5c5f7418b8a1a0c8a09bca2b176a07dc5e940c7826e062c063844d0a1a07dc1f78a2c889b2edc46a850f07dd07de209850d092e0fbc3fb898117461d6c0fb40c797aa2e9c513897b17621b8407b80c683170dac5e44137889a062c4e28a5f11ea04dc61f418ba1ae213c3d9840d146e290419f818a881b1a4c206444d86d61a4c09f840d81f620c21b5c3bb07de0dac62143ef8bca0bb215cc377077a0fbc60e8c53189a23c45fa8bb9170a0ea415c43ef87aa288c09f8a5687ab0ed41e489bb136a261c4b3887912ee0ae615c885e87930ed407b883102e21a4c3b08bbb0da62e621decbbf1372315c52d8bf902321d7a1bbc377077a16ec2de8a5a877b0ddc52a85c318a10dde2dc85bf0b82298a0d1c1a30e3a0d047fd886110c6219c42887b50ee21cb41bb83bd0792143428788dd07aa22b21e4c3c91586435c54c43c987aa30840c943bd87762af41ea8bf48777143428788e886ef0ddc0c993430762435c1d789b310fa1dbc48a43b1937214344d643779272249c86b893086c706a40d68ccd12610d062f285e912662a7455f88b513d604dc55b41a386820d8c1b5850d03450dae53289cb11f22f3c09bc017026d0d8e4d78c4714a22edc37b875e83470c8c3fb81a30eb6304463a8a6f03ee275a1a0c9bb18b22fec5e08ac514ba047c3af43238826125a0d1c7f70fea1d6c42c90d713024d0c5d181a311b50c8616686590cf90bb638e906285d313b496c424d85a2087a125c71d0bce183a0fec57306d5024e28685b9012506de38e83d90f8d03f638e902e810b16341b186d880b70d840e6821e80ab3a2c0778f54805b228479e401b810a1a1404286ad0d4a19fc34386b90d762b240fe864b0cae1964190867b0cc200b41fd83a108060ef41e487030db6184c2b285850b12042420f801b01fa015402d81b701f603e448b41b79c8606dc16b8c1502ea307a0dbcbf702ea2faa02dcccd027e03ec0db805b02eb104c724405b8b7a05d45ae89af17e2016c22687e082eb16f42f2824b16822f7402d83d3207a05d2125c5bd037621844318ff90eaa05d40fb805b12a506de07d824d049626940db8be6849b26ec5fd8c2506921f8408c83cd05ae4d7c3a8424b8b7a03ec38e85e504962d0c4c38bdf06920f4c3a58ffb20c604f446f88610a122a8c7fc8bf3014205d40298cc884971c742de80fb0376217c430886310ce3fe43aa80c302e207dc4d8813912aa265c93585a7056a42c45c3413f827e092c52e8911146603e40db413f94a228c451e813f121d092e2dc850d0826091448f8a3b148e03e416b8e40848b1c742f2906307a60f5c5174055999a0f241de83a1002a091402a824d178226045d18bb700b607dc3ab8814848b) (q (ReplayFast.packedGroup 6 0x1eb43aa902301ee31ac52f8c3f0dc203d47348e4f0896049a07bc0f714ca0f4c37085e50e3103de1d1834901ea20c417a83731cc5031e1bb8a3f185e30746148c2d18260eb438e85e50df6143442887dc8067198432d8033122a05cc4e240338cb60ddc20f864b035a031c07a8e4d1cd6399c72380f7006631c46178373106100ce07a81ad00661b841b98c41089607da019cc1d185200cc60940f784520da41998c2f07b22e02063ca65049a0f4c51f40938d361a04341836102861f7c09b92c9073a04e40dc85a907960f8433f86d90c32498c3468661018e04fc07b806b06ee093404989cb134e271401989b281ef2f345dc8a9b175e2f3c2df85e90a1a0bb2063c36102861f7c34686ad0db2498c30c858500d61a041bb8683026e06e4964839d0272031c07b809317922f3c35b8b9c81ef272c4e286b71315031e51a8a5f0d6e2992049c349075a03d40ad406f805a1a34168867d0cb619ec330864b06c2006c293841f0d0219fc34180850db2498c30c861300de01ac0848377012616a43ef83e1028619a409b81b925920e7409c882f018e06ac0b085a30c1613a40b583d501ee05bc1d680fb0692056e812817081ef4d0c0ad80f71c6218ac71a415b92f6260435b8970826f056c10f406b878a0ae403582a88127149c168810906ee04dc04981750316265c4dc840d027205142d389b68317024c293810906ee05d407d83ad0692052c0c58c23033e04e40a285a718b5067e61d90bd077a112c22181f51ca505d60b7814b01f60eb40ba8c190a5e398c721880506e61d9c0b8418b81f639220b7c0fb02de05d44d6416f81f606ac38f840d018a20fc09c88550b4e200c2988413092226a444b89aa8127149c1bb809312ee25fc4ba80c508262154401852a8127149c1bb80f7012605bc5ed409381ee06ac29383770e3a062c5df8bb517a61794049418b81ee05be06293b510a904de293837705a2113c191871d0bca04dc5118a2b1442242450f850d0752502c3ee41378e3a04dc0d680f90296296c0498a4e829703e41a490d7075e091442a80132046088c0dc82f6826f1c7429383771222243c48e890d0a1a104c86b86e11a9247d2063c44f018e1adc19140c7946628c44858a3903a22872037c361005a006c168867d0a4e19fc36c86130c32498c04286810cb6107c33d806f079618841f985a9043e088c1e28007018e4acc0f5816b24d60a3c09285a302ca067c09b40c78a4e0b441e583f3078a042433e8621043e484c2d4865b0c960ccc0b780c701f603dc4b183d91301031e19183d307b22852037c361005a0b4433e867f0db2184c30c9263010a1a0c340865b0cf6031c03785a703ea052c1e2818d2622097c63d826f062d052e00d82d10cfa00b4293867f0d060d8493180c70d021b643098619010a01bc2d381430cb6107c33d86610c96062c0a583f307ca04de09b81a284df088c919826e8297149c084864b04d2088c0a58e608667215c13489ec862f1ffc334885704ba0c5a0fad213066d062e2938109079a1984238860b08fe121463d91df09d20a3c0b7819f031501be0a182d10cfa149c33d806f0b4601341a0862103ea0cca1a0c5a3009a050c29383fb07ca253415482b9821643ba154d311212d07d684a8222831707d419183411ff6218442887f1031603e486b891c8317288c0c58a2083eb06ac0fa414b8a4e0ddc0098027029607d607d80f7057225ea0a5c52706ee0c8c22785e507de3fec43187550296143451180f9122101be03783e50c420fcc1e289ed0cd220bc0b2406f82c6042c1e290ef262201bc10f822303be00d2063c361005a006c33f86d924c6021434080c68347149c0848e61034603e448c891114e6243a0d1ca23145229cc51041378a4e05a408481631cc203ec07b897712fa29cc4ba412588fe120c02685a6818f184c30c82d10cfa196c293841f0cf6198432580c70b4e168c09c84710c160134241926b09d20494084816b02de0ddc0d181ab07aa04dc07b81f482df39543158e66826f06ac2dc850f00ae12643fb8767057e05bc07d813683eb06ac2dc88870ae621fa0d1c36b035e06b4435416b85a219ec33e90fd0046068c0704125878a05640a983e907e5031e330864b0792004c1e68125018e05ac1b182a903e905ae0b583b10bbe435c42e8ffa82d707d4122816b176d07d64d7816b88263dea063c3cd024a031c0b589d517b20744624416b8762435c42788550f5a1d547fd81fd0775031e1e6836318ed00b6168867d0cb619ec330864b06c2006c56486d50db61d3c35686870c32184c2bf841f0d0a1aec06383c9002600b41e283f3079605ac0fa83cd8b6216ec2dc8c5a83eb04940fa83630762435c42788550f5a1d5438a8ffb03fa1b7c1ddc5e513990ec61d8897b12ea27a415c43b1835a0d9c2fe850d1ff62ec45cb886302322b421b3c71d07de418c2ef8bd086c70bcc7fd88630eaa0d8c0d681fd05da14345da4363939e0ec44d689e907dd0bce2ef85e518e507d60fa8c7713ae0aa65ed8c4b18ea06b417941f58e3e07d44c08bd917aa2edc5d181ad0a1a04644a141f5a1ae1a4c42a875503fa26bc2098f78824b04945e089bb048a3172092c125177e315c4dc8bf903ea07f2092c125177a26dc122c1fd274e435a092c5df0dbe3fec430886310a21d5437c90d707da2eec4bb8b990232) (ReplayFast.packedGroup 6 0x2dc41d581ad04f60ad433483f90eb207f4009801711f6028487e40718c96198402b85650afe16142c6858900d206b438e86ad05a20314038827b0186031c5b38bc901260ad41a491190f5a3fec38a85e90dc22b1c9328c2881870b4402b857f0b0a03140d686ad0aca198432583610b76030459b83b3056a030c2fe85e906ce2a7407e86f910ba1c5207ec6e124ca2e9a061c0570afe06b438e86ad0cc23fec43491170686030a038c1ad0e3a198432582d106c201c42dd80c117622dec9358bc30bce0326284906280e306b438e866105a2031c5b38bc9187e2e241a4926b18be179c2848ffd05da21a42df85c3222e313452f82bd11ea016c03882a719910316325836107ae030c06086bb1801030e35d8b9e81831a4c0a540698e3a27144bd89a9139e435c2dd884f10b21eb403483eb07b2030c4b5926b137d01a63568ffb0e2a17a42ef86e112662734932899c804f0b4433e867b00ae16242c685850afe1594309802d0cc2192c1b0801b0d1a1b34340805b0cbe1a0c0348027018203244bd89a9139e435c2dd884f10b21eb407e926b010a25ac06289cc81fb1c7433489bf054e077406181a9035e24cc43f91e123a50326168864b0d1a030432f85650c26186433080fd16e22f4c62283ab01f2044c3348c6303b60a9460483f3023216c42de8c7314ce169c064815302f230cc56782d7022a38ba08cc3d70a12179c1a481ad0e3a030c12590630f621d6c17a831f0245044e1a480f9075606b438e856524d602145c88c7305e60f6415a85b1222e0fe43e688050eb214c422481fc81fb06b438e856505a216ec0a58b3717620ecc089884f10b21eb40618bc324d602145bd8bd1018b0f642ef86df0e31030663a8bd502962742013c01b06c200b4168867d0cf6015c2bf85850b1a1624366805b00d2184c3409213039e1a0c34685650c321984325802724d6076c15282a707e60e8406280fb023204dc0608c4b18ee2f6c63285a301f2178c238813d0fc103060d6871f0b76044c0a580fd10b22f1c2f180c0826f2e8c0a58c1082330fcc1d085e50212046409b8ba101ea2ffc60680f90692168c0918471027b1d443fc8082826f1c740d685bb0226052c42c80c3173504665f7814b172d042635b83d70686046407b87b7064903ee07d8109130a26b407b885d022504262f28109109e044c4c889d301ee168c43284710ffa020c4e041138b761bea084c5e50f5a1fe407b8989131e10ac28485a308e2135207dc9d513ae03f44e185a30b761bec2f1842b0a1211c442787f909a903de35b81ba818b0fcc1d085b1017a031438e80f7135a26444e086b708563e2a07bc0f501ee2ed42a98bc481eb045c08c81a5155103166088bdb13ae046407b40bd8bb616c438f8907109e215442c88510f5a200c29580fb01fa042439687dd1a9e10ac4e140278cbe073c2b286130cc2192c334806b010a02f42d885db018a03d438f8907109e215442c87ad100614ac07d80fd02121cb401384411acd042621f84471f0503f65db814b135d03ee2ed86df0d6a1c4a07ac5b101ea2ed45ed897f0e3a06b407e905f021248ec07d40fd96fe2cf411a80fd175503d606285b101ea0cd41ee83e5046a044c0d680f9069203dc297811710062b5c54882b5036d044e4eb896f134203f611386e51e8103ee44b8e59088a394207bc0f9069214bc24d812281eb16c44af8b7716b606b407c83490e3a225c2978511100a23343ad882115120f9405081a4818b0e841f983dd018a03d41d583a316a503d60628b3d074a2eaa062c3b3075e0ea459640bd817a03141d983af167103165ba83ab17ad02f62b280bd24722e4c4e98c7716ea2f5c1ec82b5035a0d2438e83f90eb2044c09140bd8aca192c38f85bb0df6213c42887ad0f4602f45d9897d16fa2f6459c81ad07b20ad42f288170516144404088d90ffe12b407040bd829625b44ea895d07b20ad42f2871905121b84112899f073a417c09c840d123101a6168867b0cfa1a0432f868d0cc2192c03481db0cd2021404980c7017a2da44e38c6d179631bc5c581ad0e3e0d242f283d9056a445c07e885b0366031482f8a60818f031c5b583ab1799031e1d983af166902f606381ad0179031e4e580c7139102f6168867d0d061a3432580f516da31c45e78b8f0e3e241c1a482b510b602f488b40f58bb60b44341867b0cc2031c5b58bcd171a0d241ec82b5069a30b41ee8334818f176c168867d0d061a3433d86610c961b7c483884f0f5a1c6405ec3cb0669024e6348b67179231ac4e28b8918ce0ecc0d6834907b20ad42ef86df01f90216309861923e101a6168867b0cfa197c959806b03ba0734111803501c201a484a40838856142426a406f822e0464552406b839a04da02bc36100ad00b61b08033005a159402bc9131a7900ce1b080830cfe2b32016c2d10cfa196c325867b06c2006c016868d00de1a6c340867f0d061b649318619010a01ac049810906ee00cc5e68bb912f22ebc5e48a250e3e0ed437d81ad0a1a216439685e5179d00ce168867d0cb619ec325803300ae272c4e489a7122a27144d9899b0e3a1b842f2850d0179015e168867d0cb60ddc20f867b0cc2192c06383a301ee31446208c7114c631a4286871d07a61adc2f280f5108a300c09e805300ae0ccc56588f70cd2028407040f787460d2437d884f10aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dea227c0ef0d0e3d22226c5c708fa4cc41c7815f193e05dc224c51d098d111e2748483009a0fbc274847f07d6120c00094250bd60134a2f444581da3ada220c8011c6d10fe0738e94885703c47964413a2c6105a206ce5b1f663dd21fccff123810fae27493a107d50fc673f83ef81da3aba1f6c0ed1d290fae301868907ad0f6e0778e7687b339ec0778f2c85af0b5c73d43d7827e39f21eac35b24c10f4e8418241047e37721e5c455079610921e7c8bf08450f361668274879713a419643c983fe08041f943c7847e1dfc86e43bd88aa076a1ddcf61076703bc74b43b19d7a0ebe0768e96821f012425280f92672109c825810f0a890eb656083570ed610e21d5c23f091a006438b43a98916195200cc7970f1e1cfc3ec8fe300c2105c00c81bc834f10940d38422874b0dec1df8234874703b46dc438b871636e21d0c24123ed0e2e0768dba83fb003c0fe437982064b12085c10b020a4c142e843779f9e122c874436ba2b63f941154369a17e1c5a1b3c48d27a64d3a015c35f005640021b1c25b008208e21b0c07323410d361e3865d26a10d2628f80de868f15f42ae42f7892a091c08d932a855f0ffc17b42a1809e0abc30584f1190a0a849328237068706d405b43418082095c94e433f849641ca19bc03f28690cce22592b880ef01dc03c823d0d210ca60768e98864b14fc08543239d9a0c7e0778e70863b0c9c1f9431789de0fd2097c2f3025d005600a87068623129c30542f7859e4ec217ac45327790bce1af931685df189c7ab42eda6962224182900308490ba6a06864885af03b475442bd8ab210d215cc03d04760e0414e41fd8b8a4c140fe42b7801e0ad68fd845705521da421b42a99486457a147c03f02ee11a40b086150bea490c21a8ff720350a2e1ff883c851313a4472419d8b120672137c351102109360068700849700fc2a14245932a1e12114c00d20f9089e000944a84471aa40e641fd801e220a069c58901a507460059398810b02140e840178c86005a0fbc37b28ad07d61bd945882870d4c0a141db89ee48320e8c5c70ed906fe2c18934837742dc93341b7a53e1f020d9d249015217ea0d7c28d223d00be291802f280106b61f986250425024e0498422835309043be8797037a0704116822b068e0adc17582ef079e1f0a0d1c923101d067e123915a83270ab416292470561062e9ee8fe5037d05d62f8866881c315ec2a6403581c200d20b9c57b1c1905c62ac83f481c30fd42c080e082df390c2948f4881c3038406f82cf0ac505ae0778f5e82b73a5418e8e7c82a7064c3de837882a3167c1fa414f87be11ca0a5c11701de04fe0768eaa827b186430f84be826f0b3433d41238b8e17ac1fa411f8c0239f208cc0ed1d71045e71980e91cd904560768eba8227119c8cb91af0432040401d410988ca10942c3803481fb05e41be815e81f70cbc19483f281f31294829875281ef129492d918d019103d6024800d0e8d032621384230a2a081a063d3c5009e0c441c89339231a496c16087110b8a1fea062c03b06b60542061d10d0ac247e2060c38b07e502f6818848f017e1f9c39d919c816b161403240b38c2a0ba2050c005007a03349d8409381521e9a041c00f03cd01c610c8467036101be0bb903e80d7139c26d82070c0e14b4213406988aa230202dc0b3270e02d202bc73b0fa2018c20d8169266500b61239134804f0f9c941401b9d2638cc2948e7e802f006c1b082d10cfa19ec3258661005a015c30c86130aca15fc2c2858d0b12009c36a86ad002e01c42f2805b039e484c034806b24d6076c15282a70d0a0694041813f00de262c4de89a7126203dc215811f10c620242ab406f821201bc5fe8aa517d20f6c284842b07de3a1437a8e8881070fcc1d0808301821a4c05e80fa810706942f280831ff6218c40493430aa9020e1ed83d7034a2a4a034c0570b12016c1b086d5002e01c4356858d0b0a159430982d100d2073c2f2866124d6076c15282a701060f5c07b810910c625fc3da833f064a047c0d289388107300c4c88ba117fe2fbc07a834901f210ac0918557100e1d4202dc2d100b501c61b086d5002e1ab402b85890b1a16142b286130cc20b4403889d718962f6c638806924d631942f1842b01061d443fc8807029e24a42ab80811822045c1f181a515ad020e07c81fd0fc2004c9838c1080e30d8436a801700ae16242c685850afe1594325871f00e2272c4d789810b761a4c86b885900d649ac21a89c30bc610ac2848d570e5901c61b086d5002e0b44049806900ae16242c28c430d5a159430986190cc20b449358c610bc601c4637805b0d0a076c60285a3125211c440587fd010501c6284842b0bc606b438f85b500e1024e0d6871f06c21b5435680570b12159432582d10b7603045db806b24d62f1c2f1842b0a1201c63e588070aa101ae1b086d505a201a635d836100d5005e02b858d0b0a15fc32582d106c2005c6358c7517aa03044e840178d5a015c2c4858d0b0a15fc2b286130cc2192c034807118d22f4c622801707ae1aec604401796e206b438e866101422b3c00b8093172231cc179926b0b62032463140a186920eac07c81ad0e3a17a47fd886310d21d5488b81fd02460ad4009811517224c1c6044093835a1c743308017172249ac1f38c630bce142417685bd14ce054c0d040178692) (ReplayFast.packedGroup 6 0x2415a4511891a448a287c689066514262e584228a0f0c3c8649003064910e618787930a7e437a154c30f219200c4192409788ae002421c82a90ab621b2033c2192616019c4388097199113c6201900a89df507c93a4465860a4b02072c46501c9005e28b801680db1754036818c84130fcc104833889d321ec0b344df87fe10141cb44d5876e0e5a263c37104fe380225fc241047e374a254c5931d55096612c8222893f468c21144998e62023a248c4050561121e2908752862f137c18b447f8846109c8f587af0b0611b2143c661050d11863a98676850f240414392ca88b71d0c2038a44889f147c6fe43c3950e1c2c1e181cc886b0efc13a44318d0e3e2a05ac0b505ad10561ff827887d70fac6ee823f1dbd0fae121816b1b7d0f56164908687a751a41f943b18962108a1c5c61b0c3e1514228842482e3156c0b842d788aa503a072c46107e9016e02d80e5239a0ffc8e342c7894623ba122c04d0f0e120a10fc2c1094a0e44407847f08621d4a098c5eb0be211fa091c259039903d608683d5020d006e1f584e90246104400d903b090e11fc000804d091210dca12843d0afa03d429385cd037e15040ba868304f610543ea8fcd05ae0ec4916833281eb10d407a813109d2006c2438001086e010c81d866b0c8a0a22098c4e9003611fc2438001086e146c96c84e9003611fc2438001086e146c0918411284a15f4237843501ea113c026804309520fbc2ad865b039200c42b58801089903d622784e90036121c0008437284a15f423f851b087a122402680432076048c20880f5026211bc96c84a907de05d41638737055606341fe821f275604cc08682e72312420c11f838a8263048c274801b090e010c23f8001086e146c21e94250912013481d84110cd64c2c2638273231217541e982e70716043411f81311002091471b444f89d2006c2438001086e50942be847f0a3610f4244804d0086048c208844f08de47ac20b838b08b603b44428e9888b72214738444f89d2006c2438001086e10f423f8489009a010c091866b0f5e462420b87d9110a432c6ee443589d2006c81d8487009a0b5a00dc4e90036000421b94250bd615f421a855e889b3a8431b8eba886b006c026868707f30ccc1e6c0f1072b03b473e43338c123aaa15ec64528590a260e492ad079908760778db883e712541fc411f892a113a00dc123082213a43a38783090612242e3801b239e150434181f30cfe436421a82890d4210f4322859d0396047c33441f38246006c27491cf0906171c20885410e8e002480d84350cfe43620b5c2470482373200dc4e90906171c2448783024610441f581f30666113400d82bd02d6147434184c7043a10f422d87e32312105c24887d5089e208c120831b0c9d087633984e90e8e00243c180f5043905ae00d844d066613a43a380090f0603d4339816b043b10d42f5855f0afe0e541fe821d0c910c6e7a086f31e7905ae2748483024610440f985c70a3a131c3c1844d088a1d1c00d8333091210f422d844f0fc64624334824104f60c6c73d401b824613a43c181f3089a006c19982bd02d5112631b8f3e888b3a3c0778f5882d711f431b816b1d290af627484830b8e104422282bd08911116274878307d603d49bb84350cd219cc32093c70d810af6274859d0fc61f9415e401b87d6048c0f984e90906171c244878308221a0c343851d098e11142d383f524be4df42088491093e006ca3086370931127e20d87d51046193c24d86371e461bcc78f449b9d2a12660738e6089233c6c31b8fb4888b0ccc0f984e90906122409185eb0b3a10d421e8645039208f4222844f1d1d1116222844fa43a105a226c1f30246113c24884e90906171c20883eb01ea169c8888e290899124622784e90f0616743438491022a18dc24bc0ed1d4112462488e76889f07cc27484830b8e12243a387830246104422786150bd6167426384350cd24b8c21e811f84f6462408f831b882e1f4c3c0800901da3a847558d8d03de0c6c0ec444f89d21e0c227847da30239da227c47d0666113c248c6371d29113e27484830fca10d42e3844e88fb13a419984830fca171c274843509d2120c077844f08f718dc7af444f8ab2111e28e83f4866707cc274833309050fc60738e58866713a433a41f389d2120c244874700121e0c091841101ea479c335849f088e0fbc1f88559086a10f41998e771bee362c6dc8e8d03e602fc95892be866713a4241812308221d1c004866b093e111c1f783f10ab210d421e925f23ce122407a844f066603bc3438d9c8667048c274848309121d1c3c1847b066618b48cc447b8c5a3712199d2bf0faa1cf43e98733017e0ccc073805f03e638ec0b48106889f36ac6ed8e1b017e039c20b8e590faa041c39e816900bd111e30985eb08de10d21f8c4e90cd61e0c1e5c3cb0c5a18a479043cb9e3218dc7d74395855619a2092d0e9082d048e274839508fe0fac2418001284a17ac09285c50246109c73f4395872a048c274847b1cfd0e5630b812389d20f2c3358447094a3dcc09192a7089d048e1e58447094a13a424f83950246121c02683f0872b0f2c22384a50cd63dcc2be8395089f18b478443ef8952127c1fa43cb89d2111c22784870002013421b83ef079602cc296444f89d2113c23dc39107964b62227c44708f63c2422784738c6e)) (q (ReplayFast.packedGroup 6 0x62c0e9c23f1b71062e0a480ef23ee0dc474b411b81de39dc7ee81490bc616fc6fb8e9708aa07bc13f83712492199474782d90315018e2c48437090214841ed81ef029203bc2a18db9047e046c9a781d307561c943be8001001a1cfc7ef80628a873df42e48dd48a4310dc2c4848101de39dc31b81491fba37dc74b827f241215e43c782eb0a41120623882d5050216fa21bc4370bc6145c29244378b12003c38e843701de183c1b48db8886f003c839423386fe08ca1e6c8c90096120413d83cd01de3a442678db9017e1bfc3a2808e879b003c86842bd81de3a3a0e8c1d1057907c621b81f11ea9082e2a1917083e30ad40f8820b086e019c15bc62d1ead07c61e68437089a082c00490731e923b346e8848d0d7a3cb411f81f11eae4c2c89184c90f2e179c8a593e51c15082e1058437056e3bea3aec23f091a2ad2105c4371df63d248f58437079a3aac004820b0eb741cc6e845638c4e3d6a105c4371d9a002410583691e59082e24684371d9a0f3475580091192448c414875b1ebe082c2b18f588eb710dc2a4c62f1eb510de2bb8281850206542f1403588ae00248fd8035086d0436187810c8503152414080670c5a1772140c75b0c1e15243ae8149043a1234316875f1dce3b741b8930b0992481c13f82811c064f94770475f8012074e24691830e2e074c1b341f183e20d9a3aec3cd001241cc226475b8c06162435ec04b220d152635e83da88bb00242a4845d261600d62f881870c3e00d23abc23f04591d5631386291bd51af63aa85e30a871524a0e86bd0a851d568f5917127fe45c430791eb079a1134004875506d20024839843b1bb51d563a888c90e611d4679f874f8c523cda105c04b21e2082c240474b9d863b244648ee08e8f376c3148de2806b160430c80348e73070c11a47379e3618b47d547358c6618b47d6415ba7e6056c73b46f98df23b143148ec68e631cc431786271f5d1c660768e7689c7138c38c4731a7ee3eea38ec4710d6d1bb6376871d1e4d1cb61ba87248e3f0904860471d8c5e1bb4792471b9de218a477b47199ed23d8a271c62f0c4e3d9a248c00d09c505b6027946524320f7c248816c8e2b0bcc800471381e23aca388c62f0c523e9226dc04f220d116626d845925751c2e9018418876311441d8436f859e450a0aac15507e5051631b862d1f89018e1b2848d2886018c2c88169028a05941b78dfa83f3072c0fc81cc8127024c3d382d124d1043608687038396520c0e64701860a072a37dc265069d1be631b862d1dd11bde37983a88deb0e3c025864d20da07d498646d98db23a9a376c6270c523ca22bac2a50791021e818848f2382021c8ce44ef86ea30da033c00900ce000a263cc7909dd0dbe1b784c688b7063c47344118aea42320b7c41102dd08261a9820887d7116c21142c3844a0faa05ac61f01690abe16182ae8dd700fca03428b87fa0a2a2e9c35f10dd118695b84608787174c1e1419d8c2606722b4c6390ad10aa6154943887a3129432f437987820de20d5c1ab1135054e1e881528dcb03b4464844c8dc3115444e91688dbf4f9c24491688db303b473c46d59be6039c6f74369891a0d9c8c183688aaf19ac2ab46d38c2a46fa271c4e322bd1b3618489368d9703bc74146b781e2113235ac23f06de47da354c6851ebd1a96076844c8d3718dc3168fa68d331a147a5469181d6394233ad4210d9505be0b78f5c8ca718cc7a8464f866e026403746459cba190e0738e908c833f741b38dd08c2f361c0738d8a8c1f03bc73f460d808a167c0cc81608c17149c90f46098a4a181e721860581ce39f2300c0eb1ea917f66db80e71b7117a672480e71cfd179e7ad8dd10502123411f91608573003439540c18702030415c45e5a49212e422f92428bc703bc21d8e8c8293052431b86850bbf03bc74a45dd81de3a322edc6371f41046e246811b0379175e98681668bab492425c802500f117461c991f320c20cdc2cf8e2888f7407448d84b926790536246918282931a2423d4147832a119c8648f88812309fc0a68feb0122051c0a48fee829b1e443f48ff3029a11e22e5c0f11ea9170ea148739257d1706231943c8b7f03bc6c545bd8c7216ee3198f868b7318cc6d745b58c6e3e2a2d8c6851bc5067e123811b033d11ee342847a8b5f03bc740801b0b2b18cc748458f8c723d322c6c6331eb516260778e7a8aff105c20d843d0a4e163a2bed3cb0b2a01d4558457b81de39ba1a6d3cb23e62ac41a688c2865b0cb434745799d2619fc74a4573832608da2b6c6370c6618b47e1432d80d60cb22b4c6370bb9101e253921518f6101c211410f809203dc08745678012429a2b1c2470ca515860768e908aab03c47a6454d81da3a0227fd2bb030e17c430f84fe8a2f003c39544fd897213f2226c5170899151635e9124889b3aec2a68ebb0a8a11342aa8559801e01a22abd29b23ae4c2a15ec00f03b60af489545458a2e151475d85558c523ad22a9c00f0ad115162a28ebb0a9b18d475845459d3211347598ebb1d5e151475b85511d52153400787a505364bac85b8041253607b46ff8dbb05ee36322a8c00f27bd15363178eb88a8b3aec317866b1d71150e10794228a63212c23c452f845a14b68fe86e68a5718c475245219fc61e3228dc00d00d1113622685178d0e0cca28ac24104fe4f747f2915a856b) (ReplayFast.packedGroup 6 0x7f42758186851b0b642bb850f0b11054e00784d909ce132c1468297009e11649df839f0e2a0fd49b383f280c7018c191413f89120f3a031c13f00c63d3209fc13f08e2054c00780630e221ba41b48dd10e5b39f483986a4827f018c7aa8e7d0e5a04fa3b1c04d220d1d5e7c186291f15179601f924909721794231842702ee5202031c0630ee51d1680e858712350f5e25293ca871712548cd42f7847e00648ac406382a6089403185770e5a180a0c5c00f0e56459c8ae838b287d054e0a98f4d02a61d5c7968e0b07ae07c4007818b1e921dfc6ce87451eb61e94975866b008207b47ac82f71ba11d16342862f1ebd062e1eb81f1001e3d243bf8f571eaa36740c590d11ba10f5e3a283d68eaf054c388472d801e4222388c5590d531aa42bdc6291ead143e00790ac82a7054c764857b0ec61dfa1d3c0f11d61054e0a983a70a1e003c1d790a71b99143e0a983a71e61134e2d093a102c217d42fc43a78ee6003c86882d90ec637620a9c58901e203bc74084db0d021d8c16c800f00a61b742878da91c323e7c8f98ab10726232405f82eb04f60a5c146823d00b23e740e080dd0eee1df44698feb0e7e023c045805d09a60e9c0a944db89b607c221fc48d00ad0f461e88f528143028434480a10d0a10fc93981d10f6e0b642a4c5491ebd1ba67b882d91e911ad63888fa90c5e189c7d346639eae18ac7a6443f81421a2421f46558d0e3a522a6c54d1d6114c61208654887f10fc7a685310b9718d47af443f8ee60284342843e8aab3a3c0738e5a8a631a14050443f81de1ee2215c0ef1d250f463148f4e855f18ac31a8f66834314c48c88f94826f18c43cf4111826e0f42054c4b921450286005843f0da202847ee81d103420abc0548047022102a6226842b0d0e1f3434385550b96198c6ef80a91bc5198e2c9837506d21d5c3cb87951fbe212442686e90e62198c3958f768b971a1c3db45559f7a18bc7e0442b889a172c16c8394875f3cb416c8f3487473e8c16c8f60855f1b440d0844d01420744773877f1dc23b6c34391091dca02a476441a1a7760286368800b0142011c8688111a21634e47e988e3034102863689093089a20343689093089a0abc005843f022210ac15392b3225607b49c2832b01420ebc39683a2885710ac79886311e7510ae1d7800b02223f441ba868703023e1c6eb807b0fba3e2a088c00b02223f4489581ed0aaa10ac39691ac8aab3d046f286b51ec104460058fd10f1a10ac2aa91ad06ea1d5c3cb8fdf01e23d6c0888f548f1b03c47b042af8da2424c37042998f1a3e1a0c0c6870f39028601e80a1055e0fcc17f81808343011c14c800b276222ec06a81a122251f763ab91fd22051f3679f87cb8c5e3cea3e4c62f1f391f1e7bd862f1eed1f1631a8f3e8f8718d46f147c18c6a3dea3dec00b20e51ed61b48dd08f370b642bb477f8efe3b323ccc6311eb51af63188e908bcf179c76a46438332168a300c397076e13c2298c6310d7910fe3da81d10c0210fc72e86870f3510fe3da81d10c8610fc30040a98b260dd42988799099209ec95d80a9010510fe343862f087d180630087bb815e38ca300c6010f6a0b6430246018c0249cc3dac7b50f451e863d0862b1d191ed63da86870c111ed63da87b98c6a3a523dbcf9d0c5e3e823dac0e70f6718d473047b18b8e168a2b0c5611d711eb674880ef1eb51e8e74080e71ca11e8631583f08f3f18d43158fc28f3b18c431a8fba8f3718bc730478d8c5e3e2a05dc00b01751b3e2f18f4c8d7b18bc3138f908a67178c303441f8a66107a275c6bd0c3e1b3c231940e863b18ac7ab40af81ce03bc721405b801e132ca34933109b20a3402c80af20f621dc18e4049801a13ac02481c5214e016a3c2c007214d068630a81a08eff0b6476d4501a42a290c2804771809a07f4007839108aa459c8ae82d709ce06742af83f5058e19fc2cc841f290217e20fec21f267207f4160476f892a104a3b6c09b00dd1dae3ec8728882b12c44394399882a0e620c9c25f095a47e40c992928ed344449a893308ecf186430985a28ec71d143014761809e0fec20282b125451d7e36786c08e8b15f41a646bd8d7a1a2a387c7432076167416345318e1e164c298471d8e3a3b0a392c04d21291c7631b84368dc3461c226453186ea14c2368c00b20e11af630f84630ccb1b44a0745e78bce18c476780ef1ce5179e34385a68b873b843178ee48b4f18d47724595870e0b921f7c3ef1c710cfe253833f242915e68889331053e4d443dd8403067241ea25bc4a5267246342d392bd084d12069c78ed4886f1a1c77243ef81ce39c218bc049062e0fbc24140f98002496c07c84330ea505fe01f84b702fd0b66140831e80d3000403442818bc60b64140845501de03ac21b84811c66150e211868f0a6a17342708ff70ab61b82240c2d508aa052434590c91c650a06031822901de37dc16c847105aa0a0403185e3086e03bc6c580f1089a183c31b8e9501d603bc33f81ef029211c416a82811d263a5c71982eb090236e417b85218cd63a3a240c22924b21bac11e825f1d1e122c3dc443785b20f36077859485b3178c16c855907b50b661ed82d900c603bc9f08df685b30f6c240806308e21adc1e6860e831712342e1406380c60c7a08dc4b1040d018e23882d5050210dc2c4806302360f6c2df81ef01de))) (q (q (ReplayFast.packedGroup 6 0xfc054817720e604ec1a78078802b0054705817f00be0054064808b00be00540438d9d1eb20f3c7a44087815e017c1fc8015011605fc6ce81a91eaa3d2422181d31eba3d647b08f2d010e1bcc1208e43097e374485381bb091204920e9cf490886013494e829b265a08f411d862b07123d747ac8f611eae021c31a8e431ebe13ac92c813b1ba205a43b741a99eaa4a5c36e805f02724f2c24481d30886105c3ec8d331a6e3d747ac81a91e59074e31a86988287012c0a1408b811602be33f805f002a172a045c05f002a022c0e980af0c623d6c064c62b0cd63d5a057cd9d00be13341fc84291eb20a346e8803f1cfa18c47ad80af01ce390c0bb813b02a6450a057c03f05364cb492c823b0cc60e241f9868b041a207a045c01507f2022c7aa804d1189022e00a8f5902fe074c00a83f900be0b3c7ae8f551ec2013437983b31e5a18ac7ab808b1ba213c42448e7d090a120c057859d01910ece1fc804d00be10a494e932d076504fe09f84f1848214c43a0913289d703ec26cd36907e50ece0318279a54209e2167c0151b39074e00a805f0d0a172a0bfc015023b1e6402f40bd8cfe3f02047c0ef0d790056077801500be19fc3dc408d859e01ba043c83524ed0056979805f010e03bc00a8e7f0c623a446c583cf01de136200ac0ef002a3a2a043c05f002a0fe409c811d01de10ac74580870bc618d42f28e951d1e1a141d94087899a0bac318808702fe18ac047808d0efa074c0e0408d8e923f7c23a84790b6602346ef84f11bb9023605f80db0119023e94880bd1bc9021e17580870efa18d40e0823f0b61021e04386dd099a1d247ef847508f216cc046808f0d0a13ac6ef862b09e319ac6ed44eb817e18d46d8408f9bba02fc6d6408d811e023414185e0810f09040e0877d0ef21cfc7ef8fcd010e36e208ec3f908560bac08e80ef01d6178c73d8e330bca17440bb8e8f1d2e04ec37986eb047a096c0e082450ef6149c9b6411d802a03bc745805f099a03bc2df8db9051a3a3c08e82bd8cd6178a08ec6bd00bd005697983f9023a10ac00a80ef01d60af474b92911c663a3c83984ad03750af61758e9701b636e20bfcd8101b636ca00ac42b05d600541fc805f01de03ac73f82bd1cf6362c22182eb0d7a013414d823702fe08f47199083091206ea15ec0ef1b16110c15e86311d22136629085e2857b16dc6dc411d802a0fe402f85a108560bac15e811d27a21a1407780eb1d1e44141b290610f65047617593cb091203bc3428d8b0f8608fc08e42bd89b213ac9e882bd0d0a18d47a244eb869a1a143e244d98c96136415e858889b30bac1a6868509b2091c0e0877d1e5e1dac6cc44d98c6a373a15ed3cb095616841c083930e1a1bc200ad2f3002a017c1fc85bf009a0af4462842b05d618ac1d98fb71f56036c0458ddc87674a441d942bd809a16849e593390912129c16182bd05d607043be873f0d0a44cc3e142bd8d0a18d47df401580be0fe42df804d0852136446280151c0e388470e8e2500c60bac3798db5048e13ac9b2401587f2013446282bd00be0fe42df84d9009a231421582eb09e20c6c3158f37011609cc6e6816b017e00544668b3d0bb20372278c2eb0852018c0778db9048e07043be873f226613ae24483ea89b34f2c253834d1c0e01342d093392796129c2448f391b9a3cf40b5913305d64f52265c3750a5d12fe394925d0e5d0f3e26684432201006624a801887330e6411d439f8ace07c2177c2f507e9017e02f8322805b00b424786f30e7e20a42984245a6fa50cc80e405f80be09147a642d18a7e432480e86cd26f9036e06d823f1fcd0a3681891cb0059091602f8772843f00bc40d414385364bac9c1929d028608ea0ddc043111d064690b9061066e1674714417f85364a749c192eb0286485a0acc6eb02a709c49b984f0827710242ec900a81170cfc2e081a71fd2117c0bf905480c7010c2539215212a429c0318c7b044e17b40ac85010536485a031c043094e485484a90a718f6089c2f6930280bf0a34705828d001e018c396806300be0a34007808b0f6a3d52045c28d00c6054c00786e90e56181a031c15300be0a34007806304163674853801b1eb60a140078dd1032208fc05f822b1e921e443cb80190c5e3fac39f8489092a3d7c045805d1eb24efc09d82451d55064600d8459001e459c1e7821f05ae12fc2a24153851a003c0a984d90e59054e02f828d09d607c47ab8dd11b3a031e11f800f225e1de47e6822b04f6020c168939280bf017c1468e0a80bf0a3479680c703220a34007872d03e20a346ce800f1ba21564374805f1eb623241ca844c80bf3d5424680bf099e1bfc31787e90fce3d7c7f5873b073e0234899805f027608f42b7844c818f0644146800f00c6006c1058f2d1b3a3d6c0638f490c5e3d7c9df81530cfe39f472193d71eba05bc2a382f11c55031e22c801b08aa459c1e780c70d72503a0c8c4cb051a003c27583af21a207c41468d9d1eaa003c0318dd1017e0bbc7ad88c903764bac2d5844d09521b1445b81911cf913ae7ab801b0ac5136600790a689970a340318f60893350a405f8498851b4bcc3cd828d0996006c8d944cb801e178c10584cb09b24efc0778d8b214e180c6dc82f7091212541228e8e89b318bc2ef44cb8bc603ac307801b001e1cac3b88440879f006c007806908aa) (ReplayFast.packedGroup 6 0x5e473d85510a4104960078019002a232414d9383089a4e6c195862901d24a847468e3307e6082c0fb81ae818f031c08ac0150d06045400a8063003203240b381251f1a060479880ed1d62074c00386291f06368c7c480e71ca206a4120848b0de600b41bb93650c16375a0e9c6831e623e347c481d31f0a18a43358f8283a71ab48658241091618a47ef912501ce1bdc7c18477064e3944415916f0b22188c83083c71bad060604a86a4822b059c0648019022a03b4226808b8116003c031818120e6074a104c6291cb1074e007806306d219ac35687468303003c1b4855120e63772045c8c9002a018c0458f390c5219ac79b408b9192003c32593d9105241cc341808b06360ea208ac00f02ce032400c806303020da4076844d0c5e04520c0c01900c60054076844d0f96003c02c81810c5e3ec20c0d3d910521a0c3178fbd1f721bdc86882471bbd059e064801900c600547c087c902ce03b422686831e6a003c7d18f9f03023e6c33586291f31060637990731bb20f1c415872e82cf1b947c0411980321a9208ad0731bbd006600a801902320a3400d8114823300540c08655002a060408c868701da1c9475d4119802a00640b381190cd60676343818a8233005434380150032018c08c816703021a24112819d0d063f046d88fb51f7e110c07382410de6398407684bf1d76378c026817709ba074c92183270912402c1739082833b1a1c15e41818c6a059e00c801b002a10c400c801b1d02006400d816701da1c9475841678032006c00a806302321a247c686291f06059c33580190036368c08c8063002a1a0c7c480e71ca208947c286f301da060475881d31bad059e00d8da30d123e343148f830d063e240738e51064e19ac7c282410de603b475881670302375c0bb81bb2016122426b4181892a13c20b3d0cb20e61cfc1c58dd68233005400c81190302059c3438f3e82cf013ca34829b0d0e4a740b3921703ca062c10685a88303005400c86350231059e14d82e3242d046600d8f31012a153208ac6351c21006600c8015051a00643178e1e8033006408a86550029045600c80c78c5e3a4200cc0150302006202dc6871f7500660318015018e016c218800f0d0e3eec0768ebb009a00647da87830f0e06740078687050a03b475d804d0f0613240738e610e4a429c6d88de3093208fc7d7811922490066142824127ba1c948538db10032378a02dc4310d0e3cfc02d8114818f031c356862f1f0e003c34180ed1d72039c72e90a71bbe08fc8928731075a046622c832b009a0b8c3c184e7226e03f40af816704124ff482b40c78c5e3e1c79d805b0231025614d911080c7018c06380150d0e1f02031c0c700c600543438095031718d415e4063802a1a1c063818b00c604fe31a862b0cd63eba031c0c7046a031c3dc80c703160054344813f0d06005413c844d00c61f1431a8db11f6a3f047d08fbf0c5600b47d780e71bc6083c730413f818e00540c580630d121a0c3e286351b623ed47e08fbf0de603b42038ebb1bc6013409f42bd8c563eba031c429002a0a6c3448063222211343438278853305e474a428d8d0e388a13cc0ed0f71097634382358c6a388a0c5c0c702ff060400a414385a241ca09fc13f0005031e06381431c21018e02780628287031c70780150d0e156471181118c52386a063c015019204440638f6b0d0e3e3400a8757028619ac00a8e8101da3ac40bf86831f1105fe00a800102fe3cc47c28e81012a368c37980e71ca2062c7c0802d1bae083e0bb81d306560c9c80582dd066e41840fec5ef0349074e00a94730dd609c41dc83bf05c906be19382df2015062e203813f1bad050e7c68e8102863cc40c581a98cd63e120c5ce81012a368c0768eb120e61a0c6eb8f89005a42247c04143828603b4758417f85364cb411d838505c651cc26c41559d0e18a47414063802a0a6c94e932d2222018c25b8278818f005434380c9002a044406385590aae36840bf801b1ee2003c73f80ed089a1a0c0aa90731ba905567bc8f2f1efa00b43358f74818f04440bf80c71ee618a47bd40c78ea2006c00781551f5e3a54076844d20e600d46f180c71b6105560aa81798c523a320aac01b001e0054076844d20e600d43148ddb047e4494073832b064e396416f900b02f205520bfc1110036003c00a829b02864bac9c19385089a0cac1fb837b074a07dc11a825d0aa6155c8058800822300543438111053104963178f8682230054343812502221f1c007915d08aa459c0c585f1098a107c2af4059801e0e3c02590f1222208e40d7829700b20fcc193907a824b0444092811d0f8d049622c800f002a01a48ae84550d0e07f40c3819d281d0476343801482230054343873081931a2400a40af890e0442054c66d08d9005600a832280bf18d43158f7e802b005470592f3002b02a400a805f01920474054c015057a023c02f4015815e02a400a800700be04940bf8f491eb23cb47aa8241099a43820bfc0071e923d6479687851ba2125418e820f253609ec0f9912d02d710f49ce4125815e0054003805f0c5618c47ab8f5b041e4baa057c05f015200540578125000e15dc26680ef1cfe39ec8758e8e824b02bc00a800700be023c0a186b6815f00543928602815302a400a805f012a0c72054c015012a178a045c16b05863ce2043c4b92492)) (q (ReplayFast.packedGroup 6 0x1a1c31b86391f2501d603a832d057901d603a82850173073c03dc687079501d60e7807500f619ac13c407b80ea1a3c29d9169050201ec28e84c280f7019c0e8868f0a6a400429d82b9076208449288171035a3fdc27985ed0bea0b5c1568181073a1aec1f44075a2d20ae4343830100ea196c0e6404980b2073c03d804924e61202024c07b0092016400690710dc101ee00c8edf00b20ae433585e6803301ec05c8018856b0aa40ec81f6817302e415a83250c5a18e41148f8283f3011c32683011fa6072c9f485d303f10c9615a862d1c350ad605c82b50572073c036828e856b02e40e7806d25ed00e610c8467000a00e2036d3ed06020734127864d03964fa42e983f3070a0b941f1823b008e0004395806c817302e415080b9051e074432583012362402c38181770c721532150c62d04bb18e47c140b98c96073c05c8325050902e6325851b00ea37dc343930e8103426c15040498c5a18e476b4019809202040e7863700323b62040c6870645012602c82b9039e1be402c84f50d0e1dfc0069071009101ee12e807b0ad2097403d808100b202e40e7862d0c6e0ad47a1832703ee1a2a193c64d0602072c9f485d3056a07e2192c2b5064907de3c9943903ee0b243514325860207340e581f905920d4c1af83fd080609d4172891b07350c7e18f8423084e14ec072431f8946127407288aa86374b7436d431980363cea12ec07b04b90b3e2158f5c84bb1a1c142407b8102016432581cf03b201ec03a82cf0c96020403a825c86231c0c805407583b20744347916900ea14d424e801b0dae0b5a167c68b00db4fb408981d10c9a0c049f4801120164d14001806d2006108a12ec0b9024b18dc31c8f3280eb044c0e8868f22d214ec28e84c305020c040e68075201501ee0408059017201ec092825d062216f49f681d1059e0b8c389431181720494160c6391e610976343825d0c660b041678f54858318e47a8425d8d0e18e4795412580f6074405c868f024a14d429d82c127da09743198f9c8587040c8a142c1824a3cd203dc2c30c960764040811303a202e423886390c660b047988f891b463e1c9f686f325c61c1c6eb848f017e0b8c2d5807b11fa0d2462d42e38522012c31d823b05bb093c168c38907e50b0605c86870c9618e431982c103a21a3c29a853b05a24fb412e91b285a31a3c29d853500d245a423880811e7603c42708ea91fee05c42ad84b10b4617e4081870285833d340e8868f0a6a14ec79682c11eb50b3e0e893ed0522152c04584ed0cd10b0e34383ba82274284845836102250b069f6825d8522083e27086688173083c12e80b90d3615b400d85688173097405c8281051d076629f90c92872428c187864707861aaa05cc25d041e09fc11280810c960c0405c81cd03da08f431b822b0f221e040ec831905ca0f542038fa084bb083c343825d05820b0c31686390d950b0e31686391e9d0b063168f99057b006c39a425d8d0e0974147c58f0c721dca12ec687041e0154092c68f0a760e440358124841f18e412e820f050b18b42ee8f5684bb083c12e85b505031154864868a84bb083c12e823504f318cc3d6425d841e461211ac4550a85083e13f81cf0d0e0c040e681cb047a07b411586330f221e5c31b87811fbe076418c82e5046a0f2c18081d1041e1f7c1c3825d099219a47dd425d909a3aea11ac6371f81089e30f866480930e44024415b85aa056a10bc0010ba9083e0e8817c83430c4420340bb808a02ea09bc137034108360dc8280841715b437641f7861e0c920e9c0a11d85074610b8700835f074400a41a9a49a0052050c0a1002906068fd828e808301042b9413f82ee00fc00984710c9604fc2c8846902ff1844369413f891605dc839801308e23f6409f852706ca03d483084f30f62089a02cc0151d86016476a817f1db6006c3198ee082ff016476a84710efe005438e416d8036428c29f932f0d060054027876100d603dc253870f02da4d441cc4167a0e6492425c8177007e01e437d922082b319c4261408782ee04ec0438158827f14b47f9412582e23fda08ec4b50a76109a08cd1690d1e439c28e82068193006c16084a522d21184057840521e5031e1bf8362812b0fac448842480b30c7c02c86871d99022e24e84a300cb081c03283f480c700542bc4059802a006631c86351d8d005600a80190d0e018a00cc0191c060064738808b023a00640e78ed500b2198404a874b0651025600c83290032047402c808b1daa006c76d82251da6003c8398dbf091a4ffc8b8918b1b26037c05f866b0586130413988c68117006408e85a680c700647728063003218d476a4063803215649ff40598b86006602c8df700b2005412e80150d0e016470880c900323864711862f1c3e022c08c4059802a1a1c02c80c71d29016600a8687002a0064063816700c6016408a80ed089a025479f8125027e3ed20b3c17f00b1049626683cf21d6001c6d840d781ae01ba063c63500b300540638431018e0064031801500b219543438115001e1b940924059802a1a1c0638e95018e0064031801500b21a1c08a800f024b3cfc0768369089a41cc6f14059802a018c00c80c7022a1a1c00780151f76133c076844d00b23ed42458fd7087a13fc90941158d0e3e82063c1151d02031c00c81151d1604940b341798cda199c97d416780c6) (ReplayFast.packedGroup 6 0x24180864d27d21a1c9f681cb268a04ac018818682130c049f4864d27da016c05ec2212689016e18285d30395015e11d82dd046d00ae02b802b0c6e18e431984310036016a02bc02b0c7218cc02b8f4d00363d6a02bc6390b5d015618c8f30805700ac341802b0c6e092400c8149005618dc08483d90f2601541358115047a19fc05e8fa11f6a0dc4078848b1d76075c7f040558056015431b8057027e092633f8f5e827f1e4c11e830f0292006408480bd06e208b4077878f087e36e2084c67f1ef5015e33f8f3e80ab00ac31b867f1f4100ae02b81490032073c084824900560c0434381cd262208f431985db0c6e18e41e58fc11f763ed47c591b109163f746d8824d1c463aec09f8fbe80570b3c02a824f0492015c08a8109005618b431c86331eae3d347ad866b03e236740a480190e0e3d643798fdd1c1604fc2d5839d1d5612a4277402b8212092402a824f00ae04540a4801904b209ac2fd825d007e051403784bb0b46184c2a0802b26f9097602b81090492093c02a82590c5a18cc0788eb90cd63ad212cc371022a05240788333028a1644222848b0dce1fb423b424f82920eea124c23507b1075e2c8814582ee00fca209060822b0c2c13381cc821318dc00c810901131a1c7bd405781121a1c0eb8249022a015c31b8de280af0c040e6823d0d0e123402b8144849b0dd42c98fe080af015c3c790c1229618dc31c8ebb1c463f6c7c54115822a02220a2c48d0602052431980570f1e452c116822b0c6e18e40a2836504f63e5c7168fc7236209341724249811208d6343844883af0224343801908e5022631c8149011204247968f551ec237447a6848d03e208d40068fdb230616ac1ce8eab09520dd41178fcb04f6075c7ad824d17c908d60f88d9d1eaa382c2c6862d04fe3d5c31f821d8cd63d62044c21d0c7216242bb823501121dca11ac0ef0bc61dcc6fb81f104fe0f346c5863f0cd61112084c01902123d22110d41b2015086e342854884271d8c0f841f987e6103c0b6c197066d05067b8801b1eed048e31281c882334fb4a44846507e5042600c860e812714d49974089801a41c4301408784d617ec9618141044101fe33581b280eb22a425c826b2622040c03e406d82ee183401e921b0093081c023403d807a12c42b8402f820600bc03f401982920062023d37d05da407200cc1cf00ea012400c9427056900660248075039e0064023806d03f1011e02480750032011c3578086803301240dc801900ea073c044873727da1e9c08e86b1024618740618259095e174c180809302823324148822124a604241b686db07ea1a2c045c1750d81022603a804901121ac43358118811301240e7807500da021e0dc801908890206127821280c719a428e84fa8093021c03a8063043601d4043804f01ee018c85184890a7e3fa4024816d010218e40454081a32e0a82031c08700ea018c04092730b79018e044873500ea021c027808901ee0634142868700c50636316833a8113021c03a832d0112153a045cda31f0a38440cf8dd6811301d404383eb0116184c3088407009e03dc0e78467046a1a1c04487610ed20634174892d0dae0d740824235810e0cb4147421ba4e602041a741918db60256360868a805317b49c8820720ae108401481068117022c1f54063871e06440314089809e071423390a10d0e068404a849d09da0224334829f028e086c19c829106f614120a3c649125a00ea043c08704f2021c06941318d0e36c208cc6330ac1034e319863700b5021e04380d300a9045631b8114810f18e4043410f8712246c09483f2810f021c02480d3021e18b47c1410f841a0ada069c0870171032617a93cf232a0fd2043c0870a7e19fc34786390b6902be07786871ea9021e31c80870d1608d48c2408780ea051c343868f22d2021c29a853b0a3a13841088ff70bd617cc836844d0c6e0fb2043c66b023101d6057808700ea18e419240af84920f64043811d039e0974252810f0ea6109c85180c9090e081c0988329015e13b433785690cd24f1c15580d30d810ca612e8087094a428c1248721009219ac19483490b190ab631c865284bb092402482ad056e18b47cc820d04b90d3e33f9404869318cc6ef859701b50ab61568249009201542c6820d0b790ca63198fbc815f02bc95b84050e110bbe24884f5001a0bba124c24901710b067ee8fd508d9092612482ad0c663cea156c66b010d092631c8087049206541564249810e01241248147057219ac16081ef0b710b063198e1f02e2377a124d2490cd611542dd4171847e09249a74087810e06e400c8170857b18e40a3c6370861021e0a380870541051e04382c1057a021c02483290c723e147a68f8d2522051a194c2bd010e012431b86391f0a0ca433f8f8a86530ca40f783a11e9a0dc47c643299b4a366c9488da6857b18e431b8431010f0ca404382bc86530ca404380490c5a3e641068f56806b1a1c01a43298172021e19684552192065415c8049039e0ca408c8087075e1114226819504820e8c86087970f1e3f7c7f186df22b636a2194c68f0a7614d422a90c922d20ae419483fd08120aac28e917700ca13840ba8ff686531a1c0ca84550dae1bf2192c329064a1b3a194c325064f1a1c2b443258c720ab68c286870cd65012140c4af10e500ce8649439006610e20b8c44500ea)))) (q (q (q (ReplayFast.packedGroup 6 0x8492042f382ee00fc344838f056e0cdc2f785a30b8a171c9be901d24420d6c17f825107e60a2c88842c383ce1ef400a4291807e51dc0374239809608dc11c837f05210b0601f824502ee40741fd83b702bd0a0e0bb81670972108c01e82c084fb05dc01f884306620d541a8891a82a3412c0a841ab817e09f414181ab00b90a36193900084d3006c3178f1c8483370c120889e83b31a040ec41fd8de630da0f4c2c30399079e01f81770602072c48d81cd06be18941c3884305c9057e0b281fd02bd066e0cd8f0b099e3c420cdc4d1099a3c5a0c4c65126c607020c3c00f05e61c5480188ce82f3006c0f841758c3e1b5c93a4111831e06240f340a5a5de451c0c34017814a005c3188e1e814b044405241738336058a088c015002e003c3d78e270d0e0442052c0a51bea1a1c70440a59c2e005c3178e14802f02947088015002e08143158e1a822f009c360401782e600542fd801702ea07a40f2861d052a07240e5840b022d05d600a8173255a07248e8826307e505ce00a85fb002e0fec15281e503ce0cac1f283dd0002175c6f84017802a005c09ed0110c420c340e44017802a0d3c152801703ca50e4197832b0d1504462f18e0a802f005408881c3040a029470982a5065e19a400b808b0d8205cc2ae4111802a07341028301014a37e43158e10814b005400780a50a1223448ca84530402044408e830d09c20fd41528175254d044600a8363022e044414640a5802a0d8c007913b069e0294988835323aa0b7c09e868b065e20e408b413d802a0294988836306a6475416f9403022d029600a8363001e44ec00d834f23d605e404191d5273619b497d84f304d2029409e91ff25dd09a68f592fb001e09a431081c3064203ec19580170d161aac982846f030d02960bc834f23aa00541b191eb0cda4bec279865f014a484c35f865f039a157c989869f0c321c22052c66d002a0d8c1a791eb08de18640e6869f014905e600a836323d605e213bc20104ed0d8e00787ae86a717ec98891eb054a0f2498984b324d64bea1a7c68925ed0d360bb901d1236161c2a086110b3217e208bcded0da900be08b93110bf6492425c826b005e22a2099c18f0406001c85491c3060204ca1a4c2050f4d0d1e08a8144867702f41958594867302840078338841f142422980a111a2080408e830d054a083a19cc7af0bc50cce0e581cd04d20f22196ce2904750ca61be82fd05c90c9e1ad835f03950c9694f804f03ea063c1e9429b809e0a6a18cc2a5234a20ea183c23d059d09be0c7826e8537028494e829b047616b4972909c84df080418388332022079413781ca84a7094c9bd85d684b30d3412c4277a62a071a099d38d04ee04cc87f430d8792188489f42d7a3d6028210cc68904b1037606e83070a12003c8ca845322760fd49e68175054a188410c83f2816b0b5c33c8409016a1b5a17ad129231e07320fbc2a903ed0ba613f8e3a85c71c64750427f81ce39da12ccefb01e23a820c9c48525ea120a0c6d36b0909032e9e0939f1e1d0106886825f00824d8403780ca819b40ac79486312811028e8fc84ad23ce4a4c0c980cd014502e6319807b1eb60b8c05c81ef04b201ec3168f57031a382c28a821c831b006c7aa800d077a19047a440b984b201ec048c01b03e2367203dc0d304b20b8c03d80910c6e02e43438e2304fe0dac12081718cd63ed2048c171003618dc015818d0d0e36c47118fa100124c2c83984c9012211320c6c62d031a36aa0b8c01b02e20ba431b86871c463e846f1827f07550ba60b8801b0c6e1a1c7118fa11b62378c13f848d0012460c38b417185d207bc31b86871c4605c46f142e98c6e073c17486871ef606541e542e985ea368203dc25924e601ec12c82e305d23f740f7800d0c6e1a1c7d083671bc50ba6171807b04b23f7417486331eee006432242e983de13dc281800d0c5a0ba410f827b0d0e05d4a2e407b84b2073c186807b27ca034a186c63702610be6253916885eb006430b42e99baa0ef46ed42e380563b3431b802b086d096631c82bd1e99087e11f912084330c340e64039843246bc233803906ba192208bc5fb04d612e410f9248810f09ac27e8086805700ac29282590056181a062c44101ce045a01cc03901890b7616e8e2922210b7630885ef21de0ada167c38f259d04ce30f8132856f0e3c0258164834f187c22f81a6856b248c1a3886c8557410417242a188464154213429fa5ba4dc2058c19701610636004907303190a3e0738e92850b18dc073865484f30be49604223896a088a12ec3f11d19096601586370caa039c124424f8c6e09263438e60806f00dc00280c484431c0c1e0813e83af412c2d1413fa58a4b1c213408780fe021a038c3f30c4a455a01bc071006d031610c908b235e119c850919706c2031201bc2192116119c95690ed006d037625a8539084d02068ba91770e8500ae0158081027e037404091b1064d037604081090055020601580810c7208a48c24081810200ac26d81d6810300ac9f6862d0c6600640408f491ee63ddc0e882e32351020601593ed0c5a18cc0a4801903ae08846ce8f5b1ec2382c7ab92e3003607446e88f5505c6020405f848d095216ac06e88f30cd61302110c60300564fb41e682e303a2178a0ebc02b27da18e431686331e9a3e1c7c181d105c60e9a09fc1090063) (ReplayFast.packedGroup 6 0xbac34b8f1b0de63c8a060ceff0dce3c1203ec03f02ee031c0b08029008202ac29d83370726168c2f68615018201f2063c09f20e600a40bb85d1061a0e2493e8615018e035e7fa921102325002063c09f0052010483985d1061a49f42fa85f30c2a0dfc055853f013a028413e80c1018e0c4c1a7891a818f02ac020809f0a7e00a4839830d06fe02740bb803f0812450c087835d0129030604f8041005241cc2e8830d02ce08c433491b481570104839937d203a0d6c49b8424813f01040148177007e3f5405580c102c2027c3b3853b24810306014804120e602ac186837f028605dc01e809d033202641038ff50489027e04f8041015600a4a17801902ee3f7401f81610b4617b43348f1d0c623c3204fc02920e602ac18682310ed901060148177007e03049be891b008217448f9838124020e4c14e9061066e0c242cd809f0a8201e430f84bc808303049be8177007e031c02080d70c3217140a9816081af00a4060937d008207ec1c4837f123605dc01f80d700de48840c98813097a0fcc8fc8309013e15043b3816081af00a4060937d008207ec1c4837f123605dc01f825104be0fcc18485410c3e1d9c25e815d02c1010606380c126fa00a40bb803f26f2010412f817f06a50106060891b007e05dc063937d26f200a41aa8541061e0284184809d2442064c11c80410979031e060891b26fa00a40bb803f1faa41cc063830d0712030c1aa854106120fcc12880d6818718442e285f8818300a40608fd520e60a4409485d1018e079c18640c1805205dc01f813904be03042e8817f0bf2168c3b393792481030609c825b04a200a406080c3025a0752061c0c11fba030c06c813904a20d1449d809d04fa00a40bb803f248207ec118815302c24d342e285a30c2a17b43608669038a082a0a9c177007e06640a942159f1e032a0fdd061066e171432140c1827209440bb803f072618340608337025a054a055d1f307260cdc05590d083ab1d9c1f9838920c1054e0a98079024e111a0e2c93b0ece11ac324415d80f2054e04c90d0827300a40bb806f2442064c09384bd23f2113c04d90d0818700a40bb8257018648840c98291097a049e30c85cd248103660bb803f014250bc94f82570522450a014c177007e054c014906102c240ec1f0927e8053054c01f859d005205741964029866e0e2443b859902a615f4853812728ca095c128801507e600a400881bb067e1f8c042812d26fa14dc9374029866e0e2443b812728ca09441f9833d02a6095c00a80590afa47e411e83650b3a1644853809d02ee00fc00984db021e04a4173840106124df4293803b0e8601e406c802902723c7c0e08779108e3c6c3738f22827307543ba81c1114e14343bd88270c7218dc31684110d2a3e2201dc361037e00ea093c33707120d9443b859d02a602740bb803f00a604e4079823100de48841628489094e1d3422783f301c2004c26d90950256043c19e8309042a09f49be82e706ba01642938127038a075631c8f6a838b15fc84f87db0c7207543d582db1e99049e2b28f1f1e1215fc3ba909f0fae0aec41386970d2a18f40fd878b0f121d643b28841024e0afc36386b31215054e2be90a702ee00fc0e281bb02a6021414183370556026c118903e85570d0ca3242838156499490b415382c202b481d413b8276054a0f3c25105a1064e037851f2441060600a8341013a05dc01f826701ee0ff442182a51102402a0a7cfcd045a39d209ac28b03c903f677686351ded03de1cb815e813b05dc04e838f056e0bcc19b85ef242e429c0558e28813b04d4161803f01fa03dc198803f058603f40bb91e7095a429c03c81bb013a14642b381930d0e19ac1e540f7803203dc78a40fd858603f40c083fb08060bfc1be82aa81fb0cc40f38337050600fc0bb81610b321a241648337070e00fc0bb816101fa0bec1f982cb1026033c042814f016d0b8680e933d1235079e8538177007e079c80e891b0b0e1a0c1a68541013212ac03c41e7a14e0c0c1b6937d03ce01bc9108099095615042c2858305c21bac011819a85c3429c0f3806f01320db49be8303244212ac170854083cf0bfc0f3836686db079c17f82fb214e0d3c1b3c2cd04e10d3e0bb803f00de0a4404c914320020b861ff93b68593407448d85870d061502141c03f0d060b841a64181826a0b0c0f38177007e006478a84a706cd04d60f3813508e20bcc198836d0d1241cc186837d12360e1c1f9835f0d061a1c496901d030209c4910841d033719248dd418186da246c23882c3069e1a1c198901d0b0e059c141866b1fba03320a3c03f207e409c03c413588120db40bb81352436402a09ac47106da1a24839830d06ca407416583310962081c25c841d05860d3c341891b0d0e24b4179848908120ffc2c38177007e3814164859102c243dc2fa900b026a06041488021028e3bbc11e92d903364012164c2cb203a10740bb803f06ee40fc03b82c90c921c6a1bbd0730812246c0bb802120150db6238868905c20c34839436b82ee49021b4c4bd05950d9e03e82cb04e10d3e238834e86ab186430983538b4617e2165c177007e0b2a1a7c01906610b2e03c82cb24410cc60bb803f0d121a0c839830d05c20e1c80e891b0b0e1504308861b0b8a17348b6915500f10c360bb803f20c20cdc2f785a30c3217142e3937d00f2)) (q (ReplayFast.packedGroup 6 0x941fd803b20c20e340a2403b802200a401283fb07fe09c432d8025007617bc19b83650bd6184c30a8011005200fc0bb884307fa027403c803d00e201cc48d807500da490a03acfd5200101ce11e82e7203e1a9c36080a100ea01cc0924075814239d4116878f0e460c8a039c0b9045a1e540ad87a905b501c601f817700e100ee0bb803f007618642e285c700e34df403c836b00db0084839403d9fba0e7c921403b807a0044014802507f60ffc138803b071a0cdc0cb81670d0201061fe83fb0022027418982e0807b0044014802507f60ffc13883fd013a05dc01f90a711fe12b48f385990b3a01e4125851900420fd49be891b0a6e407a012c029013a05dc01f802502be0ee41cb84d300da01cc012801102ee00fc0af83b9005200f41668146807b05dc01f8025013a00a400880a1047a057c1b283b9072e052403684891e2a00f42c885f90c26184402084bd04ca1a042a0911a80db01040128011014202740bb803f02be0ee401483970292381402c823d00f20b2c92193cb04e20fcc1cf907300423c5410b937d1236030c17383090a82184c2fc859103821df47ef8479099a3c32020c025013a05dc01f815f077200a41cb86150dde17e201ecfe11ce900ee014809d0b460512012c177007600a47ea809d066e18041b2801101420094173823d00da05240e0814f0ef100ee7ea8177007e00ec0938070807706640bb803f00760fd4068851d00f100ee01d803d1faa00940bb803f0c3e010432d8071804601e2036c011013a0c8a024c05f1e0d011e050821480830044014809d02ee04ec9b9814306d100f602090a680770664008809d004a0efc01481450b46429c05691e7059a4dca012cfd5002200a404e8177203a1d14012853d2016102420182710d020e5c19b81fb03320c5a012cfd5002200a404e8177027609b4012812708f5009680e8029013a05dc01f807901a200948398207013218341cb8336804b00fc0bb8079203a1d142a085c502c2008e04c9072802305dc01f8011004605840cb80250c4a0c14193891a804b008c8308177002200fc0b0819700523f5404e8601070601b491088130f26049c1f9830505c1008e01d80111faa00ac014809d02ee00fc2c880230c26167c2f785ed066e0d9401e92210f26122408a839701763c5478f807700ea11dc01287ea807b008c2f7833706ca17b42cf859100223f540158029013a05dc11e826b04ce0e5c1fe80bb20160c3c78f8eef045a1e54012c8490049008e0088fd502ee008c30c85c52481008e0239221002200f406780230076168c1fa8745060a103c0b68624808f004401e80cf00763f542e381b50b46045496181f8807b008c01d80111faa05dc01f903f00f209ac2e380490979008e0088fd502ee00fc30d861f007a034403c85132482008c2a0891b201a50e201dc01102ee00fc023859d007612842b8403b8076011e00890a7005202740bb803f02c20d1c020c0ad274100ee00890a71faa16641fa81bb0022424c01587450b4202740bb80e104fa429c7ee80850046026c33480cb0ebe0332012c3db0181008e0bb903f002200fc1828625032e0a2c05b4011805202740bb803f0082008c012903f00f209ac13381450b8e011c25e8011214e1674852874d05c204ac0e1803b26f9011e2e386150942168a008c03f02ee009403c8041207e09ac014809d0046099c0a285c7097a011c853801101ee0ff4421900b038604d2023c03f02ee009403c8029013a008c81f8267028a16743a68085239e03d2012c023008200a404e8177007e009428f83610f260d1c2e382e1061601f4023839f00e101f60128023013a00a41a385c706c2147c0208767097a49b42fd937d0522500203bc12724da4902023c02506c21e4c28f8023008200a404e8177007e0d3418580470e4a01c607b83ff01c5011e0128361214e01dc00840258596009407186150c3e01c2012c029013a008c9108267028a01040bb803f073e41cc84a90a5004209f49be80c30a8216140d18094804705dc01f804720e601f403c8023004901f601f817700fa18442e385f880fb01f4130826b008e41cc0bb90a500820b84182840f2862147425e4025808e00fc04e909504fa41cc0bb90a500560e7c0208021004a4df406185410b0a03843608f0d0c5618d43248f2680fb011c839806f00ef008c0e44047808205dc01f804700ee186430f92430bf2168425e826b0bf60dbc0374077808e01c60208177007e49042fc85c50a820c3ca1c891b06be402a023c04102ee00fc30886130b3e05842fa924127421504a01817e8083045402080470092184c2cf9061071a0a3448d83050c4a0fcc0468122809300fc0bb8049096201e42918422808f04542328071071a41842cd859f01ca109408d842280830454014809d028a010419f859d063d0106014809d022a051401f907302ee0c343b381d7072e17ac1fe88430082044c85281908083011c04e8115005241cc186839707fe1bac0bb803f028a075c30a80e307be210c1fe85eb06ca1644015853f0082404c0c086c920160a7c360813680833c5403b8e74805305dc01f80290082027c055853b018e0cdc0b083930712168c30a80d7008202ac29f809d018e0cdc1c9803f02ee05842c883650a4e027c0b380190052028402c8f151e3e01f424484770fce1fac40e88490182) (ReplayFast.packedGroup 6 0x1c29280088063010413b4009800e181c003807d25c60314004910900fa012c0fa8030800f01f4971800680af025408540078012001c0db807c800f016c000800900fa001c1fd83fd052e021402b80bc810b016c0008009052e08dc03e81c300b60004004829704760f740f2405b8006012c03e800903c2016c9f681b723d61b8c05e829707ba1ce203ec0a10011011e020942102ea46d2020d2e9007b508493a40318c9a0272013c0b103ed0026004800d9cee00f48c0400980623c3403e8f15010a003400490d11b8a123c78d801f8d0e00a41e5866b1e3900260068489008201f478a80311e1a02140e98009233245a473b8d971e324e2c24b8423087a039c0438307003e06f2006c04100fa3c540188f0d010a011c004800d233239dc6cb80ed1d4202ec23a847709921644343906d22223c840138ff722f502ee3f3873b04fe021c1839132808f1c6483c8ea0808300c403e8f0d1e2a0214174807d00820b8a018cf0d00fa09fc71d8047006207c205bc52b1d3d027e8bf8f20808f042477d80f1008e3a8203ec07d013e3c8405b82691e1902de03e809f0c6a3c8204fc07d01031a1c23e40298c5e00a203ec0a101020284192807d0d3a14ca03ec07d0141026e7e480631e25018600a81491c0a018478a809f0efa3f7c8d58f0d0d120212030c0b7002a0524702805900a6006c78e809b050e3bbc11f821f04560bdc0f687971b2e1cfc3ec800900c205ac20b40b7802a0524786863500e9027e00a81491c0a016434480851e1a46ac3f386350fa2209479080731e3602dc04f83a8816f091c0398f1a810f37140088e3a80af021c02b4095812a4002058c03303b102b606e81ae810f012c04340638c72018a036c3fd00d901ee16a807a81573fa425392bd031902a673c86d901ce004471e409f8cfe106c0e086931e3d027616e86f481371a2412c40998552141a04ad0030b02484a047c409080609d4961408d8bea17cc953408784aa08ca042c2d91df5020694f83490536020203ec32507f101e6043802e80e7052403c868900fa01cc335821a80fb01f403c86890cd61e6203ec0790cd6023a03cc07d085201e4344814900e63bea03ec07900fa0524786407d829201e4344939700f205241ed40798bc61a2434282af0d12073c03986a880ef07fc0e440758d0a3c82039c77306720f6a038c66b1e51018e2148fc90c563c9a022c0710d020114031800f0a12083c4688453232a44ec82a820102a2103c2e786f080c7011403891eb0cd6018c29a80730152108a031c0710d121a1433580630d220f42031c68900e21a1433582af01d608247304045884e12bc03a820103fe103c02281510cae1bc2022c07100ea47ac21384af1152035434283d70d12184c997806300ee0a9c0228a9e80ef4cbc33587ff0cd20a9409e853280c7002c0ee806280eb109c45486b1125e0722038c1b30d021b4403887af25520814140800104c6072c0d8846302a201d432d842680eb10741bc80c302ca0a84808840e80e704f41c684af040e167c0b981030de219740e640718d0a1a242f184e280df1d546f3862f1bd101b61fd83e50305011602282a30161012631a8f02808f39dc13f8e3b0c9a4602020cf091e2a004402586890c9a371479181d30d0600f478f8f0d220e365c18386871e4212348488f19008e4664899873f0081011e7908511008318bc4148f1d0dee19ac78d403d885200ee8bf80298d0e3c82012c0b91df1008e180828d02090086a0280cc80230274014802500de064c01180210022246c01e8291066e137c071803b07fa01d201dc011004a246c1488177007a027401480230c020cda008c021004600940c9922100de00a404e80470b8e0fd42f7833711c213541ff8011052201d40714011804602740148047004a064c01092210b8e0fd42f78337002223841db83130d424df2010c023004a488430c86130e8a011c3b384a70076008419b804926fa14dc02081a48093008419b8023004a48843098745008e01c461c40218076008c01292210c261d140238c3900de0044014809d11c20edc26a831307fe14dc375802126f900ee01180252442184c3a2804718720044014809d0076193c9be88e1076e14dc1894047804600a404e9061076e051201dc58b0e8a0404008809d004a3f743098023244201bc0428767187212b4327809b076e09143348227008d008e00880a1004a064c91080230b8e167c1fa874500da3f540bb8813286e1684039803b0b22122403b8527037e161405086850c92052478a8fd9009101de008809d004a064c91080230b8e167c1fa868100da1d1412283b70c9e41ca039c06d0046167c01281930022027483982070c9e050c1c1824480db00940c980230b3e004404e806d040e050c160406d804a488424480110142008c2d081491e2a164423b87e70fa2027434082c10a4e106c784403b804a01bc04e8fdd073e43f2011c03f02ee058401e906107060094011803b20e601b49be807186b60d3a036c011004a48840b3803d013a14fc20e85d906260d641ae819a807b00940c9922100de407448d87450b9a0a441fa819901c61024800403ba0c20e0c008809d004600ec3408244807741841c68383007e05dc0b0802500de00ec16983f28077009491085cd06124edc2a04023807e05dc0b08025004601ba012c029013a))) (q (q (ReplayFast.packedGroup 6 0x82c04b82148027000c16b801900123c34001802108ae05e40ed80348013000c16b80210032001c21480090032074c00c80070042000c16b80130482008c23390c9232e14ec1398635004a00bc03a8f1f05d6001c1208f23004e036c6e4402f8852001c0348ef30d0a009a012c42900060b5c00c8007004a01a43438eea804b0064003802100060b5c00982410046465c29d8467219209cc2148025004e3c6a012c6890049009e78f8f230e0a1bcc5ad842d085e2d9443a8b70804710a400182d7003200e2009c62b00060b5c00c80230026009c9c780630d0e19fc77e82eb1e3d009e009802300060b5c00c846721923c7c0e982eb00f2006400182d70c6a18c423390c900e23c7c009864b08520bac34380648027008c318863500060b5c0108019000e03cc01390a108ce122425290c91e2a3c7c03886851e46004c22680a71b8a074c11f824c80270b5c01390a1094a3c548cb85270912119c3188013000e016c90d8e05099a11d43f38fe3103a1a5436186490cd607b46e5934f1de9009e3158429271e018c05d8dc70d0a1a1c01e80db1e45008e214800305ae008400c8007001300dc01c4003804e028400180ff0a2e0c04004866b230a18c43d64009804e000c050802101fe4aa400c8007059a10d2001c009005e04dc01380a12022008400c800700060a54152806a800700bc01380a10042000c8de80a10032001c0e583010109000e03b8009005e04dc0108027014200cc00c8007027a0ffc011832b0082000c345866903920784336832101f2010c27d4023801200bc09b8669005e002401381eb01f2028403b87ff0866108c32d81cd0602008a001c0a10656077c3458003008a19b402884a508fd01de004802f026e009c05090110042002c36892b3054e02c419a83fb017a0bb403b811d0cd215ac27284f9040d01de09b8319014100be0108027014200cc017406b827a012603583f280670064003853f00660432017c049004e0284808831b005e002415a86c08093009c050901100420064003832f027a0124035c30b0621012601380a1065e04f40108019000e0f24144402f804e0024309861508da4324211802f0012184c30a846d004e1d4c0598077014100be05090110636185401090e7027a0ffc197867b054a022a004c027014240440108019000e003c80988d103fe0124004806b00a200bc2ad88b9011a17b404c831b0d8201048e480fa805f14242288093005d01ae28484510142024c468885309ea0bbc1e48207030a4902017c02f07e900260138019000e008400780930012008e2f1857b1ebd002605080090602031c0114049804e14242288093003601ac95380490ab61cc2024c207058e109a012c0250d0a012203cc019000e03047754065803201943358efe80d3001c07e40659e0218c4012403da72e0092017c20702f64902013c019004e0f2c78c80190d0e10ec77d40278032020401080191e42027c31791690d1e3c74335853b00360562010c0190022009c04e80210e3200ba01ccf190c563c32017c44d1d7e3a8c00d862b1d3d0086013809d00220064010802f089a0be405b402f804e027400c87188043009c04e8019004200440798685034202a433f94670cd6113478f8007014e3c6c2658007014e4e940e94021804e027400c80210572027a010c02f091200843358027013a00640d08f15002211340038059007202a477793e70fde1c9c38f8f1a807300640088027013a0862017c027013a00648b4809e80431054013809d0042115486492490169009e0088019000e045401781d100fe06b40328611004e47b407f8517255206a41878301225200e401e8047054a1b2480a868b0087405c2f686f0807b0cbc36482a507ce00f415986850b561ae42fb40399fd2040c8674027805e0194308807f002200640138f1f05ea01e405480390d0e010a01cc019004e00bc032861303a21b5c04f803900ca184c0e88115035a0ffc00882b90d1e01a422a916903d21924800906b206e0412032c41500ca081c89c40798022006410c402f812a1a1404a8687003200bc0138f1f00f2045400880a90e0e010e05180430155028e003839d0b56519c05180cb1d363bcc1b981fc81970dc461b86f31e3502ee00380ba8147519c2d5800701463baa04ac02f00f2025410583b1042213cc96c40a3800e0e740518c370de63bfa017c11523da4044017808f07fe46ec24f400986020022063c13d0e05030e71f80c1846a3bbc050868706023cfc07f874e8177511477640b1814247ac0c7830101fe073480583c5206e02f421191ed005e468a053ce3f00323bba051c37106ea3a7200ad2b3002a0f2499183f280ef19dc1668076813b47b400a409b8c420f240e440958ad2026a047c3c90245021604781c903964ab421a905b07fe45ca03ec29305460fca02dc0592436363a027c70b0455012e003804b278a02140e7804f0559012e042804b0c0d013e34380208097031400381cf0ec2012c051804f26620e3c12991108097001c0e7807d278a1d8404a807d278a001c01581cf00964cc4888809d0ed1012e025805b01d23ae204ec09d04a24b6c158407d80fa1e8a04ec007039e1d8404a802b266244443b4907b04a2029c1584095800e18cc7ad808581d6016a03ec639000d016e72e804b8c66001a020c7bf0bfd0026195845a800f) (ReplayFast.packedGroup 6 0x8140e3803100164694151862123da09ec8f58003066a001c11e912b0cea00cc6f080450092013a022cd7d01de35fa019c033087a00040224049887a110c022c01100410106001803d0d0e097402080e7008718a473040418c561cc49e48154807b000c2994039800200e40374033800e08ac0f98797081a488a018c003006200cc01e800706ae49d41008351038e002c8d2843d0cb209ec11e818f04561e5c3ec800d0832149c355816e807b000c0c785328067002c0c78003282a14ca018c2012256063c0058003006214ca00fc13d07f6404400f8301262200ca01dc0030bd100e69e480208053063c19982fd0135006e0c78205234a505419588570c420bf40e34019806a000c0158e3b005609fa004c225000f00e400d8029000e00ec00c80091e9100ee2928607003700a4003801b007218dc044401b80520094003801900361a2401581cf0076113401e82290d061a1c1678059047a18dc1e58e611f7e3f0433582f11f6a1bcc0c4403d81a6001a01dc029000e0064074824e807300a401c8007000618dc1248285000d006e00d804a807300e401480091b3a00ec00384db055900260148007039e002201dc007039e00240008091004100e60148001004200e400d8003009500e600380390002073c01d80030012390c07380211d16083473e403b8d0e1a0c003803903de00ec3be80030c6e39849028fbe8077001c2ed87d9000e1a0c01d80030c6e4fd47308fbf233e05c201dc007039e0f2a01cc007006f00ac01ac00307dd00a61ec86871e7e1d3c0148ec900563bbc3438f3f0f5e003c31a802080670cec199402f91a208040ff800f152a01040ab817c805b003c046806d034900a61ec868703720284224802780060ba2012c0010041001600281328047063c3e782fd011d008600187a2800b028413c80050406007c95a938d00fa04440f1401d8c421a14111401386c60282008c0a1040a020c8eb92ba801b03ac001850a80130004001869107b618cc001800900361912004c02b0f350006000863900190006000800901420044343867f040a10a400192ad03960c549748351098e1b02000c639000e002405080110d0e19fc10280030f5e072c0d3800100164ab4342888b062a03ec1fe826f25d21b0408b92450b4a13a40a540118c6a000c24d40098f42000e0108003033a000c008831d0041000e0048011000600a4050401181e2000e00885e300050046004801300061dcc31880a101fe0c2c0e8801d002246ca00ec0090026000c3b986310c6a028407f830b01de3a54748867301f5004605080150d91000e0018011003a3d2400480a100061a1c18080ff00bd007600980090142000c7a3868706023dbc07f86291ed900460098011003a4612010c01d0026461200ec01300120284343830101fe1d5a008c00901420044343830101fe062a008c0090c62073c0038f5b1e5a00446e8800901420c7407f830f1eba002401086350c56008c3688e0b1b3a002401080a1063a4aa411e81d10f5e009407f82e701e6110c69b801d0a4e041c0b48413092a087200ec0bf08321f4c3ea87d70e661cf47e6882725720074899805d04561a5c1a58493076a06aa011ceab01421a1c18080ff1d81004600480a10022008c07f8301005a009c755402d8022180c00480a1004600a607f83010729009e0088602804b028449b893b24e9008e00480a10046004401387ce8047002400880a1004a008a013c009004a0282011c00901420ffc011861f262219f2011c01100461a0c1fc402380120284008802300064c7c012c30107f1005615280148047008400480a12002063c1fc402185ae0022009c0090026007c10983f8803f028418090a880270024050800f0f5e178c00986270c52000c00480211eb6007c7af40138012003c001802101421ebc0098f56803f003c050913b030e008c1fd9251003d008e00780a1227603ec8ea85752449008600780a1031e1a0c1808056803f028409e800f039e001c02481cf000e0284201827504ed004e19c800980260024015801f017201ec01081f1004600940a482d91b523e8c0f785c8804b01ec015877e80470084004801f017200ac00980f1089a004416c8dd88043002400f80b90026006c1e6401f802610a401080090c66015401080f3018600240158021075e004a004c0211dde11f400980250012074c01180f30e323a84043801f1c0a1d7478e848d00c23c8c00880130d0e1a0c1e58f1f08ba19ac6cb802d1e35007e38c8ea11fb6004a004c0f3003e0022012cf15003600a478e401f803e1a1c1e5805306020084009806703a20c42011c003002600847848f2f005618cc05c82d9028100860098003000e00ac3198637004205047bd84710d0e1ba2010c0130042004400386370c66008c012801b0ac100967d080af1d15008e00880070c6e00ac23882d9089a0e5434383ec8043004c00386370056008c00d80211bc6376416c86871ba1008600980230452006c00380210c6e00941e58fa11c4611742468db1033e05c2012c01b004a3a2c00d80ae804b08a400d8021000e18b401582d9091a1a1c0f88e0b1b3a3d5c0cf821c8047001c31b86331f761a1c3d64021800e00ac11480588027008431c80132309008623e8013857a00ea004c08705c5000e004801900060b5c00981951e19004e00182d70026)) (q (ReplayFast.packedGroup 4 0x1400880c480130024050802523d6004c19580230052004401682210d12005606280a1202600bc026816303ae17ac2f692a68027004c050802511a208040ff800f0f5e01cc8d380ad0d160324197801c8027009400780a10f5e23440ff905080230024050901106020cac00f80230621002e0128019001e00d43d78035003200ec00580150022000c00980310bf9004e01a80190076002c00880030026178c7214013801e0314075875a802300440018555002e000c0098e590f761a1c0214017800647ac008801b002e02fc02980330d1a14a42a380eb002618140078687025e029430f80df10fa048414c403380661a0c147403381d6181200dcdad1b0e006c6d580eb1b3a18a4098401b801e006c0758d9c8023003c00191eb0c9600cc21e8011007236ac3138daf2276414201cc44b04b900ce0018033001e031483985fc8067001c121811e80630cac0114015806a006400a8031006500560018033040a1a1c100802523aa03143988329002900ce91280248063081401e400b800e006401a803b00664acc005941523da00c4001802523aa09ec03e85330d0e0bf4172836524e608bc35a814d007100ce01982df007a00cc018800b234a01f417e80030c1100ce018800b008208148d281c722560a8c31080330d0e1a0c02340338082) (q (ReplayFast.packedGroup 1 0x9c001800120260092000c001007e0312000c0010da20312000c00501420004010800f005a182422d868905fa04fc00a40058026028400491ed0da2) (ReplayFast.packedGroup 0 0x3400080b9000d000601380a1037200dc0e9800b0056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30975 : (runProg 6 (evenMask 217) (s30975,get4 s30975 0) p30975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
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
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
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
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h75 h105 h120 h121 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u56 := (R u120 Z2840 120)
  have u128 := (R u120 (R u112 (R u96 Z3310 96) 112) 120)
  have good : Claims4 f s30975 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1017,Z5082,Z1017,Z1017⟩,⟨(R u96 Z1646 96),Z5687,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2461 48),Z7081,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z300,Z4746,Z300,Z300⟩,⟨Z1161,Z5213,Z1161,Z1161⟩,⟨(R Z1919 u97 97),Z6014,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u121 (R u113 Z2924 113) 121),(R (R (R Z7363 u41 41) u75 75) u105 105),(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩⟩,⟨⟨Z501,Z4904,Z501,Z501⟩,⟨Z1341,Z5363,Z1341,Z1341⟩,⟨Z2028,Z6361,Z2028,Z2028⟩,⟨Z3202,Z7584,Z3202,Z3202⟩⟩,⟨⟨Z714,(R Z4990 u127 127),Z714,Z714⟩,⟨Z1501,Z5535,Z1501,Z1501⟩,⟨(R u112 Z2275 112),(R (R Z6724 u41 41) u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3500,(R (R Z7769 u41 41) u105 105),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z172,Z3763,Z172,Z172⟩,⟨Z1040,Z5117,Z1040,Z1040⟩,⟨(R (R Z1760 u66 66) u97 97),Z5720,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2483 112),(R (R Z7155 u41 41) u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z335,(R Z4767 u127 127),Z335,Z335⟩,⟨Z1190,Z5248,Z1190,Z1190⟩,⟨Z1954,Z6102,Z1954,Z1954⟩,⟨(R u121 Z2982 121),(R (R Z7416 u41 41) u105 105),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z567,Z4921,Z567,Z567⟩,⟨Z1382,(R Z5407 u127 127),Z1382,Z1382⟩,⟨(R u120 (R u112 Z2073 112) 120),Z6437,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7616 u41 41) u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z773 u75 75),Z5010,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1519,Z5596,Z1519,Z1519⟩,⟨Z2341,(R (R Z6841 u41 41) u105 105),Z2341,Z2341⟩,⟨Z3533,(R (R Z7801 u41 41) u105 105),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3862,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1102,Z5142,Z1102,Z1102⟩,⟨Z1821,Z5772,Z1821,Z1821⟩,⟨(R u120 Z2671 120),Z7238,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z356,Z4800,Z356,Z356⟩,⟨(R u96 Z1229 96),Z5280,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1973,(R Z6170 u75 75),Z1973,Z1973⟩,⟨(R (R Z3050 u115 115) u127 127),Z7477,(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨(R u9 Z624 9),Z4940,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1418 32),Z5444,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2183 u105 105),(R (R Z6542 u41 41) u105 105),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3380,(R (R Z7672 u41 41) u105 105),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5034,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1557 96),(R Z5624 u127 127),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2363 48),Z6953,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3613,(R (R Z7832 u41 41) u105 105),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3882,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1133,Z5173,Z1133,Z1133⟩,⟨Z1857,(R Z5822 u127 127),Z1857,Z1857⟩,⟨Z2787,(R (R Z7276 u41 41) u105 105),Z2787,Z2787⟩⟩,⟨⟨Z403,Z4854,Z403,Z403⟩,⟨(R u121 Z1287 121),Z5321,(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨Z2009,(R (R (R Z6265 u41 41) u75 75) u105 105),Z2009,Z2009⟩,⟨Z3109,(R (R Z7548 u41 41) u105 105),Z3109,Z3109⟩⟩,⟨⟨(R Z666 u73 73),(R Z4965 u127 127),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1457 96),Z5475,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2239 u75 75) u105 105),Z6610,(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3454,(R (R Z7717 u41 41) u105 105),Z3454,Z3454⟩⟩,⟨⟨Z979,Z5062,Z979,Z979⟩,⟨(R u96 Z1601 96),Z5656,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),(R (R Z7019 u41 41) u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3719,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1022,Z5090,Z1022,Z1022⟩,⟨(R u96 Z1652 96),Z5696,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),Z7119,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z320,Z4751,Z320,Z320⟩,⟨Z1170,Z5220,Z1170,Z1170⟩,⟨Z1924,Z6041,Z1924,Z1924⟩,⟨(R u121 (R u113 Z2937 113) 121),(R Z7369 u75 75),(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩⟩,⟨⟨(R Z508 u73 73),Z4908,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1349,Z5375,Z1349,Z1349⟩,⟨(R u48 Z2035 48),(R (R Z6374 u41 41) u105 105),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3207 u128 128),(R (R Z7590 u41 41) u105 105),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z719,Z4994,Z719,Z719⟩,⟨Z1506,Z5566,Z1506,Z1506⟩,⟨(R u112 Z2285 112),Z6761,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3512,(R (R Z7779 u41 41) u105 105),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z176,Z3816,Z176,Z176⟩,⟨(R (R Z1064 u17 17) u53 53),Z5122,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨(R u51 (R u49 Z2577 49) 51),Z7161,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z342,Z4771,Z342,Z342⟩,⟨Z1194,Z5256,Z1194,Z1194⟩,⟨Z1958,Z6113,Z1958,Z1958⟩,⟨Z2991,(R (R Z7427 u41 41) u105 105),Z2991,Z2991⟩⟩,⟨⟨Z605,Z4926,Z605,Z605⟩,⟨Z1395,Z5423,Z1395,Z1395⟩,⟨Z2156,(R (R Z6465 u41 41) u105 105),Z2156,Z2156⟩,⟨Z3333,Z7628,Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5015,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1523 32),Z5603,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2345,(R (R Z6856 u41 41) u105 105),Z2345,Z2345⟩,⟨Z3559,Z7813,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3870,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1117,Z5148,Z1117,Z1117⟩,⟨Z1831,(R Z5782 u127 127),Z1831,Z1831⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7250 u41 41) u105 105),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z378,Z4805,Z378,Z378⟩,⟨(R u96 Z1238 96),Z5293,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1977,Z6193,Z1977,Z1977⟩,⟨Z3078,(R (R Z7505 u41 41) u105 105),Z3078,Z3078⟩⟩,⟨⟨(R u9 Z631 9),Z4946,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1425 32),Z5449,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2187 u105 105),Z6565,(R Z2187 u105 105),(R Z2187 u105 105)⟩,⟨Z3388,(R (R Z7690 u41 41) u105 105),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5040,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1561 96),Z5632,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2377 112),Z6966,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3617⟩⟩,⟨⟨⟨Z277,Z3886,Z277,Z277⟩,⟨Z1139,Z5184,Z1139,Z1139⟩,⟨Z1865,Z5841,Z1865,Z1865⟩,⟨(R (R (R Z2839 u115 115) u117 117) u127 127),Z7282,(R (R (R Z2839 u115 115) u117 117) u127 127),(R (R (R Z2839 u115 115) u117 117) u127 127)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4861,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1315,Z5342,Z1315,Z1315⟩,⟨Z2015,Z6294,Z2015,Z2015⟩,⟨(R (R Z3131 u53 53) u57 57),Z7555,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z671,Z4971,Z671,Z671⟩,⟨Z1479,Z5489,Z1479,Z1479⟩,⟨(R u48 Z2247 48),(R (R Z6634 u41 41) u105 105),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3460,Z7728,Z3460,Z3460⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5066,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R Z1624 u127 127),Z5665,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2411 48),Z7025,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3739,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1027,Z5096,Z1027,Z1027⟩,⟨Z1712,(R Z5707 u127 127),Z1712,Z1712⟩,⟨(R u112 Z2472 112),(R (R Z7138 u41 41) u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4757,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1178,Z5233,Z1178,Z1178⟩,⟨Z1937,Z6061,Z1937,Z1937⟩,⟨Z2962,(R (R (R Z7379 u41 41) u75 75) u105 105),Z2962,Z2962⟩⟩,⟨⟨(R u9 Z515 9),Z4912,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨Z1354,Z5383,Z1354,Z1354⟩,⟨(R u48 Z2048 48),Z6397,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3225,Z7601,Z3225,Z3225⟩⟩,⟨⟨Z735,Z5000,Z735,Z735⟩,⟨Z1511,Z5575,Z1511,Z1511⟩,⟨Z2295,Z6795,Z2295,Z2295⟩,⟨Z3519,Z7785,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z187,Z3842,Z187,Z187⟩,⟨Z1070,Z5128,Z1070,Z1070⟩,⟨Z1796,Z5738,Z1796,Z1796⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7179 u75 75),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z347,Z4776,Z347,Z347⟩,⟨Z1199,Z5263,Z1199,Z1199⟩,⟨Z1963,Z6133,Z1963,Z1963⟩,⟨Z3006,(R (R Z7454 u41 41) u105 105),Z3006,Z3006⟩⟩,⟨⟨(R Z613 u75 75),Z4930,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R Z1407 u75 75),Z5434,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2162,Z6493,Z2162,Z2162⟩,⟨Z3351,(R (R Z7653 u41 41) u105 105),Z3351,Z3351⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5021,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1533 32),Z5611,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2349 48),(R (R Z6867 u41 41) u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3569,(R (R Z7823 u41 41) u105 105),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z244,Z3874,Z244,Z244⟩,⟨Z1124,(R Z5156 u127 127),Z1124,Z1124⟩,⟨Z1845,Z5800,Z1845,Z1845⟩,⟨(R (R (R Z2756 u50 50) u53 53) u56 56),(R (R Z7258 u41 41) u105 105),(R (R (R Z2756 u50 50) u53 53) u56 56),(R (R (R Z2756 u50 50) u53 53) u56 56)⟩⟩,⟨⟨Z383,Z4817,Z383,Z383⟩,⟨(R u120 (R u96 Z1245 96) 120),Z5304,(R u120 (R u96 Z1245 96) 120),(R u120 (R u96 Z1245 96) 120)⟩,⟨Z1996,(R (R Z6207 u41 41) u105 105),Z1996,Z1996⟩,⟨Z3092,Z7519,Z3092,Z3092⟩⟩,⟨⟨Z647,Z4954,Z647,Z647⟩,⟨(R u96 Z1440 96),Z5458,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2210 u41 41),(R (R Z6574 u41 41) u105 105),(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3432,Z7701,Z3432,Z3432⟩⟩,⟨⟨Z941,(R Z5046 u127 127),Z941,Z941⟩,⟨(R u32 Z1575 32),Z5638,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2387 112),(R (R Z6985 u41 41) u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3632⟩⟩,⟨⟨⟨Z288,Z4736,Z288,Z288⟩,⟨Z1143,Z5196,Z1143,Z1143⟩,⟨Z1871,(R Z5852 u127 127),Z1871,Z1871⟩,⟨(R u120 Z2872 120),(R (R (R Z7313 u41 41) u75 75) u105 105),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4869,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1327,Z5347,Z1327,Z1327⟩,⟨Z2019,Z6310,Z2019,Z2019⟩,⟨(R (R Z3155 u117 117) u127 127),Z7572,(R (R Z3155 u117 117) u127 127),(R (R Z3155 u117 117) u127 127)⟩⟩,⟨⟨Z694,Z4979,Z694,Z694⟩,⟨Z1484,Z5497,Z1484,Z1484⟩,⟨(R u48 Z2254 48),(R (R Z6650 u41 41) u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3465,(R (R Z7741 u41 41) u105 105),Z3465,Z3465⟩⟩,⟨⟨Z993,(R Z5072 u127 127),Z993,Z993⟩,⟨(R u32 Z1634 32),(R Z5671 u127 127),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2432 112),(R Z7053 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨Z160,Z3759,Z160,Z160⟩,⟨Z1031,Z5106,Z1031,Z1031⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5715,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),(R (R Z7145 u41 41) u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z331,Z4761,Z331,Z331⟩,⟨Z1186,Z5238,Z1186,Z1186⟩,⟨Z1948,(R (R Z6074 u41 41) u105 105),Z1948,Z1948⟩,⟨(R u121 Z2973 121),(R (R Z7404 u41 41) u105 105),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z522,Z4916,Z522,Z522⟩,⟨Z1360,Z5397,Z1360,Z1360⟩,⟨(R u112 Z2065 112),Z6417,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3235,(R (R Z7612 u41 41) u105 105),Z3235,Z3235⟩⟩,⟨⟨Z765,Z5004,Z765,Z765⟩,⟨Z1515,Z5589,Z1515,Z1515⟩,⟨Z2330,(R (R Z6822 u41 41) u105 105),Z2330,Z2330⟩,⟨Z3525,(R (R Z7797 u41 41) u105 105),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3858,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1093 u81 81) u117 117),Z5136,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z5746 u127 127),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z7208 u41 41) u105 105),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z351,Z4781,Z351,Z351⟩,⟨(R u32 Z1209 32),Z5272,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1969,Z6154,Z1969,Z1969⟩,⟨(R u121 Z3028 121),(R (R Z7470 u41 41) u105 105),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z618,Z4935,Z618,Z618⟩,⟨(R Z1411 u75 75),Z5438,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2179,Z6525,Z2179,Z2179⟩,⟨Z3359,(R (R Z7668 u41 41) u105 105),Z3359,Z3359⟩⟩,⟨⟨Z883,Z5027,Z883,Z883⟩,⟨(R u96 Z1547 96),Z5618,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2359 48),(R (R (R Z6925 u41 41) u75 75) u105 105),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3589,(R (R Z7827 u41 41) u105 105),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z263,Z3878,Z263,Z263⟩,⟨Z1128,Z5160,Z1128,Z1128⟩,⟨Z1850,(R Z5806 u127 127),Z1850,Z1850⟩,⟨(R u120 Z2775 120),(R (R Z7272 u41 41) u105 105),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z392,Z4833,Z392,Z392⟩,⟨(R u9 Z1257 9),Z5314,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2002,(R Z6253 u75 75),Z2002,Z2002⟩,⟨(R Z3103 u128 128),Z7537,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z654,Z4959,Z654,Z654⟩,⟨(R u96 Z1450 96),Z5467,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2223,Z6597,Z2223,Z2223⟩,⟨Z3437,(R (R Z7713 u41 41) u105 105),Z3437,Z3437⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5057,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u32 Z1581 32),(R Z5646 u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2401,(R (R Z7009 u41 41) u105 105),Z2401,Z2401⟩,Z3639⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4742,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1147,Z5208,Z1147,Z1147⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5879,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R u120 Z2890 120) u128 128),(R Z7331 u75 75),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z475,(R Z4888 u127 127),Z475,Z475⟩,⟨Z1335,Z5354,Z1335,Z1335⟩,⟨Z2023,(R (R Z6322 u41 41) u105 105),Z2023,Z2023⟩,⟨Z3182,Z7579,Z3182,Z3182⟩⟩,⟨⟨Z703,Z4984,Z703,Z703⟩,⟨Z1490,Z5512,Z1490,Z1490⟩,⟨(R u48 Z2261 48),Z6705,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3491,(R (R Z7751 u41 41) u105 105),Z3491,Z3491⟩⟩,⟨⟨Z1010,Z5078,Z1010,Z1010⟩,⟨(R u32 Z1642 32),Z5678,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2456 48),(R Z7062 u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z3710,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z1018,Z5083,Z1018,Z1018⟩,⟨(R u96 Z1648 96),Z5691,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2462 48),(R (R Z7088 u41 41) u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z308,Z4748,Z308,Z308⟩,⟨Z1162,Z5214,Z1162,Z1162⟩,⟨(R (R Z1920 u97 97) u117 117),Z6022,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u121 (R u113 Z2928 113) 121),(R Z7364 u75 75),(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩⟩,⟨⟨Z504,Z4905,Z504,Z504⟩,⟨Z1343,Z5367,Z1343,Z1343⟩,⟨Z2029,Z6365,Z2029,Z2029⟩,⟨Z3204,Z7586,Z3204,Z3204⟩⟩,⟨⟨Z715,Z4991,Z715,Z715⟩,⟨Z1502,Z5537,Z1502,Z1502⟩,⟨(R u112 Z2279 112),Z6750,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3508,(R (R Z7776 u41 41) u105 105),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z173,Z3764,Z173,Z173⟩,⟨Z1041,Z5118,Z1041,Z1041⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5723,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2485 112),(R (R Z7156 u41 41) u105 105),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z336,Z4768,Z336,Z336⟩,⟨Z1191,Z5249,Z1191,Z1191⟩,⟨Z1955,(R Z6105 u75 75),Z1955,Z1955⟩,⟨Z2984,Z7417,Z2984,Z2984⟩⟩,⟨⟨Z588,Z4922,Z588,Z588⟩,⟨Z1383,(R Z5411 u127 127),Z1383,Z1383⟩,⟨(R u112 Z2074 112),Z6445,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3318,(R (R Z7617 u41 41) u105 105),Z3318,Z3318⟩⟩,⟨⟨Z774,(R Z5011 u127 127),Z774,Z774⟩,⟨(R u32 Z1520 32),(R Z5597 u127 127),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2342 u105 105),(R (R Z6849 u41 41) u105 105),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3536,(R (R Z7802 u41 41) u105 105),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3866,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1105,Z5143,Z1105,Z1105⟩,⟨Z1822,(R Z5773 u127 127),Z1822,Z1822⟩,⟨(R u120 Z2672 120),(R (R Z7241 u41 41) u105 105),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z357,Z4801,Z357,Z357⟩,⟨(R u96 Z1232 96),Z5283,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1974,Z6174,Z1974,Z1974⟩,⟨Z3052,(R (R Z7494 u41 41) u105 105),Z3052,Z3052⟩⟩,⟨⟨(R u9 Z625 9),Z4941,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1419 32),Z5445,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2184 u105 105),(R (R Z6543 u41 41) u105 105),(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨Z3382,Z7676,Z3382,Z3382⟩⟩,⟨⟨Z920,(R Z5035 u127 127),Z920,Z920⟩,⟨(R u96 Z1558 96),Z5626,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),Z6959,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3614,Z7838,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3883,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1134,Z5176,Z1134,Z1134⟩,⟨Z1858,Z5826,Z1858,Z1858⟩,⟨(R u51 Z2804 51),(R (R Z7277 u41 41) u105 105),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z404,Z4857,Z404,Z404⟩,⟨(R u121 Z1293 121),(R Z5326 u127 127),(R u121 Z1293 121),(R u121 Z1293 121)⟩,⟨Z2010,(R (R (R Z6266 u41 41) u75 75) u105 105),Z2010,Z2010⟩,⟨Z3115,(R (R Z7549 u41 41) u105 105),Z3115,Z3115⟩⟩,⟨⟨(R Z667 u73 73),Z4966,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1458 96),(R Z5480 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2241 u75 75) u105 105),Z6617,(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3455,Z7719,Z3455,Z3455⟩⟩,⟨⟨(R Z983 u81 81),Z5063,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1603 96),Z5657,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2406 48),(R (R Z7020 u41 41) u105 105),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3721,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,Z5092,Z1023,Z1023⟩,⟨(R u96 Z1653 96),(R Z5697 u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2467 48),(R (R Z7121 u41 41) u105 105),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4752,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1173,Z5225,Z1173,Z1173⟩,⟨Z1930,Z6042,Z1930,Z1930⟩,⟨(R u121 (R Z2942 u105 105) 121),(R (R (R Z7370 u41 41) u75 75) u105 105),(R u121 (R Z2942 u105 105) 121),(R u121 (R Z2942 u105 105) 121)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4909,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1350,Z5376,Z1350,Z1350⟩,⟨(R u48 Z2039 48),Z6381,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3208 u128 128),Z7597,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z720,Z4995,Z720,Z720⟩,⟨Z1507,Z5567,Z1507,Z1507⟩,⟨(R u112 Z2286 112),(R (R (R Z6772 u41 41) u75 75) u105 105),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3514,(R (R Z7780 u41 41) u105 105),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z184,Z3817,Z184,Z184⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5125,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1770,Z5733,Z1770,Z1770⟩,⟨(R u51 (R u49 Z2578 49) 51),Z7168,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨Z343,Z4773,Z343,Z343⟩,⟨Z1195,Z5258,Z1195,Z1195⟩,⟨Z1959,Z6114,Z1959,Z1959⟩,⟨(R Z2998 u114 114),(R (R Z7437 u41 41) u105 105),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z606,Z4927,Z606,Z606⟩,⟨Z1397,Z5431,Z1397,Z1397⟩,⟨(R Z2157 u41 41),(R (R Z6466 u41 41) u105 105),(R Z2157 u41 41),(R Z2157 u41 41)⟩,⟨Z3335,Z7634,Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5016,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1530 32),Z5606,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2346 u105 105),(R (R Z6863 u41 41) u105 105),(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3561,(R (R Z7818 u41 41) u105 105),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3871,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1119,Z5150,Z1119,Z1119⟩,⟨Z1834,(R Z5788 u127 127),Z1834,Z1834⟩,⟨Z2734,Z7253,Z2734,Z2734⟩⟩,⟨⟨Z379,Z4807,Z379,Z379⟩,⟨(R u96 Z1241 96),Z5296,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1989,Z6202,Z1989,Z1989⟩,⟨Z3080,Z7512,Z3080,Z3080⟩⟩,⟨⟨Z634,(R Z4951 u127 127),Z634,Z634⟩,⟨(R u32 Z1430 32),(R Z5453 u127 127),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2189,Z6569,Z2189,Z2189⟩,⟨Z3394,Z7695,Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z5041 u127 127),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1572,Z5633,Z1572,Z1572⟩,⟨(R u112 Z2378 112),Z6967,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3618⟩⟩,⟨⟨⟨Z281,Z4733,Z281,Z281⟩,⟨Z1140,Z5185,Z1140,Z1140⟩,⟨Z1866,(R Z5842 u127 127),Z1866,Z1866⟩,⟨(R u120 Z2867 120),Z7292,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4863,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1316,Z5343,Z1316,Z1316⟩,⟨Z2016,Z6302,Z2016,Z2016⟩,⟨(R u121 Z3137 121),Z7567,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z676,Z4973,Z676,Z676⟩,⟨Z1480,Z5492,Z1480,Z1480⟩,⟨(R u48 Z2248 48),(R (R Z6641 u41 41) u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3462,(R (R Z7734 u41 41) u105 105),Z3462,Z3462⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5067,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u32 Z1630 32),Z5666,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2428 112),Z7032,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨Z141,Z3741,Z141,Z141⟩,⟨Z1028,(R Z5101 u127 127),Z1028,Z1028⟩,⟨Z1723,Z5710,Z1723,Z1723⟩,⟨(R u112 Z2473 112),Z7139,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z328,Z4758,Z328,Z328⟩,⟨Z1180,Z5235,Z1180,Z1180⟩,⟨Z1942,Z6063,Z1942,Z1942⟩,⟨Z2965,(R (R (R Z7380 u41 41) u75 75) u105 105),Z2965,Z2965⟩⟩,⟨⟨(R u9 Z516 9),Z4913,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨Z1355,Z5384,Z1355,Z1355⟩,⟨(R u112 Z2058 112),Z6409,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3232,Z7603,Z3232,Z3232⟩⟩,⟨⟨Z747,(R Z5001 u127 127),Z747,Z747⟩,⟨Z1512,Z5579,Z1512,Z1512⟩,⟨Z2315,(R (R Z6799 u41 41) u105 105),Z2315,Z2315⟩,⟨Z3521,Z7789,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3847,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1089 u81 81),Z5129,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1798,Z5741,Z1798,Z1798⟩,⟨(R u51 (R u49 Z2588 49) 51),(R (R (R Z7181 u41 41) u75 75) u105 105),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z348,Z4777,Z348,Z348⟩,⟨Z1200,Z5266,Z1200,Z1200⟩,⟨Z1966,Z6138,Z1966,Z1966⟩,⟨(R u51 Z3008 51),(R (R Z7461 u41 41) u105 105),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R Z614 u75 75),Z4931,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1408,Z5435,Z1408,Z1408⟩,⟨Z2176,(R (R Z6505 u41 41) u105 105),Z2176,Z2176⟩,⟨Z3352,Z7658,Z3352,Z3352⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5022,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1534 32),Z5612,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2350 48),(R (R Z6868 u41 41) u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3572,(R (R Z7824 u41 41) u105 105),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1125,Z5157,Z1125,Z1125⟩,⟨Z1846,(R Z5801 u127 127),Z1846,Z1846⟩,⟨(R (R (R Z2757 u50 50) u53 53) u56 56),Z7259,(R (R (R Z2757 u50 50) u53 53) u56 56),(R (R (R Z2757 u50 50) u53 53) u56 56)⟩⟩,⟨⟨Z385,Z4827,Z385,Z385⟩,⟨(R u120 (R u96 Z1247 96) 120),Z5305,(R u120 (R u96 Z1247 96) 120),(R u120 (R u96 Z1247 96) 120)⟩,⟨Z1997,(R Z6234 u75 75),Z1997,Z1997⟩,⟨(R Z3099 u128 128),(R (R Z7524 u41 41) u105 105),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z648,Z4956,Z648,Z648⟩,⟨(R u96 Z1444 96),Z5462,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2211 u41 41),Z6577,(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3433,Z7703,Z3433,Z3433⟩⟩,⟨⟨(R u51 Z943 51),Z5049,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u32 Z1576 32),Z5641,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2388 112),Z6987,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3633⟩⟩,⟨⟨⟨Z289,Z4737,Z289,Z289⟩,⟨Z1144,Z5198,Z1144,Z1144⟩,⟨Z1873,Z5855,Z1873,Z1873⟩,⟨(R u120 Z2873 120),(R Z7316 u75 75),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z459,Z4871,Z459,Z459⟩,⟨Z1328,(R Z5351 u127 127),Z1328,Z1328⟩,⟨Z2020,Z6313,Z2020,Z2020⟩,⟨Z3163,Z7573,Z3163,Z3163⟩⟩,⟨⟨Z695,Z4980,Z695,Z695⟩,⟨Z1485,(R Z5498 u127 127),Z1485,Z1485⟩,⟨(R u48 Z2255 48),Z6658,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3467,(R (R Z7748 u41 41) u105 105),Z3467,Z3467⟩⟩,⟨⟨Z999,Z5073,Z999,Z999⟩,⟨(R u32 Z1637 32),Z5672,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2434 112),(R Z7057 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨Z161,Z3760,Z161,Z161⟩,⟨Z1035,Z5107,Z1035,Z1035⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z5716 u127 127),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2478 112),(R (R Z7152 u41 41) u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z332,Z4762,Z332,Z332⟩,⟨Z1187,Z5240,Z1187,Z1187⟩,⟨Z1950,Z6081,Z1950,Z1950⟩,⟨(R u121 Z2975 121),Z7411,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u9 Z524 9),Z4918,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨Z1374,Z5398,Z1374,Z1374⟩,⟨(R u112 Z2067 112),Z6418,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3236,(R (R Z7613 u41 41) u105 105),Z3236,Z3236⟩⟩,⟨⟨Z766,Z5005,Z766,Z766⟩,⟨Z1516,Z5590,Z1516,Z1516⟩,⟨Z2331,Z6830,Z2331,Z2331⟩,⟨Z3528,(R (R Z7798 u41 41) u105 105),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3859,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1094 u81 81) u117 117),(R Z5137 u127 127),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R (R Z1817 u97 97) u115 115),Z5759,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨Z2628,(R (R Z7220 u41 41) u105 105),Z2628,Z2628⟩⟩,⟨⟨Z352,Z4782,Z352,Z352⟩,⟨(R u32 Z1212 32),Z5277,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1970,Z6162,Z1970,Z1970⟩,⟨(R u121 Z3029 121),(R (R Z7472 u41 41) u105 105),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u9 Z619 9),(R Z4936 u127 127),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R Z1412 u75 75),Z5440,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2180,Z6529,Z2180,Z2180⟩,⟨Z3372,(R (R Z7669 u41 41) u105 105),Z3372,Z3372⟩⟩,⟨⟨Z894,(R Z5028 u127 127),Z894,Z894⟩,⟨(R u96 Z1548 96),Z5619,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),(R (R Z6939 u41 41) u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3591,(R (R Z7828 u41 41) u105 105),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z267,Z3879,Z267,Z267⟩,⟨Z1129,Z5163,Z1129,Z1129⟩,⟨Z1852,Z5809,Z1852,Z1852⟩,⟨(R u120 Z2776 120),(R (R Z7273 u41 41) u105 105),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z398,(R Z4837 u127 127),Z398,Z398⟩,⟨(R (R Z1276 u17 17) u57 57),Z5315,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2004,(R Z6254 u75 75),Z2004,Z2004⟩,⟨(R Z3104 u128 128),(R (R Z7539 u41 41) u105 105),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z658,Z4960,Z658,Z658⟩,⟨(R u96 Z1451 96),Z5471,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2232,(R (R Z6601 u41 41) u105 105),Z2232,Z2232⟩,⟨Z3439,(R (R Z7714 u41 41) u105 105),Z3439,Z3439⟩⟩,⟨⟨Z967,Z5058,Z967,Z967⟩,⟨(R u32 Z1582 32),(R Z5652 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),(R (R Z7016 u41 41) u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3641⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4743,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1148,Z5209,Z1148,Z1148⟩,⟨Z1899,Z5951,Z1899,Z1899⟩,⟨(R (R u120 Z2891 120) u128 128),(R (R (R Z7336 u41 41) u75 75) u105 105),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z478,Z4892,Z478,Z478⟩,⟨Z1336,Z5356,Z1336,Z1336⟩,⟨Z2025,Z6349,Z2025,Z2025⟩,⟨Z3184,(R (R Z7581 u41 41) u105 105),Z3184,Z3184⟩⟩,⟨⟨Z704,Z4985,Z704,Z704⟩,⟨Z1497,Z5515,Z1497,Z1497⟩,⟨(R u112 Z2269 112),Z6714,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3493,(R (R Z7752 u41 41) u105 105),Z3493,Z3493⟩⟩,⟨⟨Z1014,Z5079,Z1014,Z1014⟩,⟨(R u96 Z1643 96),(R Z5679 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),Z7070,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z3715,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1019,(R Z5087 u127 127),Z1019,Z1019⟩,⟨(R u96 Z1649 96),(R Z5692 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2464 48),(R (R Z7100 u41 41) u105 105),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z309,Z4749,Z309,Z309⟩,⟨Z1164,Z5215,Z1164,Z1164⟩,⟨(R (R Z1922 u97 97) u117 117),Z6026,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u121 (R u113 Z2930 113) 121),(R Z7367 u75 75),(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4906,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1347,Z5368,Z1347,Z1347⟩,⟨Z2030,Z6370,Z2030,Z2030⟩,⟨(R Z3205 u128 128),Z7587,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z716,Z4992,Z716,Z716⟩,⟨Z1503,Z5552,Z1503,Z1503⟩,⟨(R u112 Z2280 112),Z6753,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3509,(R (R Z7777 u41 41) u105 105),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z174,Z3810,Z174,Z174⟩,⟨Z1042,Z5120,Z1042,Z1042⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z5724 u127 127),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R (R u112 Z2487 112) u128 128),(R (R Z7157 u41 41) u105 105),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩⟩,⟨⟨Z340,Z4769,Z340,Z340⟩,⟨Z1192,Z5251,Z1192,Z1192⟩,⟨Z1956,(R Z6106 u75 75),Z1956,Z1956⟩,⟨Z2985,Z7419,Z2985,Z2985⟩⟩,⟨⟨Z590,Z4923,Z590,Z590⟩,⟨Z1385,Z5418,Z1385,Z1385⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6454,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨Z3322,Z7619,Z3322,Z3322⟩⟩,⟨⟨(R Z775 u75 75),Z5012,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1521 32),Z5598,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2343 u105 105),Z6853,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3540,Z7804,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3868,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1107,Z5146,Z1107,Z1107⟩,⟨Z1824,Z5777,Z1824,Z1824⟩,⟨(R u120 Z2673 120),Z7242,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z365,Z4803,Z365,Z365⟩,⟨(R u96 Z1235 96),(R Z5284 u127 127),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1975,Z6178,Z1975,Z1975⟩,⟨Z3073,Z7495,Z3073,Z3073⟩⟩,⟨⟨Z628,Z4943,Z628,Z628⟩,⟨(R u32 Z1420 32),Z5447,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2185 u105 105),Z6549,(R Z2185 u105 105),(R Z2185 u105 105)⟩,⟨Z3384,Z7680,Z3384,Z3384⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5036,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1559 96),Z5630,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),(R (R Z6964 u41 41) u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3615,Z7842,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z275,Z3884,Z275,Z275⟩,⟨Z1137,(R Z5177 u127 127),Z1137,Z1137⟩,⟨Z1859,(R Z5837 u127 127),Z1859,Z1859⟩,⟨Z2807,Z7280,Z2807,Z2807⟩⟩,⟨⟨Z405,(R Z4858 u127 127),Z405,Z405⟩,⟨(R (R Z1301 u73 73) u81 81),Z5331,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2013,(R Z6289 u75 75),Z2013,Z2013⟩,⟨Z3121,(R (R Z7550 u41 41) u105 105),Z3121,Z3121⟩⟩,⟨⟨(R Z669 u73 73),Z4969,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1466,Z5486,Z1466,Z1466⟩,⟨Z2242,Z6625,Z2242,Z2242⟩,⟨Z3456,Z7720,Z3456,Z3456⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5064,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1604 96),Z5658,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2407 48),(R (R Z7021 u41 41) u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3733,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1024,Z5093,Z1024,Z1024⟩,⟨(R u96 Z1655 96),Z5700,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2469 48),Z7122,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4753,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1175,Z5226,Z1175,Z1175⟩,⟨Z1931,Z6045,Z1931,Z1931⟩,⟨Z2946,(R (R (R Z7377 u41 41) u75 75) u105 105),Z2946,Z2946⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4910,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1351,(R Z5381 u127 127),Z1351,Z1351⟩,⟨(R u48 Z2041 48),Z6389,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3210 u128 128),(R (R Z7598 u41 41) u105 105),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z721,Z4996,Z721,Z721⟩,⟨Z1508,Z5570,Z1508,Z1508⟩,⟨(R u112 Z2287 112),(R (R Z6786 u41 41) u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3515,(R (R Z7781 u41 41) u105 105),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z185,Z3823,Z185,Z185⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z5126 u127 127),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u51 Z1771 51),Z5736,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u51 (R u49 Z2579 49) 51),Z7172,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨Z344,Z4774,Z344,Z344⟩,⟨Z1197,Z5259,Z1197,Z1197⟩,⟨Z1960,Z6118,Z1960,Z1960⟩,⟨Z2999,Z7443,Z2999,Z2999⟩⟩,⟨⟨Z607,Z4928,Z607,Z607⟩,⟨Z1401,Z5432,Z1401,Z1401⟩,⟨(R Z2158 u41 41),Z6474,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z3337,(R (R Z7636 u41 41) u105 105),Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5019,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1531 32),(R Z5607 u127 127),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2347 u105 105),(R (R Z6864 u41 41) u105 105),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3564,(R (R Z7819 u41 41) u105 105),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3872,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1121,Z5151,Z1121,Z1121⟩,⟨Z1839,Z5796,Z1839,Z1839⟩,⟨Z2754,Z7255,Z2754,Z2754⟩⟩,⟨⟨Z380,Z4811,Z380,Z380⟩,⟨(R u120 (R u96 Z1242 96) 120),Z5298,(R u120 (R u96 Z1242 96) 120),(R u120 (R u96 Z1242 96) 120)⟩,⟨Z1990,(R (R Z6205 u41 41) u105 105),Z1990,Z1990⟩,⟨Z3081,(R (R Z7515 u41 41) u105 105),Z3081,Z3081⟩⟩,⟨⟨(R u9 Z637 9),Z4952,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1431 32),Z5454,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2199,Z6570,Z2199,Z2199⟩,⟨Z3395,(R (R Z7698 u41 41) u105 105),Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5042,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1573 32),Z5636,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2385 112),(R (R Z6975 u41 41) u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3619⟩⟩,⟨⟨⟨Z282,Z4734,Z282,Z282⟩,⟨Z1141,(R Z5186 u127 127),Z1141,Z1141⟩,⟨Z1869,Z5845,Z1869,Z1869⟩,⟨(R u120 Z2869 120),(R (R (R Z7300 u41 41) u75 75) u105 105),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4866,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1317,Z5345,Z1317,Z1317⟩,⟨Z2017,Z6306,Z2017,Z2017⟩,⟨(R u121 Z3138 121),Z7569,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z692,Z4974,Z692,Z692⟩,⟨Z1481,(R Z5493 u127 127),Z1481,Z1481⟩,⟨(R u48 Z2249 48),(R (R Z6642 u41 41) u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3463,Z7735,Z3463,Z3463⟩⟩,⟨⟨Z989,Z5068,Z989,Z989⟩,⟨(R u32 Z1632 32),Z5667,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2429 112),(R Z7037 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨Z158,Z3756,Z158,Z158⟩,⟨Z1029,Z5104,Z1029,Z1029⟩,⟨(R (R Z1734 u2 2) u33 33),Z5711,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2474 112),Z7141,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z329,Z4759,Z329,Z329⟩,⟨Z1181,Z5236,Z1181,Z1181⟩,⟨Z1943,Z6065,Z1943,Z1943⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7381 u41 41) u75 75) u105 105),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z518,Z4914,Z518,Z518⟩,⟨Z1356,Z5385,Z1356,Z1356⟩,⟨(R u112 Z2061 112),Z6413,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3233,(R (R Z7605 u41 41) u105 105),Z3233,Z3233⟩⟩,⟨⟨Z748,Z5002,Z748,Z748⟩,⟨Z1513,Z5587,Z1513,Z1513⟩,⟨(R Z2318 u41 41),Z6803,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3522,Z7792,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3848,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R Z1090 u81 81) u117 117),Z5131,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5744,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7182 u75 75),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z349,Z4778,Z349,Z349⟩,⟨(R u32 Z1203 32),(R Z5267 u127 127),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1967,(R (R Z6142 u41 41) u105 105),Z1967,Z1967⟩,⟨(R u51 Z3016 51),(R (R Z7468 u41 41) u105 105),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R Z616 u75 75),Z4932,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R Z1409 u75 75),Z5436,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2177,(R (R Z6506 u41 41) u105 105),Z2177,Z2177⟩,⟨Z3353,(R (R Z7660 u41 41) u105 105),Z3353,Z3353⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5023,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1535 32),Z5615,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2351 48),(R (R Z6894 u41 41) u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3575,(R (R Z7825 u41 41) u105 105),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z261,Z3876,Z261,Z261⟩,⟨Z1126,Z5158,Z1126,Z1126⟩,⟨Z1847,Z5802,Z1847,Z1847⟩,⟨(R (R Z2759 u50 50) u53 53),Z7263,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z386,Z4828,Z386,Z386⟩,⟨Z1254,(R Z5306 u127 127),Z1254,Z1254⟩,⟨Z1998,(R Z6238 u75 75),Z1998,Z1998⟩,⟨(R Z3100 u128 128),(R (R Z7532 u41 41) u105 105),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z652,Z4957,Z652,Z652⟩,⟨(R u96 Z1445 96),(R Z5463 u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2212 u41 41),Z6586,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3434,(R (R Z7705 u41 41) u105 105),Z3434,Z3434⟩⟩,⟨⟨(R u51 Z945 51),(R Z5050 u127 127),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u32 Z1578 32),(R Z5642 u127 127),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),(R (R Z6994 u41 41) u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3635⟩⟩,⟨⟨⟨Z293,Z4738,Z293,Z293⟩,⟨Z1145,Z5202,Z1145,Z1145⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z5862 u127 127),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u120 Z2876 120),(R Z7320 u75 75),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z471,Z4883,Z471,Z471⟩,⟨Z1330,Z5352,Z1330,Z1330⟩,⟨Z2021,Z6317,Z2021,Z2021⟩,⟨Z3164,Z7574,Z3164,Z3164⟩⟩,⟨⟨Z697,Z4981,Z697,Z697⟩,⟨Z1486,Z5501,Z1486,Z1486⟩,⟨(R u48 Z2259 48),Z6694,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3488,(R (R Z7749 u41 41) u105 105),Z3488,Z3488⟩⟩,⟨⟨Z1002,Z5074,Z1002,Z1002⟩,⟨(R u32 Z1639 32),Z5673,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2436 112),(R Z7059 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3761,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1036,Z5115,Z1036,Z1036⟩,⟨Z1749,Z5718,Z1749,Z1749⟩,⟨(R u112 Z2480 112),(R (R Z7153 u41 41) u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z333,Z4763,Z333,Z333⟩,⟨Z1188,Z5241,Z1188,Z1188⟩,⟨Z1951,Z6097,Z1951,Z1951⟩,⟨(R u121 Z2978 121),Z7412,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u9 Z525 9),Z4919,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨Z1375,(R Z5402 u127 127),Z1375,Z1375⟩,⟨(R u120 (R u112 Z2070 112) 120),(R (R Z6422 u41 41) u105 105),(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7614 u41 41) u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z771 u75 75),Z5006,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1517,Z5591,Z1517,Z1517⟩,⟨Z2336,(R (R Z6832 u41 41) u105 105),Z2336,Z2336⟩,⟨Z3530,(R (R Z7799 u41 41) u105 105),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3860,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,Z5138,Z1095,Z1095⟩,⟨Z1818,Z5761,Z1818,Z1818⟩,⟨(R u51 Z2637 51),Z7226,(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨Z353,Z4790,Z353,Z353⟩,⟨(R u32 Z1215 32),Z5278,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1971,Z6165,Z1971,Z1971⟩,⟨Z3035,(R (R Z7473 u41 41) u105 105),Z3035,Z3035⟩⟩,⟨⟨Z621,Z4937,Z621,Z621⟩,⟨Z1413,Z5441,Z1413,Z1413⟩,⟨Z2181,Z6530,Z2181,Z2181⟩,⟨Z3375,(R (R Z7670 u41 41) u105 105),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5029,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1549 96),Z5620,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2361 48),Z6946,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3595,(R (R Z7829 u41 41) u105 105),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3880,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1130,(R Z5164 u127 127),Z1130,Z1130⟩,⟨Z1854,(R Z5816 u127 127),Z1854,Z1854⟩,⟨Z2780,(R (R Z7274 u41 41) u105 105),Z2780,Z2780⟩⟩,⟨⟨Z400,Z4839,Z400,Z400⟩,⟨Z1281,Z5318,Z1281,Z1281⟩,⟨Z2006,(R Z6257 u75 75),Z2006,Z2006⟩,⟨Z3105,(R (R Z7546 u41 41) u105 105),Z3105,Z3105⟩⟩,⟨⟨Z660,Z4961,Z660,Z660⟩,⟨(R u96 Z1452 96),(R Z5472 u127 127),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2237 u75 75) u105 105),Z6606,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3451,(R (R Z7715 u41 41) u105 105),Z3451,Z3451⟩⟩,⟨⟨Z968,Z5059,Z968,Z968⟩,⟨(R u96 Z1599 96),Z5653,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),(R (R Z7017 u41 41) u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3653⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4744,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1151,Z5211,Z1151,Z1151⟩,⟨Z1906,Z5998,Z1906,Z1906⟩,⟨(R (R u120 Z2892 120) u128 128),(R (R (R Z7346 u41 41) u75 75) u105 105),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z497,Z4896,Z497,Z497⟩,⟨Z1338,Z5357,Z1338,Z1338⟩,⟨Z2026,Z6357,Z2026,Z2026⟩,⟨Z3189,Z7582,Z3189,Z3189⟩⟩,⟨⟨Z705,Z4986,Z705,Z705⟩,⟨Z1498,Z5516,Z1498,Z1498⟩,⟨(R u112 Z2273 112),(R Z6715 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3495,(R (R Z7753 u41 41) u105 105),Z3495,Z3495⟩⟩,⟨⟨Z1015,Z5080,Z1015,Z1015⟩,⟨(R u96 Z1644 96),Z5680,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2458 48),Z7071,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1021,Z5089,Z1021,Z1021⟩,⟨(R u96 Z1650 96),Z5693,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2465 48),(R (R Z7111 u41 41) u105 105),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z310,(R Z4750 u127 127),Z310,Z310⟩,⟨Z1167,Z5217,Z1167,Z1167⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6037 u75 75),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u121 (R u113 Z2934 113) 121),(R Z7368 u75 75),(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4907,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1348,(R Z5372 u127 127),Z1348,Z1348⟩,⟨(R u48 Z2032 48),(R (R Z6373 u41 41) u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3206 u128 128),Z7588,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z718,Z4993,Z718,Z718⟩,⟨Z1504,Z5554,Z1504,Z1504⟩,⟨(R u112 Z2281 112),(R (R Z6757 u41 41) u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3510,(R (R Z7778 u41 41) u105 105),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z175,Z3813,Z175,Z175⟩,⟨Z1044,Z5121,Z1044,Z1044⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5727,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u51 (R u49 Z2576 49) 51),Z7159,(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩⟩,⟨⟨Z341,Z4770,Z341,Z341⟩,⟨Z1193,Z5253,Z1193,Z1193⟩,⟨Z1957,Z6109,Z1957,Z1957⟩,⟨Z2988,Z7422,Z2988,Z2988⟩⟩,⟨⟨Z591,Z4924,Z591,Z591⟩,⟨Z1388,Z5422,Z1388,Z1388⟩,⟨Z2136,Z6462,Z2136,Z2136⟩,⟨Z3328,Z7621,Z3328,Z3328⟩⟩,⟨⟨Z777,Z5014,Z777,Z777⟩,⟨(R u32 Z1522 32),Z5602,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2344 u105 105),Z6855,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3542,Z7806,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3869,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1114,(R Z5147 u127 127),Z1114,Z1114⟩,⟨Z1830,(R Z5778 u127 127),Z1830,Z1830⟩,⟨Z2674,Z7246,Z2674,Z2674⟩⟩,⟨⟨Z366,Z4804,Z366,Z366⟩,⟨(R u120 (R u96 Z1236 96) 120),Z5292,(R u120 (R u96 Z1236 96) 120),(R u120 (R u96 Z1236 96) 120)⟩,⟨Z1976,Z6186,Z1976,Z1976⟩,⟨Z3077,Z7499,Z3077,Z3077⟩⟩,⟨⟨(R u9 Z630 9),Z4945,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1424 32),Z5448,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2186 u105 105),Z6561,(R Z2186 u105 105),(R Z2186 u105 105)⟩,⟨Z3385,Z7688,Z3385,Z3385⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5037,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1560 96),(R Z5631 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),Z6965,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3616,Z7851,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z276,Z3885,Z276,Z276⟩,⟨Z1138,Z5181,Z1138,Z1138⟩,⟨Z1860,Z5838,Z1860,Z1860⟩,⟨(R u120 Z2823 120),Z7281,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4859,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1307,Z5340,Z1307,Z1307⟩,⟨Z2014,Z6293,Z2014,Z2014⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7551 u41 41) u105 105),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z670 u73 73),Z4970,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1477,Z5488,Z1477,Z1477⟩,⟨(R u48 Z2243 48),(R (R Z6629 u41 41) u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3458,Z7721,Z3458,Z3458⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5065,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u96 Z1606 96),Z5663,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2409 48),Z7023,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3735,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,Z5095,Z1025,Z1025⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5701 u127 127),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2471 48),(R (R Z7130 u41 41) u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4754,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1177,Z5228,Z1177,Z1177⟩,⟨Z1934,Z6054,Z1934,Z1934⟩,⟨Z2959,(R (R (R Z7378 u41 41) u75 75) u105 105),Z2959,Z2959⟩⟩,⟨⟨(R u9 Z513 9),Z4911,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨Z1353,Z5382,Z1353,Z1353⟩,⟨(R u48 Z2045 48),Z6393,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3222,Z7599,Z3222,Z3222⟩⟩,⟨⟨Z723,Z4997,Z723,Z723⟩,⟨Z1509,(R Z5571 u127 127),Z1509,Z1509⟩,⟨Z2292,Z6793,Z2292,Z2292⟩,⟨Z3517,Z7783,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z186,Z3830,Z186,Z186⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5127,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u51 Z1773 51),(R Z5737 u127 127),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7177 u75 75),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z346,Z4775,Z346,Z346⟩,⟨Z1198,Z5261,Z1198,Z1198⟩,⟨Z1962,Z6129,Z1962,Z1962⟩,⟨Z3005,(R (R Z7446 u41 41) u105 105),Z3005,Z3005⟩⟩,⟨⟨(R Z612 u75 75),Z4929,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨Z1404,Z5433,Z1404,Z1404⟩,⟨(R Z2159 u41 41),Z6490,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3339,(R (R Z7645 u41 41) u105 105),Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5020 u127 127),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1532 32),Z5610,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2348,(R (R Z6865 u41 41) u105 105),Z2348,Z2348⟩,⟨Z3566,(R (R Z7821 u41 41) u105 105),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3873,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1122,Z5155,Z1122,Z1122⟩,⟨Z1843,Z5797,Z1843,Z1843⟩,⟨(R (R (R Z2755 u50 50) u53 53) u56 56),Z7256,(R (R (R Z2755 u50 50) u53 53) u56 56),(R (R (R Z2755 u50 50) u53 53) u56 56)⟩⟩,⟨⟨Z382,(R Z4812 u127 127),Z382,Z382⟩,⟨(R u96 Z1244 96),Z5301,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1993,(R (R Z6206 u41 41) u105 105),Z1993,Z1993⟩,⟨Z3086,Z7518,Z3086,Z3086⟩⟩,⟨⟨Z646,Z4953,Z646,Z646⟩,⟨(R u32 Z1432 32),Z5455,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2209,(R (R Z6573 u41 41) u105 105),Z2209,Z2209⟩,⟨Z3397,Z7699,Z3397,Z3397⟩⟩,⟨⟨Z936,Z5045,Z936,Z936⟩,⟨(R u32 Z1574 32),(R Z5637 u127 127),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2386 112),Z6980,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3620⟩⟩,⟨⟨⟨Z287,Z4735,Z287,Z287⟩,⟨Z1142,(R Z5192 u127 127),Z1142,Z1142⟩,⟨Z1870,(R Z5846 u127 127),Z1870,Z1870⟩,⟨(R u120 Z2870 120),(R Z7311 u75 75),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4868,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨Z1325,Z5346,Z1325,Z1325⟩,⟨Z2018,Z6309,Z2018,Z2018⟩,⟨(R u121 Z3150 121),(R (R Z7571 u41 41) u105 105),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z693,Z4977,Z693,Z693⟩,⟨Z1483,Z5494,Z1483,Z1483⟩,⟨(R u48 Z2253 48),(R (R Z6649 u41 41) u105 105),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3464,Z7739,Z3464,Z3464⟩⟩,⟨⟨Z992,Z5070,Z992,Z992⟩,⟨(R u32 Z1633 32),Z5670,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2431 112),Z7042,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨Z159,Z3758,Z159,Z159⟩,⟨Z1030,Z5105,Z1030,Z1030⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5712,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),Z7143,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z330,Z4760,Z330,Z330⟩,⟨Z1185,Z5237,Z1185,Z1185⟩,⟨Z1945,(R (R Z6073 u41 41) u105 105),Z1945,Z1945⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7382 u41 41) u75 75) u105 105),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z519,Z4915,Z519,Z519⟩,⟨Z1359,(R Z5389 u127 127),Z1359,Z1359⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6414,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨Z3234,Z7608,Z3234,Z3234⟩⟩,⟨⟨Z764,Z5003,Z764,Z764⟩,⟨Z1514,Z5588,Z1514,Z1514⟩,⟨Z2319,(R (R Z6811 u41 41) u105 105),Z2319,Z2319⟩,⟨Z3524,Z7796,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3854,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R Z1091 u81 81) u117 117),Z5132,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R (R Z1814 u97 97) u115 115),Z5745,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7195 u41 41) u105 105),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z350,Z4779,Z350,Z350⟩,⟨(R u32 Z1206 32),Z5271,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1968,Z6150,Z1968,Z1968⟩,⟨Z3018,(R (R Z7469 u41 41) u105 105),Z3018,Z3018⟩⟩,⟨⟨Z617,Z4934,Z617,Z617⟩,⟨(R Z1410 u75 75),Z5437,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2178,(R (R Z6507 u41 41) u105 105),Z2178,Z2178⟩,⟨Z3357,(R (R Z7667 u41 41) u105 105),Z3357,Z3357⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5024,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1546 96),(R Z5616 u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2352 48),(R (R Z6910 u41 41) u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3579,(R (R Z7826 u41 41) u105 105),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z262,Z3877,Z262,Z262⟩,⟨Z1127,Z5159,Z1127,Z1127⟩,⟨Z1848,Z5805,Z1848,Z1848⟩,⟨(R u120 Z2774 120),(R (R Z7265 u41 41) u105 105),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z391,Z4829,Z391,Z391⟩,⟨Z1255,(R Z5312 u127 127),Z1255,Z1255⟩,⟨Z2001,(R Z6246 u75 75),Z2001,Z2001⟩,⟨(R Z3101 u128 128),Z7533,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z653,Z4958,Z653,Z653⟩,⟨(R u96 Z1446 96),Z5464,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2214,Z6589,Z2214,Z2214⟩,⟨Z3436,(R (R Z7712 u41 41) u105 105),Z3436,Z3436⟩⟩,⟨⟨(R u51 Z954 51),(R Z5056 u127 127),(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u32 Z1579 32),Z5645,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2390 112),(R (R Z7002 u41 41) u105 105),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3637⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4740,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1146,Z5203,Z1146,Z1146⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z5868 u127 127),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R (R Z7325 u41 41) u75 75) u105 105),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z472,Z4887,Z472,Z472⟩,⟨Z1333,Z5353,Z1333,Z1333⟩,⟨Z2022,Z6318,Z2022,Z2022⟩,⟨Z3181,Z7576,Z3181,Z3181⟩⟩,⟨⟨Z702,Z4982,Z702,Z702⟩,⟨Z1489,(R Z5508 u127 127),Z1489,Z1489⟩,⟨(R u48 Z2260 48),Z6701,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3489,(R (R Z7750 u41 41) u105 105),Z3489,Z3489⟩⟩,⟨⟨Z1005,Z5075,Z1005,Z1005⟩,⟨(R u32 Z1640 32),Z5674,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R Z2453 u127 127),(R (R (R Z7061 u41 41) u75 75) u105 105),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3762,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1037,Z5116,Z1037,Z1037⟩,⟨(R (R Z1759 u97 97) u114 114),Z5719,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2481 112),(R (R Z7154 u41 41) u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z334,Z4765,Z334,Z334⟩,⟨Z1189,Z5242,Z1189,Z1189⟩,⟨Z1953,Z6098,Z1953,Z1953⟩,⟨(R u121 Z2979 121),Z7414,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z531,(R Z4920 u127 127),Z531,Z531⟩,⟨Z1376,Z5403,Z1376,Z1376⟩,⟨(R u112 Z2071 112),Z6434,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7615 u41 41) u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z772 u75 75),Z5007,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1518,Z5592,Z1518,Z1518⟩,⟨Z2337,Z6836,Z2337,Z2337⟩,⟨Z3531,(R (R Z7800 u41 41) u105 105),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3861,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1101,Z5141,Z1101,Z1101⟩,⟨Z1819,Z5768,Z1819,Z1819⟩,⟨Z2648,(R (R Z7231 u41 41) u105 105),Z2648,Z2648⟩⟩,⟨⟨Z354,Z4799,Z354,Z354⟩,⟨(R u32 Z1218 32),Z5279,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1972,Z6166,Z1972,Z1972⟩,⟨(R u121 Z3041 121),Z7475,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z622,Z4939,Z622,Z622⟩,⟨(R u32 Z1414 32),(R Z5442 u127 127),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2182,(R (R Z6541 u41 41) u105 105),Z2182,Z2182⟩,⟨Z3378,(R (R Z7671 u41 41) u105 105),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5030,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1556 96),Z5623,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),(R (R Z6952 u41 41) u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3596,(R (R Z7830 u41 41) u105 105),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3881,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1131,Z5172,Z1131,Z1131⟩,⟨Z1856,Z5817,Z1856,Z1856⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7275 u41 41) u105 105),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z401,Z4840,Z401,Z401⟩,⟨(R u121 Z1284 121),Z5320,(R u121 Z1284 121),(R u121 Z1284 121)⟩,⟨Z2007,(R Z6261 u75 75),Z2007,Z2007⟩,⟨Z3108,(R (R Z7547 u41 41) u105 105),Z3108,Z3108⟩⟩,⟨⟨(R Z665 u73 73),Z4964,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1456 96),Z5473,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2238 u75 75) u105 105),Z6609,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3452,(R (R Z7716 u41 41) u105 105),Z3452,Z3452⟩⟩,⟨⟨Z970,Z5060,Z970,Z970⟩,⟨(R u96 Z1600 96),Z5654,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),(R (R Z7018 u41 41) u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3654⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4745,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1160,Z5212,Z1160,Z1160⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6002 u41 41) u105 105),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u121 (R u113 Z2921 113) 121),(R (R (R Z7355 u41 41) u75 75) u105 105),(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩⟩,⟨⟨Z498,(R Z4903 u127 127),Z498,Z498⟩,⟨Z1339,(R Z5362 u127 127),Z1339,Z1339⟩,⟨Z2027,Z6359,Z2027,Z2027⟩,⟨Z3193,Z7583,Z3193,Z3193⟩⟩,⟨⟨Z706,Z4989,Z706,Z706⟩,⟨Z1500,Z5519,Z1500,Z1500⟩,⟨(R u112 Z2274 112),Z6720,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3496,Z7757,Z3496,Z3496⟩⟩,⟨⟨Z1016,Z5081,Z1016,Z1016⟩,⟨(R u96 Z1645 96),Z5685,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2460 48),(R (R Z7075 u41 41) u105 105),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3686⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30975 ok30975)
