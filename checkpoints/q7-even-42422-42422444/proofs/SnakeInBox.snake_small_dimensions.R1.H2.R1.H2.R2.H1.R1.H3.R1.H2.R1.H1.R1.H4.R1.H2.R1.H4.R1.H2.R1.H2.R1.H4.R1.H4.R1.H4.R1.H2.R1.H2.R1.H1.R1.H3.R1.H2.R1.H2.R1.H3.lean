import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s15918 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 10335977576) (lf 1138823) (lf 1138823)) (lf 4094009373) (lf 69827109511255) (lf 88519813414920)) (node (node (lf 6420178585566483398790) (lf 11409358890) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 972891882211803272) (lf 3490073) (lf 141300398358596)) (node (node (lf 270353) (lf 7231889378995314442276) (lf 270353) (lf 270353)) (lf 16443482325) (lf 3309923) (lf 74771488620552)) (node (lf 11879702699) (lf 17114587295) (lf 9150512894450206359592) (lf 81373390487566))) (node (node (node (lf 92919001391241) (lf 1098986071150985284) (lf 92919001391241) (lf 92919001391241)) (lf 12819325103) (lf 69827243499579) (lf 1319060)) (node (node (lf 7674638256168252833928) (lf 13556842570) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1679437) (lf 3326247) (lf 137449758998636)) (node (node (lf 30239724216359) (lf 1125990074984349732) (lf 30239724216359) (lf 30239724216359)) (lf 14564384981) (lf 3252619) (lf 78074720927756)) (node (lf 16174686353) (lf 942187) (lf 9150512897748741242926) (lf 137448483930126))) (node (node (node (lf 13624369291) (lf 11007115300) (lf 13624369291) (lf 13624369291)) (lf 1515697) (lf 1153060609204125884) (lf 13557309514)) (node (node (lf 972878685320454280) (lf 107762474844198) (lf 972878685320454280) (lf 972878685320454280)) (lf 44535523139599) (lf 3506497) (lf 9933225992)) (node (node (lf 1400875) (lf 9224254835848416624682) (lf 1400875) (lf 1400875)) (lf 16846151899) (lf 7379517363785671557136) (lf 9395552268)) (node (lf 103915996881045) (lf 68727060930605) (lf 9150512902146787754038) (lf 765690006676520974))) (node (node (node (lf 112711552868493) (lf 11006705700) (lf 112711552868493) (lf 112711552868493)) (lf 14228717765) (lf 3416479) (lf 17248239720)) (node (node (lf 121506572230805) (lf 107762475253828) (lf 121506572230805) (lf 121506572230805)) (lf 14027432137) (lf 3195211) (lf 9127378952)) (node (node (lf 59926403964941) (lf 9224281871739832057924) (lf 59926403964941) (lf 59926403964941)) (lf 16980353243) (lf 6420241643651337650206) (lf 738667311682322444)) (node (lf 12416622745) (lf 8255365235) (lf 8043708269816829296716) (lf 1212454)))) (node (node (node (node (lf 1122313) (lf 137449289449594) (lf 1122313) (lf 1122313)) (lf 12685107373) (lf 13798732086666477846614) (lf 1157559253780561928)) (node (node (lf 7600842271574581174406) (lf 137450362978346) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 50033081294923) (lf 3522845) (lf 17247830086)) (node (node (lf 1319057) (lf 9224137738959569895460) (lf 1319057) (lf 1319057)) (lf 16443416725) (lf 3342697) (lf 765686708141637640)) (node (lf 3288719377) (lf 1827033) (lf 7600977387255553949740) (lf 81373390880782))) (node (node (node (lf 900803498022609030) (lf 9932963910) (lf 900803498022609030) (lf 900803498022609030)) (lf 17114325167) (lf 140204578660539) (lf 17248190572)) (node (node (lf 117110136348821) (lf 16778215532) (lf 117110136348821) (lf 117110136348821)) (lf 59929625468997) (lf 3195179) (lf 76974940848136)) (node (node (lf 1384489) (lf 107759119400998) (lf 1384489) (lf 1384489)) (lf 14564368585) (lf 3424633) (lf 639588117598289932)) (node (lf 483381) (lf 62129453998121) (lf 9372062977818008420398) (lf 84671925370894))) (node (node (node (lf 24740957921293) (lf 1261638) (lf 24740957921293) (lf 24740957921293)) (lf 2105521) (lf 1153061709118423230) (lf 16375881844)) (node (node (lf 120409073901723) (lf 10335731750) (lf 120409073901723) (lf 120409073901723)) (lf 14027448463) (lf 3227973) (lf 765693309640589320)) (node (node (lf 1342130966965354539) (lf 93466407780394) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 16846119115) (lf 9371864802941729341456) (lf 111060070252556)) (node (lf 9002857885867424645268) (lf 13429734148749316948012) (lf 9150666024534118629430) (lf 7453367389375915655182))) (node (node (node (lf 918828891648401546) (lf 11408850982) (lf 918828891648401546) (lf 918828891648401546)) (lf 179226167279687) (lf 3547567) (lf 141304022646906)) (node (node (lf 8117288054694580748428) (lf 134150754304070) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16174948497) (lf 3539285) (lf 134149546344456)) (node (node (lf 97318390292621) (lf 1126007667170394180) (lf 97318390292621) (lf 97318390292621)) (lf 14832803997) (lf 9372026940224896368670) (lf 882782497342275596)) (node (lf 8254873643) (lf 68727597867123) (lf 9372062994310682837068) (lf 13557203018)))) (node (node (node (node (lf 1188989886728896521) (lf 9933078566) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 12685058205) (lf 113643749955258445950812216) (lf 141297580081164)) (node (node (lf 82209907429036952849072140) (lf 13154222148) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1486246157188956235) (lf 3227941) (lf 141300801126474)) (node (node (lf 160531650773029) (lf 90167872897060) (lf 160531650773029) (lf 160531650773029)) (lf 1761367) (lf 3342701) (lf 882780301003620360)) (node (lf 7583703085) (lf 1810649) (lf 6863008546213539004462) (lf 93468018163726))) (node (node (node (lf 9597722763) (lf 111060607369290) (lf 9597722763) (lf 9597722763)) (lf 1564857) (lf 139654822838458) (lf 2105498)) (node (node (lf 116560313417877) (lf 765702106941571108) (lf 116560313417877) (lf 116560313417877)) (lf 121509793849541) (lf 3391789) (lf 6272523563778688778248)) (node (node (lf 57727112224777) (lf 137447141638182) (lf 57727112224777) (lf 57727112224777)) (lf 1794139) (lf 3187075) (lf 9933258764)) (node (lf 942139) (lf 1621361843598065704) (lf 7896044233139708969014) (lf 84671925764110))) (node (node (node (lf 1207006484530069517) (lf 16375824500) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 46734412161093) (lf 1056881) (lf 16778535034)) (node (node (lf 981886983818403978) (lf 93468823978026) (lf 981886983818403978) (lf 981886983818403978)) (lf 999913480378728590) (lf 3211591) (lf 1098959682066612232)) (node (node (lf 102816082649227) (lf 9224281857446180896810) (lf 102816082649227) (lf 102816082649227)) (lf 9224371956933029609626) (lf 7600842268271616311320) (lf 137448349712396)) (node (lf 12752191671) (lf 139654084542638) (lf 7600977394952135344186) (lf 9224281842053018107918))) (node (node (node (lf 25840603766799) (lf 852006) (lf 25840603766799) (lf 25840603766799)) (lf 40136939708425) (lf 3293453) (lf 141300800765990)) (node (node (lf 1288081174635479071) (lf 137449289236588) (lf 1288081174635479071) (lf 1288081174635479071)) (lf 1786068) (lf 3408225) (lf 84671522455560)) (node (node (lf 97318390243469) (lf 111058593857606) (lf 97318390243469) (lf 97318390243469)) (lf 8523604055) (lf 8855256902879259574312) (lf 765688907164893196)) (node (lf 855787295844155546) (lf 13724936103172250681428) (lf 9372026971011221946454) (lf 1212534)))) (node (node (node (node (lf 110510650499207) (lf 93468421324842) (lf 110510650499207) (lf 110510650499207)) (lf 4228341791) (lf 140754200232120) (lf 10805690382)) (node (node (lf 114908697059465) (lf 13556596806) (lf 114908697059465) (lf 114908697059465)) (lf 981897982156300426) (lf 3211559) (lf 17247944808)) (node (node (lf 98967590600869) (lf 909817292601770020) (lf 98967590600869) (lf 98967590600869)) (lf 5973385289) (lf 3457393) (lf 9224281838754483224584)) (node (lf 11879702697) (lf 1777825) (lf 8043618181331607306286) (lf 9530310670))) (node (node (node (lf 10403045515) (lf 9933078632) (lf 10403045515) (lf 10403045515)) (lf 1548473) (lf 114852675792889672658288700) (lf 11408850977)) (node (node (lf 10330573028833030774792) (lf 90170289127460) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 990906280989769924) (lf 3424565) (lf 639585916427550728)) (node (node (lf 828759099802157192) (lf 882798992432857130) (lf 828759099802157192) (lf 828759099802157192)) (lf 14832853195) (lf 3416479) (lf 81373256581132)) (node (lf 7852171301) (lf 8255266891) (lf 9150485880549023481910) (lf 882783596853903374))) (node (node (node (lf 112710479093899) (lf 93469494558756) (lf 112710479093899) (lf 112710479093899)) (lf 178126521434181) (lf 2105585) (lf 10335338529)) (node (node (lf 1279072875734892573) (lf 107762474860612) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 5436416017) (lf 3342663) (lf 90169080578056)) (node (node (lf 102266259726474) (lf 909834883848290372) (lf 102266259726474) (lf 102266259726474)) (lf 8389369933) (lf 9372026936926361485336) (lf 84671791153164)) (node (lf 8120639541) (lf 140753663295664) (lf 9371864833728054919240) (lf 9224470993237368012814))) (node (node (node (lf 96216999387271) (lf 16778215462) (lf 96216999387271) (lf 96216999387271)) (lf 99135754527527676485861384) (lf 3440913) (lf 93467145977898)) (node (node (lf 999903581619609742) (lf 90164651409444) (lf 999903581619609742) (lf 999903581619609742)) (lf 14564368581) (lf 3162467) (lf 84671522996232)) (node (node (lf 846773498580123788) (lf 1126010965705162826) (lf 846773498580123788) (lf 846773498580123788)) (lf 14967038159) (lf 7600959370658021179432) (lf 9933275150)) (node (lf 1126003273486385306) (lf 1135043461982617780) (lf 17247830049) (lf 93468824338474))))) (node (node (node (node (node (lf 1130630) (lf 10335977580) (lf 1130630) (lf 1130630)) (lf 8389107757) (lf 69827109511223) (lf 88519813693448)) (node (node (lf 7600770206283894702214) (lf 11409391658) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 118761216090248) (lf 3391773) (lf 141300398391364)) (node (node (lf 1319071) (lf 7453250307880231714852) (lf 1319071) (lf 1319071)) (lf 14832803989) (lf 3342691) (lf 74773770321928)) (node (lf 12819226795) (lf 761937) (lf 9372026945722454507560) (lf 909808498119360526))) (node (node (node (lf 110512261177481) (lf 107762072600644) (lf 110512261177481) (lf 110512261177481)) (lf 12819325087) (lf 114248139091603013227069530) (lf 2105492)) (node (node (lf 99516339658901) (lf 13556875338) (lf 99516339658901) (lf 99516339658901)) (lf 59928551710789) (lf 3457321) (lf 141304022384758)) (node (node (lf 161631296618535) (lf 909820588183601190) (lf 161631296618535) (lf 161631296618535)) (lf 14564384969) (lf 3277175) (lf 693632417335984140)) (node (lf 3959873589) (lf 23757471850) (lf 9150548926545760272430) (lf 738675010813853710))) (node (node (node (lf 13624500363) (lf 1261606) (lf 13624500363) (lf 13624500363)) (lf 1515681) (lf 2089087) (lf 2105448)) (node (node (lf 7969822190145161560200) (lf 10335338534) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 43435743043599) (lf 3547567) (lf 84672328564744)) (node (node (lf 1342104577880981547) (lf 909820588183830570) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 14967070875) (lf 7896026197850478526480) (lf 93467883945996)) (node (lf 134702322458773) (lf 62129722466349) (lf 9371900852629469298742) (lf 7453250295785603809294))) (node (node (node (lf 112711552966797) (lf 11006738468) (lf 112711552966797) (lf 112711552966797)) (lf 14228750533) (lf 3449251) (lf 17248239724)) (node (node (lf 121506572230797) (lf 1126007669317910596) (lf 121506572230797) (lf 121506572230797)) (lf 16174948557) (lf 3244363) (lf 111059801817096)) (node (node (lf 59926403915789) (lf 1126007667170279492) (lf 59926403915789) (lf 59926403915789)) (lf 14832853149) (lf 7896026205547059920926) (lf 738667311950757900)) (node (lf 12416524441) (lf 974963) (lf 9371900864724097204300) (lf 11409719338)))) (node (node (node (node (lf 22541666230281) (lf 90169886474276) (lf 22541666230281) (lf 22541666230281)) (lf 12685107357) (lf 13798705064518622036022) (lf 88519813808136)) (node (node (lf 7600842271574514024582) (lf 13153910852) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 58829174317131) (lf 3522847) (lf 17247944774)) (node (node (lf 1351717) (lf 7453367401470543560740) (lf 1351717) (lf 1351717)) (lf 134704738771141) (lf 3178861) (lf 7453250292487068925960)) (node (lf 7583703087) (lf 1827025) (lf 9371864818334892130348) (lf 10335928334))) (node (node (node (lf 900812294115631238) (lf 9932996678) (lf 900812294115631238) (lf 900812294115631238)) (lf 17114325151) (lf 139654890217690) (lf 141303619944564)) (node (node (lf 98966516727957) (lf 16375529588) (lf 98966516727957) (lf 98966516727957)) (lf 59928551661581) (lf 3244331) (lf 693631317555904520)) (node (node (lf 22542605918217) (lf 107759387836454) (lf 22542605918217) (lf 22542605918217)) (lf 16711885013) (lf 3449251) (lf 639588119879991308)) (node (lf 942133) (lf 66527500509225) (lf 9371765743541136310324) (lf 84671925649422))) (node (node (node (lf 42333143965709) (lf 13557252170) (lf 42333143965709) (lf 42333143965709)) (lf 2105505) (lf 2105473) (lf 17248977012)) (node (node (lf 837756402579759242) (lf 137449289236518) (lf 837756402579759242) (lf 837756402579759242)) (lf 14966972619) (lf 3293509) (lf 81372987834376)) (node (node (lf 1342130966965370923) (lf 1125993373518839850) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 14698504347) (lf 9150548910053085855760) (lf 9396092940)) (node (lf 3825655847) (lf 13429788191944845393964) (lf 9372026953419035902006) (lf 909805195021041678))) (node (node (node (lf 918828892453707914) (lf 13153894438) (lf 918828892453707914) (lf 918828892453707914)) (lf 179226167328839) (lf 3178761) (lf 141298250874916)) (node (node (lf 8117414157133615939732) (lf 10335731782) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 14698602709) (lf 3490135) (lf 9127772168)) (node (node (lf 103915460059301) (lf 111057654333510) (lf 103915460059301) (lf 103915460059301)) (lf 14832738461) (lf 7527046293573482151976) (lf 76972793577484)) (node (lf 105015911211163) (lf 68727597867093) (lf 9372081008709192351820) (lf 1212520)))) (node (node (node (node (lf 1188989886728962057) (lf 882798995385647146) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 16980091061) (lf 113643749955258445145505848) (lf 738678858970333196)) (node (node (lf 82209907429036952849055752) (lf 134153572876356) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1486246157188972619) (lf 3309861) (lf 1157562556744679498)) (node (node (lf 160532187643941) (lf 1125990074983956516) (lf 160532187643941) (lf 160532187643941)) (lf 1540295950055702615) (lf 3285391) (lf 9002893888271801679880)) (node (lf 7583703081) (lf 2105565) (lf 7896026214343152943150) (lf 107761669537806))) (node (node (node (lf 10403029131) (lf 111060607402058) (lf 10403029131) (lf 10403029131)) (lf 1564849) (lf 2072701) (lf 11007172644)) (node (node (lf 1253401) (lf 882795697253416996) (lf 1253401) (lf 1253401)) (lf 112713566560397) (lf 3277107) (lf 7231754255613330292744)) (node (node (lf 89464347826477860678565896) (lf 137447141720102) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 67626206978123) (lf 3219847) (lf 84672328597516)) (node (lf 1378164162030911540) (lf 8255283307) (lf 9150422830154240180278) (lf 1125984578768420878))) (node (node (node (lf 1207006484530167821) (lf 1261686) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 1459212463857270853) (lf 2105599) (lf 141298251284516)) (node (node (lf 981886983952621706) (lf 93468824010794) (lf 981886983952621706) (lf 981886983952621706)) (lf 5436465229) (lf 3227975) (lf 81372988227592)) (node (node (lf 837765199746654346) (lf 1125993373519118378) (lf 837765199746654346) (lf 837765199746654346)) (lf 6241869909) (lf 7379517368183718068248) (lf 738675010679635980)) (node (lf 12752191671) (lf 13577380161132188794928) (lf 9371864826031473524794) (lf 78073245270030))) (node (node (node (lf 43432789811215) (lf 884774) (lf 43432789811215) (lf 43432789811215)) (lf 57729259986953) (lf 3326221) (lf 17247830054)) (node (node (lf 105014032031887) (lf 1126034057596977268) (lf 105014032031887) (lf 105014032031887)) (lf 1786070) (lf 3440993) (lf 765696608175472648)) (node (node (lf 103915460010125) (lf 1126010965704917062) (lf 103915460010125) (lf 103915460010125)) (lf 14967070935) (lf 9150404808059149271080) (lf 7453250294686092181516)) (node (lf 1126004373065261226) (lf 13724936103172250681396) (lf 9372063014101892137072) (lf 16778428538)))) (node (node (node (node (lf 92919001325703) (lf 93468421357610) (lf 92919001325703) (lf 92919001325703)) (lf 4228309039) (lf 2056315) (lf 17248141326)) (node (node (lf 114908697043081) (lf 852038) (lf 114908697043081) (lf 114908697043081)) (lf 113263389532298) (lf 3227943) (lf 141304022384744)) (node (node (lf 11544101029) (lf 90167873175588) (lf 11544101029) (lf 11544101029)) (lf 8120901717) (lf 3506545) (lf 74774710386696)) (node (lf 11879686313) (lf 2105553) (lf 8855274920576303972398) (lf 9530343438))) (node (node (node (lf 11476787339) (lf 9933078636) (lf 11476787339) (lf 11476787339)) (lf 1548465) (lf 114852675792886373586534460) (lf 11409825834)) (node (node (lf 101715094446217) (lf 90170289209380) (lf 101715094446217) (lf 101715094446217)) (lf 990906280989769868) (lf 3350935) (lf 6272532570977943535624)) (node (node (lf 101166882300068) (lf 882798992701292586) (lf 101166882300068) (lf 101166882300068)) (lf 16846135515) (lf 3506557) (lf 1125981280099319820)) (node (lf 11363716799950966136868) (lf 8255266859) (lf 9371846809433940754486) (lf 78072305205262))) (node (node (node (lf 112711552835723) (lf 107763145932836) (lf 112711552835723) (lf 112711552835723)) (lf 178126521466949) (lf 3252619) (lf 10335821894)) (node (node (lf 10478164998020239958028) (lf 107762475139140) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 7583965201) (lf 3457353) (lf 9127116808)) (node (node (lf 1417261) (lf 909834884116725828) (lf 1417261) (lf 1417261)) (lf 8389369885) (lf 9371765730346996776988) (lf 909811796520026124)) (node (lf 8120639529) (lf 7986913395) (lf 8855365006862502707272) (lf 1125977980356444174))) (node (node (node (lf 113809185431687) (lf 107763548586026) (lf 113809185431687) (lf 113809185431687)) (lf 114912455598217) (lf 3490065) (lf 141298653528106)) (node (node (lf 270367) (lf 909817289648685092) (lf 270367) (lf 270367)) (lf 16443449557) (lf 3195235) (lf 1125984578365767688)) (node (node (lf 846773498580074636) (lf 1126010965705195594) (lf 846773498580074636) (lf 846773498580074636)) (lf 17114587351) (lf 9371846801737359360040) (lf 84672328613902)) (node (lf 1126004372998013082) (lf 136355885252788) (lf 17247862817) (lf 107762475499588))))) (node (node (node (node (node (lf 9597689991) (lf 134150754566260) (lf 9597689991) (lf 9597689991)) (lf 8389107741) (lf 66528440148023) (lf 141296371826696)) (node (node (lf 7600842263877932630150) (lf 134151828045866) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 972891882211803272) (lf 3440925) (lf 1157559257807093828)) (node (node (lf 1319069) (lf 765702103586127908) (lf 1319069) (lf 1319069)) (lf 16443416773) (lf 3178857) (lf 74774038757384)) (node (lf 11745452175) (lf 106390194915959185433296928) (lf 9372080988917983051816) (lf 81373390766094))) (node (node (node (lf 110512261243017) (lf 1126007668915257412) (lf 110512261243017) (lf 110512261243017)) (lf 17114325179) (lf 114248065300118170422165562) (lf 10805788820)) (node (node (lf 117108525703317) (lf 134153975529546) (lf 117108525703317) (lf 117108525703317)) (lf 42336231399437) (lf 3522857) (lf 5239505895649074839560)) (node (node (lf 161631833489447) (lf 93465736462374) (lf 161631833489447) (lf 161631833489447)) (lf 16711885015) (lf 3309943) (lf 6051171644292049518604)) (node (lf 450613) (lf 66528037642313) (lf 9371909855430677545006) (lf 84671925108750))) (node (node (node (lf 7453250302387237781643) (lf 11409768490) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 2105529) (lf 17114816735) (lf 1319020)) (node (node (lf 102815008792731) (lf 10335649830) (lf 102815008792731) (lf 102815008792731)) (lf 14027448523) (lf 3178821) (lf 738671711876317192)) (node (node (lf 10994736881380318609451) (lf 93465468256298) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 138003676356811) (lf 9150404794865009737744) (lf 107761535320076)) (node (lf 1098981675520925860) (lf 68726792233005) (lf 8855401025763917086774) (lf 765690009226657806))) (node (node (node (lf 774704907479523466) (lf 134151425392676) (lf 774704907479523466) (lf 774704907479523466)) (lf 1468220762757857351) (lf 3482023) (lf 141303619993716)) (node (node (lf 103914386137229) (lf 10335617094) (lf 103914386137229) (lf 103914386137229)) (lf 14027432081) (lf 3293515) (lf 9127657480)) (node (node (lf 90673421238059478307602444) (lf 1126007667170312260) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14832804045) (lf 9150404802561591132190) (lf 9002749775282748817420)) (node (lf 16711622825) (lf 1007731) (lf 9371927886321861476428) (lf 13154549828)))) (node (node (node (node (lf 40133852274697) (lf 107762072191014) (lf 40133852274697) (lf 40133852274697)) (lf 16980091067) (lf 13798732086116386258998) (lf 1125988426656464904)) (node (node (lf 1187857) (lf 111063828348996) (lf 1187857) (lf 1187857)) (lf 1486237360290627659) (lf 3178789) (lf 141300801011786)) (node (node (lf 29140078370853) (lf 882795694837497892) (lf 29140078370853) (lf 29140078370853)) (lf 134705007206597) (lf 3244397) (lf 9224137723566407106568)) (node (lf 3288703017) (lf 2105567) (lf 9372026947921477763116) (lf 90169483231246))) (node (node (node (lf 900812294652502150) (lf 9933078598) (lf 900812294652502150) (lf 900812294652502150)) (lf 96718788214909369626001440) (lf 139654890217658) (lf 17248190582)) (node (node (lf 116558702772373) (lf 16778215542) (lf 116558702772373) (lf 116558702772373)) (lf 114912724082885) (lf 3309867) (lf 6051162634893771505672)) (node (node (lf 57727112241189) (lf 6979895334) (lf 57727112241189) (lf 57727112241189)) (lf 14564368537) (lf 3473785) (lf 639588120148426764)) (node (lf 483383) (lf 1621361844068098120) (lf 9371864822732938641460) (lf 84671925682190))) (node (node (node (lf 42334217707533) (lf 1261672) (lf 42334217707533) (lf 42334217707533)) (lf 9445588753034933305504) (lf 1056893) (lf 1319030)) (node (node (lf 981871590655615114) (lf 882798995788300330) (lf 981871590655615114) (lf 981871590655615114)) (lf 122609439694991) (lf 3342661) (lf 81372988112904)) (node (node (lf 102816082665643) (lf 909820590197129258) (lf 102816082665643) (lf 102816082665643)) (lf 16846119067) (lf 9372026932528314974224) (lf 9396125708)) (node (lf 4228309031) (lf 2089167) (lf 9372062982216054931510) (lf 78072305467406))) (node (node (node (lf 918828892453732493) (lf 573478) (lf 918828892453732493) (lf 918828892453732493)) (lf 1646665) (lf 3293449) (lf 141298250907684)) (node (node (lf 8117414157133615939724) (lf 137449289236550) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 14631485652) (lf 3539291) (lf 137448081276936)) (node (node (lf 95119232770189) (lf 111057922768966) (lf 95119232770189) (lf 95119232770189)) (lf 6376087583) (lf 7379517376979811090472) (lf 76973062012940)) (node (lf 138001528610987) (lf 68727597867061) (lf 9150666037728258162766) (lf 1212524)))) (node (node (node (node (lf 84122371432583) (lf 93468421046314) (lf 84122371432583) (lf 84122371432583)) (lf 12684992669) (lf 113643749955257345633878072) (lf 141296640294924)) (node (node (lf 79724190736521) (lf 13154304068) (lf 79724190736521) (lf 79724190736521)) (lf 120410416455883) (lf 3326245) (lf 17247862888)) (node (node (lf 160532187676709) (lf 909817291662245924) (lf 160532187676709) (lf 160532187676709)) (lf 14899937495) (lf 3408241) (lf 909801896486158344)) (node (lf 7583703057) (lf 1810593) (lf 9150404811357684154414) (lf 9530032142))) (node (node (node (lf 11476770955) (lf 1126010967450140746) (lf 11476770955) (lf 11476770955)) (lf 1564833) (lf 68727732084845) (lf 1318950)) (node (node (lf 1261056277933719577) (lf 90170288816164) (lf 1261056277933719577) (lf 1261056277933719577)) (lf 121509793849485) (lf 3326259) (lf 666610819303325704)) (node (node (lf 97318121808009) (lf 882798990151155754) (lf 97318121808009) (lf 97318121808009)) (lf 67626341195851) (lf 3244411) (lf 882786900220870668)) (node (lf 1482805) (lf 7315742795) (lf 7600959378354602573878) (lf 738668411193950222))) (node (node (node (lf 95117487743115) (lf 16778477690) (lf 95117487743115) (lf 95117487743115)) (lf 1459212463857270853) (lf 2105597) (lf 17248239654)) (node (node (lf 1286173) (lf 93468824092714) (lf 1286173) (lf 1286173)) (lf 5436448785) (lf 3260743) (lf 1125981279830884360)) (node (node (lf 95669055742090) (lf 1125993373519151146) (lf 95669055742090) (lf 95669055742090)) (lf 6241869901) (lf 9371765728147973521432) (lf 84671790891020)) (node (lf 12752191671) (lf 13577380161131920359472) (lf 9372026955618059157562) (lf 1125977980356362254))) (node (node (node (lf 1216014783430770703) (lf 16375513126) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 48933166948361) (lf 3244303) (lf 17247862822)) (node (node (lf 122606218076303) (lf 137449289236598) (lf 122606218076303) (lf 122606218076303)) (lf 1744981) (lf 3473761) (lf 882790198487318536)) (node (node (lf 6936768500368374268044) (lf 137447141638214) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14967070927) (lf 9371765736944066543656) (lf 9224137725765430362124)) (node (lf 1126004373065261210) (lf 138555110105300) (lf 9372081028500401651824) (lf 90170289455140)))) (node (node (node (node (lf 110511187370119) (lf 107762072485956) (lf 110511187370119) (lf 110511187370119)) (lf 4228309023) (lf 69827377979483) (lf 141297580097550)) (node (node (lf 7674638256168252850316) (lf 884806) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 119860459298954) (lf 3260711) (lf 141303619682412)) (node (node (lf 12080971941) (lf 90167873208356) (lf 12080971941) (lf 12080971941)) (lf 8120901705) (lf 3178869) (lf 1125974681821446152)) (node (lf 11879686289) (lf 1712289) (lf 9297996778346138517550) (lf 134149948997646))) (node (node (node (lf 13624270987) (lf 137448886583404) (lf 13624270987) (lf 13624270987)) (lf 1548449) (lf 1153060609606975676) (lf 13154656324)) (node (node (lf 119307280490633) (lf 1125990077131866148) (lf 119307280490633) (lf 119307280490633)) (lf 990906280989720716) (lf 3408193) (lf 639585918575034376)) (node (node (lf 101166882300040) (lf 9002893906963499352106) (lf 101166882300040) (lf 101166882300040)) (lf 14832853147) (lf 6420241635954756255760) (lf 10335911948)) (node (lf 101716973625493) (lf 7181262891) (lf 9371864823832450269238) (lf 78072573640718))) (node (node (node (lf 95118293082253) (lf 11006427172) (lf 95118293082253) (lf 95118293082253)) (lf 117111747322053) (lf 3318163) (lf 17248239686)) (node (node (lf 10478164998020239958028) (lf 107762475171908) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 14027448525) (lf 3539273) (lf 93467615510536)) (node (node (lf 24741897609229) (lf 9002920942854914785348) (lf 24741897609229) (lf 24741897609229)) (lf 14832853205) (lf 9371864809538799108124) (lf 84671791431692)) (node (lf 8120639513) (lf 8255348851) (lf 9150512912042392404040) (lf 1261716))) (node (node (node (lf 96217938911367) (lf 11409080362) (lf 96217938911367) (lf 96217938911367)) (lf 119310502109321) (lf 3408153) (lf 141298653560874)) (node (node (lf 270365) (lf 90167201546276) (lf 270365) (lf 270365)) (lf 14564368533) (lf 3228003) (lf 738665108229881864)) (node (node (lf 1433647) (lf 9224471026222716846154) (lf 1433647) (lf 1433647)) (lf 14967038111) (lf 9371864816135868874792) (lf 765693310043242510)) (node (lf 4094074925) (lf 138554908508340) (lf 10805641224) (lf 10335977542))))) (node (node (node (node (node (lf 9530572935) (lf 10335977590) (lf 9530572935) (lf 9530572935)) (lf 12685107381) (lf 69826975031351) (lf 141296371859464)) (node (node (lf 7600842271574581174410) (lf 11409473578) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1663051) (lf 3490077) (lf 10805379142)) (node (node (lf 1319065) (lf 765702103854563364) (lf 1319065) (lf 1319065)) (lf 14295802005) (lf 3211625) (lf 7231889363602151653384)) (node (lf 855780697969082510) (lf 1827037) (lf 9371765739143089799212) (lf 81373390798862))) (node (node (node (lf 756688309946753158) (lf 111060607123526) (lf 756688309946753158) (lf 756688309946753158)) (lf 12819226783) (lf 114248139087094465260372026) (lf 17248190568)) (node (node (lf 117110136316053) (lf 137452510462026) (lf 117110136316053) (lf 117110136316053)) (lf 59928551710733) (lf 3162411) (lf 666609719791681544)) (node (node (lf 161631833538599) (lf 107756837699622) (lf 161631833538599) (lf 161631833538599)) (lf 14564384921) (lf 3408249) (lf 6272532573176966791180)) (node (lf 7717969973) (lf 66528037642281) (lf 9372026949020989390894) (lf 882790198889971726))) (node (node (node (lf 1155085) (lf 13154598980) (lf 1155085) (lf 1155085)) (lf 1450145) (lf 17114816703) (lf 2105452)) (node (node (lf 120409073885339) (lf 134150754304038) (lf 120409073885339) (lf 120409073885339)) (lf 114912858300559) (lf 3195205) (lf 81372987572232)) (node (node (lf 1342130966160048171) (lf 1098971775351963690) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 122610245001371) (lf 9371765723749927010320) (lf 9395814412)) (node (lf 1098981675520925844) (lf 13429788193594314407980) (lf 9150548930943806783542) (lf 9224137726864941989902))) (node (node (node (lf 918820095555379338) (lf 137449960325156) (lf 918820095555379338) (lf 918820095555379338)) (lf 179225630408775) (lf 3514795) (lf 17248239734)) (node (node (lf 121506572181645) (lf 10335649862) (lf 121506572181645) (lf 121506572181645)) (lf 14027399313) (lf 3342667) (lf 9127690248)) (node (node (lf 97318390292645) (lf 9224471022924181962820) (lf 97318390292645) (lf 97318390292645)) (lf 16980353237) (lf 9150548917749667250206) (lf 765688905285812236)) (node (lf 1531963) (lf 2007157) (lf 9372026965513663807564) (lf 1212486)))) (node (node (node (node (lf 40134926016521) (lf 9932963878) (lf 40134926016521) (lf 40134926016521)) (lf 12685058221) (lf 66528440393833) (lf 10805673996)) (node (node (lf 9346855575561) (lf 13154189380) (lf 9346855575561) (lf 9346855575561)) (lf 1486246156383649867) (lf 3195173) (lf 141300801044554)) (node (node (lf 1315079681447624741) (lf 909817289648947236) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 134704470204565) (lf 3309933) (lf 7453367386077380771848)) (node (lf 3288702993) (lf 1826977) (lf 9372080991117006307372) (lf 9529769998))) (node (node (node (lf 900812294652559497) (lf 137448886583366) (lf 900812294652559497) (lf 900812294652559497)) (lf 1564861) (lf 138555311210682) (lf 1319066)) (node (node (lf 116560313385109) (lf 90170288554020) (lf 116560313385109) (lf 116560313385109)) (lf 114912724082829) (lf 3326251) (lf 630578717172793352)) (node (node (lf 57727112241161) (lf 111057922768934) (lf 57727112241161) (lf 57727112241161)) (lf 16711885001) (lf 3506553) (lf 9002650696090946486284)) (node (lf 942135) (lf 1621357445551554600) (lf 9372026952319524274228) (lf 1098962981004148750))) (node (node (node (lf 1207006483456327693) (lf 1261676) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 1613893) (lf 1056889) (lf 2105462)) (node (node (lf 981886983952629915) (lf 93468823699498) (lf 981886983952629915) (lf 981886983952629915)) (lf 13893197967) (lf 3162439) (lf 81372988145672)) (node (node (lf 96218878664843) (lf 909820590465564714) (lf 96218878664843) (lf 96218878664843)) (lf 138003407790235) (lf 9372080975723843518480) (lf 134149814779916)) (node (lf 7986405415) (lf 1695919) (lf 9372080996614564446262) (lf 909805197302775822))) (node (node (node (lf 1171471) (lf 13556596774) (lf 1171471) (lf 1171471)) (lf 57729259987013) (lf 3326217) (lf 17247551526)) (node (node (lf 8117414157133615890572) (lf 10335731820) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1753300) (lf 3318163) (lf 738675010411200520)) (node (node (lf 103915460059277) (lf 1098989367538040902) (lf 103915460059277) (lf 103915460059277)) (lf 6376054863) (lf 7896026211044618059816) (lf 1098955282677284876)) (node (lf 138001260044443) (lf 68727329169461) (lf 9372026969911710318676) (lf 16375775348)))) (node (node (node (node (lf 92918464454791) (lf 909820593149919274) (lf 92918464454791) (lf 92918464454791)) (lf 16980091053) (lf 136905641107641) (lf 1157559254048997388)) (node (node (lf 114908697059469) (lf 137452107808836) (lf 114908697059469) (lf 114908697059469)) (lf 119860593524939) (lf 3162407) (lf 141303619682408)) (node (node (lf 99517413531813) (lf 909817291930681380) (lf 99517413531813) (lf 99517413531813)) (lf 5973401673) (lf 3441009) (lf 909801898499457032)) (node (lf 11879702701) (lf 2105561) (lf 7527109347266800336942) (lf 111060204470286))) (node (node (node (lf 13624254603) (lf 9932996712) (lf 13624254603) (lf 13624254603)) (lf 2105535) (lf 114852675792889672658419772) (lf 2105382)) (node (node (lf 10330573028833030774792) (lf 90170289094692) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 114912724033677) (lf 3391797) (lf 693632417067548680)) (node (node (lf 101716168319113) (lf 7453367404769078444074) (lf 101716168319113) (lf 101716168319113)) (lf 1558312547588472923) (lf 3391869) (lf 81373256548364)) (node (lf 4094074917) (lf 7315742763) (lf 8855337975369133785142) (lf 9002749776382260445198))) (node (node (node (lf 95118293049483) (lf 11006165028) (lf 95118293049483) (lf 95118293049483)) (lf 178125984563269) (lf 2105593) (lf 141298653937706)) (node (node (lf 1279055281669775372) (lf 1125993375666749482) (lf 1279055281669775372) (lf 1279055281669775372)) (lf 7583965257) (lf 3293511) (lf 10335879176)) (node (node (lf 102266125508746) (lf 9224471008630530801706) (lf 102266125508746) (lf 102266125508746)) (lf 6241820749) (lf 9371864807339775852568) (lf 882790198755753996)) (node (lf 3825639449) (lf 111225898279994892218925104) (lf 9372062984415078187066) (lf 1098956382323769358))) (node (node (node (lf 87420906365063) (lf 966694) (lf 87420906365063) (lf 87420906365063)) (lf 57729259970569) (lf 3408145) (lf 17247944742)) (node (node (lf 999903581619609754) (lf 765702099425345572) (lf 999903581619609754) (lf 999903581619609754)) (lf 1531287651155116117) (lf 3514795) (lf 84671522717704)) (node (node (lf 846773498580123812) (lf 1126034055449444422) (lf 846773498580123812) (lf 846773498580123812)) (lf 14967070879) (lf 9371783751342576058408) (lf 76972793839628)) (node (lf 9224227824150619963546) (lf 138555110105268) (lf 9372081032898448162936) (lf 10335977510)))) (node (node (node (node (lf 110512261111943) (lf 107762072518724) (lf 110512261111943) (lf 110512261111943)) (lf 12819325111) (lf 68727731871803) (lf 738678859104550926)) (node (node (lf 7674638256168252850312) (lf 16778215494) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 119860593516682) (lf 3309863) (lf 17247944812)) (node (node (lf 12081004709) (lf 1125990074984267812) (lf 12081004709) (lf 12081004709)) (lf 8120901657) (lf 3211639) (lf 666610819571761164)) (node (lf 16174686381) (lf 9445732885817342951584) (lf 9371783754641110941742) (lf 9530425358))) (node (node (node (lf 11476885643) (lf 1126034057194324084) (lf 11476885643) (lf 11476885643)) (lf 2105533) (lf 1153060609606779068) (lf 1318982)) (node (node (lf 972878685320454292) (lf 93468823470118) (lf 972878685320454292) (lf 972878685320454292)) (lf 1695823) (lf 3473729) (lf 639585920856735752)) (node (node (lf 828759099802157192) (lf 882798993372381226) (lf 828759099802157192) (lf 828759099802157192)) (lf 14967070923) (lf 7600842263873569800208) (lf 90169349013516)) (node (lf 134702591025317) (lf 68727060930637) (lf 8855364996966898057270) (lf 7231889366900686536718))) (node (node (node (lf 112710479126669) (lf 111061680865316) (lf 112710479126669) (lf 112710479126669)) (lf 13691846853) (lf 3350935) (lf 141300801421386)) (node (node (lf 86322065875085) (lf 1098986071553638468) (lf 86322065875085) (lf 86322065875085)) (lf 14027448521) (lf 3162443) (lf 107761266884616)) (node (node (lf 59926403964965) (lf 909834884787814468) (lf 59926403964965) (lf 59926403964965)) (lf 14832853197) (lf 9372026939125384740892) (lf 1125984578634203148)) (node (lf 12416622761) (lf 958579) (lf 9372026963314640552008) (lf 11007066148))) (node (node (node (lf 113810124955783) (lf 111062083518506) (lf 113810124955783) (lf 113810124955783)) (lf 118761216090308) (lf 3424537) (lf 141298653642794)) (node (node (lf 270361) (lf 90167872634916) (lf 270361) (lf 270361)) (lf 14832804037) (lf 3260771) (lf 882780298319020040)) (node (node (lf 25841409253391) (lf 1126034055449460852) (lf 25841409253391) (lf 25841409253391)) (lf 14966972575) (lf 8855364989270316662824) (lf 882786900355088398)) (node (lf 8389107765) (lf 1135043461982617780) (lf 88519813152776) (lf 111061010382922))))))
set_option maxRecDepth 524288 in
private def p15918 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2802087c0db08a6115c2e684550b9e043c1f685ab00f615540ee84590b96012c2dd83a5063a0b5c1cd8393049208fc15e817b049e042c08b82790aea13740c9813308d21292087c45308ae173403d855503ba043c22c85cb009616ec1d2831d05ae11542e7844b07360e4c34e8415077e14b42de846509b6036c13c8175049e0af206dc45300f6155402585bb00120034340854680f701ec22984590b96115c2e6804b0b760e9418e84550b9e112c124823f06360a144fd80a7014a16ac2ad81ff03b2105406d852702f6118408589ec850b01ec22984570b9a11542e783ed050a16aa18dc45308b2172c22b85cd009616ec1d284550b9e161c1e08694850b029c4fd4175808e114c22c85cb08ae173402585bb074a0c7416b844b03ba1054294846301b603fc23c855b00ba151c0ca809281b7011c22984590b96115c2e6804b0b760e9418e84550b9e112c21d80db077e151c03085bc821f0f9c03d82f508a611642e584570b9a012c2dd83a5063a11542e7839b07261a541e083bf0b0e16f40ba82bd008e018403185470ab6036c0ed81d90aea16ac08b810e82eb01ec187845308b2172c22b85cd009616ec1d2862680f7012c13084530b860e4c1cd845308aa173c22c85cb009616ec03d85bd057a011c15c803708ae17341d28249048a1a541e0858700c2018c2a3855b02ea076c0ee81d90aea15542d58117027e094600d800280f70efc128868280f30e6c1258249013e01e403d83d084bb070c31440db88aa114c2e7820506b6040422b85cd0896036a0bac45508a6173c102835b0202115c2e6844b07d60c6c06dc41501b6149a025c04b00120e6c1cb82828097114c22b85cd08b2172c22a85cf07360e5c124824509460e9c2ba804b0c0e0a1409f83c1077e161c2de811704ba16ac1ff83ed0c11012e22984590b96115c2e684a3074e15d422a85cf0896281c012801f004615542a380ff05b605d42de83bf0096011c049847b08ce146c1e9404b88a611642e584550b9e0efc1c9824b049208fc30a804b009a156c2c389f701d905d622984590b96115c2e684a3074e15d40118547004a155400f8a09140e0e6c1c9824b047e281415e82bb04ba28440ba85870092156c0768a138082000a0bac45308b2172c22b85cd074e15d422a8249047e05ec0ba811707fd284622a84530b9e115c2e685c307d611642e58249047e185430b83c107fe161c08b817a940b114c22c85cb05b6115c2e6831f01fe011c302c093016f11e4231847f016d128e22984590b9611542e7839b07261a541e083bf0b0e16f430284a3140a0af4023806100c6151c2ad8101032a0d6c1028a0108ee036e230848301b5181622984570b9a0e5c12281dd1412245c2aa44a38c0a114c22b85cd0b860c6c22a85cf07d6112c20a852d08ca128c294846308f211642e58695077e16f41e08587049208fc5038a0102f6042c34b813307fe045c2ba4a01808e01842a381011401283e1348a0d84b2282e4d084ce9413076c0ee8575004a1552503c193032a15d40118546940b114c22c85cb08aa173c12e8a038b7a0efc34a4a0185b6024a21dc20506b6105421d852713f314e429b49c793160522340c39b0496092403080a08cd712bc092449589de132a087c66b0d02043c24a89c704b505d622a84530b9e115c2e685c307d611642e583a50b760e9c2ba801f004a27e40ba80af0c5518b6316840f0c4d27fe1ad80dc93fb095c262c3a3098a19f629884f88cdb19f430a815d0cd927ee1cb824b048a02fa4fcc9f50cc927de0bc89f5807e000a4f9c0330005137e15284de88d714c423549bd88aa114c215834d0c61128625089bd04d127c601c800293df066c08b813893db12dc0dd49e985be0dd44f689e9073e0a54194826287b311641ec49ed86ba0d7c13149eb852a0b424f4c2df05a113c6019806489830e14241853909e1035e26080d693cf04141b5806301d9279629c84b682eb066c107811702e9278e0838917072e09324f0c0dd0376121429584b893bf045c4eec20f03891306243822d08ce130210fc21f03e1276e05580b1065a245a4ecc3bd076a206a4ebc28f134f269c0a44917820e030224cc3b7122d11d61d18499024501d603a849b0a4211d24eac30705e1274e29c851493a3148429a49cf806a05b4032450b8a62142a4ddc1c3023d13f64dd826689af13bc26b44ab89fa116e22d84aa939b05fc0a549cb822612be4d7849688bf117c25749c9895e095c4e3c45f099927161de8293134e052a4e1c9a504cd270622f84a0937f128413589bd88be13624dcc2c3137126ee26b84ef093d172622c845707520eac2e449b9876a26a64d483a289c7148427149b788be12524dac2b304c526ce1d18499893214cc27d49b1825a044a4d7c531091926b61da89ab88ba0a424c3c98709c512ce28984b28033006404f4095812a001401880848b53101c2d449a98a02139414944df8522137c12b49a7895a139627784e488bb13941d1845d0a01269626884e093470a4412d84df89be268629884c4933f00c404a8084933b04a4091499b806226660028002932f00c40014995874609ac4c9c4fb09a314cc26844ab895605224c4c3a31312052a4c8c5210955263e22d898d89fa0e8a4c5c3a3131312ac4c3c52109f92616093898389522606299849887ab0b5c0c983a907a9) (q (ReplayFast.packedGroup 6 0x115c22a83970496091405f8021014e0fd4325405988a6115c22c85f308fa01642ac805f13f5018e2f884050095017e22a845308b217d422b85f307da06d4325830907f101660ec80fd063e02d2012c62d0c55007600e8003006618c200ec62308a6115c22c85f3003a15640ee831f008e11542fa802507060d6c1ac855f0046018c02f858d0a9a063c02c800d0016177c18d858280b303fc30240558bde02a42d7402588a6115c22c85f3003a15640ee831f01fe011c22a85f5016a11f4230848301b6157c06f86308043115422984590bea115c2f983eb07da17bc05385ae803b0924122823f046e278c22c845308ae17cc01080030036007406b86428043092c1228397017e115422984590bea115c2f9838d046e00c407c85690042157c05280a300b2015c2f780230b1a0fac1e2869c804303ec0198035008e115422984590bea115c2f9844b047e0d6c10280db0906118425e80550b1a00842c181db031a08b410e82190096087c2ea402188a6116401280210bbe15340c780dc80ab115422984590bea0d6c07d804701b6120c2308477006200d40048249046e015402d854d00460b540498189030e169a06ec45908a60b6407e8477072e09140498009001a245c2ac40b983ba104405c852f09ee120206dc20501b9035e22c845301ae0e9406d40d788b2114c06b85de826711fc29584f281ab11a4276408d8086000a026c6470612115422b83f9038601340468022816f14cc28f408d811a0354001408d88b2115422980b7011a17d206dc3ab0b05035e1d3857a8147115c22a80a501460fe2026c04d08ae11541fb80a907e9013622c845708aa114c06b85f50bee01342c283a70c8502361e1858e809b01340468079838602ac00d811c809b035c122804d0386276a026c001004601e4033804c80f3114c22c8078809b115422984590bea0e6c1258249047e02840bd854f0b1e01341e1861481af0924122823f046e0c2405680b10386278c0008023049208fc00a806702f6191c05bc45908a60efc1e2858c809300ec4cc402381b601240118453047e09240bd84570bd211642f380b70afa0e9c2fc819303b6011c22a85eb089618c406f855d040a035c12282370ce607340e8804a81b7115c22985e908b2179c0b280b78092023612482450275008e024845308ae17a422a85eb08b2179c1c9824b0492091411f858b07821a541d283a70bb215f418d813f0012008c2a480b70aba023433689f501d9023622c84530bce152416d84550bd6162c1e085fb04060644024844b008e01a40998093006a00dc019847701b6118429b843680930234024811a8187264c1d14049818601240e1845708a617a422c85e7011a05962be83a70c4d0126024816d02b6115c22985e908b2179c046857d074e11542f5816507d219ec34a83b7086a1a6c22a8453085a0e8c0f384aa82cb115c22985e908b2179c046857d074e1a5a061c11d011b0124023810b08a6115c2f484550bd611642f3844b011a176416b83a50186162c08b85ad07da1a5c22b845507ed030e0c883c1040605941eb89d30961023602480470216114c22a85eb08b2179c046800900461524080819505b6024c23b84610962030c2d681170b160f0410181648187114c04680250aae008c2a484570bd211542f583ed03910236024845308ae17a422a85eb08b2179c04683ed07d616b42f181170b160f0406180a90c51030e1cd824b049201b40358031013d023602480470216115c22985e908aa17ac1cd824b049202342a4809f0062030c2ae806b06b6081408b85ad03b203f44f040c38092114c22a85eb08b2179c02e858b07821a7412e811e811b012422984550bd611642f38393049608fc04680c3022e162c0368069078200cc34e81c301d5030e22981010092011c08584570bd211542f58397049609142d681ff03b207242ab80c3037612e4231848504f227fc2ae427988ae115406f80a507f219920e4c45708a617a418f81d908aa17ac0ff8101021606ec25b846108fa02d2024c10b08ae114c2f484550bd611642f3839b072e07241d283a70bb215f413c8549050a040402481170b5a07fc14181d9001200942ab831f017206ec4f2847c86370924122801f02790126142845308ae17a422c85e703920e942ec83a70afa09e42a484550bd60e4c125823f0b160f0430a869d009215744dd80ee850b114c22b85e908b2179c0e483a50bb20e9c2be82790a9211542f58393049608fc1f683eb0b5a178c08b858b016e157405480ee84f30e6c1258249004602820e4c23f0492114c22c85e708aa17ac34a83c10b1605e40e48697086a1a6c22a8453085a07bc33041c988aa115c1fb81c30c4d05d61d18987051d04ce22b84530bd211542f58245047e0f9c1f683eb0b5a178c0e480a9014e15742ab80fd06b6081406e831f03ba02e4241853908f9043e232851881b7106c22984550bd60e4c1c6823f046e07dc1a885d3083e179206ac249047e05ec01a8176816f03540ad83c1009201b430a407b849209144cc813c8097114c22c85cb009616ec16b84570b9a0e9422a85cf016e161c1e0844b03220f5c28b846308fe01ec2aa81dd01fe0c7405a40b788a611642e584570b9a012c2dd83a508aa173c501845308ae173403d855503ba03fc02585bb063a11642e580db021e01842a38195016e) (ReplayFast.packedGroup 6 0x12fc116413f86ea04fa04ec1090139094e0ef89ee8497077c4ef40a18212028204fc109013d03ae08280ea81d3041407440ed820a03b207cc10301f103de08180f684930ef4148424588a20f5211fc455088108de22b841883bb114c22441db88aa10fa0eac4550879074e021829e839b10cc2174121824204420e4c12d024906361dc83bb0766253a0b2c2a304ad029601f80ca80f713442474075850a0442031c4f90745013614f80c90115012e22e829306620bcc1888994804b26941494023941a099a010c26f04a5007e03a8126803b09bc26789a104a5006e27784cb04b5006600c8165047e08dc0f9807b00de0e5c1c6818d014a0c5400d821d0099006e11b824503a6115c1cb838d03ba0c5402585b1080216ca00cc01900f6008c22b8397071a09241228237027a074c0108025003e006c1e2800303ba0c5400b804b0756007420081db0d1500762b180730a85006e0108025003e092400c8245027604f411b81d300f6008c22b845504960e5c1c6823f0006077418a801b002e0bcc031829b06b2055c08b89e707ee02ac00e866680c70e4c1c689bd06a1007600e804a804b01ec037824b071a08dc07c401f84920064122813d046e074c011845908ae000c0ee801f0b8216fc03185b4804301ec037802307360e5c1c6823f046e0b441e7838302b20d3c0fa401d88ae007401283aa803b100c203856700e6152a00cc019003a00820b2c45508a608fc11b842d08560d340f84021849208dc03d806f030e1164229824507a2063433982e10d1200840e982bf03760c440b2401d803200740c6c249046e01ec037818708b2114c1e880a50cfe19dc18d838302fe1a8c0f4818c803b006403d806f072e0e340528383003a0d3c026401d803201ec03780a50636007411b824503a6115c1cb838d03ba0c542d9840103a9006603d802307820f3c0e4866f0ce600640e682c30ce20f1432a4019839219dc00c8672839301ec1e083cf02fa008c0e486990d160a0c0e682c30d220f1433342838d1601ec011826d03ba199c14183c503b70b0c34841c980f608dc1e083cf02fa008c22b824503a6076c34481c900420f0c161868d078a19821e1c3c30375076e11b824503a600640e781da803301ec0378237078209140e983cf0046115c1258397071a000c18a81dd01f200640ea804b080217041d5c56500e615121d3c40f0815073622c81cd07d20eac1d385da87d3116422b85ed075217721ebc12f02490f161a5829e878710042e043c180460e6c03d806f071a116422983d105a205641cb831506b10e0e22a8453069210aa1acc23f046e0bcc10e834903e90d3e18a821c866f09ac20584d5063b144c29141cd88b2115c0e641d588b2115c0ea431b88aa114c11f823703e607c41a7842a861f262c4e642e18cf605fc33942d9854626b216bc115050b0e8c33e848c850713f409342799302131a12ec4c504b5087e21380d7931e14d203dc61b046e09140e9802300f6035c0ee81db0c8507760ee8636843b0d2c179418d846e09140e9845908aa114c2cf859d0b36164420e8599052a165c1df818c840713fc1d141db88b2115c0ed85c90b6e0e9c2dc41dd839e193a0edc45908ae15c42b983a50ad907664d9812483ab17142b783a70b8d07362bf8581074a15e20b2c45708a605940e684030802164a0e6c45308ae059402584050b490726122823703a6008402541bb937e049a0c9c5030745064627d83a281af008c1cd839701ad063633a81cf0d3d062e15089aa82a30ef44eb414f84de095a011c18b07360e3401d804305a2008c2298455085a11640a883d0804700ec01f8043006a1164229839b071a0b441e8861d07260aec0a8817d06a2053c09480230d2619c4348868f0766048c1f089b280471844334865d0cc60b0c15380230bc210842e8414f807600fc021803508b2114c1cd838d05a20f440a7861d07260aec08d865f0c221974331865305860a9c0b185888317062c05280390c61062e020863083130e8c4c98266814b0e6c1c682d108b2114c1248237014902760ce809c82cb16542d485a2828b073c0f4812713060512060c0bb015d006e00d80c0827f0b744f5413385c20d7c1cf40fd83160f4a077c10501dd03c61c3838b05750376191837905be0e7a06ac0f1066e035424540db86120bc205ac1dd063e0e1409980b481b3128409240d78006001414140bf806a000a05cc2b3006e019a052c18707a1028e28d84f708f50066125839b04920062049c34b0539018e1d2864280ab14ec27b8486809b195c0f48668803b007422b84530bae0e9c2bb40218ce6073c34c401d88a6115c22c85f3047e00741c9824b0042157c07780550126028c2ac80ff009a0024225831f01720e5c1c68245046e075418a8062809b024c026801d08a61164010855f047e0e4c12580ef08aa115c1cd80a507f20c3c15e40a588b2114c11f801d0726092c010855f01de02a4026839b072e0af4141826081270154325404d809a015611f801d0726092c22984590042157c07784550bea115c2f983eb07da0152026c393003a08fc125845308b200842af80ef009a185c011869d05561a14183826280430084230848308aa114c22c85f5040a0d6c02fc0fd01b1016601e80028043114c22c80fd08ae17cc23e80210ab20c7c0ee80b48043114c22c80590b5e))) (q (q (ReplayFast.packedGroup 6 0x13b60b68465099613b408f44f582fa0552277c00102ae055408d811f09d6081c27744ed840e13b2279c46d02aa13be11084ed833207ea1b5c36b01dd13ae08f81df0235137609b811a89b704dc08e44d584ee095a265c16d08ca077c08f44c785e60bc419083148987023c00844c186ca093225fc11b041e047225ec043053512ee138825689730d2417944b782b208240aa44b5864604ca252c159094a0552258c37d01f112ae11180f8894b066c10481fa894707cc06544a186420de4126449d86920a72064c22306ee032407b448f9302134413484050249123610a80ea864b0c9411b448b876e051a0d0c1a10141117609783b108ba0492244c34905e1121e01a81550442055a071c35f06ca0bc200cc01901c5099600c82648267006409940dd803203721cfc01913d1093600c839e83f7006412641f983f208bc0fd44858542120e15f829a816f02dc08a447b88f614421d2c2bf04cd01ce1a680cc80e301cc03883a4890307bc0ab447f825e048a23ec3e5135511ee22f814888f307a44c4447787c20a12239c03500d111c6152817488df00cc06f806a81270104049446d8086055a234c04302b1119e15e829c88af0b0c22b446582da046a231c00513e111860968122874b0ef41d2445d938214221d2c3a5051d06261378188874f0f6c1d3445b898a096222cc03f03de056222bc9c3051d11561c684d880eb057403a44539416099a074c0e901da0844057432d865a0c9c177444d842a05e2224c359131910ce0bf843288830c4421fc2f505dd10f618882f505d910e61888437869a0bca13dc2a304f507fe218842d06c207fa219c98d032226444c0814702b6267408d442f85c60f62209c395073a041408482b900cd103615382a30ed110264c6828509c6135c022431d863a12721f8c2c3051d0fbe13886f887a709dc0b243c9837e04721d6c2e501390e9621e84e6841b10c4215820d047d0c0625389af082907fe109823e839b0a4c19882f081e30c0417840458586011205bc45b092101161e9826680572634271802b05460a441988285092a07fa015c04510b60734022802b03220d3c4c0828509ae217405b80f10f1a001443086d904e604bc1348405076103c6092878d000a218409786d880570734031831b03220d3c4c0828509ae26341ac84e31322011420983a5137a0a1c05b83ad07921c943b0802b0133073c092402b8c2604a409786ad005a00ac12f8261065a02641b280f1073d0f264cb825f04c2187c3da82b706ca0bd417c8305073e09943db8445081e10ac21983f0875b09b41e48269132e0c443da82ef05e60bd418283310f6e0eb412443c984da09a418882ef05e60bd418283310eca09241d68760874b011442e436d85460a264c6828509c6125413dc291048b0cc40ffc2f105ea096a06ac36d01a90736022885682770d34178412186060bc2022c41b02be0114151898d050a018c2718359092a26bc14883cb0792095c12d811502220d4c0ff83ef04890116022812102be26344c8814702fe06444c081cd000a04ec3cc41cd82be018c4d7843b03222604372813b839e0722090c063135e0a1426b8121000a21b405b878e82431b6c1fc8870816f0b0c4dc826b062210fa022c04502be26344c8814702fe05f40a481e700c626bc0c880b706b2138c0e684130542048409d8331069a0a4c15f827b0f4e267c3ab427b82be10ec37a413b931a26440af814903ce064405b843108860bcc188840c824326f421d812104be098c1948307051209ec1328107048e0424121813b004d0a2635a89970d4d0486218844305e60c44090426586760d041cf404582be26344c8814702fa05240f38063135e064405b828509ae0d6427181cd0826011449489270ed20fe437f843706620a24218842f088610cc1e382f3062210241d28264886f2634271829313720afc4cf87b8808b26341ac899109c60734150815f0292079c03189af050a135c00c825f04c601141758323062209b4218842f088a0bc417f8305047e08f41cf827b04d210e2022c26d131a0d644c884e3039a0a842098063063626bc0c8834f0892110414482f3069a0cec1a082ef05ea0ca40018045132e1dac1d6876e808b0a1c0a08045089a0e7c13d8439137210da226c247047a0414084817700d910360e7840c88970bfc1784449860a0bba220c293087f0cc4179427584ea1302071c0cd020a038c1cf443d88be051a21dc12b022110e649683f90e0107360af81cc886f1eec1fc86b8884f05fc093412182421032210c0c304d110761518174883313140b24245848a0f044fc8514882b06e408a441382c20a9c0e6c1cd06620a42208c27304d107360a483cb03ce0732203c2770ded100e172809e8803070408f43ff811e01421fcc15f07db04c408843eb842e08fa1f4c40f032202dc20543d5841205e21dfc161054e0f2a1d6c40f07e20efc1d643d3851e09b4150825e879f00cc06f80d085070b0c13540ff81be02c207dc3ab021e0a0a06ac0fb01a90136020804c816b03fc05a43c580820f1207ec45101f90f0e22784128123040404843c1889a10e21d5c45107a50e8e2618488873713dc2754397897612d21c9c4bb08e50e3625d846e870b13bc238438389de11b21acc5210a190d3e2998506863714c428e42e18a621412142c50107450a0e27a8384845b) (ReplayFast.packedGroup 6 0x1882136c105020e09b4056827f04a7094c317427f84da0c1c32082f50c7a0a9412d84c909c618bc13f8281858618fa13fc28d04560cc40cb863a84db016c1f38243047a071a129c103020a094a12ac34b010d07de01d81f684a70d2c02080cc817302e400041f782060414039862e83a304ac089408782060414043407980f22732005c109020a14d40058066832f040c082803f019905160828107060e02b20a1c2c3137226a41dc86a0810f00e4066405b8a5a1882014c3bd028d000631a805b02b60e3c1ce82350c8218ec31f83bd0052065c168861902fe0b0c000402980b608f4123803102f10036207845c800300040848107028e154429f84a909a2099c136800d005217f203cc983084d016e3178103020a08f411a8073094500660bf84488017093c1cc8109020a0e74083805b0b22002c31080030a5a01e4125827f005d002e02d8103020a08f411a800b0032033c043807303e1021e0678399071e040c11e839d046a07da00cc24f08260d2c312400b8542056c02d824f08260e641218105073a08d408380030a5a02b400c825305ea0d240038295050207440be80870c76002c2ff860d028a182a005c00b04aa13244c881ad0285021e043860304e21a1a2c8c23d048e05da00cc399071e040c11e839d046a033c00c81f083ef00640fb436983ca0cbe0cd813c80b3001402c432b865e08da075c36901d5022e01e808a83ab08dc192832a81e3075427680f103b5045e08b83fc82a700d40b68152826b059c09a811a889b066c22641a5842203ba087c113034a049207ec10f01f9060e05580af06d203b20c0c1830301163e00081588b1b010c0aa43d987b20f42260c2ef098209822c5c2a5052116260f982230199130613184b505e1100e130825f06421302145c26f05150596201816489eb0acc12f4123825610ec27a81228a1b070c08e44518556143207dc45101f515ce1db8572889f00d4227458781be032a2c2c1e10389160e4918581876e24ba2bfc1e702a5121e01a84868a97073c213454984de152426b84950a9510961d984248a93124c24f85488afb15f44b983bd129515f61dd83b9128515ee43e83bb113d15e64e085488aef0a943b645758ae606344aa457387760ef44bd45718eb60ee43af409d854a057404e456f854a1d322b6c3e310ed10060ad817d08910f0e0b5840087370e6c1e1456985560f2a1fbc16d023d028e1fd80a307ed159e0f58152890f121c0b6853489d3081c0e343a3874613a22b2c23302ed1526096854885070ed41db881681ef088c07b402585860094141456383da05622afc38901f115760b08554889304b422484608a5f14bc03140d781ae1092026c4af030a0b3c026455b833e0f622acc2ab029d155e49281630ecd15561db81488aa704f408c452f9342053a1cdc39b0a5d114e13884528a9f0edc1dd891e8a9b235c1d988d289070a8424182668a97099c242814e8a93044427a84608a8f04dc0de811888a7114c25d454587c60f94490454384e2099a2a0c091075d14ee06f80ac88070ed4262406b80ca100c0354539841e05da29bc1e1064e245a16dc4c505b5140e28187d107761f0a29ac10502120192293c26f0a4d14ce107820708d9124617282b8884b10d421242b5822a0f2c1ac8490830306040fd42af855e0ad2075c20b01d510661da8271083114c611380f88a5b041c08280aa8a570d941af82ec8a530e2c1a8452784e21afa291c15b03ce11b21d3c3bd05250c7618e83a68a430cfc18a40e381c60a7228fc26f04d1147601b82c5055e0a6a28dc271141d13d60ad84f48a330d2424e80e381c60a7a195c32b05dd145e26b84950515145609681b90225144e18884208a231254272827b876a09ea286c43507950db61da836c8a070ee41de87c689e709bc22d44a189420ee41d987ce89431f441da87d4891f07a40a442b5856a0932245c0370692127415a820c889f05a40c0815482030ef421940fb820203ea20ec3b5083900660198018828b0eec0a243bf808613ca194c329053500ae1da802a832b0ed41df40b5889e02d2048c19501210a5601b829481130d6c0444481806e1282147c161091508ae1de828e83bb08ac0ee42e98456140a0d0c2e903410eae01f848086cf123c1d842db84ee096210bc0430539028e10b836703b5024616d809101460eaa0cbc197030d12be01d84ae8a130b3c14f4507848e08d40c343ab832a0eaa07dc19505b603ea282c30505e1033e0818105019e18ba173c3b305cd02060be8080891b0d8c246442184de1082050c19d01410c36185830d049912be0c28158816f0e8405b4381853a0b7414f41dd87020772250c2b30531038e16e80e305e61284178428b84ae0a2c1334449895e04421e0c5fd025618ca173c43507ba11241e542958212040c082802d052a019a04ec249077a269a044c2050781020e15f808280170424083856d0aa6002c2a0408784ee09bc300402d810e00040444027804e00b4173809c8a070e0407c417182e205cc0fd4501859e0a6a27fc46b002113b61b081da890f05b40aa8157090e13b227ec229044a11a2197c32f0656098227dc04309d6047c08d8157040e13ca27cc043065212f2191c373049a0c8c190826086bb03741bc826106420932194c263053a097c194837506ba0b7c12644b586e612d227bc2a504ad)) (q (ReplayFast.packedGroup 6 0x127c10c84e5074e08ac1aa80d4851f0104230421b8556086a13cc27909a908b619f83668437272414741fd927224fc1ce893c83af04bc1d7411182fe11fa007c15d054a003c1d5405185460f2a007c4ad094e0e1424a89af00a2095c0078110831f26cc0934113824a127c26b849504b103f6096817f08e901ee089807b0821004e13b813108ea064c0c88285071a26dc4e0834f092a0044009843b07ae0ebc26a818f05aa075c0fe80fd043608b225ac3bb07721dca187c3bb061d12c61dd81cf03d201e2255c04103e1124e1888331004911661f18062875b124c24f8122864f133413d416f864e116201ac16f006a055a030c061075912960f487c481031f544ba82c312f5016e021808300b60b3c257818501920554040802c894726cc21344978066161a07bc2770985031601680f7018a019a166c2cd0141123616580a0884b0eec1de896087d326dc2bc41f583ea055a132c26501610d9e19c80a084d309cc097834f06cd00861378021088209a2089c13102250dd61198374873f0f6c1f4407d869a01f20ccc16b033108161dd842480ab081402a435f87c60e7a114c35f0451101e139812f080e10421adc005027d02261f1802a80ab02241ad8054890b073c42940dd81ba0bca241c7eb025e1f82124c7e104921f7a045c005011511661af8373014104e61a180a08213041415682b1027204240e9435186e60c541c88350865309c4134426584ca0bba113c349052d07ee137832883df070c05840d381be13c203ec03f03de116400180d300fa089c258415182a20dcc15b81fa88fb0ab40504415825a105214cc041067e0e2c1c382bd05310da60e189bb0a1a0da41fd40ab81be02aa23dc03d03e101a6033848d00d111e61378a0d0a3d096613782590a3d11861a580e288bb0df42554103806e040a038c3dd00e1115e1b9835086eb09b411380ca86af0ed41ab422986ea0b74050419982ce021c112822902b105160cc82410466051222ac03703e11126161826681af0ecc1ee80d6887f0d2c15982ad0562010418382f901420dac200c37d04390dae06980cd04160daa1d8c2ab09750eae0ae80288707073c1eb436f89d600040aa42d38756100422c42a9821e11840d589ca829f06bc0d58414821f04b407dc19100c626044d7810e816b09bc24f849709ae0e0c24a82e104ce09a4009814f07620b4c1b780fb055202d2212c3e508f1101e22a801287df101c13783ee880f101c472441f808607c220ac66b02250ad615581630569104e13b839c880b0f8c1ef88aa88070a8c2b743c1819a12ac068439987320a121dfc3e507be25f2025c2c300950e7e1f283df12fd0e760e7800c8733135c24a826904b30c4421f825882c30edc0b089c6838b08ec12081c4872b07bc257438f876a0d76151852e86af0a8c22b431f89ae1254133848504ad03ee24f849709ae0e0c24a82e104ce09a4008801304ae09641d883af06de0c7c1ab80fa8653064429784d109050c8e1f283df12cd0c3604b8066860b0cf409042df860e04ea168c3e507c625a215dc309027503a607480ac855f07a404e4295850a09cc26b8268851b0a9c17341f583ea07e41108154832b20143ff88030e6620243fc8435076a05840f4847b03290a06104808703da05e213fc30905dd0206172808084db081c110808684cb14dc056425585f20282129c161032a107c0a441038566040a126c2df0141092e45281b910bd092609586c0848f05fc048405580aa017a121c15d0ed908f611d8241038d07de18381f6846f057420a423582ba04520efc6c503721b420c6c30503ed060e11c81df030506062b9818d0aea0ed44a84001800206020fdc001080507de00084c081c7000407141f1800214620cbc001055d061e000830c82e300040b84151800212d20a2c0010949050e00083be827300041914133800213ba084c00106b9041e00084fa820b000427c410380020ca206ec00104c9033e00081328173000406e40a580020e7a050c0010499021e00081fa810700f4284408180c20282038c3b3050901b61ee8424805f092c017405b807a1402005c2a504910006000800b0c920c1413f400184a61904000863d05461912000c00104a61902000c06d00b618ec143800107320e3c121839d00e214d40188619050208ac27084d1130218d431f82d10c9a08dc135817f084e10142d040718002141c018853480db01b40438619050e016c000863b0212040c12382350c6a061c0bf853d00e21582036c06d0216021c143805b0002090c1ce8395048e0204002863502720f0415d856a80db0a1c02d8001001601b4324408180b618ec08481030106033c198824909ce117c317802900720202041c109020608f411a81e703e2054401c8082810f183c02d863b050e0004005864902ba01b631989bb0c41016e02d86190c7e021c32883e500da050a043c103020a021c052862e810f07bc317405b83ee1944036805b08f901b619881970c5d016e1da86448017090c0848105047a0f9c02d80870c1e002c4e781c48017021c307800b006e0424082800100da0e741ca80b9028a0ae205cc0870c1e002c019862480170424082800b0a6a02e431e408784da18643178087066200e402d83e70486040c082823d020e071c0568255028a01cc17a86410c7a194415283b9134509fe0828107015a) (ReplayFast.packedGroup 6 0x60a06cc34b04990036085800c80f70ee41294011825e09dc1e9847f0022075a00cc395002500360068019041a0364009807b086e04ec16f846306220bd4447851b0dc90366006889a80f71fac006c0d9001a006410687e9002610dc15d84630622092c03d86e281b3083444c800d835a053c13d812d0fc60b841398887039e003406c8885062209fa170c27b029e006410686dd08c6004a0d6c27b10fa053e106812380fa004a00dc2a5003503ee0a780fa81fb125c03b80d2816f06444c48981035a049a00fc981135e048a00cc20d0026006400f807d016e03f41de82f705c2043a17bc1f70f0903f61a689d50f0502de1a689d50ef9007e00c820d083602dc07e801f036d0b4e0e7831d0a9503f605b8019041a004c07e81cf00fa221a07ec20d01fa01f416182d3025a10e41b242d383ee206207ec34d00fa275440b40b78032083400980fd016d06de0fb87e881fb03f40fb882c81fb05fc1f1854b093626440db83bd075603f43bb82a9105106de0fb882683570ef425140b780320834009807d03ee1f8a00cc0190f260b4c106801300321e5c17b81b707be02dc39782bb0e3d02de0ae81b1035602da0dbc3bd021e06dc39542f785521de20dbc3bd03260a141c989b7092a13940db42d380320834009807d0f21006600c82d3041a004c17b841b003e083400982a90fcd0bde3f482a981be00cc15442d380320834009807d00661f8c06f834d086e01cc1be83c085530d3421b807308ba0f3a00cc20d05a60bdc00c83bd02fe1d2c09682a8803305fc00c83ab095a129c1c2849509ca26bc0db888e85ef1d2400c88a0803f0b0c00f83bd02fe06bc0d6898885a7083400982d300fa1d0a169c2d3041a004c17b807d041a004c43d82a502760aec17a825b099a26dc440851511090bde03e887e85a71cc410682d302fe1fa41d584ad094e0e1424a84e5135e1f940dbc15d054a002c08a805304b6095c1a981b9036e017c18c83a305ed0b4e10680130fc60b4c3f5407d80fa10da145c0010ac6021a11fc42d06c208fa134c3b5091908360f88041041a2102123c00500b5083623d8455095608343c5873d00322132106c41f108906261db819282ab13fc267413184e6075a07bc12f01ed044e138831e8023091c008407586f60832022c34503a500660ae8018804300ec0c281548027004c010804511920f8446540459096004c01080450772232a022c021109a212c02288c1002600841a840458822230a010c84d0042004c425804503ee201c4258013109a008402281f709de212c009884d004201140fb802b09d50116015804511ea0ee40874045805604b402288e307720f52022c02b025a073c08783b9022623b2015c3e307ca23d2010c8af1096213400988bd117622d426d83e10772062423b81910586135c24a82690f460084377899b0ea5004e425884d002600ac4618507084d004e426884b0026011403a846b025a10540e781d9076a200c0fb88dc80eb212c0098045109a0b840228485025a043c0928075093e12ec4754075876a04b404c849f09ae125414588e6808b136c45b88b5115e22ec02283b5117101161f1845903120a140c889a10586135c13487a30dde061428b40139096146400983f8805713d44604013802601d423583f5005606340fb83bd050a139426b8131008a057419d82d6805700ac470446b87c6105647081f7100d0fe64258519002623640fb87fc87eb142446640758986236a009c84d002601d41fa83bd0a0e10421fac075109a09ee13d82e1835606bc20a427b877a043a03ac3f511a9004e42688cf1186004c1f188ea802704b41de80fd00c60a1403a89af134213944d8827b0cb61964009843a808b07dc17080450ef6266c39942e183ee1b0a098c3bd050a135c03182e1135e11ac098827307f2004403a84490a81130e0fb8800882309bc14284f309ae0bd422482ef062210442614519909622dc45a88bb116222bc1de83e30322260414284d708b226840e782690a96049c37787a302fa145c26dc4db1165145e0c482bf012a1d4c010c2a5004114260fb87f889470f8c0e784a28a0f0f8c46444d384e2073219bc2c3066d02460488010867706e4402412186760482015c3e300550736133802309a60bd427181cc8a03117c2aa44fb8f661bec4cd875e89f30f941ef88f286a30d443fb44f583ee1fda277c3b9101113ae0c88981039e0494096880086a30c1c1a889d489d304bc0ec44db83ee1fd2261c6f10f4a266c144875489830a941f844bb84de145a1a8c35105dd123615183f088fb0a9412e410d836604340ec4289854a0a2221dc7a90dee266c3ac4427871e23121fac8d311a2233c1f1838e8057237401588cc87ab073c0ec43cb825607621d7c23913b50e9e0de84da86af09bc1ab436b876a080a1b3c2c313890c3e0f483e5061d0d964df812486ab1e4443e82c310fd0c9e0f4885483770b0c0dd4069806e01a214bc297059b0b1424642c7858e0b3214dc3390895029625e80a5042d095614d829d058a08b211ec36504a9076e1fd81db07e907e60fc80c903a5084e17c822c83b7084c0ed4179847a083c0bc42d5823e13ac274424d856601040fb836a8337066c1ea40b9817213d2115c8a5114610d4453422784320bfc113824d04bd0866158847c81ab139c193401f877a05fc2138079003e)))) (q (q (q (ReplayFast.packedGroup 6 0x59627b8164831709c426982850586125427b872682e7070c17b81ba82ab0c641a98960825b06f4096811c8147028c18e415383d600fc06f814f02a5028e0f280a2828b00fc23b413d875609bc1dc8400824308ec11c81c102e6154a088c0ed08de0cc40c540ed81be00cc2c483ce81d307040b9811e80470b0c238401b8046006a02bc49509ca002a011c12106120aec4dd850d038606ec1b480af042a03b402b82508037101400d401d835e09e200dc01b0692036c25c8311095611ec20f801d119e12ac3ca88e911ca0b4c475401d8036122417e8121004612e4188848905ea0d2414b82a1003a12ac426401d803a147a011c01b0692036c25c8311095611ec20f81f7092612ac3d384ab11b6237c16988e08037008c00d80e9024201f424383c301da06ec0f688e911ca23ac20986f681d3008c00d807d03ee2362059c12f02a9008e090801b00fa121c1e180ed03760514088813d03da008c3d787ab0f6206ac35b402380fa048416183ef0892008c26782f5134203a417784f701660c4435584070eb906ee18481ee828b006c03e80c103da07dc06081bb028907b61e1808703da111c11f41bb91b6237c0d586f4828b07dc470413d824201f424383c301da00ec0248003048204cc0a28167027a0472088c3510037044400d81f7111606ec1de810103220a144c0849509ca002c122813b05ea226c16d824d08c61b82126c2a90e51091647588e5070610ea0ddc1f70182006c088888b12d625bc4b884130e2a212c21b846306220b4c3e541118376006a005c2a5048a002a05ac12f016a04420ddc0c1064a04ec21b82fd0622093419b83bd0842102c0e781bb081e00e417580a9065e0472207c13b05ea0aa423e872a88170ef408083210fa6118c38d4337818204ec21b824d06220bd423c88a0849b0c440fb8337077a22540e7824d03ee223a0ddc17f03750cde0fb895912ba257c21882d308c61f22192c32510960ef41cf884c864b07dc423401b818207dc1928943126a25144a48947039e103c2098709119e04ec21b846305ea0c44154840b0ee2006c292432581820cdc422813b086e0bd4188847911010306184827f03860fec1b480c106490cde0fb893f039e24e449b893d081e06ac3838493086e118c18883370f7d124e0fb88cc891b253438580f70f8504f6096813c8863257c4ae81ab0e1d05960b2872c810f0f0c09a83a7010d0ade3a188810ab2220a11fc23f08610a0601882b7061907fe0038a12828b06f40ff811b028a04f20ffc16703320a040ff448588661ea2226c44d076a0ee44ba447f87ca0f7c4ab4477800e000a235c3e5113d117618a852a88b3001c04640bb83d602ac05d808682ab023c0aa8448889b25b41d989728337047c08e82f703360342220c1e90ab910761e1815887af012402d436f859600041e84159800200fc1b7815902ce07ac04340d9817203621c2c24f07090a0e4ec828280a30ed402840898f1a02240fb87de873b0b2c0e941ab84e60e72044c85d011206ac1eb820d083e23da1ebc1ab024610e40d580890246240448182c3039a24120fdc2fd01d106ae0d588630766219a0d5c5450356012c459828f121506ae04481ab07ae151420e804303f6038c1a588b6883b0e7c48a43d78a8a012a0d5c545120206ac481828f116106ae161841d120d022604488f912220f5c489820d0356243a1ebc4b111f102262208089041a0f5c22e820d07ae128c486891d06ae246a044c8ff11fa022422c444190ae0504220844c88bb128c48c445991f612ac457444d82fe128c102892088971f941cf87ea86c3097c1b043db87b6012a1bbc37707760edc454437791120ecc44141d786ee0ee40eb43778e320eec38540f986ee03e20e6c26f0399096626684d904b110e61eb8439120503be0f4816081b301041a581f7078a024c16580d905620f0407c822f01dd11062a789090766241a21cc3d7076a241a0c1c18307760edc4b2418392760ecc4a0407585fe0d2425c8075030510b62a683b7077623c2213c3e50fe5106e13f849301b5100638e827112c50ebe29d858501fd09061848264843b033420083c081730d2c10e844b017212020bbc1770a720eba0e2c241038a276a20bc2a505461d8a20ac07d083e004a1fcc2f307f20bc2208c2050fe51036138843702760fe618882f5141d075620b81d487eb131426a43d7877a12620c4c15f0a0206221eac1f3040e0eba1d5c26f04e21c5a1bec069042d0c7e138831e86f3035c29182e6864309c41cc429986960bc41798321062a0de414c40c38186150a175c2eb062a0df406643a38696141206ec2f901b90e7e137839f08410c7e18f8284873f110422d4079836206bc03c439582ba05221c2c40d0aed0dee25a877484f309e41eb437584ee0a944fe43658556135216fc2df12990a0e141883286c3229c1d988a286a70ecc4ad435180fa212a15ac1b9086a0ad2118c3bb04610d3642f800d10dd0d1618483688677073c274432f8252076218ec11d065e047a18cc3b50772259217bc11d089a047a170c3bd0772250216fc3b912a509ee1f183e50fb5097e1da83b91151094e1f283df0fb1093644a839f1125092e1f183e5115908c60f4815d138d089e0fb87e083af0ef438641ad87c60f94499418385f2089a062c03101890296052825e829f08c41ba412d83c6) (ReplayFast.packedGroup 6 0x2a6289843681230a9429787ea80830e8c02040118022006a03ac18d00ea1222008c011011f00043f780010fce1fc40d587ea811b0004046404180820a6c1a5819b02f2069416a80d0811b1fcc39880ef0fd900460c6801100021f92008c011010f00043f3401180360044206806f80021f72008c0110002109a008c01b002201bc011404f8002013a037c00106420ef43f4804f89561f72008c00100221a9c36486d503d205843674011802200040118321007b0eec1de8834804700043f140118022006e00086c08023004400d83bb008e0004404401b8022000406180b7057e0c7c0bf83c5007a1dea008c0010d92000402387f88003006c04781f700020c8c008800100460f0c1d381f7009d008e0fb80010046004403780b508c6211a037c1f7003601bc219887a804700441d3800103ee008c1e1804f82b2211a011c001004607dc00d81828047004402c800103ee008c2198792804702cc000c011003607dc011800102da151c05f8087078611941fb8143002e054c4e7847301ce02a415c852905e100060008023078600441d38159109100060088023003602341af83c3074e04d4043804f02b20204000801b10aa0ee44254001878613f40218001022e0954165845d0599020605e8080809f006c027808d878604ba027c98d06b20a142728495009e021c024801b011a056c08d812908ea05f4048884f0e7a15644264091807e159a046c08d08060fc4390879d0f420a343cd408d8e92228c1158568809f0f0c04683a702b204cc0ad801b01e204f44c6835900362154427873d08a22142018c79906ba1e6a011c01b06ee006c09681310022266c0188091025a03a4008899b0062008c0aa8433009e1e5a096c0310046006c2b9801b02e60d7c0088031004604b423182851096015c39e412d825a00c2040c39103f500c643e80310046006c0988181010104c6074812f81b613b409e4081803611fc00880311336008c43f804b0f2100c6018887c8047006c097808101d2008c4244081825e004402c801b02e60204098857b08661e52098c87d025f004402c801b025e03a401180f1027a04c4216835f02ab10cc3c5413d8612070c1fe4131803603a4011884481230e84048412f8022016400d817300620d7c1bb812d803604860c9843308be1e6c39084410f41024603c8252806305cc00d847f06ee0a1424a82b680470d2c07640118046006c008803100b60d82037c2e1084a24da018c0310021011e1e28093057e0a84229403180360dda008c34500360d7c0fb80310022121c14284950022008c023889d11361b841b28746808f0a1424a8047037a04b408e81e3015e0bd4147825b08b6100c1d54047850a125401d841d008e1b5c13882570806212a023c1130dad00460fb8345002200c6447888b0dbe224c0d5889480230d14011801b027a011c018835f032606441428091071a27041a78495109201bc42686d702260044425406f868a006c1af809110920a14011813d006201bc08986dc8123006c09e812101da0d2c037804703260644142838d13820d3c24a80911132226c00886e081230a14272801b027a0484076834b06620c84371829105461b9a037c023027a011c1a2806f003611fc43f819303220a141c6834f092a220443e86dd026209dc09783d3012104f61a2801b027a212427c83ef073104f61a28023003600e40b2813d0102227c0c981e908be1d1c2ae889c827b0d1400d835f02aa04f20b2c345003611fc3a18285092a220443e86dd04ee0c7c27b887e827b0a142728495064204f20aac34b010504f637186a900161b72011c13d0316008c0fb87a6827b006c0c581bb004607dc0aa81f7027a23620a2c36308ad04f600d808f03ee006c191804b111903de47183b311b9008e01180f700360d1412981bb094205143d48285092a0514293848702ca212a08bc4bd02220f6207bc18b0046006c07b8487037604f408b844c82230b8c1e840f783160d14011801b022202040c9838d090e239437b80f70eb104460c58345003606ec27c819109a20fbc08841bb88b2008a0c5c1450045052647683b311cd04f642583b90df5045e4258571058607b2088c4491095008e011801b03ee060c01180b503ee006c0118345022224e449a870704e607f2088c323086502d60fb8792816707dc43d408f861226ec28680db0376045c10a84ec8047008c00d83450166023c1de84f9090a040435b84190f5902ce011801b011e13e40598485077623b2059c01b085a02cc142843310961adc01b811281670a1421984950e461adc1d887ac811f006c23f8023119e023c00d842c811f0c84379408187be0f944bb404f803603b419882d9077a006c076834b066210cc08881931352056c22f8081094a0522011c05f068a006c0ff81f7011e008c1de804f03d6094c3e686bd06ea1ca2027c3bd003607ac129819303220a141c689c1069e125429384f70e5600443524023804615f428181d7027a0dec05982de804711fc027818b0045023e00d83bf03de023c100850303ae0eec05a897884030eac1cc408f8ee612344a6838d04b1017e00389f2809f18e423f87c10ee219e44a58709054a023c4d5817503260a14199833505820e4c24a83ff009e13dc100827500bd07be4a18973061e1f2a0f6c2a508a507ae03c8432804711fc35d80230d61)) (q (ReplayFast.packedGroup 6 0x1641eb80750149028e00c8320813f034407c80ca813300640c7409780320a1204ac01913f9024600c8190811b03a4076408b89960fdc0fb81c6810700641cf40578002003404440558002217a01ec1e103c6047200cc019011600f400c828f011900f601e80570032010c02a83ad0106044c000820d0122118407b4091800200641068057007a00240fb809100b60362041c0010032083402b804308c20522038c05b0a3a113c159809f06f90156000801900ae00f4004805b01110066038801901060ef402a408380e200642c1407180320d8403e808280330d84000800d08720064044403f807e004a01ec071007a0d82046c8cb0766231201ec03d10e600f403883b310f100f604b80010132023401e80950766022402b80431056152441b4099813202541d987ec813300f404a83b3004e213a04bc09507661fb40fb8890812b00f403887f310aa009c046c03d00e202340fb8057008601640268854811b0ecc0fb8057008600f402c884f009b0f141a58093058a0f0407082bc807b00f402b804d00762664371404d80e2097a01ec05700e2023402684af030a0b3c0fc803c811b016c02b407180e2022e20f8056810f00041064083918a0ed442540718106000403840838246015a038c86f076a21ca02bc05706ee01a41de8001041a0d32034c00d00020834029890280af015c034807080f303741774071877a1602034c057076e0eec49884ab1189015e02b828f117d015e4918055876a2492029c00d00022164028c001001a02241438018809f1fcc023c1f7112d011646388c505ce232a020c3bb0326073c0f4845f072e0434247403d859e022a01bc70513321ef201ac6df03ee1b02018c0570509009e01b80df06960872011c0df08c6090200ec077012e04e4066401b8e9a025437340118fbe000600d801d0022121c000828f0ff1006e00e804f003a0a3c00d8011090e10b40aa807904f5006e00e8011003614740418349067208b417d81d503b500460088001049e007414c87dc802300043f2801d00360044011810702d6059c08282b1055a010c14581bf079207941fd830b030e0b340224023820e0414156855b004605ac1588043014606fc195819906de061c0ed4023820e05ac08282ad0086009c0cc836f030e00f200ec04100021fb401a84870002008c01a8047003a204c0778814803b00040118035020200744cd80310f0100760008023006a1b041da800103222604046801d08320e0c40e4031876a0404018404787c600761da8001104620b441c82a306ae00743c4899b0da500d60818023006a021a00ec01d07e900d6008801b076a0f9c0008035054e112c1f281af015203541c989c1024a04a408d815b00a6015402885110a1d00d60008730806300c43c94027826e0f22011c18d0037008c00d800107ee132c0e382070069008e04380c300021fb401380230036011c034815b00e2006c20f802680e3006c0008099054212f410b82bf066201c441282ab0e75026600082e70fe501a609a858d08da1374136811e808f009c011801b008600041ef8069054212f410b82bf066201c424e804680e30f7c03883b3086a035c26b898d00c606440f3826704d60d644e8831b130211a42368317084605f40ad8371024e11d41e381cf0396068c1d4831307360fca034c01b004e107c000801b00460f7c021804705ce056c0998002808f209436a831f008e0242011c01b000201a408281090046201203ac2ad047a00f2034c01b020a042400080690046200a034c01b020a041c0ad82a102120b9c000807500462022013c0010fde00043f38069000203c43f483df004e006c00080490e7202641dc880300fa20f204cc001050a139440f84c10f0d009e1ef836b09660ed414284e50326270400d8001016a01240e78099024e04a40be84bf023604740e381b503c206cc01381e70b1d02d64118269016903c600087e900d203c4081c0010fd903c61ef801b00020ed420480490ef102d6024878881531fec03e882480d3000403486cf105620dc0d5883a80d300041ef8069011b209c3658829105a0ed419d406987be000403488390d9a20c40e783b5015101a600086c103561fc2026c2470099016619f839c80470d2c21f82ec8037008c043801b002200dc000806900b202342458349079a0a7a02cc037000202d4219831f0d8201643bc40b588aa02d2034c0110036000403483b70206207a034c00100d20f7c081882080d3000421980690efe02e43bd40698fca26d417c80b905360acc16384810426025c03440ef80020a0c40d898d0546106427186c907e2266c3be401b80460104077801b000204043bc40ef80360f8c1ef83bd00f21f5a00dc0111336006a073c9f3002e13c2047c33107f1006e047801a818700043f740b587be0f9441f40a989060762051c11f01460472048c8090766200a046c3bb076e20f203dc4e109a20ca2037c2a700c626344d5850b132201ea008c01107c600043f8403d84c6098413e82188023008c01e808d00ea00441de804180021fa2008c06f0022118c21980010ef100f60468011000200f4404818d0776010402c84330ef501060008194807b0234008800108c6010401e8120811b00043f2808d0002021c04883b70fd9024606180b501221ccc0548736818712e425583110842200205ac84b1062) (ReplayFast.packedGroup 6 0xfe415f802c800b001c0008089004200ec0c284b702f606740138417000a021415f80dd004e001c1438141005d010e00380010d8a005e00380010112017401d8185096e00840138999008601440bd8417033a067c00b82bf08a61b62021c0070002009c1438036804f001c0008055004e001c02a80870092010c022c35f031a0b42021c04500aa010c071834b031a0124423404580aa013403a8055009a07dc022800703ee000402180d9003e26dc0ef86a7022a058c367404d80920154021806d009a036400f89b70d661c4c0dc811502c61c42026c04900da013406c89b710421cd40dc811502c6207a026c04900da0154024804d108d01b63f28003108d019e04884d1078a024c1a582bf054209ac21e80e08093015402180e306960124003854910990156024805500ce2284035c007010609644db89c11362069c0e44067836e2232030c0f7000d015602a80068093012444c401f803e001a02ec0070002217202dc00700b304ac07d4049851e212201bc0030025007e031801f0121008e03086ae802b1f840018740800f21b401b886b00920024003886f0046016c00a82f105fe00840c68059088a131a02cc3eb0855005603e8185004212bc19884290682019c188801d057e016400a815100ba031200ec01d04d500560c28021095e00ec1e88059033e0052033c42905de01e418380eb05020b2402c405b800e21bc0248023095e002402d830713aa099417780c70289016e0c6887510f20f7406c89b7012e135c06a89d1000e21bc02480230042056c25781e7030a0024407827307da047c18882f3066201b4077806708860e9402cc3d1034200b6064802c8093001c4378049004601243c78037000e21bc02d880c809300dc02486ff03ee1b1a01bc037014600dc02c878f0042001c437807300ee01aa039c27107f20cc4038c07304ad00de02c878f00762664010800710de1c0c13780370dfa05b403886ae806f00dc03bc3e500ee21e201bc0590f1e00ec4cc8703000e21bc1c7803680ef042c20a40738992138c0654071811e0422035c00710de0a8c1c2806782da23f202cc00710de016402dc11710ea0f7c0254059800e21bc025800710de0b0c08981ad00fa2002003c0070fc1011605c8070800f010c0f8887903ee0114003834b00b223041f280a30de10166003834b1185001e021829d000e07dc1c082bd00b20e4403340458086001c039805904aa019c1c08331054201340fb81f110f206b402d8875008a055c0fa8533041602c417a837900d50116021800700e6016c0f88255054201340ad804480cf1174050404d808626640fb8067009901ce4cc81f707120134040400780ee010c0f881ad090e001c4cc8089000601cc17e80ad015e08440fa81b502b6034203bc007017a01ce0218059032e095202dc0e30a4209fa003c05b000e02fa033c38707160d1c233406583720342030c0030d8d01061f0804080bf0f741184053869a00f6000886e80670f941184031846e21d2017c00107c615140298918804f0f5c044402383ee063443a878f021e204200ec9a50185005e0c28017005900562ad842f0619000e06f803313e6000c255834b004e0f3c066846304460f5403f81d28007005400e80f50006131a00bc1dd07a1000e06f89f300060c0c17e8015002e007407984f108c60c2406484af01be008c0b881bd007a02aa011c1c502ed007601980df13e6000c18182fd002a005c03384f108c6125c03980cd045200b40a6822107a9005e019801c802b000c17e830313e6037c01982a900be008c00b806700ca005404d80ab0142083c1a183cf019a03b40ee837f029a0f6200bc00300be0c0c1838023002e0aa4030802f05720ba403b82dd022100be18482fd01be00cc24b80cd04120d0c067803102d202ec053802e80ef01dc24b8209044205340f940778a620e2c15c40238066000c17e830301be008c050834305d60bca00bc05f01be005c073811a802f00cc02f80170552000c17e830313e6037c0b6808d00ee0d0c050809b00ce0d6c171808b092e14c4072408b844a08841e84031841215940f9402381a60b9423740038006008c018853b04fe036c19683730629000e00180ff01be05b44e789bb038211bc04583050921000e07f853b03c227cc06f8033013e034c237800305ca03340b782ee813f027c06f8264813f04ec07f820f01da0cf41a1853b13e6037c019899b002a02f403380a1027e0b8c03b814f01ca125c11283d080ef07cc04f406b81c224aa001c0df0066034c001807700d6245c119855e81cb0ba41e8406581be00cc033819d08dd008e07f853b03c227cc01183af13ba081c07e40038066034c00a8002802f039411c822f02e2070408c8065002e000a018c033075e037c07f822f040e027a00cc0190061048600c82b4823f006414a411d80320c7a037c01900dd045e00c841a822700640e6410f80320f6a025c0190095043600c83948213006426f40b7803202da083c0190945041600c828881f7006407d410380320f2a080c0190b1503e600c847081ef006408740f180322622077c019043d009600c802481d3006429740e18032097206ec01902e9036600c819281af006410140638032018a06ac0191319034600c82d68197006414840c380320a4a05ac019028d02a600c814a814b155c0af824280eb))) (q (q (ReplayFast.packedGroup 5 0x1bb402f86a8800f003c00b800713361f7c006873100661fca00bc00700231f7c12480fa801f00240bf80070ef1002600780190022002400286dc8023003c0028011002d006605b81b1035e261405440178fbe1f8c00684108023003c23180570022001c1af80b6800f036c1a580068023118c002801101b609fc198834b06221e44012887e8023003c2318057011207dc0018005111221ec3a188850242220a007c009000a003c434801900461b1c00884a7135e08dc43a818d01b60aec37f83310696005c04e886e80331f840028003003212ac15d886f014a21d418080288033000c43c81e90152129c4d7801910de0d2c3a080db0061006643c81e90152129c4d784630f1e0d9c19880db10ea08dc00a400f8112118c37e40098032001443480190012003c113840d10d5006602c800510b21f7c0fb885b081a00241028018801f215c00b80a9094e26bc3f08015046e21d40c680db10d60d2c007886e8033005c05484a9130221e409381af01e1005e19381e90fe6000c02387510dda227c138821b115100460ae80b4800f005c00f8007031a0064008827f01b6030400183110662022442e84630e7e1b6442d807b0201004600c80110fbd00660c680190fc200343f987e507ca0db43f640198576000c06d8331031a00644358741055e21e200cc0db066209fc188818d04960064448804f00de1d1200cc0190e8e0abc44f4019803a012c05182bf003202dc1b6872102fa006a003c01f002e063400287e30576000c00388890e860f94082401f800a21fc00b801f0043217c02987e9114e000c0198748803f03043f4401780260304008c0010fc1001e43d80058022001c002800d004e007c00b8117084e012a00bc0170fde00840138011003e0b0c00b8007000a0034000828706be224c07c80370e9d00860fb80170fdd007e00f8799004201840024021803e001c002800d04f5007e002802d005e00ec00f8020805f001c002800d008900b601d8999000a0044035805b0dc900864cc8034802f00141ef8063135e035c25981b9000e00440138287002e01940e8815b009600840e78099036605f42bf40218f3e26643754011800e00140068011105e0f9406c8027050e005c1f48828802f001c000803e802300440138017020a1d1c0018848802f001c002800d08d500463f381f7111500160038001000a00440fb885a802300440034005800e00040448017000a266c36280070002017400b8027004210644054021804e001c0008021054601441f2891e8043017413883f9066201c40134005800e000402e80890076061425b8021095e009c0bd8417033a0014021827108a6) (ReplayFast.packedGroup 3 0x3422a85070eaa002406c4007800600ac003887911ea073c06c81070206002427d40078006210c0f480030056062402088ee8007001c3f3800710ba07dc007800700061d1c445800909ce1334005828f1131003e003800510f9001e003800f000a2162007c007000a003c05987e2801f003c07d812b000e001403486dd0fc62224231800307ca1d0c033835501f221fa007c007000a21a2003c00710ae0054004856d01b100264db845f046a06a40864007801205fc003808900ae1de43d0800300661c82003c0070072118c008800303ee003c43286d90e7e216c1ef8271023a02541528020801f003407d812b0dd2)) (q (ReplayFast.packedGroup 1 0x140fb886a800b000c00087e1018221d41ef8005002a001c01e82a501d221c2003c28f000b000c00088428007000c4208003000a21140018013000e) (ReplayFast.packedGroup 0 0x14001800110d9001600180010fc2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15918 : (runProg 6 (evenMask 217) (s15918,get4 s15918 0) p15918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h66 h75 h89 h105 h115 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u51 := (R u115 Z2575 115)
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u99 := (R u119 (R u115 (R u113 Z2613 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s15918 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z7196 u10 10) u13 13) u116 116),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u32 Z1533 32),Z3005,(R Z5994 u99 99)⟩,⟨⟨Z347,(R (R (R Z7337 u11 11) u75 75) u116 116),Z347,Z347⟩,(R Z1866 u99 99),Z3437,(R Z6548 u116 116)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7502,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u105 Z2168 105),Z3773,(R (R Z6809 u83 83) u99 99)⟩,⟨(R u119 Z1178 119),(R u112 Z2437 112),Z5394,(R (R Z7044 u10 10) u99 99)⟩⟩,⟨⟨⟨Z184,(R Z7254 u10 10),Z184,Z184⟩,(R u96 Z1600 96),Z3121,(R (R (R Z6170 u10 10) u11 11) u75 75)⟩,⟨⟨Z405,(R (R (R Z7371 u11 11) u75 75) u116 116),Z405,Z405⟩,Z1924,Z3506,(R Z6686 u118 118)⟩,⟨⟨Z941,(R Z7566 u123 123),Z941,Z941⟩,(R u112 Z2269 112),Z3854,(R (R Z6885 u11 11) u75 75)⟩,⟨(R u96 Z1247 96),(R u49 Z2499 49),Z5563,(R (R Z7067 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z7293 u11 11) u13 13) u75 75),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1652 96),(R Z3210 u118 118),(R (R Z6262 u11 11) u75 75)⟩,⟨⟨(R Z616 u75 75),(R (R Z7413 u13 13) u83 83),(R Z616 u75 75),(R Z616 u75 75)⟩,Z1981,Z3618,(R (R (R Z6748 u10 10) u11 11) u75 75)⟩,⟨⟨Z1042,Z7651,Z1042,Z1042⟩,(R u105 Z2333 105),Z4839,(R (R (R Z6919 u11 11) u75 75) u83 83)⟩,⟨Z1350,Z2749,Z5684,(R Z7109 u99 99)⟩⟩,⟨⟨⟨Z289,(R (R (R Z7314 u11 11) u75 75) u116 116),Z289,Z289⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),Z3331,(R (R Z6328 u13 13) u116 116)⟩,⟨⟨Z704,(R (R Z7451 u13 13) u123 123),Z704,Z704⟩,(R u112 Z2067 112),Z3663,(R (R (R Z6770 u11 11) u75 75) u99 99)⟩,⟨⟨Z1105,Z7747,Z1105,Z1105⟩,(R u112 Z2377 112),Z5208,(R Z6953 u116 116)⟩,⟨(R u96 Z1451 96),(R u49 Z2904 49),Z5791,(R (R (R (R Z7175 u10 10) u11 11) u75 75) u83 83)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z7201 u10 10) u13 13),Z141,Z141⟩,(R u96 Z1547 96),(R Z3020 u51 51),Z6020⟩,⟨⟨Z351,(R (R Z7342 u11 11) u75 75),Z351,Z351⟩,Z1873,Z3458,(R (R Z6580 u99 99) u116 116)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7511,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u105 Z2172 105),Z3800,(R Z6820 u99 99)⟩,⟨(R u32 Z1209 32),(R u112 Z2473 112),Z5473,(R (R Z7051 u10 10) u123 123)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R (R Z7259 u10 10) u99 99) u116 116),(R Z189 u66 66),(R Z189 u66 66)⟩,(R u96 Z1607 96),Z3147,(R (R Z6216 u10 10) u118 118)⟩,⟨⟨Z504,(R (R (R Z7391 u11 11) u75 75) u118 118),Z504,Z504⟩,Z1941,Z3519,(R (R Z6715 u11 11) u75 75)⟩,⟨⟨Z989,(R (R Z7591 u83 83) u116 116),Z989,Z989⟩,(R u112 Z2279 112),Z3860,(R Z6892 u99 99)⟩,⟨(R u25 (R u9 Z1260 9) 25),Z2647,Z5585,(R (R Z7073 u13 13) u99 99)⟩⟩,⟨⟨⟨Z261,(R (R (R (R Z7298 u11 11) u13 13) u75 75) u99 99),Z261,Z261⟩,(R u96 Z1656 96),(R Z3260 u123 123),(R (R Z6282 u11 11) u75 75)⟩,⟨⟨Z660,(R (R (R Z7421 u13 13) u83 83) u123 123),Z660,Z660⟩,(R u119 Z2013 119),Z3635,(R Z6752 u10 10)⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R Z7658 u99 99) u123 123),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,(R u105 Z2338 105),Z4875,(R (R Z6924 u11 11) u75 75)⟩,⟨Z1359,(R Z2757 u50 50),Z5702,Z7129⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R (R Z7320 u11 11) u75 75) u83 83),(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3339,(R Z6348 u13 13)⟩,⟨⟨Z719,(R (R Z7458 u13 13) u99 99),Z719,Z719⟩,(R u112 Z2076 112),Z3715,(R (R Z6776 u11 11) u75 75)⟩,⟨⟨Z1124,(R Z7768 u123 123),Z1124,Z1124⟩,(R u112 Z2387 112),Z5309,(R Z6961 u83 83)⟩,⟨(R u25 Z1484 25),Z2947,Z5815,(R (R (R Z7180 u10 10) u11 11) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R (R Z7225 u10 10) u83 83) u123 123),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u96 Z1557 96),Z3075,(R Z6044 u13 13)⟩,⟨⟨Z377,(R (R (R Z7357 u11 11) u75 75) u118 118),Z377,Z377⟩,(R (R Z1896 u5 5) u33 33),Z3491,(R Z6624 u123 123)⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7537 u99 99) u123 123),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z2189,Z3817,(R Z6843 u118 118)⟩,⟨(R u32 Z1216 32),(R u112 Z2477 112),Z5521,(R (R Z7056 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7266 u10 10) u116 116),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1644 96),(R (R Z3157 u117 117) u121 121),(R (R (R Z6236 u11 11) u13 13) u75 75)⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z7399 u13 13),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1955,Z3528,Z6719⟩,⟨⟨Z1005,(R (R Z7626 u83 83) u118 118),Z1005,Z1005⟩,Z2295,Z3866,(R (R (R Z6901 u10 10) u11 11) u75 75)⟩,⟨(R u25 (R u9 Z1273 9) 25),(R (R Z2652 u50 50) u51 51),Z5657,(R (R Z7080 u13 13) u123 123)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R (R Z7304 u11 11) u13 13) u75 75),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1723,(R u48 (R u32 Z3284 32) 48),(R (R Z6290 u11 11) u75 75)⟩,⟨⟨(R Z669 u73 73),(R (R Z7428 u13 13) u116 116),(R Z669 u73 73),(R Z669 u73 73)⟩,(R Z2025 u99 99),Z3644,(R Z6761 u10 10)⟩,⟨⟨Z1082,Z7666,Z1082,Z1082⟩,Z2345,Z4971,(R (R Z6931 u11 11) u75 75)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R u119 (R Z2837 u117 117) 119),Z5717,Z7151⟩⟩,⟨⟨⟨Z308,(R (R (R (R Z7326 u11 11) u75 75) u83 83) u116 116),Z308,Z308⟩,Z1822,Z3378,(R Z6420 u83 83)⟩,⟨⟨(R (R Z747 u11 11) u13 13),(R (R Z7482 u13 13) u118 118),(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z3759,(R (R Z6780 u13 13) u83 83)⟩,⟨⟨Z1133,(R (R Z7774 u99 99) u123 123),Z1133,Z1133⟩,(R u48 Z2407 48),Z5359,(R Z6973 u99 99)⟩,⟨(R Z1513 u89 89),(R Z2967 u50 50),Z5859,(R (R (R (R Z7186 u10 10) u11 11) u75 75) u123 123)⟩⟩⟩,⟨⟨⟨⟨Z174,(R (R Z7232 u10 10) u116 116),Z174,Z174⟩,(R u32 Z1575 32),(R (R Z3103 u116 116) u123 123),(R (R Z6106 u11 11) u75 75)⟩,⟨⟨Z386,(R (R (R Z7362 u11 11) u75 75) u99 99),Z386,Z386⟩,(R Z1919 u97 97),Z3500,(R (R Z6668 u116 116) u123 123)⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z7544 u123 123),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,(R u48 Z2253 48),Z3829,Z6862⟩,⟨(R u96 Z1232 96),(R u112 Z2483 112),Z5537,(R (R (R Z7062 u11 11) u75 75) u116 116)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R (R Z7281 u10 10) u116 116) u123 123),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1648 96),Z3181,(R (R Z6245 u11 11) u75 75)⟩,⟨⟨(R Z591 u10 10),(R (R Z7406 u13 13) u118 118),(R Z591 u10 10),(R Z591 u10 10)⟩,(R Z1971 u118 118),Z3566,(R Z6735 u83 83)⟩,⟨⟨(R Z1036 u83 83),(R Z7646 u116 116),(R Z1036 u83 83),(R Z1036 u83 83)⟩,(R u105 Z2326 105),Z3875,(R (R Z6912 u10 10) u118 118)⟩,⟨(R u25 Z1316 25),(R u49 Z2698 49),Z5669,(R Z7097 u83 83)⟩⟩,⟨⟨⟨Z282,(R (R Z7308 u11 11) u75 75),Z282,Z282⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u112 (R u96 Z3310 96) 112),(R (R Z6313 u13 13) u99 99)⟩,⟨⟨(R (R Z694 u10 10) u13 13),(R (R Z7444 u13 13) u99 99),(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,(R u48 Z2048 48),Z3651,(R (R Z6765 u11 11) u75 75)⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R Z7742 u116 116),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,(R u48 Z2362 48),Z5053,(R (R Z6937 u13 13) u99 99)⟩,⟨(R u32 Z1426 32),(R (R Z2892 u116 116) u118 118),Z5760,Z7171⟩⟩,⟨⟨⟨Z332,(R (R (R Z7331 u11 11) u75 75) u83 83),Z332,Z332⟩,Z1844,Z3394,(R Z6459 u99 99)⟩,⟨⟨(R Z775 u75 75),(R (R Z7492 u83 83) u99 99),(R Z775 u75 75),(R Z775 u75 75)⟩,(R u105 Z2164 105),Z3765,(R (R Z6787 u13 13) u116 116)⟩,⟨⟨(R Z1145 u118 118),(R Z7807 u116 116),(R Z1145 u118 118),(R Z1145 u118 118)⟩,(R u112 Z2432 112),Z5374,(R (R (R Z7037 u10 10) u11 11) u75 75)⟩,⟨(R Z1517 u89 89),(R Z2995 u121 121),(R Z5930 u116 116),(R (R Z7190 u10 10) u13 13)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R Z7197 u10 10) u13 13) u118 118),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,(R u32 Z1534 32),Z3006,(R Z6006 u116 116)⟩,⟨⟨Z348,(R (R (R Z7338 u11 11) u75 75) u118 118),Z348,Z348⟩,(R (R Z1869 u99 99) u116 116),Z3452,(R Z6552 u118 118)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7504,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u105 Z2169 105),Z3774,(R (R Z6812 u83 83) u116 116)⟩,⟨(R u119 Z1189 119),(R u48 Z2462 48),Z5414,(R Z7045 u10 10)⟩⟩,⟨⟨⟨Z186,(R (R Z7255 u10 10) u123 123),Z186,Z186⟩,(R u96 Z1601 96),Z3126,(R (R (R Z6172 u10 10) u11 11) u75 75)⟩,⟨⟨Z497,(R (R (R Z7372 u11 11) u75 75) u118 118),Z497,Z497⟩,Z1930,Z3512,(R Z6712 u123 123)⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7570 u83 83),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u112 Z2273 112),Z3855,(R Z6886 u13 13)⟩,⟨(R u25 Z1255 25),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z5574,(R Z7068 u13 13)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R (R Z7294 u11 11) u13 13) u75 75) u83 83),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 Z1653 96),Z3211,(R (R (R Z6272 u11 11) u75 75) u116 116)⟩,⟨⟨Z617,(R (R (R Z7414 u13 13) u83 83) u99 99),Z617,Z617⟩,Z1990,Z3620,(R (R Z6749 u10 10) u13 13)⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z7652 u99 99),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,(R u105 Z2334 105),Z4843,(R (R Z6920 u11 11) u75 75)⟩,⟨Z1353,Z2750,Z5692,Z7110⟩⟩,⟨⟨⟨Z293,(R (R (R Z7315 u11 11) u75 75) u118 118),Z293,Z293⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),Z3333,(R (R Z6332 u13 13) u118 118)⟩,⟨⟨Z706,(R Z7452 u13 13),Z706,Z706⟩,(R u112 Z2070 112),Z3665,(R (R Z6771 u11 11) u75 75)⟩,⟨⟨Z1114,(R Z7758 u116 116),Z1114,Z1114⟩,(R u112 Z2378 112),Z5252,(R Z6954 u118 118)⟩,⟨(R u96 Z1456 96),(R u49 (R u25 Z2908 25) 49),Z5801,(R (R (R Z7176 u10 10) u11 11) u75 75)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z7210 u10 10) u118 118),Z158,Z158⟩,(R u96 Z1548 96),(R Z3023 u51 51),(R Z6022 u123 123)⟩,⟨⟨Z352,(R (R (R Z7353 u11 11) u75 75) u99 99),Z352,Z352⟩,Z1874,Z3467,(R (R Z6596 u99 99) u123 123)⟩,⟨⟨Z883,Z7523,Z883,Z883⟩,Z2176,Z3810,Z6821⟩,⟨(R u32 Z1210 32),(R u112 Z2474 112),Z5480,(R (R (R Z7053 u11 11) u13 13) u75 75)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R (R Z7260 u10 10) u99 99) u118 118),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u96 Z1608 96),(R (R Z3152 u117 117) u121 121),(R Z6224 u10 10)⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R (R (R Z7395 u11 11) u75 75) u123 123),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,Z1943,Z3521,(R Z6716 u13 13)⟩,⟨⟨Z992,(R (R Z7592 u83 83) u118 118),Z992,Z992⟩,(R u112 Z2280 112),Z3861,(R Z6895 u116 116)⟩,⟨(R u25 (R u9 Z1264 9) 25),Z2648,Z5597,(R (R Z7076 u13 13) u116 116)⟩⟩,⟨⟨⟨Z262,(R (R (R Z7299 u11 11) u13 13) u75 75),Z262,Z262⟩,(R u96 Z1657 96),Z3264,(R (R Z6284 u11 11) u75 75)⟩,⟨⟨(R Z665 u73 73),(R (R Z7422 u13 13) u83 83),(R Z665 u73 73),(R Z665 u73 73)⟩,(R u119 Z2017 119),Z3639,(R (R Z6755 u10 10) u99 99)⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z7659 u99 99),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,(R u105 Z2339 105),Z4891,(R (R (R Z6926 u11 11) u75 75) u116 116)⟩,⟨(R u25 Z1362 25),(R Z2759 u50 50),Z5704,(R Z7137 u99 99)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R (R Z7322 u11 11) u75 75) u83 83),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3351,(R Z6380 u116 116)⟩,⟨⟨Z720,(R (R (R Z7459 u13 13) u99 99) u123 123),Z720,Z720⟩,(R u105 Z2110 105),Z3722,(R (R (R Z6777 u11 11) u75 75) u123 123)⟩,⟨⟨Z1126,(R (R Z7770 u99 99) u116 116),Z1126,Z1126⟩,(R u112 Z2389 112),Z5318,(R (R Z6965 u83 83) u116 116)⟩,⟨Z1506,Z2958,Z5816,(R (R (R (R Z7182 u10 10) u11 11) u75 75) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7228 u10 10),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u96 Z1558 96),Z3077,Z6046⟩,⟨⟨Z379,(R (R Z7359 u11 11) u75 75),Z379,Z379⟩,(R (R Z1897 u5 5) u33 33),Z3495,Z6628⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7538 u99 99),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R (R Z2212 u11 11) u41 41),Z3823,Z6845⟩,⟨(R u32 Z1219 32),(R u112 Z2479 112),Z5526,(R (R Z7058 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7267 u10 10) u118 118),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1645 96),Z3158,(R (R Z6238 u11 11) u75 75)⟩,⟨⟨Z565,(R Z7401 u13 13),Z565,Z565⟩,Z1957,Z3559,Z6721⟩,⟨⟨Z1015,(R (R Z7632 u83 83) u123 123),Z1015,Z1015⟩,Z2303,Z3868,(R (R Z6902 u10 10) u13 13)⟩,⟨(R u25 (R Z1276 u17 17) 25),(R u49 Z2686 49),Z5660,(R Z7081 u13 13)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R (R (R Z7305 u11 11) u13 13) u75 75) u123 123),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R (R Z1733 u33 33) u50 50),(R u112 (R u96 Z3300 96) 112),(R Z6296 u13 13)⟩,⟨⟨(R Z670 u73 73),(R (R Z7429 u13 13) u118 118),(R Z670 u73 73),(R Z670 u73 73)⟩,(R u48 Z2032 48),Z3645,(R (R Z6762 u10 10) u123 123)⟩,⟨⟨(R Z1089 u81 81),(R Z7677 u116 116),(R Z1089 u81 81),(R Z1089 u81 81)⟩,(R u48 Z2349 48),Z4992,(R Z6932 u13 13)⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),(R Z2864 u55 55),Z5724,(R (R Z7161 u116 116) u123 123)⟩⟩,⟨⟨⟨Z309,(R (R (R (R Z7327 u11 11) u75 75) u83 83) u118 118),Z309,Z309⟩,Z1828,Z3380,(R (R Z6428 u83 83) u116 116)⟩,⟨⟨Z764,(R Z7487 u13 13),Z764,Z764⟩,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z3760,(R Z6781 u13 13)⟩,⟨⟨Z1138,(R Z7775 u99 99),Z1138,Z1138⟩,(R u112 Z2428 112),Z5360,Z6974⟩,⟨(R Z1514 u89 89),(R Z2968 u50 50),Z5870,(R (R (R Z7187 u10 10) u11 11) u75 75)⟩⟩⟩,⟨⟨⟨⟨Z175,(R (R Z7233 u10 10) u118 118),Z175,Z175⟩,(R u32 Z1577 32),Z3105,(R (R Z6108 u11 11) u75 75)⟩,⟨⟨Z392,(R (R (R (R Z7364 u11 11) u75 75) u99 99) u116 116),Z392,Z392⟩,(R (R Z1920 u97 97) u117 117),Z3501,(R Z6672 u116 116)⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z7555 u116 116) u123 123),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R u48 Z2254 48),Z3831,(R (R Z6872 u116 116) u123 123)⟩,⟨(R u96 Z1238 96),(R u112 Z2484 112),Z5538,(R (R (R Z7063 u11 11) u75 75) u118 118)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z7285 u10 10) u118 118) u123 123),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u96 Z1649 96),Z3184,(R (R Z6246 u11 11) u75 75)⟩,⟨⟨Z605,(R (R Z7409 u13 13) u123 123),Z605,Z605⟩,(R Z1974 u118 118),Z3613,Z6736⟩,⟨⟨(R (R Z1037 u83 83) u116 116),(R Z7647 u118 118),(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,(R u105 Z2327 105),Z3878,(R Z6916 u10 10)⟩,⟨(R Z1333 u10 10),(R u49 Z2699 49),Z5671,(R (R Z7101 u83 83) u116 116)⟩⟩,⟨⟨⟨Z283,(R (R Z7310 u11 11) u75 75),Z283,Z283⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3322,(R (R Z6315 u13 13) u99 99)⟩,⟨⟨(R Z695 u13 13),(R (R Z7447 u13 13) u116 116),(R Z695 u13 13),(R Z695 u13 13)⟩,(R u48 Z2050 48),Z3656,(R (R (R Z6766 u11 11) u75 75) u83 83)⟩,⟨⟨Z1095,(R Z7743 u118 118),Z1095,Z1095⟩,(R u48 Z2364 48),Z5137,(R Z6938 u13 13)⟩,⟨(R u32 Z1431 32),(R u49 Z2895 49),Z5764,(R Z7172 u123 123)⟩⟩,⟨⟨⟨Z333,(R (R Z7333 u11 11) u75 75),Z333,Z333⟩,Z1857,Z3397,(R Z6472 u116 116)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7493 u83 83),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u105 Z2165 105),Z3767,(R Z6792 u13 13)⟩,⟨⟨(R Z1147 u118 118),(R Z7811 u118 118),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u112 Z2433 112),Z5381,(R (R Z7038 u10 10) u13 13)⟩,⟨(R Z1518 u89 89),(R (R Z2996 u114 114) u121 121),(R Z5934 u118 118),(R (R Z7192 u10 10) u13 13)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),(R (R Z7199 u10 10) u13 13),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1535 32),Z3009,(R Z6008 u116 116)⟩,⟨⟨Z349,(R (R Z7340 u11 11) u75 75),Z349,Z349⟩,(R Z1870 u116 116),Z3454,Z6560⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7506 u116 116),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u105 Z2170 105),Z3793,(R (R Z6813 u83 83) u118 118)⟩,⟨(R u119 Z1190 119),(R u48 Z2471 48),Z5417,(R (R Z7047 u10 10) u116 116)⟩⟩,⟨⟨⟨Z187,(R Z7256 u10 10),Z187,Z187⟩,(R u96 Z1602 96),Z3130,(R (R Z6174 u10 10) u13 13)⟩,⟨⟨Z498,(R (R Z7374 u11 11) u75 75),Z498,Z498⟩,Z1931,Z3515,Z6713⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7573 u83 83) u118 118),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u112 Z2274 112),Z3856,Z6887⟩,⟨(R u25 (R u9 Z1257 9) 25),Z2645,Z5576,(R (R Z7069 u13 13) u83 83)⟩⟩,⟨⟨⟨Z244,(R (R (R Z7295 u11 11) u13 13) u75 75),Z244,Z244⟩,(R u96 Z1654 96),(R u119 Z3251 119),(R (R (R Z6274 u11 11) u75 75) u118 118)⟩,⟨⟨Z647,(R (R (R Z7418 u13 13) u83 83) u118 118),Z647,Z647⟩,(R u119 Z2006 119),Z3632,(R Z6750 u10 10)⟩,⟨⟨(R Z1064 u17 17),(R (R Z7654 u99 99) u116 116),(R Z1064 u17 17),(R Z1064 u17 17)⟩,Z2335,Z4846,(R (R Z6922 u11 11) u75 75)⟩,⟨(R Z1355 u89 89),Z2754,Z5694,(R Z7113 u118 118)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z7317 u11 11) u75 75),(R Z294 u66 66),(R Z294 u66 66)⟩,(R (R Z1786 u33 33) u51 51),Z3335,(R Z6340 u13 13)⟩,⟨⟨Z714,(R (R (R Z7455 u13 13) u99 99) u116 116),Z714,Z714⟩,(R u112 Z2071 112),Z3668,(R (R (R Z6773 u11 11) u75 75) u116 116)⟩,⟨⟨Z1121,(R Z7762 u118 118),Z1121,Z1121⟩,(R u112 Z2385 112),Z5255,Z6956⟩,⟨(R u96 Z1457 96),(R u49 (R u25 Z2911 25) 49),Z5810,(R (R (R Z7178 u10 10) u11 11) u75 75)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z7217 u10 10) u83 83),Z159,Z159⟩,(R u96 Z1549 96),(R Z3025 u51 51),Z6026⟩,⟨⟨Z353,(R (R Z7354 u11 11) u75 75),Z353,Z353⟩,(R (R Z1893 u5 5) u33 33),Z3488,(R Z6608 u116 116)⟩,⟨⟨Z894,(R Z7529 u123 123),Z894,Z894⟩,Z2179,Z3813,Z6828⟩,⟨(R u32 Z1212 32),(R u112 Z2475 112),Z5505,(R (R Z7054 u11 11) u75 75)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R (R Z7263 u10 10) u99 99) u123 123),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u32 Z1642 32),(R (R Z3153 u117 117) u121 121),(R (R Z6228 u10 10) u123 123)⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R (R (R Z7397 u11 11) u75 75) u123 123),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,Z1951,Z3524,Z6717⟩,⟨⟨Z993,(R (R (R Z7599 u83 83) u99 99) u116 116),Z993,Z993⟩,(R u112 Z2281 112),Z3862,(R Z6896 u118 118)⟩,⟨(R u25 (R u9 Z1266 9) 25),(R (R Z2649 u50 50) u51 51),Z5624,(R (R Z7077 u13 13) u118 118)⟩⟩,⟨⟨⟨Z263,(R (R (R (R Z7301 u11 11) u13 13) u75 75) u116 116),Z263,Z263⟩,(R u96 Z1658 96),(R u48 (R u32 Z3280 32) 48),(R (R (R Z6286 u11 11) u75 75) u123 123)⟩,⟨⟨(R Z666 u73 73),(R Z7424 u13 13),(R Z666 u73 73),(R Z666 u73 73)⟩,Z2018,Z3641,(R (R Z6758 u10 10) u116 116)⟩,⟨⟨Z1070,(R Z7661 u116 116),Z1070,Z1070⟩,(R u105 Z2340 105),Z4900,(R (R (R Z6927 u11 11) u75 75) u118 118)⟩,⟨(R u25 Z1371 25),(R u119 (R u115 Z2830 115) 119),Z5706,(R (R Z7139 u99 99) u116 116)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R (R (R Z7323 u11 11) u75 75) u83 83) u99 99),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1818,Z3357,(R Z6384 u118 118)⟩,⟨⟨Z721,(R (R Z7460 u13 13) u99 99),Z721,Z721⟩,(R (R u105 (R Z2130 u97 97) 105) u121 121),Z3741,(R (R Z6778 u11 11) u75 75)⟩,⟨⟨Z1127,(R (R Z7771 u99 99) u118 118),Z1127,Z1127⟩,(R u48 Z2405 48),Z5353,(R (R Z6966 u83 83) u118 118)⟩,⟨Z1507,Z2959,Z5832,(R (R (R (R Z7183 u10 10) u11 11) u75 75) u118 118)⟩⟩⟩,⟨⟨⟨⟨Z172,(R (R Z7229 u10 10) u99 99),Z172,Z172⟩,(R u96 Z1559 96),Z3078,(R Z6084 u118 118)⟩,⟨⟨Z380,(R (R (R Z7360 u11 11) u75 75) u123 123),Z380,Z380⟩,Z1899,Z3496,(R (R Z6656 u116 116) u118 118)⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7540 u116 116),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R (R (R Z2240 u75 75) u99 99) u123 123),Z3827,(R Z6848 u99 99)⟩,⟨(R u32 Z1221 32),(R u112 Z2480 112),Z5529,(R (R (R Z7059 u11 11) u75 75) u99 99)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7271 u10 10),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u96 Z1646 96),Z3163,(R (R (R Z6242 u11 11) u75 75) u83 83)⟩,⟨⟨(R (R Z588 u10 10) u11 11),(R (R Z7402 u13 13) u99 99),(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,Z1959,Z3561,(R Z6731 u10 10)⟩,⟨⟨Z1027,(R Z7643 u99 99),Z1027,Z1027⟩,Z2309,Z3869,(R Z6907 u10 10)⟩,⟨Z1307,(R u49 Z2687 49),Z5664,(R Z7089 u116 116)⟩⟩,⟨⟨⟨Z276,(R (R (R Z7306 u11 11) u13 13) u75 75),Z276,Z276⟩,(R (R Z1734 u2 2) u33 33),(R u112 (R u96 Z3306 96) 112),(R (R Z6300 u13 13) u83 83)⟩,⟨⟨Z671,(R (R Z7432 u13 13) u123 123),Z671,Z671⟩,(R u48 Z2045 48),Z3647,(R Z6763 u10 10)⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R Z7681 u118 118),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,(R u48 Z2350 48),Z5001,(R (R Z6933 u13 13) u83 83)⟩,⟨(R (R (R Z1411 u75 75) u83 83) u123 123),(R Z2865 u55 55),Z5749,(R Z7166 u118 118)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R (R Z7329 u11 11) u75 75) u83 83),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,Z1833,Z3385,(R (R Z6432 u83 83) u118 118)⟩,⟨⟨Z765,(R (R Z7488 u13 13) u123 123),Z765,Z765⟩,Z2136,Z3761,(R Z6783 u13 13)⟩,⟨⟨Z1142,(R (R Z7790 u99 99) u118 118),Z1142,Z1142⟩,(R u112 Z2429 112),Z5362,Z6981⟩,⟨(R Z1515 u89 89),(R (R Z2993 u114 114) u121 121),Z5871,(R (R Z7188 u10 10) u13 13)⟩⟩⟩,⟨⟨⟨⟨Z176,(R (R Z7251 u10 10) u116 116),Z176,Z176⟩,(R u32 Z1578 32),Z3108,(R Z6112 u13 13)⟩,⟨⟨Z403,(R (R (R (R Z7365 u11 11) u75 75) u99 99) u118 118),Z403,Z403⟩,(R (R Z1922 u97 97) u117 117),Z3503,(R Z6680 u118 118)⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z7559 u118 118) u123 123),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R u48 Z2259 48),Z3842,(R Z6873 u116 116)⟩,⟨(R u96 Z1241 96),(R u112 Z2485 112),Z5540,(R (R Z7065 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7286 u10 10) u118 118),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1650 96),(R Z3206 u118 118),(R (R Z6254 u11 11) u75 75)⟩,⟨⟨Z606,(R Z7410 u13 13),Z606,Z606⟩,(R Z1976 u118 118),Z3615,(R Z6739 u99 99)⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z7649,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,(R u105 Z2328 105),Z4799,(R (R (R Z6917 u11 11) u13 13) u75 75)⟩,⟨Z1347,(R u49 Z2700 49),Z5679,(R (R Z7102 u83 83) u118 118)⟩⟩,⟨⟨⟨Z287,(R (R (R Z7311 u11 11) u75 75) u99 99),Z287,Z287⟩,Z1749,Z3326,(R (R Z6316 u13 13) u99 99)⟩,⟨⟨(R Z697 u10 10),(R (R Z7448 u13 13) u118 118),(R Z697 u10 10),(R Z697 u10 10)⟩,(R u112 Z2058 112),Z3660,(R (R Z6767 u11 11) u75 75)⟩,⟨⟨Z1101,Z7745,Z1101,Z1101⟩,(R u112 Z2375 112),Z5164,(R (R Z6940 u13 13) u116 116)⟩,⟨(R u32 Z1432 32),(R u49 Z2898 49),Z5765,(R (R (R (R Z7173 u10 10) u11 11) u13 13) u75 75)⟩⟩,⟨⟨⟨Z343,(R (R (R Z7334 u11 11) u75 75) u99 99),Z343,Z343⟩,Z1859,Z3433,(R Z6476 u118 118)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7496 u83 83) u118 118),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u105 Z2166 105),Z3769,(R Z6793 u83 83)⟩,⟨⟨Z1148,Z7816,Z1148,Z1148⟩,(R u112 Z2434 112),Z5389,(R Z7041 u10 10)⟩,⟨(R u32 Z1530 32),(R (R Z2997 u114 114) u121 121),(R (R Z5966 u11 11) u75 75),(R (R (R Z7193 u10 10) u13 13) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R Z139 u75 75) u83 83) u99 99),(R (R (R Z7200 u10 10) u13 13) u123 123),(R (R (R Z139 u75 75) u83 83) u99 99),(R (R (R Z139 u75 75) u83 83) u99 99)⟩,(R u96 Z1546 96),Z3018,(R Z6012 u118 118)⟩,⟨⟨Z350,(R (R (R Z7341 u11 11) u75 75) u123 123),Z350,Z350⟩,Z1871,Z3456,(R (R Z6578 u99 99) u116 116)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7507 u118 118),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u105 Z2171 105),Z3794,Z6819⟩,⟨(R Z1195 u83 83),(R u112 Z2472 112),Z5453,(R (R Z7048 u10 10) u118 118)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z7257 u10 10) u99 99),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u96 Z1606 96),Z3131,(R (R Z6212 u10 10) u116 116)⟩,⟨⟨Z501,(R (R Z7376 u11 11) u75 75),Z501,Z501⟩,Z1934,Z3517,(R Z6714 u10 10)⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7588 u83 83) u99 99),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u112 Z2275 112),Z3859,Z6889⟩,⟨(R u25 Z1258 25),Z2646,Z5583,(R Z7072 u13 13)⟩⟩,⟨⟨⟨Z247,(R (R (R Z7297 u11 11) u13 13) u75 75),Z247,Z247⟩,(R u96 Z1655 96),(R u119 Z3252 119),(R (R (R Z6276 u11 11) u75 75) u118 118)⟩,⟨⟨Z654,(R (R Z7420 u13 13) u83 83),Z654,Z654⟩,Z2007,Z3633,(R (R Z6751 u10 10) u83 83)⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z7657 u99 99),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,Z2336,Z4848,(R (R (R Z6923 u11 11) u75 75) u99 99)⟩,⟨(R Z1356 u89 89),(R Z2756 u50 50),Z5695,Z7117⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z7319 u11 11) u75 75),(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3337,(R (R Z6344 u13 13) u123 123)⟩,⟨⟨Z715,(R (R (R Z7456 u13 13) u99 99) u118 118),Z715,Z715⟩,(R u112 Z2074 112),Z3670,(R (R (R Z6774 u11 11) u75 75) u118 118)⟩,⟨⟨Z1122,Z7767,Z1122,Z1122⟩,(R u112 Z2386 112),Z5300,(R Z6959 u83 83)⟩,⟨Z1466,Z2946,Z5813,(R (R (R (R Z7179 u10 10) u11 11) u75 75) u99 99)⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R (R Z7221 u10 10) u83 83) u116 116),Z160,Z160⟩,(R u96 Z1556 96),Z3054,(R (R Z6038 u11 11) u75 75)⟩,⟨⟨Z354,(R (R (R Z7356 u11 11) u75 75) u116 116),Z354,Z354⟩,(R (R Z1894 u5 5) u33 33),Z3489,(R Z6612 u118 118)⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z7531 u99 99),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z2182,Z3816,Z6840⟩,⟨(R u32 Z1215 32),(R u112 Z2476 112),Z5508,(R (R (R Z7055 u11 11) u75 75) u83 83)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z7264 u10 10) u99 99),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u96 Z1643 96),(R (R Z3156 u117 117) u121 121),(R (R (R Z6234 u11 11) u13 13) u75 75)⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z7398 u13 13) u83 83),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1954,Z3525,(R Z6718 u83 83)⟩,⟨⟨Z999,(R (R Z7607 u83 83) u118 118),Z999,Z999⟩,(R u112 Z2285 112),Z3863,Z6898⟩,⟨(R u25 (R u9 Z1270 9) 25),(R (R Z2651 u50 50) u51 51),Z5649,(R Z7079 u13 13)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R (R (R (R Z7302 u11 11) u13 13) u75 75) u118 118),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,Z1712,(R u48 (R u32 Z3283 32) 48),(R (R (R Z6288 u11 11) u75 75) u123 123)⟩,⟨⟨(R Z667 u73 73),(R (R Z7425 u13 13) u99 99),(R Z667 u73 73),(R Z667 u73 73)⟩,(R u119 Z2019 119),Z3642,(R (R Z6759 u10 10) u118 118)⟩,⟨⟨Z1071,(R Z7662 u118 118),Z1071,Z1071⟩,Z2341,Z4903,(R (R Z6929 u11 11) u75 75)⟩,⟨(R u25 Z1375 25),(R u119 (R u115 Z2832 115) 119),Z5707,(R Z7147 u118 118)⟩⟩,⟨⟨⟨Z300,(R (R (R Z7324 u11 11) u75 75) u83 83),Z300,Z300⟩,Z1821,Z3359,(R (R Z6416 u83 83) u99 99)⟩,⟨⟨Z723,(R (R (R Z7481 u13 13) u118 118) u123 123),Z723,Z723⟩,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z3756,(R Z6779 u13 13)⟩,⟨⟨Z1129,(R Z7773 u99 99),Z1129,Z1129⟩,(R u48 Z2406 48),Z5357,(R Z6968 u83 83)⟩,⟨Z1512,Z2965,Z5849,(R (R (R Z7185 u10 10) u11 11) u75 75)⟩⟩⟩,⟨⟨⟨⟨Z173,(R Z7230 u10 10),Z173,Z173⟩,(R u96 Z1560 96),Z3094,Z6092⟩,⟨⟨Z383,(R (R Z7361 u11 11) u75 75),Z383,Z383⟩,(R (R Z1918 u97 97) u117 117),Z3498,(R Z6664 u116 116)⟩,⟨⟨Z920,(R Z7541 u118 118),Z920,Z920⟩,(R u48 Z2247 48),Z3828,(R Z6857 u116 116)⟩,⟨(R u96 Z1229 96),(R u112 Z2482 112),Z5533,(R (R Z7060 u11 11) u75 75)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z7278 u10 10) u116 116) u118 118),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1647 96),Z3180,(R (R (R Z6244 u11 11) u75 75) u83 83)⟩,⟨⟨(R Z590 u11 11),(R (R Z7405 u13 13) u116 116),(R Z590 u11 11),(R Z590 u11 11)⟩,Z1963,Z3564,(R Z6733 u13 13)⟩,⟨⟨Z1029,Z7644,Z1029,Z1029⟩,(R (R Z2318 u13 13) u41 41),Z3874,(R (R Z6911 u10 10) u116 116)⟩,⟨(R u25 Z1312 25),(R u49 Z2688 49),Z5668,Z7092⟩⟩,⟨⟨⟨Z281,(R (R (R Z7307 u11 11) u75 75) u83 83),Z281,Z281⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u112 (R u96 Z3309 96) 112),(R Z6304 u13 13)⟩,⟨⟨(R (R Z692 u10 10) u13 13),(R Z7433 u13 13),(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,(R u48 Z2047 48),Z3649,(R (R (R Z6764 u11 11) u13 13) u75 75)⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z7686,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,(R u48 Z2359 48),Z5028,(R Z6936 u13 13)⟩,⟨(R u32 Z1425 32),Z2866,Z5751,(R Z7170 u123 123)⟩⟩,⟨⟨⟨Z331,(R (R (R (R Z7330 u11 11) u75 75) u83 83) u123 123),Z331,Z331⟩,Z1834,Z3393,(R (R Z6444 u83 83) u123 123)⟩,⟨⟨(R Z773 u75 75),(R Z7489 u83 83),(R Z773 u75 75),(R Z773 u75 75)⟩,(R (R Z2159 u10 10) u41 41),Z3763,(R (R Z6784 u13 13) u99 99)⟩,⟨⟨(R Z1143 u118 118),(R Z7795 u99 99),(R Z1143 u118 118),(R Z1143 u118 118)⟩,(R u112 Z2431 112),Z5372,(R (R Z7003 u99 99) u116 116)⟩,⟨Z1516,(R (R Z2994 u114 114) u121 121),Z5872,(R (R (R Z7189 u10 10) u13 13) u83 83)⟩⟩⟩,⟨⟨⟨⟨Z177,(R (R Z7252 u10 10) u118 118),Z177,Z177⟩,(R u96 Z1599 96),Z3115,Z6114⟩,⟨⟨Z404,(R (R (R Z7369 u11 11) u75 75) u99 99),Z404,Z404⟩,(R (R Z1923 u97 97) u117 117),Z3505,(R (R Z6684 u118 118) u123 123)⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z7560 u118 118),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R u48 Z2261 48),Z3852,(R Z6884 u10 10)⟩,⟨(R u96 Z1242 96),(R u112 Z2487 112),Z5541,(R (R (R Z7066 u11 11) u75 75) u123 123)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7291 u10 10),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 Z1651 96),(R Z3208 u118 118),(R (R (R Z6258 u11 11) u75 75) u99 99)⟩,⟨⟨(R Z614 u75 75),(R (R Z7411 u13 13) u83 83),(R Z614 u75 75),(R Z614 u75 75)⟩,Z1977,Z3617,(R Z6742 u116 116)⟩,⟨⟨(R Z1041 u116 116),(R Z7650 u123 123),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u105 Z2332 105),Z4818,(R (R Z6918 u11 11) u75 75)⟩,⟨Z1348,Z2748,Z5683,Z7108⟩⟩,⟨⟨⟨Z288,(R (R Z7312 u11 11) u75 75),Z288,Z288⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3328,(R Z6320 u13 13)⟩,⟨⟨Z702,(R Z7450 u13 13),Z702,Z702⟩,(R u112 Z2061 112),Z3661,(R (R Z6769 u11 11) u75 75)⟩,⟨⟨Z1102,(R Z7746 u123 123),Z1102,Z1102⟩,(R u112 Z2376 112),Z5189,(R Z6945 u13 13)⟩,⟨(R u96 Z1450 96),(R u49 (R u25 Z2902 25) 49),Z5785,(R (R (R Z7174 u10 10) u11 11) u75 75)⟩⟩,⟨⟨⟨Z344,(R (R Z7335 u11 11) u75 75),Z344,Z344⟩,(R (R Z1865 u99 99) u116 116),Z3434,(R Z6488 u123 123)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7499 u83 83) u123 123),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u105 Z2167 105),Z3771,(R Z6808 u83 83)⟩,⟨⟨Z1160,(R Z7852 u123 123),Z1160,Z1160⟩,(R u112 Z2436 112),Z5393,(R Z7043 u10 10)⟩,⟨(R u32 Z1532 32),(R Z2998 u114 114),(R Z5978 u83 83),(R (R Z7194 u10 10) u13 13)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15918 ok15918)
