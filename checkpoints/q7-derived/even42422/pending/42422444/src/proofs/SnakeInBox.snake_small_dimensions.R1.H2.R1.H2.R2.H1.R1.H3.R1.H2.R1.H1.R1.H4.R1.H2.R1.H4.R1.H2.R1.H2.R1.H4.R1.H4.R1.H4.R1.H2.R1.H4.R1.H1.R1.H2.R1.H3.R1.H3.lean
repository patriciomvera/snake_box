import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s33952 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3162407) (lf 6051207674188580175886) (lf 1106053)) (node (lf 1315079681447624741) (lf 9297861658262689251352) (lf 1098987168514752580) (lf 1315079681447624741)) (node (lf 118210990497927) (lf 8855392014166615818286) (lf 118210990497927) (lf 118210990497927)) (node (lf 2105567) (lf 1157560355171254308) (lf 2105567) (lf 2105567))) (node (node (lf 1946296333) (lf 3440993) (lf 747687700647411732) (lf 1946296333)) (node (lf 25841409253391) (lf 9372080980121890029592) (lf 25841409253391) (lf 25841409253391)) (node (lf 131406606491791) (lf 9371873840927309676616) (lf 131406606491791) (lf 131406606491791)) (node (lf 69826572574799) (lf 1098987171535028294) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237139) (lf 878300893584719896) (lf 1125982378402545686) (lf 1237139)) (node (lf 12416639127) (lf 8855392004271011168284) (lf 12416639127) (lf 12416639127)) (node (lf 65426780905495) (lf 88520081440780) (lf 65426780905495) (lf 65426780905495)) (node (lf 1684415537923153974) (lf 7453223270889304653832) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 120409073885339) (lf 6862900443329807499280) (lf 9076689887159191650340) (lf 120409073885339)) (node (lf 4228341807) (lf 7822203205952626606120) (lf 4228341807) (lf 4228341807)) (node (lf 120410684874907) (lf 141301337702420) (lf 120410684874907) (lf 120410684874907)) (node (lf 69827243728991) (lf 9076473701182937939980) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 7453223274187839537166) (lf 11208351879)) (node (lf 100617059377319) (lf 9371657641756916432920) (lf 9002920943954426413126) (lf 100617059377319)) (node (lf 972891882211819656) (lf 8043618184630142189620) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1925315) (lf 1107976778603741222) (lf 1925315) (lf 1925315))) (node (node (lf 774704907479523460) (lf 3539313) (lf 130849266024468) (lf 774704907479523460)) (node (lf 1071961176664227982) (lf 9371657643955939688476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027448525) (lf 9150666037728258162766) (lf 14027448525) (lf 14027448525)) (node (lf 8855513644349823500462) (lf 1098993765584617505) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 47832447000599) (lf 954870333990141982) (lf 747682205102555162) (lf 47832447000599)) (node (lf 8120639543) (lf 7895963155152276619294) (lf 8120639543) (lf 8120639543)) (node (lf 8191327264458147414166) (lf 909815644810723340) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9150697582724241866934) (lf 1071931485487185928) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 33537050976269) (lf 9150359758868735950864) (lf 945847186716180518) (lf 33537050976269)) (node (lf 12819226783) (lf 9298059825442386935848) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 909809593067249686) (lf 6241820701) (lf 6241820701)) (node (lf 1056889) (lf 7453223273088327909388) (lf 1056889) (lf 1056889)))) (node (node (node (lf 92918464454791) (lf 3227975) (lf 891790796242894862) (lf 92918464454791)) (node (lf 92919941079177) (lf 7527055291976643887128) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249052440094493458444) (lf 9371900852629469298742) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16712081639) (lf 141303216980010) (lf 16712081639) (lf 16712081639))) (node (node (lf 96216999387271) (lf 3219847) (lf 693636808805924886) (lf 96216999387271)) (node (lf 11879686289) (lf 8855220867485170778140) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 9372026973210245202010) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007283) (lf 630578715964833800) (lf 2007283) (lf 2007283))) (node (node (lf 118209782210711) (lf 1080983770423492698) (lf 9002902905366661087258) (lf 118209782210711)) (node (lf 1531963) (lf 7822203200455068467230) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 747686058359308302) (lf 14564384921) (lf 14564384921)) (node (lf 69827377979483) (lf 9002956938666584981512) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 34636696870935) (lf 7822320286348798918672) (lf 9076689888258703278118) (lf 34636696870935)) (node (lf 1564861) (lf 9371765739143089799212) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 891801247240732698) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 909804095509184524) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7379382255801213173892) (lf 3277139) (lf 9076707889463073259534) (lf 7379382255801213173892)) (node (lf 1342104577880981547) (lf 7822257240352062128152) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 61029271330887) (lf 9371873833230728282170) (lf 61029271330887) (lf 61029271330887)) (node (lf 16846282987) (lf 115454224400417) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361882121) (lf 3506559) (lf 7305658333195195957270) (lf 44531361882121)) (node (lf 133053390700690) (lf 9150422815860589019164) (lf 133053390700690) (lf 133053390700690)) (node (lf 64327672045589) (lf 747686057956655112) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641320629) (lf 7453124191697502322696) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 828750302635278472) (lf 8043465042451602014224) (lf 945846087204552740) (lf 828750302635278472)) (node (lf 8389107771) (lf 9297996769550045495326) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357961290) (lf 1157560353694859278) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072701) (lf 747674506507747340) (lf 2072701) (lf 2072701))) (node (node (lf 122608365592719) (lf 9298239956233342550032) (lf 1098987168514752554) (lf 122608365592719)) (node (lf 1630403) (lf 8043618181331607306286) (lf 1630403) (lf 1630403)) (node (lf 14966972575) (lf 90170758561828) (lf 14966972575) (lf 14966972575)) (node (lf 3326231) (lf 9224263826554996965388) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 6051225688587089690638) (lf 1597575)) (node (lf 99517413499013) (lf 6420178589958019465240) (lf 1071967769371164740) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 9150548926545760272430) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105565) (lf 91270269976614) (lf 2105565) (lf 2105565))) (node (node (lf 42333143965709) (lf 3539297) (lf 909817289648668692) (lf 42333143965709)) (node (lf 97318524477583) (lf 6641539521041959993372) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125297806) (lf 9372081006510169096264) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1648386740367253582) (lf 1157562556476244038) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 1728659) (lf 878304192388087836) (lf 9076897045045469675542) (lf 1728659)) (node (lf 12819292327) (lf 8855419025868775440412) (lf 12819292327) (lf 12819292327)) (node (lf 135804250415303) (lf 725164211797442572) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672231) (lf 9076536749378697986056) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 837756402579759250) (lf 7895918111459421437968) (lf 9002920925262728740900) (lf 837756402579759250)) (node (lf 4228309023) (lf 7379517376979811090472) (lf 4228309023) (lf 4228309023)) (node (lf 8191345281055680184474) (lf 1157509776696098838) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204578889967) (lf 693631311247785996) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 9076536752677232869390) (lf 13356032135)) (node (lf 819750800968704134) (lf 8855193843688383250456) (lf 9002956974950468698186) (lf 819750800968704134)) (node (lf 6107537483) (lf 9372080995515052818484) (lf 6107537483) (lf 6107537483)) (node (lf 958501) (lf 10805084202) (lf 958501) (lf 958501))) (node (node (lf 918828892453707908) (lf 3277175) (lf 108856349327380) (lf 918828892453707908)) (node (lf 3288719377) (lf 7600815248872875294748) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 9372081009808703979598) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 1126015363751493665) (lf 1974385) (lf 1974385))) (node (node (lf 10256777044239291973655) (lf 927848737299611694) (lf 891797393312661530) (lf 10256777044239291973655)) (node (lf 8120639529) (lf 6420241643651337650206) (lf 8120639529) (lf 8120639529)) (node (lf 9076798001593970114710) (lf 1157555955514064908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950812216) (lf 891787497708224520) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736230924) (lf 9371729694952907980816) (lf 1125991174495354918) (lf 85837127663781805736230924)) (node (lf 516157) (lf 9298086847040151207976) (lf 516157) (lf 516157)) (node (lf 14832853197) (lf 1107974029086474262) (lf 14832853197) (lf 14832853197)) (node (lf 2105593) (lf 9076536751577721241612) (lf 2105593) (lf 2105593)))) (node (node (node (lf 110512261111943) (lf 3457353) (lf 1098956382188945422) (lf 110512261111943)) (node (lf 12416524455) (lf 8043564126041450856472) (lf 12416524455) (lf 12416524455)) (node (lf 14832738507) (lf 9371909859828724056118) (lf 14832738507) (lf 14832738507)) (node (lf 16712081609) (lf 135247849406497) (lf 16712081609) (lf 16712081609))) (node (node (lf 113811198713999) (lf 3375485) (lf 8781343815899115896854) (lf 113811198713999)) (node (lf 16174686353) (lf 7379508363183486566428) (lf 16174686353) (lf 16174686353)) (node (lf 133605092909203) (lf 9372081032898448162936) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 630578719186059272) (lf 16846315731) (lf 16846315731))) (node (node (lf 7896026205551489900690) (lf 5756068777307456864272) (lf 9003083049351756234778) (lf 7896026205551489900690)) (node (lf 11585104751533025091610) (lf 6862999530218191224862) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711885001) (lf 141296773971982) (lf 16711885001) (lf 16711885001)) (node (lf 1702429936701104218) (lf 6051171644292049518604) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 52231030431771) (lf 9298059812248247402512) (lf 9002956955159259398182) (lf 52231030431771)) (node (lf 2105535) (lf 9298140892434703007788) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 1157540563290570778) (lf 6376054815) (lf 6376054815)) (node (lf 3375377) (lf 1125976880844193804) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7379454317793767399556) (lf 3424597) (lf 82466190835732) (lf 7379454317793767399556)) (node (lf 11068316686594672459788) (lf 7896107267041817853976) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912858300615) (lf 9298122885732774887482) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175161517) (lf 134148203773985) (lf 16175161517) (lf 16175161517))) (node (node (lf 82209907429036952849055752) (lf 878288798419763216) (lf 891795194289405974) (lf 82209907429036952849055752)) (node (lf 12416622757) (lf 7600959364060951412764) (lf 12416622757) (lf 12416622757)) (node (lf 134704738771155) (lf 891801246032773128) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664330421) (lf 5682272789415183171592) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 972878685320454280) (lf 5829873768000938803216) (lf 1125990074983727140) (lf 972878685320454280)) (node (lf 8389107757) (lf 9371873817837565493278) (lf 8389107757) (lf 8389107757)) (node (lf 121510733439179) (lf 90162369667092) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227422780) (lf 909804095509004300) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8191210140627843072142) (lf 5829873772398985314328) (lf 1071967769371164714) (lf 8191210140627843072142)) (node (lf 5167980613) (lf 7600959373956556062766) (lf 5167980613) (lf 5167980613)) (node (lf 778321) (lf 1157533966891794468) (lf 778321) (lf 778321)) (node (lf 3490073) (lf 9076707888363561631756) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 11074084997) (lf 3424553) (lf 7305604285601620901902) (lf 11074084997)) (node (lf 98967322140804) (lf 7526983234382605828120) (lf 1071972167417741380) (lf 98967322140804)) (node (lf 40136939708425) (lf 9298140893534214635566) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777825) (lf 891803990382395425) (lf 1777825) (lf 1777825))) (node (node (lf 95117487743109) (lf 3309935) (lf 91262283989012) (lf 95117487743109)) (node (lf 131404458746023) (lf 7526983236581629083676) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436465225) (lf 9372062994310682837068) (lf 5436465225) (lf 5436465225)) (node (lf 132507192090831) (lf 1157555959674814538) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46732801187861) (lf 963877533110681628) (lf 7305649328194964455450) (lf 46732801187861)) (node (lf 16577388711) (lf 9298239962830412316700) (lf 16577388711) (lf 16577388711)) (node (lf 135804653068499) (lf 747686058225090572) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204310421719) (lf 7305658325498614562824) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 981886983952621714) (lf 6420223621556246741008) (lf 9002956954059747770404) (lf 981886983952621714)) (node (lf 8523341855) (lf 9297978760649094119464) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956382669815962) (lf 1157516373765963798) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099734106334) (lf 7748326142271943819276) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 40133852274697) (lf 3506497) (lf 7305658328797149446158) (lf 40133852274697)) (node (lf 1035927981531652230) (lf 7527046284777389129752) (lf 9076897078030818508882) (lf 1035927981531652230)) (node (lf 981897982156300482) (lf 9371864823832450269238) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1892551) (lf 108862456250410) (lf 1892551) (lf 1892551))) (node (node (lf 25840603766799) (lf 3408249) (lf 135247849619476) (lf 25840603766799)) (node (lf 3288670225) (lf 9371702679952213475356) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 9372081013107238862932) (lf 14027399313) (lf 14027399313)) (node (lf 1974511) (lf 1126030756914511905) (lf 1974511) (lf 1974511))) (node (node (lf 100615582834835) (lf 1144021519950659638) (lf 1107970178647670810) (lf 100615582834835)) (node (lf 12416639129) (lf 7822194193255813709854) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 1125988426924900364) (lf 8120901717) (lf 8120901717)) (node (lf 16712130777) (lf 1098953083654275080) (lf 16712130777) (lf 16712130777))) (node (node (lf 121508719730829) (lf 7379517363785671557136) (lf 1071947978161815590) (lf 121508719730829)) (node (lf 499761) (lf 9298113868637915480104) (lf 499761) (lf 499761)) (node (lf 16980353237) (lf 738678859909857306) (lf 16980353237) (lf 16980353237)) (node (lf 3252619) (lf 7305658327697637818380) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001325701) (lf 3244363) (lf 909805195021025294) (lf 92919001325701)) (node (lf 101716168319113) (lf 7379508360984463310872) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832738445) (lf 9372062982216054931510) (lf 14832738445) (lf 14832738445)) (node (lf 136355549855944) (lf 141304022384682) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 927828394321764486) (lf 3473789) (lf 738672806824542230) (lf 927828394321764486)) (node (lf 12550840467) (lf 7896026204447548293148) (lf 12550840467) (lf 12550840467)) (node (lf 8929206032956583854226) (lf 1157502079175065608) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389599349) (lf 8781280757807751200776) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 6420151563962208682000) (lf 7453232293481722200100) (lf 1253401)) (node (lf 12819325083) (lf 7896026205547059920926) (lf 12819325083) (lf 12819325083)) (node (lf 1794139) (lf 891790796242821134) (lf 1794139) (lf 1794139)) (node (lf 140204578857179) (lf 7305550241306580729868) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 86441664369572614550765582) (lf 9371873810140984098832) (lf 115454224400426) (lf 86441664369572614550765582)) (node (lf 2105533) (lf 7600869301964008489006) (lf 2105533) (lf 2105533)) (node (lf 14967070935) (lf 1125984577425514522) (lf 14967070935) (lf 14967070935)) (node (lf 3522833) (lf 1071933684510654476) (lf 3522833) (lf 3522833)))) (node (node (node (lf 614413) (lf 3359067) (lf 747682203089190932) (lf 614413)) (node (lf 103915460010125) (lf 9371864807339775852568) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967695) (lf 9298140900131284402234) (lf 131405666967695) (lf 131405666967695)) (node (lf 16174915757) (lf 141303753916484) (lf 16174915757) (lf 16174915757))) (node (node (lf 97316511015049) (lf 963877532305375248) (lf 1098960780235456534) (lf 97316511015049)) (node (lf 16443154597) (lf 9298059818845317169180) (lf 16443154597) (lf 16443154597)) (node (lf 1098999269854716114) (lf 1157540562082611208) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135041812513849524) (lf 6051225685288554807304) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 50029859676187) (lf 8043483056850111528976) (lf 1071946878650187812) (lf 50029859676187)) (node (lf 12685107357) (lf 9150566932148176764958) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139035) (lf 4563673108) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245757) (lf 1125976880844013580) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270361) (lf 6715317487938654404632) (lf 1071972167417741354) (lf 270361)) (node (lf 1630279) (lf 9371864819434403758126) (lf 1630279) (lf 1630279)) (node (lf 729169) (lf 945846092506480676) (lf 729169) (lf 729169)) (node (lf 3473693) (lf 9076870017950147264524) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 10134560903) (lf 3195179) (lf 6125057700878335901710) (lf 10134560903)) (node (lf 1324087980348211239) (lf 8043492068447412797464) (lf 1099009158747635780) (lf 1324087980348211239)) (node (lf 14564270279) (lf 9372026949020989390894) (lf 14564270279) (lf 14564270279)) (node (lf 1925351) (lf 1157536166049300518) (lf 1925351) (lf 1925351))) (node (node (lf 112711552868493) (lf 3441009) (lf 4563746836) (lf 112711552868493)) (node (lf 1071961176731410598) (lf 8043492070646436053020) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436448785) (lf 9371909873022863589454) (lf 5436448785) (lf 5436448785)) (node (lf 132507191861423) (lf 1107996569813041226) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1243039680132513813) (lf 878304192522305566) (lf 9002749782979330211866) (lf 1243039680132513813)) (node (lf 135801968320663) (lf 6420223629252828135454) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 88520081833996) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310192311) (lf 74771354435592) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 51129237069845) (lf 8855193839290336739344) (lf 9224480012531250675748) (lf 51129237069845)) (node (lf 17114325179) (lf 7600959370658021179432) (lf 17114325179) (lf 17114325179)) (node (lf 8389369947) (lf 82467935756310) (lf 8389369947) (lf 8389369947)) (node (lf 9445881518900173848766) (lf 6125057699778824273932) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1188989885655154697) (lf 3195205) (lf 9002758783581515202574) (lf 1188989885655154697)) (node (lf 10920724719606218145800) (lf 8043555118842196099096) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1679437) (lf 9298086854736732602422) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 141300800765994) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301854223) (lf 3506553) (lf 1098989367538040852) (lf 5301854223)) (node (lf 11879702697) (lf 9297933718055750565916) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157846528083) (lf 9372026971011221946454) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1974449) (lf 1126034058066739316) (lf 1974449) (lf 1974449))) (node (node (lf 118207768879239) (lf 963886881576763476) (lf 1071941381092048922) (lf 118207768879239)) (node (lf 16711622837) (lf 6862972508620426952734) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 1157509776159227918) (lf 8120901657) (lf 8120901657)) (node (lf 16712114361) (lf 9002902895471056437256) (lf 16712114361) (lf 16712114361))) (node (node (lf 8117414157133615939724) (lf 8043618164838932889616) (lf 7453376409769309945894) (lf 8117414157133615939724)) (node (lf 1056825) (lf 9371909852132142661672) (lf 1056825) (lf 1056825)) (node (lf 16980353181) (lf 141297579278362) (lf 16980353181) (lf 16980353181)) (node (lf 3449251) (lf 9076545758776975998988) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110511187435657) (lf 3359055) (lf 1107963581578117134) (lf 110511187435657)) (node (lf 6789194545579406164104) (lf 9371765728147973521432) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 61028331806791) (lf 9371864826031473524794) (lf 61028331806791) (lf 61028331806791)) (node (lf 136355549610152) (lf 111055641018401) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 1187857) (lf 3383707) (lf 9002749780780306956310) (lf 1187857)) (node (lf 102266796671122) (lf 7527109337371195686940) (lf 102266796671122) (lf 102266796671122)) (node (lf 51132995624981) (lf 725162012505718792) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389566549) (lf 6051171642093026263048) (lf 8389566549) (lf 8389566549))) (node (node (lf 84628054252200188107194376) (lf 7526956208386795044880) (lf 9224119724561060380708) (lf 84628054252200188107194376)) (node (lf 1126004373065261210) (lf 7822257243650597011486) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072694859) (lf 945844441963970574) (lf 67626072694859) (lf 67626072694859)) (node (lf 9372081034555501134010) (lf 9076437672385918910476) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 105014032031887) (lf 9371900831738748370960) (lf 137447141310506) (lf 105014032031887)) (node (lf 1450145) (lf 8855256906177794457646) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 90162772344865) (lf 14967038159) (lf 14967038159)) (node (lf 3162391) (lf 7453376395475658784780) (lf 3162391) (lf 3162391)))) (node (node (node (lf 352283) (lf 3539291) (lf 909811792090447892) (lf 352283)) (node (lf 846773498580074636) (lf 9371909843336049639448) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439694991) (lf 9372062984415078187066) (lf 122609439694991) (lf 122609439694991)) (node (lf 131957100478636) (lf 909835987185123398) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 7674638256168252850316) (lf 878288798956634136) (lf 909809593067536406) (lf 7674638256168252850316)) (node (lf 1499191) (lf 7822347314543632957468) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1107974028146950152) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 6125057697579801018376) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 102815008792731) (lf 6198817656675055681552) (lf 7453376408669798318116) (lf 102815008792731)) (node (lf 16980091061) (lf 9372026940224896368670) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356811) (lf 141300532297748) (lf 138003676356811) (lf 138003676356811)) (node (lf 16980549821) (lf 675616914483101708) (lf 16980549821) (lf 16980549821))) (node (node (lf 1319065) (lf 7600761203478323494936) (lf 1108019656671526954) (lf 1319065)) (node (lf 179226167279687) (lf 9150512897748741242926) (lf 179226167279687) (lf 179226167279687)) (node (lf 106390194915959185433296928) (lf 1098968476816801825) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490079) (lf 78069889138702) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 1204357) (lf 3211559) (lf 675618012249899022) (lf 1204357)) (node (lf 99517413531813) (lf 9371648634557661675544) (lf 1107994367903711300) (lf 99517413531813)) (node (lf 118211393151111) (lf 9298113871936450363438) (lf 118211393151111) (lf 118211393151111)) (node (lf 1826977) (lf 1125990074983677985) (lf 1826977) (lf 1826977))) (node (node (lf 5167521805) (lf 3473761) (lf 90162772344852) (lf 5167521805)) (node (lf 61026049810471) (lf 6198817663272125448220) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297862) (lf 9298113886230101524552) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574767) (lf 1107994370789785670) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161207443) (lf 878304192119652376) (lf 9002902903167637831702) (lf 14161207443)) (node (lf 16577405111) (lf 9371900838335818137628) (lf 16577405111) (lf 16577405111)) (node (lf 119311441748167) (lf 141296639574028) (lf 119311441748167) (lf 119311441748167)) (node (lf 1684412239320891446) (lf 7748371176069194350600) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 102815008776339) (lf 7379409277394614468624) (lf 9224263839749136498724) (lf 102815008776339)) (node (lf 4228341791) (lf 9297942731852075089960) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855771) (lf 134148203487252) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138711704186634616894) (lf 9224047653772882788364) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 7748371179367729233934) (lf 13355835527)) (node (lf 96218610196615) (lf 6862945483724127797272) (lf 9224281872839343685702) (lf 96218610196615)) (node (lf 1663051) (lf 7822320306140008218676) (lf 1663051) (lf 1663051)) (node (lf 1990851) (lf 1157560355305472038) (lf 1990851) (lf 1990851))) (node (node (lf 918820095555379332) (lf 3211639) (lf 134148203560980) (lf 918820095555379332)) (node (lf 1450033) (lf 6715371533333206204444) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 9298239990318203011150) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762365821102) (lf 1098993768604794962) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 47832447049751) (lf 981891931754414110) (lf 7305658335394219212826) (lf 47832447049751)) (node (lf 3825639449) (lf 8043537107742221467678) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571222) (lf 945844441829752844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372063017957162926262) (lf 1098953083654062088) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 51129237020685) (lf 7822203192758487072784) (lf 1071947978161602598) (lf 51129237020685)) (node (lf 17114325167) (lf 7822347321140702724136) (lf 17114325167) (lf 17114325167)) (node (lf 8389369933) (lf 909815645481811990) (lf 8389369933) (lf 8389369933)) (node (lf 1056881) (lf 7748371178268217606156) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110510650499207) (lf 3260743) (lf 909805195020812302) (lf 110510650499207)) (node (lf 11342766245) (lf 7600842268271616311320) (lf 11342766245) (lf 11342766245)) (node (lf 12249052440094493409292) (lf 8043744286519220420662) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16711999689) (lf 134148203560993) (lf 16711999689) (lf 16711999689))) (node (node (lf 113809185431687) (lf 3244411) (lf 693636810550755350) (lf 113809185431687)) (node (lf 16174686381) (lf 9297942725255005323292) (lf 16174686381) (lf 16174686381)) (node (lf 118211795902611) (lf 9372081016405773746266) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846348531) (lf 5682227753418909384712) (lf 16846348531) (lf 16846348531))) (node (node (lf 118209782145159) (lf 1135039060579942512) (lf 7748542322750639390746) (lf 118209782145159)) (node (lf 67624059232299) (lf 8855220868584682405918) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564368585) (lf 1157516373229092878) (lf 14564368585) (lf 14564368585)) (node (lf 69827377979451) (lf 9076870015751124008968) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52228882915351) (lf 7896107262643771342864) (lf 7748542329347709157414) (lf 52228882915351)) (node (lf 1564857) (lf 8043618180232095678508) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 1157533966220705818) (lf 6376087583) (lf 6376087583)) (node (lf 3178761) (lf 945832893065019404) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7379454313395251101828) (lf 3293523) (lf 9224281842053018107918) (lf 7379454313395251101828)) (node (lf 1417261) (lf 7896044216647034552344) (lf 1417261) (lf 1417261)) (node (lf 61028197523471) (lf 7896161328929044070458) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943819) (lf 115459526115396) (lf 16040943819) (lf 16040943819))) (node (node (lf 82208726765350394861289480) (lf 3539327) (lf 7748380190965030502422) (lf 82208726765350394861289480)) (node (lf 1482805) (lf 9297996768450533867548) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 74769609531400) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028053) (lf 747672307484491784) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 972865490711134344) (lf 8855121781696298680336) (lf 1071946878649974820) (lf 972865490711134344)) (node (lf 4094074909) (lf 9371783745845017919518) (lf 4094074909) (lf 4094074909)) (node (lf 104575551798932480008470554) (lf 1157562552718147598) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 14020102025499227619420) (lf 76968632680460) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 7010483411371519295630) (lf 9372026932528314974224) (lf 1107994367903711274) (lf 7010483411371519295630)) (node (lf 1663171) (lf 8855274920576303972398) (lf 1663171) (lf 1663171)) (node (lf 17114587295) (lf 141298250580004) (lf 17114587295) (lf 17114587295)) (node (lf 3408153) (lf 7748542315054057996300) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597587) (lf 3326247) (lf 6125012664882062114830) (lf 1597587)) (node (lf 810742502202318980) (lf 6641539518842936737816) (lf 1098989367538040900) (lf 810742502202318980)) (node (lf 8486466154191170060422) (lf 9298122879135705120814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1810593) (lf 141298384584742) (lf 1810593) (lf 1810593))) (node (node (lf 42334217707533) (lf 3244399) (lf 1071946878649925652) (lf 42334217707533)) (node (lf 131403519221927) (lf 6715326497336932417564) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125265038) (lf 9371873843126332932172) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1648379043718479918) (lf 945866977925742625) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 29139004497941) (lf 900827138327379996) (lf 6125057707475405668378) (lf 29139004497941)) (node (lf 12819292311) (lf 9150566931048665137180) (lf 12819292311) (lf 12819292311)) (node (lf 119311441649815) (lf 1157509776025010188) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204444672215) (lf 9224110701968642834440) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 981871590655615122) (lf 8043492064049366286352) (lf 9076707901557701165092) (lf 981871590655615122)) (node (lf 8523341879) (lf 7822239234749645635624) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029675162) (lf 738678859641421846) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204578824415) (lf 693631312992616460) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 9224110705267177717774) (lf 7305658333200028598407)) (node (lf 1035927981531660455) (lf 9297915701458217795608) (lf 9003083075740035301450) (lf 1035927981531660455)) (node (lf 1486237360290627659) (lf 8043618185729653817398) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 565285) (lf 8657600554) (lf 565285) (lf 565285))) (node (node (lf 1171471) (lf 3309943) (lf 111055641018388) (lf 1171471)) (node (lf 7583703087) (lf 7822176177757792567324) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 9371909876321398472788) (lf 16174948557) (lf 16174948557)) (node (lf 1657395039200722992) (lf 1099009161767583854) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 1252047979033067543) (lf 954870335063883822) (lf 909811792090578970) (lf 1252047979033067543)) (node (lf 8120639513) (lf 6862963501421172195358) (lf 8120639513) (lf 8120639513)) (node (lf 5973401685) (lf 1098966829160628236) (lf 5973401685) (lf 5973401685)) (node (lf 13872528070710259286072) (lf 909801896486141960) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 103914386186381) (lf 7379508356586416799760) (lf 891803990382641190) (lf 103914386186381)) (node (lf 516145) (lf 9371873823335123632168) (lf 516145) (lf 516145)) (node (lf 16980353243) (lf 1157560354231730198) (lf 16980353243) (lf 16980353243)) (node (lf 2105585) (lf 9224110704167666089996) (lf 2105585) (lf 2105585)))) (node (node (node (lf 84122371432581) (lf 3490121) (lf 1107963581577904142) (lf 84122371432581)) (node (lf 11342766217) (lf 8855220865286147522584) (lf 11342766217) (lf 11342766217)) (node (lf 121509793849485) (lf 9371927874227233570870) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712081577) (lf 135250735710250) (lf 16712081577) (lf 16712081577))) (node (node (lf 113810124955783) (lf 3391869) (lf 9002704744784033169430) (lf 113810124955783)) (node (lf 12550856885) (lf 8043591149838238384156) (lf 12550856885) (lf 12550856885)) (node (lf 133605361344659) (lf 141303216980001) (lf 133605361344659) (lf 133605361344659)) (node (lf 2056435) (lf 7305541231908302716936) (lf 2056435) (lf 2056435))) (node (node (lf 7896026202252887867526) (lf 5829855753602429288464) (lf 747687700915863588) (lf 7896026202252887867526)) (node (lf 12685107355) (lf 7379508364282998194206) (lf 12685107355) (lf 12685107355)) (node (lf 14564270233) (lf 78069889245198) (lf 14564270233) (lf 14564270233)) (node (lf 1702428837122097210) (lf 6124958620587021942796) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 52228882882575) (lf 9371864802941729341456) (lf 9076743931454231822374) (lf 52228882882575)) (node (lf 1548473) (lf 9372026947921477763116) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 1157555956453589018) (lf 8523604047) (lf 8523604047)) (node (lf 3440913) (lf 891789696731480076) (lf 3440913) (lf 3440913)))) (node (node (node (lf 122893) (lf 3473749) (lf 82467935666196) (lf 122893)) (node (lf 97318390243469) (lf 8043681219631762702360) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300559) (lf 9371909862027747311674) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772262573) (lf 134151224066116) (lf 15772262573) (lf 15772262573))) (node (node (lf 79724190736521) (lf 878296495001272336) (lf 909809593067323414) (lf 79724190736521)) (node (lf 16443187381) (lf 7822320292945868685340) (lf 16443187381) (lf 16443187381)) (node (lf 134705007206611) (lf 1157533965012746248) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982863572) (lf 675614713715015688) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1269787) (lf 6862891436130552741904) (lf 891802890871013412) (lf 1269787)) (node (lf 8389107741) (lf 7896161313535881281566) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139091) (lf 90170758299668) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025498824769596) (lf 1071933684510261260) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1318945) (lf 6198808653873847435288) (lf 1098989367538040874) (lf 1318945)) (node (lf 5704851525) (lf 8855337970971087274030) (lf 5704851525) (lf 5704851525)) (node (lf 778273) (lf 909817295487451172) (lf 778273) (lf 778273)) (node (lf 3522841) (lf 9224281840953506480140) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 11074117765) (lf 3457321) (lf 7453178238191565750286) (lf 11074117765)) (node (lf 98967590576260) (lf 7600770210677578252312) (lf 1098993765584617540) (lf 98967590576260)) (node (lf 12101460473106039095304) (lf 9371927869829187059758) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2105553) (lf 891803996489564198) (lf 2105553) (lf 2105553))) (node (node (lf 112709673787525) (lf 3342703) (lf 91264028819476) (lf 112709673787525)) (node (lf 131403384938639) (lf 7600770212876601507868) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965263) (lf 9372081008709192351820) (lf 7583965263) (lf 7583965263)) (node (lf 132507192090799) (lf 1098989367538040865) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1243022086335823893) (lf 981891931620196380) (lf 7453223280784909303834) (lf 1243022086335823893)) (node (lf 16577388695) (lf 9372026939125384740892) (lf 16577388695) (lf 16577388695)) (node (lf 122609976631447) (lf 76968632786956) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204310421687) (lf 7748380183268449107976) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1286173) (lf 7379454313390888255504) (lf 9076743930354720194596) (lf 1286173)) (node (lf 12819325111) (lf 9371765736944066543656) (lf 12819325111) (lf 12819325111)) (node (lf 1810525) (lf 82466190925846) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106302) (lf 8781343810401557757964) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 40134926016521) (lf 3522881) (lf 7453232281387094294542) (lf 40134926016521)) (node (lf 1384489) (lf 7600833261072361553944) (lf 1384489) (lf 1384489)) (node (lf 1053955576194228418) (lf 7896134305132256542774) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1892519) (lf 141300532297770) (lf 1892519) (lf 1892519))) (node (node (lf 43432789811215) (lf 3424633) (lf 137447141310484) (lf 43432789811215)) (node (lf 7583703081) (lf 6862963500321660567580) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 9298140915524447191126) (lf 16174948497) (lf 16174948497)) (node (lf 16175194289) (lf 1157562559160598638) (lf 16175194289) (lf 16175194289))) (node (node (lf 118207768879251) (lf 954870335869190202) (lf 891797393312874522) (lf 118207768879251)) (node (lf 16711622839) (lf 7895981169550786134046) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 141296773791758) (lf 5973385241) (lf 5973385241)) (node (lf 16712130745) (lf 1107960283043233800) (lf 16712130745) (lf 16712130745))) (node (node (lf 846764701413228684) (lf 7896026197850478526480) (lf 1098969576328691750) (lf 846764701413228684)) (node (lf 499745) (lf 9371900844932887904296) (lf 499745) (lf 499745)) (node (lf 14832803997) (lf 1157516374034399258) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 7453232280287582666764) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110511187370117) (lf 3391821) (lf 945833992576860174) (lf 110511187370117)) (node (lf 12416524453) (lf 7379517368183718068248) (lf 12416524453) (lf 12416524453)) (node (lf 990906280989769868) (lf 9372080996614564446262) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136355549855912) (lf 108856349327393) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 927837190414786694) (lf 3506557) (lf 7305649325995941199894) (lf 927837190414786694)) (node (lf 12550856851) (lf 8855256896282189807644) (lf 12550856851) (lf 12550856851)) (node (lf 8929206034056095482002) (lf 725157614459142152) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 9002641686692668473352) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13745439023113) (lf 6641512492847125954576) (lf 7748380198661611896868) (lf 13745439023113)) (node (lf 16845889723) (lf 8855256897381701435422) (lf 16845889723) (lf 16845889723)) (node (lf 67626206978131) (lf 1157533965415399438) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204578791611) (lf 7453124193896525578252) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 87421577519247) (lf 7896161305839299887120) (lf 130849266237482) (lf 87421577519247)) (node (lf 1515697) (lf 9371756733043346669614) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 1157562553523453978) (lf 14967070927) (lf 14967070927)) (node (lf 3178773) (lf 1098955282677530636) (lf 3178773) (lf 3178773)))) (node (node (node (lf 221199) (lf 3391835) (lf 84665214124052) (lf 221199)) (node (lf 12684992677) (lf 7896161310237346398232) (lf 12684992677) (lf 12684992677)) (node (lf 122609439695047) (lf 9371927876426256826426) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980222125) (lf 137449758998596) (lf 16980222125) (lf 16980222125))) (node (node (lf 114908697059465) (lf 981891930814890000) (lf 1107967979624415254) (lf 114908697059465)) (node (lf 134702591025317) (lf 9371846795140289593372) (lf 134702591025317) (lf 134702591025317)) (node (lf 134154915848402) (lf 1071945231127920648) (lf 134154915848402) (lf 134154915848402)) (node (lf 1135043461982617780) (lf 693629112224530440) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 50031738724379) (lf 8855139796094808195088) (lf 1098968476817063972) (lf 50031738724379)) (node (lf 16980091067) (lf 9298140884738121613342) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066955) (lf 10805084180) (lf 122610245066955) (lf 122610245066955)) (node (lf 16980599005) (lf 5682272791614206427148) (lf 16980599005) (lf 16980599005))) (node (node (lf 270353) (lf 6862891440528599253016) (lf 1098993765584617514) (lf 270353)) (node (lf 47834058006599) (lf 7822347324439237607470) (lf 47834058006599) (lf 47834058006599)) (node (lf 729121) (lf 1071946878649925665) (lf 729121) (lf 729121)) (node (lf 3490077) (lf 9076897039547911536652) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 11208302727) (lf 3244331) (lf 738668407033200654) (lf 11208302727)) (node (lf 161631296618535) (lf 8855148807692109463576) (lf 1108016358136594500) (lf 161631296618535)) (node (lf 13490512009) (lf 9372062977818008420398) (lf 13490512009) (lf 13490512009)) (node (lf 1990887) (lf 1157540564095877158) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049477) (lf 3457393) (lf 108856349114388) (lf 95118293049477)) (node (lf 1071953480082833550) (lf 8855148809891132719132) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7583965257) (lf 8855419053356566134862) (lf 7583965257) (lf 7583965257)) (node (lf 140203773485263) (lf 1157560357721391178) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1237015) (lf 900827138461597726) (lf 9076536759274302636058) (lf 1237015)) (node (lf 9076653869361651826838) (lf 7379454321087469649950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 141296639967244) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372063017957968363734) (lf 891787497708011528) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 33537051025421) (lf 6641602564839673528336) (lf 91264028852262) (lf 33537051025421)) (node (lf 12819292335) (lf 7822320299542938452008) (lf 12819292335) (lf 12819292335)) (node (lf 6241869853) (lf 88520752922646) (lf 6241869853) (lf 6241869853)) (node (lf 2105473) (lf 738667307521572876) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1188989886728896521) (lf 3293509) (lf 9076545759876487626766) (lf 1188989886728896521)) (node (lf 10920724719606218129416) (lf 9150359763266782461976) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 42336231399437) (lf 9371873831031705026614) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781959) (lf 115454224187425) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301985295) (lf 3539321) (lf 1099009158747635732) (lf 5301985295)) (node (lf 11879702673) (lf 7379481341585722294300) (lf 11879702673) (lf 11879702673)) (node (lf 185823237144659) (lf 9372062999808240975958) (lf 185823237144659) (lf 185823237144659)) (node (lf 16577896691) (lf 1157562559563251828) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782161559) (lf 981901280086278228) (lf 1098962979258925082) (lf 118209782161559)) (node (lf 12416524441) (lf 7379481342685233922078) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 738668406630522894) (lf 14564384981) (lf 14564384981)) (node (lf 136905641107641) (lf 7748542312855034740744) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 990895282853224588) (lf 9297996761853464100880) (lf 7748524314949199642662) (lf 990895282853224588)) (node (lf 401441) (lf 9298239969427482083368) (lf 401441) (lf 401441)) (node (lf 1826911) (lf 88521021358106) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 9224119711366920847372) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110512261177481) (lf 3162451) (lf 1125977980356034574) (lf 110512261177481)) (node (lf 32438747504683) (lf 7379535382582227583000) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028197556295) (lf 8043708259921224646714) (lf 61028197556295) (lf 61028197556295)) (node (lf 1958123) (lf 111061479538756) (lf 1958123) (lf 1958123))) (node (node (lf 9346855575561) (lf 3408255) (lf 9076536757075279380502) (lf 9346855575561)) (node (lf 133053390700724) (lf 7822257242551085383708) (lf 133053390700724) (lf 133053390700724)) (node (lf 64327135158341) (lf 1157507576733286408) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389566517) (lf 6124958618387998687240) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715094462601) (lf 7600743184681767469072) (lf 90164517224484) (lf 101715094462601)) (node (lf 4094124085) (lf 8043618172535514284062) (lf 4094124085) (lf 4094124085)) (node (lf 50033349713947) (lf 1157540562485264398) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372081034554964132026) (lf 9224011624975863758860) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606218076303) (lf 8043744265628499492880) (lf 909835981346619434) (lf 122606218076303)) (node (lf 2105521) (lf 9150404811357684154414) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 90170758348836) (lf 17114587351) (lf 17114587351)) (node (lf 3211543) (lf 8781541968785162420236) (lf 3211543) (lf 3211543)))) (node (node (node (lf 614427) (lf 3318163) (lf 1071941381091704852) (lf 614427)) (node (lf 1433647) (lf 9298140881439586730008) (lf 1433647) (lf 1433647)) (node (lf 131405532717199) (lf 9372080998813587701818) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554170245292) (lf 1157536168196784198) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 7674638256168252850312) (lf 878294296514854936) (lf 1071939182068793366) (lf 7674638256168252850312)) (node (lf 65424633159703) (lf 8855364982673246896156) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003847) (lf 1125988426656464904) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440148023) (lf 738665108498317320) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120407194837147) (lf 6346391609265000529936) (lf 7748524313849688014884) (lf 120407194837147)) (node (lf 12684992669) (lf 9372080983420424912926) (lf 12684992669) (lf 12684992669)) (node (lf 122610245001371) (lf 111055640731668) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445872513900345000124) (lf 7305586270103599759372) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319057) (lf 7895909108658213191704) (lf 1126034055449444394) (lf 1319057)) (node (lf 179226167328839) (lf 9298086850338686091310) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827037) (lf 1098968479837356068) (lf 1827037) (lf 1827037)) (node (lf 3522847) (lf 909805195020632078) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 1597573) (lf 3227943) (lf 675618013994729486) (lf 1597573)) (node (lf 95119098552453) (lf 6198817661073102192664) (lf 1126008766681628740) (lf 95119098552453)) (node (lf 8486466157489772093634) (lf 9371900848231422787630) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1810649) (lf 1125990077601628196) (lf 1810649) (lf 1810649))) (node (node (lf 5167620109) (lf 3490145) (lf 90164517175316) (lf 5167620109)) (node (lf 61026049810447) (lf 6346391615862070296604) (lf 61026049810447) (lf 61026049810447)) (node (lf 8191291231262545068174) (lf 9298239987019668127816) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856700463) (lf 1157560357452955718) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1269907) (lf 963877532842246168) (lf 9002920917566147346454) (lf 1269907)) (node (lf 101717107859607) (lf 8043744272225569259548) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415315) (lf 725162012774154252) (lf 135804250415315) (lf 135804250415315)) (node (lf 1684415537855774774) (lf 8781388844198808289288) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 120407194820755) (lf 7526983229984559317008) (lf 7748542328248197529636) (lf 120407194820755)) (node (lf 8523341883) (lf 9371729708147047514152) (lf 8523341883) (lf 8523341883)) (node (lf 138003407790235) (lf 141303619682324) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711704186097745982) (lf 6051225687487578062860) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 8781388847497343172622) (lf 11208417415)) (node (lf 100617059360903) (lf 7379454317788934766616) (lf 9002956972751445442630) (lf 100617059360903)) (node (lf 50033081294923) (lf 9371864822732938641460) (lf 50033081294923) (lf 50033081294923)) (node (lf 133056612319426) (lf 1157562554328760358) (lf 133056612319426) (lf 133056612319426))) (node (node (lf 918828891648401540) (lf 3228023) (lf 135247849406484) (lf 918828891648401540)) (node (lf 3288719405) (lf 6862945485923151052828) (lf 3288719405) (lf 3288719405)) (node (lf 16174948559) (lf 9372026966613175435342) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762097385646) (lf 1157559258746617938) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1252030385236410391) (lf 1080971124227833896) (lf 7748380193164053757978) (lf 1252030385236410391)) (node (lf 8120639541) (lf 8855193846986918133790) (lf 8120639541) (lf 8120639541)) (node (lf 9076770979996205891734) (lf 1157540562351046668) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372058511608756486326) (lf 1107960283043020808) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 85837127663781805736280084) (lf 8855220860888101011472) (lf 1098969576328478758) (lf 85837127663781805736280084)) (node (lf 17114325151) (lf 7896134297435675148328) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 1157555956185153558) (lf 8389369885) (lf 8389369885)) (node (lf 2105599) (lf 8781388846397831544844) (lf 2105599) (lf 2105599)))) (node (node (node (lf 92919001325703) (lf 3293511) (lf 945833992576647182) (lf 92919001325703)) (node (lf 97318121824393) (lf 7822203197156533583896) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027432139) (lf 8855401025763917086774) (lf 14027432139) (lf 14027432139)) (node (lf 16711999657) (lf 134151224066090) (lf 16711999657) (lf 16711999657))) (node (node (lf 96217938927759) (lf 3277179) (lf 7305604289999667413014) (lf 96217938927759)) (node (lf 11879653521) (lf 9371729701549977747484) (lf 11879653521) (lf 11879653521)) (node (lf 120410819158163) (lf 9372063014101892137072) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880275) (lf 6124949611188743929864) (lf 16577880275) (lf 16577880275))) (node (node (lf 6715326495144419672198) (lf 1144046259834699888) (lf 9002920919765170602010) (lf 6715326495144419672198)) (node (lf 67624059232283) (lf 9297942726354516951070) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885013) (lf 78068144414734) (lf 16711885013) (lf 16711885013)) (node (lf 68727731871803) (lf 639588114242846732) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 34636696870927) (lf 8043681215233716191248) (lf 8781559997477323096102) (lf 34636696870927)) (node (lf 1564849) (lf 9371846803936382615596) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 909815645750247450) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 1098955282677317644) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7379454317793297612932) (lf 3342675) (lf 9002956941965119864846) (lf 7379454317793297612932)) (node (lf 24741897609229) (lf 8043618169236979400728) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465358) (lf 8043735281518988918842) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250187) (lf 130852689133636) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907429036952849072140) (lf 878285499884830736) (lf 9076545764274534137878) (lf 82209907429036952849072140)) (node (lf 64324987297813) (lf 9371783744745506291740) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 88519813185544) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028021) (lf 74769609424904) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 972878685320454294) (lf 9297843639466133225488) (lf 1098968476816850980) (lf 972878685320454294)) (node (lf 8389107765) (lf 8855337962174994251806) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357961242) (lf 141297310679060) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619388) (lf 76970377510924) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 8191210140627843104918) (lf 9372062961325334003728) (lf 1126008766681628714) (lf 8191210140627843104918)) (node (lf 1728707) (lf 9297996778346138517550) (lf 1728707) (lf 1728707)) (node (lf 778333) (lf 891802890870751265) (lf 778333) (lf 778333)) (node (lf 3424537) (lf 8781559983183671934988) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 106662426886276) (lf 3375401) (lf 693632410759413774) (lf 106662426886276)) (node (lf 98967590600869) (lf 6862900447727854010392) (lf 1107996566926999620) (lf 98967590600869)) (node (lf 8486466157489704943750) (lf 9371909855430677545006) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1777873) (lf 91270270189606) (lf 1777873) (lf 1777873))) (node (node (lf 42334217805837) (lf 3260783) (lf 1098968476816801812) (lf 42334217805837)) (node (lf 131403519221903) (lf 6862900449926877265948) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092016033906830) (lf 9371927886321861476428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1648386740299874350) (lf 945866983227408458) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 46731190542357) (lf 927848736091652124) (lf 738675004102967322) (lf 46731190542357)) (node (lf 16577454263) (lf 9298140883638609985564) (lf 16577454263) (lf 16577454263)) (node (lf 135804250415255) (lf 738678858970333196) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204444672183) (lf 747672307753074696) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 981886983952629915) (lf 9297870661063897497616) (lf 9224281854147646013476) (lf 981886983952629915)) (node (lf 4228243487) (lf 7896026211044618059816) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029609626) (lf 1157515274254319638) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204578824383) (lf 7305604284502109274124) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1122313) (lf 3440961) (lf 747675606287958030) (lf 1122313)) (node (lf 1035923583082487942) (lf 6641602569237720039448) (lf 9076897073632771997770) (lf 1035923583082487942)) (node (lf 120410416455883) (lf 9298059833138968330294) (lf 120410416455883) (lf 120410416455883)) (node (lf 1958119) (lf 17247535146) (lf 1958119) (lf 1958119))) (node (node (lf 2080514063) (lf 3342711) (lf 130849266237460) (lf 2080514063)) (node (lf 3288702993) (lf 8043537106642709839900) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 9298239993616737894484) (lf 14027432081) (lf 14027432081)) (node (lf 13577380161132323012656) (lf 1157559260625666158) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1252047979033116695) (lf 1080971124630487086) (lf 945840589646413850) (lf 1252047979033116695)) (node (lf 12416639157) (lf 7379472335485979164702) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 1157559254048997388) (lf 8120901719) (lf 8120901719)) (node (lf 13872528070710125068344) (lf 945830694041976840) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 121506572230797) (lf 7822230214356251344912) (lf 909818389160558630) (lf 121506572230797)) (node (lf 516129) (lf 7896161319033439420456) (lf 516129) (lf 516129)) (node (lf 14832853149) (lf 1125982378402258966) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 747674506776330252) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92918464454789) (lf 3539273) (lf 1125977980355821582) (lf 92918464454789)) (node (lf 97318121808009) (lf 9371729699350954491928) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758980237) (lf 9298239977124063477814) (lf 13758980237) (lf 13758980237)) (node (lf 16174882985) (lf 141303753916458) (lf 16174882985) (lf 16174882985))) (node (node (lf 113811198828687) (lf 3416479) (lf 9076491721079005593622) (lf 113811198828687)) (node (lf 12282405011) (lf 7379517370382741323804) (lf 12282405011) (lf 12282405011)) (node (lf 8043744303020015894674) (lf 134151224172660) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1990867) (lf 7453115184498247565320) (lf 1990867) (lf 1990867))) (node (node (lf 7896026205551489900678) (lf 6198790635077291409424) (lf 747687702660694052) (lf 7896026205551489900678)) (node (lf 16845873339) (lf 7822230222052832739358) (lf 16845873339) (lf 16845873339)) (node (lf 16711884953) (lf 88520216051726) (lf 16711884953) (lf 16711884953)) (node (lf 1702429936633724986) (lf 639588115719241740) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 86441664369572614550798358) (lf 7822347307946563190800) (lf 108856349327402) (lf 86441664369572614550798358)) (node (lf 1548465) (lf 9372080991117006307372) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 1157559254988521498) (lf 6375989279) (lf 6375989279)) (node (lf 3457297) (lf 909804095509397516) (lf 3457297) (lf 3457297)))) (node (node (node (lf 221197) (lf 3490133) (lf 909809593067159572) (lf 221197)) (node (lf 11879686309) (lf 8855337958876459368472) (lf 11879686309) (lf 11879686309)) (node (lf 131405666967751) (lf 8855419042361449857082) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980517069) (lf 141303619682372) (lf 16980517069) (lf 16980517069))) (node (node (lf 97316511015053) (lf 878297594512916496) (lf 945838390623158294) (lf 97316511015053)) (node (lf 12685058213) (lf 7896107269240841109532) (lf 12685058213) (lf 12685058213)) (node (lf 1098999269854716114) (lf 909815644542287880) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135043461982863540) (lf 675614715459846152) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 2080612379) (lf 7379400270195359711248) (lf 909817289648930852) (lf 2080612379)) (node (lf 12685107381) (lf 8855392005370522796062) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439131) (lf 141298250317844) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599029) (lf 1098955282677137420) (lf 16980599029) (lf 16980599029))) (node (node (lf 270367) (lf 6346382606463792283672) (lf 1107996566926999594) (lf 270367)) (node (lf 5704884293) (lf 9298059828740921819182) (lf 5704884293) (lf 5704884293)) (node (lf 761937) (lf 1157536165915082788) (lf 761937) (lf 761937)) (node (lf 3375389) (lf 8781596011980690964492) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 90169349832837) (lf 3506473) (lf 8781343811501069385742) (lf 90169349832837)) (node (lf 1368103) (lf 7822131139562495524888) (lf 1108000964973576260) (lf 1368103)) (node (lf 12101460473106039078920) (lf 9150666020136072118318) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1712289) (lf 1157533967026012198) (lf 1712289) (lf 1712289))) (node (node (lf 95118293082253) (lf 3375473) (lf 945847186716147732) (lf 95118293082253)) (node (lf 131404458745999) (lf 7822131141761518780444) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465169) (lf 8855392031758801862734) (lf 5436465169) (lf 5436465169)) (node (lf 140203907735783) (lf 1098989370558283850) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1243039678521868309) (lf 878296495940796446) (lf 7748371185964799000602) (lf 1243039678521868309)) (node (lf 135802505322663) (lf 9372062967922403770396) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 88520081621004) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805995245751) (lf 8781397851398063046664) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15944730714125) (lf 7600815242275805528080) (lf 9224317882944665042980) (lf 15944730714125)) (node (lf 12819325103) (lf 7379535391378320605224) (lf 12819325103) (lf 12819325103)) (node (lf 6241869909) (lf 88520752709654) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099733975230) (lf 9002704739286475030540) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 7748380186566983991310) (lf 40134926082057)) (node (lf 22542605918217) (lf 7822194189957278826520) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173263995074) (lf 8855364996966898057270) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16577847527) (lf 111055640805409) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863553039) (lf 3449251) (lf 1098987168514752532) (lf 43433863553039)) (node (lf 7583703057) (lf 7379472334386467536924) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 9371927891819419615318) (lf 1728595) (lf 1728595)) (node (lf 16175194289) (lf 1108019659557224564) (lf 16175194289) (lf 16175194289))) (node (node (lf 100615985504407) (lf 981891933633462330) (lf 909811792090791962) (lf 100615985504407)) (node (lf 12416622761) (lf 8043555122140730982430) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 1157507577135939598) (lf 8120901705) (lf 8120901705)) (node (lf 136905775325369) (lf 1125974681821151240) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 990879889489084556) (lf 9297978747454954586128) (lf 1107976775717650470) (lf 990879889489084556)) (node (lf 466993) (lf 8855401018067335692328) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 84665214181402) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 7748380185467472363532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261111941) (lf 3457357) (lf 1071934784022282254) (lf 110512261111941)) (node (lf 11342749833) (lf 7896026202248525037592) (lf 11342749833) (lf 11342749833)) (node (lf 1695823) (lf 8043681238323460374586) (lf 1695823) (lf 1695823)) (node (lf 131956832010408) (lf 108862456250436) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 927837191354318991) (lf 3539325) (lf 7453223278585886048278) (lf 927837191354318991)) (node (lf 16308986039) (lf 9297978754052024352796) (lf 16308986039) (lf 16308986039)) (node (lf 1744981) (lf 1157503178686709768) (lf 1744981) (lf 1744981)) (node (lf 68727597867061) (lf 9076428662987640897544) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 84628054252200188107210772) (lf 6862873421732043227152) (lf 9002758795676143108132) (lf 84628054252200188107210772)) (node (lf 138001528610971) (lf 7379535385880762466334) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626206978075) (lf 909815644944941070) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578660539) (lf 7748272099076415275020) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 105014032031895) (lf 8855391997673941401616) (lf 134148203773994) (lf 105014032031895)) (node (lf 1515681) (lf 7600878309163263246382) (lf 1515681) (lf 1515681)) (node (lf 17114587355) (lf 747687700647411745) (lf 17114587355) (lf 17114587355)) (node (lf 3195157) (lf 1107962482066489356) (lf 3195157) (lf 3195157)))) (node (node (node (lf 352271) (lf 3473755) (lf 84666958954516) (lf 352271)) (node (lf 11611185293) (lf 8043735262827291246616) (lf 11611185293) (lf 11611185293)) (node (lf 131405532717255) (lf 9298239979323086733370) (lf 131405532717255) (lf 131405532717255)) (node (lf 138554573144268) (lf 141304022384708) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 97316510998665) (lf 1135014318145765392) (lf 1125982378402332694) (lf 97316510998665)) (node (lf 134702859460773) (lf 8043699236229295472668) (lf 134702859460773) (lf 134702859460773)) (node (lf 134155184283858) (lf 1157555955245629448) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023543) (lf 693629113969360904) (lf 2023543) (lf 2023543))) (node (node (lf 50031738740763) (lf 9297861653864642740240) (lf 1107975676206022692) (lf 50031738740763)) (node (lf 12685058221) (lf 9371927861033094037534) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356819) (lf 17247535124) (lf 138003676356819) (lf 138003676356819)) (node (lf 16980598973) (lf 6051207673089068548108) (lf 16980598973) (lf 16980598973))) (node (node (lf 1319071) (lf 7379400274593406222360) (lf 1108000964973576234) (lf 1319071)) (node (lf 1468220762757857351) (lf 7896134300734210031662) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056849) (lf 1071946882073083940) (lf 1056849) (lf 1056849)) (node (lf 3359007) (lf 9224470992137856385036) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 13355786375) (lf 3391789) (lf 738668408778031118) (lf 13355786375)) (node (lf 161631833489447) (lf 9150296712871999160344) (lf 1108019656671526980) (lf 161631833489447)) (node (lf 14027399305) (lf 9372080992216517935150) (lf 14027399305) (lf 14027399305)) (node (lf 1892547) (lf 1157555957258895398) (lf 1892547) (lf 1892547))) (node (node (lf 112710479093893) (lf 3482023) (lf 111055640805396) (lf 112710479093893)) (node (lf 1071961176731410574) (lf 9150296715071022415900) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436416017) (lf 9298140911126400680014) (lf 5436416017) (lf 5436416017)) (node (lf 9372026984762366017742) (lf 1157562556744679498) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 30238650343447) (lf 918841536971112478) (lf 9224110711864247484442) (lf 30238650343447)) (node (lf 3825655849) (lf 7600815249972386922526) (lf 3825655849) (lf 3825655849)) (node (lf 135804116066455) (lf 891789696731193356) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372063017957968363702) (lf 909801896485928968) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 51129237069837) (lf 7379472327789397770256) (lf 891803990382428198) (lf 51129237069837)) (node (lf 12819292319) (lf 7896107275837910876200) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 891801246972297238) (lf 6241820749) (lf 6241820749)) (node (lf 1056895) (lf 738667309266403340) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1188989886728962057) (lf 3162439) (lf 9224119712466432475150) (lf 1188989886728962057)) (node (lf 97318121824421) (lf 6862972505321892069400) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388872717) (lf 8855392018564662329398) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 115459526115370) (lf 16577781927) (lf 16577781927))) (node (node (lf 43433863667727) (lf 3187075) (lf 1126034055449444372) (lf 43433863667727)) (node (lf 16174686383) (lf 7600842270470639566876) (lf 16174686383) (lf 16174686383)) (node (lf 185823505580115) (lf 9372081014206750490710) (lf 185823505580115) (lf 185823505580115)) (node (lf 16846332147) (lf 1157562559697469558) (lf 16846332147) (lf 16846332147))) (node (node (lf 100615985488019) (lf 1135023667417153620) (lf 1107970178647883802) (lf 100615985488019)) (node (lf 16711622825) (lf 7527055295275178770462) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 738678859104550926) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812229816) (lf 9002920909869565952008) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1302559) (lf 9371783738148436525072) (lf 8781541983078813581350) (lf 1302559)) (node (lf 1056817) (lf 9372026945722454507560) (lf 1056817) (lf 1056817)) (node (lf 6376087639) (lf 141297579491354) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 76970377691148) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261243017) (lf 3195219) (lf 8781559984283183562766) (lf 110512261243017)) (node (lf 3154485291) (lf 7527109335172172431384) (lf 3154485291) (lf 3154485291)) (node (lf 43435743043599) (lf 8855364999165921312826) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056427) (lf 111059332055108) (lf 2056427) (lf 2056427))) (node (node (lf 26939175854093) (lf 3441023) (lf 9224110709665224228886) (lf 26939175854093)) (node (lf 133053122248850) (lf 8043618171436002656284) (lf 133053122248850) (lf 133053122248850)) (node (lf 46734814781461) (lf 725164211529007112) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329169461) (lf 639585916695986184) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119307280507017) (lf 7822104113566684741648) (lf 891802890870800420) (lf 119307280507017)) (node (lf 4094124077) (lf 8855274911780210950174) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 1071934784021995534) (lf 67626072694811) (lf 67626072694811)) (node (lf 9298289549712696230074) (lf 693631310173995020) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 105014031999119) (lf 9298122862643030704144) (lf 945864778902454314) (lf 105014031999119)) (node (lf 2105505) (lf 9371765740242601426990) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 141298250367012) (lf 14967038111) (lf 14967038111)) (node (lf 3277079) (lf 9002902897670079692812) (lf 3277079) (lf 3277079)))) (node (node (node (lf 614443) (lf 3375457) (lf 1098962979258581012) (lf 614443)) (node (lf 26941189349415) (lf 9298239960631389061144) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609439662223) (lf 8855365006862502707272) (lf 122609439662223) (lf 122609439662223)) (node (lf 138554572898476) (lf 945864784204152902) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 7674638256168252833928) (lf 878296495538143256) (lf 1098960780235669526) (lf 7674638256168252833928)) (node (lf 11437260579666835849238) (lf 7896161312436369653788) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 47834326425623) (lf 639588115115261964) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826975031351) (lf 738665110243147784) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 102814874558611) (lf 6420178585559972954128) (lf 8781541981979301953572) (lf 102814874558611)) (node (lf 16980091053) (lf 6715398561528040243240) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356763) (lf 111061479538708) (lf 138003676356763) (lf 138003676356763)) (node (lf 2089087) (lf 7453160222693544607756) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 8043483061248158040088) (lf 909835981346619460) (lf 1351717)) (node (lf 118211393167559) (lf 9371873826633658515502) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 1157559255659610148) (lf 1827033) (lf 1827033)) (node (lf 3178789) (lf 1071934784021889038) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 1204359) (lf 3260711) (lf 7453160223793056235534) (lf 1204359)) (node (lf 99517145063557) (lf 6346391613663047041048) (lf 945866977925742660) (lf 99517145063557)) (node (lf 7896134315035445444742) (lf 8855401021365870575662) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1810641) (lf 1157562554194542628) (lf 1810641) (lf 1810641))) (node (node (lf 24740957921293) (lf 3514795) (lf 891802890870751252) (lf 24740957921293)) (node (lf 61026049777679) (lf 6420178592157042720796) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781587041621250719886) (lf 9372026963314640552008) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 69826438094895) (lf 1126008766681628705) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14161240211) (lf 878288799225069596) (lf 9002956946363166375958) (lf 14161240211)) (node (lf 135802102669479) (lf 8855401011470265925660) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 1157507577001721868) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204444672243) (lf 9002749773083725561864) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 120409073901723) (lf 7822131135164449013776) (lf 8781559996377811468324) (lf 120409073901723)) (node (lf 4228309039) (lf 7379508369780556333096) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029675210) (lf 137449758998548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711701987074490430) (lf 6125012663782550487052) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13355901063) (lf 3522875) (lf 9002749776382260445198) (lf 13355901063)) (node (lf 127005875364007) (lf 7822176175558769311768) (lf 8781596046065551425610) (lf 127005875364007)) (node (lf 5302231115) (lf 9372026952319524274228) (lf 5302231115) (lf 5302231115)) (node (lf 958533) (lf 4563746849) (lf 958533) (lf 958533))) (node (node (lf 918828892453732493) (lf 3252619) (lf 137447141097492) (lf 918828892453732493)) (node (lf 3288719401) (lf 7379454319987958022172) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 9372062995410194464846) (lf 14027448465) (lf 14027448465)) (node (lf 9372022478413690945710) (lf 1157560358258262098) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1252047977422454807) (lf 954870334929666092) (lf 84666959085594) (lf 1252047977422454807)) (node (lf 3825541145) (lf 9297915704756752678942) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061472918) (lf 1071933684510367756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 1125974681820938248) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280076) (lf 9297942718657935556624) (lf 1107976775717437478) (lf 85837127663781805736280076)) (node (lf 9371806279240076607646) (lf 8855364989270316662824) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832853205) (lf 1157559254720086038) (lf 14832853205) (lf 14832853205)) (node (lf 2105597) (lf 9002749775282748817420) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110511187370119) (lf 3342663) (lf 1071934784022069262) (lf 110511187370119)) (node (lf 11879653543) (lf 7895990173451506008088) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 9298122883533751631926) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503794345) (lf 141303619682346) (lf 15503794345) (lf 15503794345))) (node (node (lf 113810124972175) (lf 3309947) (lf 7453178242589612261398) (lf 113810124972175)) (node (lf 16174686377) (lf 6862999529118679597084) (lf 16174686377) (lf 16174686377)) (node (lf 120410953375891) (lf 9372081028500401651824) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023667) (lf 630578717441228808) (lf 2023667) (lf 2023667))) (node (node (lf 7895918115861830975622) (lf 1144052856904466556) (lf 9002956948562189631514) (lf 7895918115861830975622)) (node (lf 67623924883483) (lf 9371729702649489375262) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564368537) (lf 88520215838734) (lf 14564368537) (lf 14564368537)) (node (lf 69827243499579) (lf 5682236762817187397644) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52228882915343) (lf 8855337954478412857360) (lf 9002920926362240368678) (lf 52228882915343)) (node (lf 1564833) (lf 7896161321232462676012) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 1157536165243994138) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 1107962482066276364) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7379454317793767399558) (lf 3391829) (lf 693636807732150292) (lf 7379454317793767399558)) (node (lf 11068316686594672508940) (lf 7822320290746845429784) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 100949364644900102929432590) (lf 8043744288718243676218) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175161549) (lf 141303216980036) (lf 16175161549) (lf 16175161549))) (node (node (lf 82209907429036952849072136) (lf 878287698908119056) (lf 82467935830038) (lf 82209907429036952849072136)) (node (lf 11363716799950966136852) (lf 7527172387765978988572) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 102762974726248130400518164) (lf 88519813398536) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905641074869) (lf 909801896485748744) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7969822190145161576584) (lf 9371630615761105649680) (lf 1107975676205809700) (lf 7969822190145161576584)) (node (lf 4094009373) (lf 8043699237328807100446) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357895706) (lf 141297579147284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 891789696731086860) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627843104910) (lf 9372080975723843518480) (lf 945866977925742634) (lf 8191210140627843104910)) (node (lf 46734412161093) (lf 9371783754641110941742) (lf 46734412161093) (lf 46734412161093)) (node (lf 778329) (lf 891802896977936420) (lf 778329) (lf 778329)) (node (lf 3473689) (lf 9002920912068589207564) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 9463472261) (lf 3408169) (lf 693632412504244238) (lf 9463472261)) (node (lf 94569275629700) (lf 7379409281792660979736) (lf 1126010965704917060) (lf 94569275629700)) (node (lf 1646665) (lf 8855419035764380090414) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 141298384797734) (lf 2105561) (lf 2105561))) (node (node (lf 86321394720901) (lf 3285391) (lf 1125990074983677972) (lf 86321394720901)) (node (lf 105015105872015) (lf 7379409283991684235292) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 9372026965513663807564) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 1157540566511796298) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801155093) (lf 954870333855924252) (lf 738675005847797786) (lf 46732801155093)) (node (lf 12282290327) (lf 9371927859933582409756) (lf 12282290327) (lf 12282290327)) (node (lf 122609976631495) (lf 1157515273583230988) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775308983) (lf 747672309497905160) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 981886983818403986) (lf 6346436645261274316816) (lf 8781596025174830497828) (lf 981886983818403986)) (node (lf 8523341871) (lf 8855256902879259574312) (lf 8523341871) (lf 8523341871)) (node (lf 9224362949183415074970) (lf 747686058896179222) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204578693311) (lf 7453178237092054122508) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 22541666230281) (lf 3473729) (lf 747675608032788494) (lf 22541666230281)) (node (lf 1035927981128999046) (lf 7379472332187444281368) (lf 9224471026222716846154) (lf 1035927981128999046)) (node (lf 129207314800843) (lf 9371846809433940754486) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023655) (lf 108856349114401) (lf 2023655) (lf 2023655))) (node (node (lf 3154255887) (lf 3375481) (lf 134148203773972) (lf 3154255887)) (node (lf 7583703085) (lf 9297915703657241051164) (lf 7583703085) (lf 7583703085)) (node (lf 16174948553) (lf 9372026969911710318676) (lf 16174948553) (lf 16174948553)) (node (lf 1657395039200477232) (lf 1157560360137310318) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 87421443301523) (lf 1080971125167358006) (lf 1098962979258712090) (lf 87421443301523)) (node (lf 12416639145) (lf 7527046288075924013086) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 1107974028415385612) (lf 5973385289) (lf 5973385289)) (node (lf 16712130805) (lf 1071931485487398920) (lf 16712130805) (lf 16712130805))) (node (node (lf 121508719730843) (lf 9371756716550672252944) (lf 945847186716393510) (lf 121508719730843)) (node (lf 499769) (lf 8855392010868080934952) (lf 499769) (lf 499769)) (node (lf 14832804045) (lf 738675003700289562) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 747674508521160716) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110510650499205) (lf 3195211) (lf 891790796243107854) (lf 110510650499205)) (node (lf 11879653541) (lf 6862999526919656341528) (lf 11879653541) (lf 11879653541)) (node (lf 14027432077) (lf 9372026953419035902006) (lf 14027432077) (lf 14027432077)) (node (lf 16711753897) (lf 137447141097505) (lf 16711753897) (lf 16711753897))) (node (node (lf 783713206245908614) (lf 3441021) (lf 738672805079711766) (lf 783713206245908614)) (node (lf 16308953269) (lf 7822239228152575868956) (lf 16308953269) (lf 16308953269)) (node (lf 8929188018558074372242) (lf 725156514947497992) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 7748263089678137262088) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551422750854) (lf 6346364587667236257808) (lf 7305658340891777351716) (lf 7896026205551422750854)) (node (lf 138001394393243) (lf 8043591150937750011934) (lf 138001394393243) (lf 138001394393243)) (node (lf 9150562459341049888920) (lf 141296774184974) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139105067032763) (lf 639588117464072204) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 86441664369572614550798350) (lf 9298086833846011674640) (lf 111055641018410) (lf 86441664369572614550798350)) (node (lf 1548449) (lf 7379508373079091216430) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 1157560354500165658) (lf 8523603999) (lf 8523603999)) (node (lf 3490065) (lf 945832893065232396) (lf 3490065) (lf 3490065)))) (node (node (node (lf 352269) (lf 3539285) (lf 738675003700232212) (lf 352269)) (node (lf 11879686285) (lf 9298059816646293913624) (lf 11879686285) (lf 11879686285)) (node (lf 114912858267791) (lf 9150566947541339553850) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980517037) (lf 135247849619489) (lf 16980517037) (lf 16980517037))) (node (node (lf 114908697059469) (lf 878304191582781456) (lf 1071939182068580374) (lf 114908697059469)) (node (lf 16443220149) (lf 8855337961075482624028) (lf 16443220149) (lf 16443220149)) (node (lf 120960776315090) (lf 945844441561317384) (lf 120960776315090) (lf 120960776315090)) (node (lf 1117027414004367540) (lf 9224047651573859532808) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 32437673631771) (lf 7822122127965194256400) (lf 945846087204765732) (lf 32437673631771)) (node (lf 12685107373) (lf 8855419026968287068190) (lf 12685107373) (lf 12685107373)) (node (lf 121510733373595) (lf 2818842644) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245789) (lf 1107962482066096140) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270365) (lf 6420169582758764707864) (lf 1126010965704917034) (lf 270365)) (node (lf 1459212463857270853) (lf 9371846805035894243374) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 761889) (lf 945846087204503585) (lf 761889) (lf 761889)) (node (lf 3391773) (lf 9002956940865608237068) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 9597689991) (lf 3522857) (lf 9002704740385986658318) (lf 9597689991)) (node (lf 30239724216359) (lf 7895918115857467949080) (lf 1126015363751493700) (lf 30239724216359)) (node (lf 14027399367) (lf 9298239972726016966702) (lf 14027399367) (lf 14027399367)) (node (lf 9445732885817342951584) (lf 909818394999078950) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112710479126669) (lf 3408241) (lf 1098969576328445972) (lf 112710479126669)) (node (lf 855780697969049742) (lf 7895918118056491204636) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965261) (lf 9150548944137946316878) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735727) (lf 1157559258209747018) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1243039680132481045) (lf 878297595452440606) (lf 8781388854094412939290) (lf 1243039680132481045)) (node (lf 135802505322647) (lf 9372080982320913285148) (lf 135802505322647) (lf 135802505322647)) (node (lf 118211661586583) (lf 76970377617420) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310323383) (lf 9076545756577952743432) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 33537051025429) (lf 7822176171160722800656) (lf 9224471005331995918372) (lf 33537051025429)) (node (lf 12819325087) (lf 8043618178033072422952) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 141297310842902) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099197104318) (lf 9076491715581447454732) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1188972293469110281) (lf 3178821) (lf 8781397854696597929998) (lf 1188972293469110281)) (node (lf 89462576903014139050622984) (lf 7895981166252251250712) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1053962173398212802) (lf 9150512902146787754038) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911047) (lf 111061479538730) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154370575) (lf 3473785) (lf 945866977925742612) (lf 3154370575)) (node (lf 11879702701) (lf 8043555121041219354652) (lf 11879702701) (lf 11879702701)) (node (lf 50033618231379) (lf 9298239994716249522262) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974481) (lf 1157560360539963508) (lf 1974481) (lf 1974481))) (node (node (lf 118208171548823) (lf 981897981551394894) (lf 945840589646626842) (lf 118208171548823)) (node (lf 12416622745) (lf 9297933719155262193694) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 725164211931660302) (lf 5973286937) (lf 5973286937)) (node (lf 16712114393) (lf 7453376393276635529224) (lf 16712114393) (lf 16712114393))) (node (node (lf 990895282853224602) (lf 9371765723749927010320) (lf 1125991174495567910) (lf 990895282853224602)) (node (lf 466977) (lf 9298122875837170237480) (lf 466977) (lf 466977)) (node (lf 14832738461) (lf 88521021145114) (lf 14832738461) (lf 14832738461)) (node (lf 3416479) (lf 9002758782482003574796) (lf 3416479) (lf 3416479)))) (node (node (node (lf 92919001391241) (lf 3490125) (lf 1098956382189158414) (lf 92919001391241)) (node (lf 11879653513) (lf 8855256894083166552088) (lf 11879653513) (lf 11879653513)) (node (lf 44535523139655) (lf 8043699252721969889338) (lf 44535523139655) (lf 44535523139655)) (node (lf 136354878521512) (lf 141300532297796) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 927837191354310790) (lf 3359103) (lf 7748371183765775745046) (lf 927837191354310790)) (node (lf 16308953235) (lf 9371765730346996776988) (lf 16308953235) (lf 16308953235)) (node (lf 51132995625029) (lf 141296371138568) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528305913909) (lf 9224002615577585745928) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84628054252200188107210760) (lf 7379382255796850196496) (lf 9076545771971115532324) (lf 84628054252200188107210760)) (node (lf 16845856923) (lf 7527109338470707314718) (lf 16845856923) (lf 16845856923)) (node (lf 67626341195803) (lf 1157536164438687758) (lf 67626341195803) (lf 67626341195803)) (node (lf 9372081034555501134042) (lf 9002650696090946486284) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 122606218076311) (lf 9298113855443775946768) (lf 135247849619498) (lf 122606218076311)) (node (lf 2105529) (lf 7896026214343152943150) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 1157516374705487908) (lf 14967070879) (lf 14967070879)) (node (lf 3293461) (lf 1125976880844406796) (lf 3293461) (lf 3293461)))) (node (node (node (lf 614415) (lf 3490139) (lf 891797393312530452) (lf 614415)) (node (lf 12684992653) (lf 9298122867041077215256) (lf 12684992653) (lf 12684992653)) (node (lf 113813078204559) (lf 9372026955618059157562) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554573144236) (lf 909835981346619425) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 114908697043081) (lf 878287699444989976) (lf 891795194289618966) (lf 114908697043081)) (node (lf 1098981675520925860) (lf 9371864809538799108124) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134155184308437) (lf 1157559253780561928) (lf 134155184308437) (lf 134155184308437)) (node (lf 69827109511255) (lf 9002704737087451774984) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 87421711769747) (lf 9371648630159615164432) (lf 1125990074983940132) (lf 87421711769747)) (node (lf 12685058205) (lf 9298239963929923944478) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066907) (lf 108862456250388) (lf 122610245066907) (lf 122610245066907)) (node (lf 16980549853) (lf 675616912738271244) (lf 16980549853) (lf 16980549853))) (node (node (lf 1319069) (lf 7526974227183351070744) (lf 1126015363751493674) (lf 1319069)) (node (lf 179225630408775) (lf 8043708253324154880046) (lf 179225630408775) (lf 179225630408775)) (node (lf 663585) (lf 1157555957124677668) (lf 663585) (lf 663585)) (node (lf 3408159) (lf 738668406630416398) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 10134610055) (lf 3457325) (lf 7305649321597894688782) (lf 10134610055)) (node (lf 161631833538599) (lf 9297870665461944008728) (lf 1126034055449444420) (lf 161631833538599)) (node (lf 14564270217) (lf 9371765743541136310324) (lf 14564270217) (lf 14564270217)) (node (lf 1990891) (lf 1157559255793827878) (lf 1990891) (lf 1990891))) (node (node (lf 112711552966797) (lf 3506545) (lf 115454224187412) (lf 112711552966797)) (node (lf 8781505959783715618958) (lf 9297870667660967264284) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965201) (lf 9371927887421373104206) (lf 7583965201) (lf 7583965201)) (node (lf 9372026984762366017710) (lf 1157555960211685458) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47830836387863) (lf 927848736225869854) (lf 747682203357724698) (lf 47830836387863)) (node (lf 3825655833) (lf 7822176178857304195102) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 891801246301208588) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372063017957968232630) (lf 945830694041763848) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 51131384569883) (lf 7822194185559232315408) (lf 909818389160345638) (lf 51131384569883)) (node (lf 17114325175) (lf 8855337967672552390696) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 1157533965952270358) (lf 8389369941) (lf 8389369941)) (node (lf 1056893) (lf 7305649320498383061004) (lf 1056893) (lf 1056893)))) (node (node (node (lf 84122371432583) (lf 3211591) (lf 78069889318926) (lf 84122371432583)) (node (lf 101716168335525) (lf 7379481339386699038744) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249052440094493458500) (lf 9298113876334496874550) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15503777959) (lf 141301337702442) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365063) (lf 3195259) (lf 6051225692985136201750) (lf 87420906365063)) (node (lf 11879686313) (lf 7822203199355556839452) (lf 11879686313) (lf 11879686313)) (node (lf 185823505596499) (lf 9298239996915272777818) (lf 185823505596499) (lf 185823505596499)) (node (lf 16443662547) (lf 5239505895649074839560) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488007) (lf 1080981571400237142) (lf 1125984577425801242) (lf 100615985488007)) (node (lf 16711622809) (lf 7600842271570151194654) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 1157515273717448718) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 9076707886164538376200) (lf 2056315) (lf 2056315))) (node (node (lf 17044242358287) (lf 7527172381168909221904) (lf 9002902911963730853926) (lf 17044242358287)) (node (lf 96718788214909369626001440) (lf 9372080988917983051816) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 891797393312587802) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 891789696731267084) (lf 3547567) (lf 3547567)))) (node (node (node (lf 6198790635083801870468) (lf 3227987) (lf 9002920913168100835342) (lf 6198790635083801870468)) (node (lf 3959791659) (lf 7600896311467144855576) (lf 3959791659) (lf 3959791659)) (node (lf 61028197556239) (lf 9298086856935755857978) (lf 61028197556239) (lf 61028197556239)) (node (lf 1925323) (lf 141300800766020) (lf 1925323) (lf 1925323))) (node (node (lf 26939175854089) (lf 3473791) (lf 747680004334469142) (lf 26939175854089)) (node (lf 133053390684306) (lf 8855274910680699322396) (lf 133053390684306) (lf 133053390684306)) (node (lf 64327135158293) (lf 738678858701897736) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852433461) (lf 639585918440816648) (lf 7852433461) (lf 7852433461))) (node (node (lf 119309428007049) (lf 7895891089861657165840) (lf 909817289648717860) (lf 119309428007049)) (node (lf 4094124061) (lf 9150422816960100646942) (lf 4094124061) (lf 4094124061)) (node (lf 67626072629275) (lf 1157555955648282638) (lf 67626072629275) (lf 67626072629275)) (node (lf 9372076526007534436538) (lf 738667307118788620) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 122606218043535) (lf 9371909838938003128336) (lf 1071965570347876394) (lf 122606218043535)) (node (lf 9445588753034933305504) (lf 7600896323561772761134) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587343) (lf 90164517175329) (lf 17114587343) (lf 17114587343)) (node (lf 3293463) (lf 9076689873965052117004) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1155085) (lf 3408225) (lf 1107970178647539732) (lf 1155085)) (node (lf 34637770743847) (lf 9372026936926361485336) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405532684431) (lf 9298086864632337252424) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 1157555959406379078) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 878297595049787416) (lf 1107967979624628246) (lf 10403111059)) (node (lf 12416639143) (lf 8043735265026314502172) (lf 12416639143) (lf 12416639143)) (node (lf 65426781003799) (lf 725157614727577612) (lf 65426781003799) (lf 65426781003799)) (node (lf 1684415537923154006) (lf 7305649318299359805448) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 120407060603027) (lf 6641539514444890226704) (lf 9002902910864219226148) (lf 120407060603027)) (node (lf 16980091037) (lf 7379481348182792060968) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855819) (lf 115454224113684) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243729007) (lf 8781325796003048243212) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 29140078370853) (lf 8855139800492854706200) (lf 1071965570347876420) (lf 29140078370853)) (node (lf 113812943986823) (lf 7896161322331974303790) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827025) (lf 1107975676205760545) (lf 1827025) (lf 1827025)) (node (lf 3326245) (lf 1107963581577723918) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p33952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x183c1ee83d70a5a14c429a8539189231046178a59098605a4994805300191ece3d387a50f5231443688c528f5f49b432947ad8f561e9c02a867704c61e9449887a904661ecc35f86ed0c4a0b8c101810905c20d04319862f0f5a0f6c1eb83d10792375c70092950f5e38123d6c2010ffa1eb4400862b043a383a3f5c87b10751ece3d287a918a208cc3d3805518a624c436681090c4a0b841a086d10c6618bc70f8eb7252a3aec3d7c21d1006201c3d787b3117e22a43a687050aa213e426946478c8e1892352c7bf0fd501563528bc10f52187c3d3865d265a1bac30c87ab0c1e1824329865109de01fc36787a512620f441e4810905c20d6460f804900aa003260fc16b0f4a1ea462887a718a61e6c309860f07ba0f5c0b4842114b207c419585390e5a22c445987b70f721fbc4658899183e060456b8c318b4a0dac0d34c1f8f4a1eac62787a718a624c43cd8c4b09a616641fe876b18760ec424986ae8d4b1a945e0c7a50f5231443d38c530da2307c0fe87a50f56313c3d38c530f3601fc13a8bc1055e0da4134881d103e1edc3dd889711a21dac2f686ae983f307c32f861f0f4a1ea43d58c4f0f4e314c3cd86130c120f741e881bb15ae16941b5876b11961edc44b932b0dd635b433e8c310406125c5c9932f85661aba60fc61f0f4a1ea462887a718a6307c37686d5265e4caa998c1730e8a374a997c65d0c3e01fc3d287a918a21eac62787a718a61e6c3078609265a07f413a8bc1055e0da4134881f09ee1eec62088d10da6167c3b5532d87ae0f441e482f705ba0b6c08283588d4b1e9c3d586130c120f6c1e882790cee19f432f84528d471a9430c86a2a65734b40378e46a653183c1ee83d702ca00640b453278c120f741e881baa64b06ec56b52958d924a52991c6cb06ae041417053219d12116c75952598d82496298fc7ab0f4e196c33a531d8c6a1a7298dc35703114c6631b9304a62f074c0c55315807622f640087c3917a1f0a989c0030c120f741e8818b2623023c0dd52958f4e1e943ab85831b79202e405929507f14c3e1ed83c9004a007c14b530d8a2e4c12985c10700194c262ac84bca60f1e942ef861695730afc101825895672acc1b0835d15712ace559836915c54c161f0840ca60712a421052e58c021e949725301879218040f3417d82fa003297fc1f7036d4b762fc92dd09cd4bf61bb81f702fe06da979c1f70b5a4bca97dc8b30e554be60fb837107260f7a974d2e90b114bde05a80b314114bd635e8624a5e7174c30b4d1b9a32346c1ef52f18c02180c1ef4d6d8b5e114a6b5cd6d1ad60f7a977ca130162290a976c82b077d4bae16f86cd0d8213c2974c4cd099e1b242c652bd8bfe17f41f084208e3f1c7c95e871d0c461b1400684010a414b9e1f083ff00194b96242848b0cc61a7a391c24706351c7e38f861b0e454b8e36382dea5c31efc4444b7d8f7222ca1c7cb93071e2df296fc1f70b6e027c0dc52dd90fe219e4668866910b1ef444285f890af221c42b48d791b2235a96dc42d0b111f6e46087daa5b3233441052d79bc637841ef52d58cba19ea969c3530612343e36582e0943b287c36a8a1c9a1b343c68683dea5a30afc1ba820304f138167028e0707bd4b3e0fc92c10c1e0f7a966c6c30c494b2e31f8624a5930dd415f83de82c307e40b041e383ea078a963c65d0c4938267048e0b07bd4b163198624a58712fc940d2810fb54b060fc8166a57f07d41cb81e2a57b187431e863b005600323dac7b504354aee9408802a50b13f494283f8a57318dc31252b78c6a1892412c8d910494ad63308624a56718b43c48724880b0f8420247878f3a1e1a958c3bf1136227441752af919a225a956c85f1187229c46152ab9ebe0bc47b652a98d8e1892953c89510b3236442c52a5900e1f7644787dca5471eac3d387a519521a0c65152a185060a1c6a4529f8c1218041ee83c9030a162c08181e4a53b18243008109020a162a948d29107ed211643d88448f6b202c25f87b510c94a6e00b80d0a5331ed4405529790160fec94ac7b5108d4a4e3d587a90ca2194c207823307ee086c948c84510f62022947c62d0ca14a3694183faa51718b4312528989f64a1e1fd9285897e4a0e41f928191822172428c8a710a136f63d387a50cba36f43658756a4ab13c462047ff8f6a1ffa6decdbd0c12180492a858924ff0f8c93ec65d24f71b2c3124dbd8cba1e9c30d86090c0249542c487a90c1e36f427786ea9b9b09e433b4dbd9b7a391c03c8dcc9b7b189c6de47d3917a1f4a93cc6870d0630d293bc87b10c521864478860a4eb10b433a4dbd8f561e9c33a844d1b7a01b468d5273850e087a938ceaf08b63a1292ac57f24a949be0878d84a4db1eac3d486130c1e18c4935c4210cb149a63188482a4cf18a474b52658f561e9c33a5263808603ea930c0791b95497e075801701a5497637e8c1aa4b71bec6535255a4aa36e403d8e38a4b31ea43d382f10dd9495e011800ca4ab01e403e8dc6906f22f441b52538f521e9428a871aa4a30424170524f8466086a926c1012497007c0065249801e1884923c01700194916460883e9037229c40d47b1843e1ec440252438f521e9c5e88bf90daa2fea920c51709a548fe4608802a47b116c1fd523b9b4a0a0c6cb52398506087a91bc63d0e3948d674f82831c3548ce24d82b30d59) (ReplayFast.packedGroup 6 0x36443d587a51b2e33ac69a8d9f183248ec23f86a29b3f36446cb8ceb1a6a1e943d583db07920a6423f863719b533ae3d587a507b60f240558281052e3062201c40307920f6c14c827b1b22367c3d587a50c5a4a4c22a8cdb8cb61a72201cd910f4a1eac60c923b0c5a02fe32d869e80931e943d5804901c6007c01080c10186306435180bf2476364205fc7a50f5601249ad8a7f01c602fc5bc80c3194a17340608c19071a008c010801f01561ea4662832b0a7207c403f87a7198e1e6c30483dd07a24d8408e86f500aa1cac45788b10f821edc3fa87ef039e05ac0db8b130b4a05bc0d48c7702160b2c61340e38f521eac30983dd07b603ec02180410cb101263d287ab0f520f6c1e489e301c6100c01680170032007400d8049190e127466d8c19251e0a7a66dc7a50f5618041e483dd03d22de43d48cc526b629fc195853903e201fc3cd82a9016203a469a87cb26c21ee437a92fa88071e943d589e326b629fc2019369190e00c466d8ceb19eb1eac3d4928e99d7335467587ab0f4a184c300848b19ea118c6524cdb8f561ea400f802119b64d843178650a6d31e943d5935b14fe278c20193658c1e184c210535d87b60f24973c223052d100e00380010f561e943d4860107ba0f24013802303d22de431884030ca232e4973811f194a02cc69a40e38f4a1eac4f1800700024d6c53f81f100fe2ef401782b126ca4abc9b487b90f9603a4071849501563294973935ca6d30ac401787a50f521eac662832b0a7207c43cd87e5102222cc0ab811b26d208e439582150dea4d829b4c00700021eac3d2860107ba0f249738023194a33540f480b316f14d963d287ab13c62ef4158935b14fe00bc3d48cc5065614e40f8807f0f36005c00c801d00364da407487cb0f721f94459936502ad4da63d287ab0f52184c3008495194a122c9b3c62d0ca54d969b086f50e554d8e3f288b50f954d863d587a50c1e18041eb83c90a4e0c6c9afccb902420152436c7bd10d9100e3d587a50c260f741ed8403003a100465280fb190e278c01880b319a94d763d287ab0c260f6c1ee80fb13c6183c24e8421190d4d6e994935302024d543d587a5128a00329acc2851c394d5e46c8822a6ab183c1ee83d7001e05a29a9c3dd07ae183c0b2535191724d3e44387e8a69b0aac3574e159c2a38cc1418e7ea69738b473382831c1d4d26010800c83530dac0d447fd8daa1ff29a3c7ab0f4e19da625c7ab0f52312a43ed34110f91f363f288b511011eee3dd87cc90f31efc43c53458f821fd40e75343912a4d0646c87f4a67f18b434f533d82b22bdc0d448a39182228a99dc7a90f4a18ec38e533981fa278a99bc7a90f4e1e9466486fb19794cd62fc872d16fa2202999cc1d0d0a32a2996c3db07ae0f441e4801b004a4b3a935d26f0f561ea4307861324d54abe3d587a90cb149be3d587a90c26183c1ed83d704b210843198650a4db1b549374e8f8daa0d94173872d104223344584c918f561ea4319824b0ca5323e026804f0cb120763df87d086d31ea43d3860f0c121bb437986bf09dd09a6157836904d21abc957881c991b0efc41687b911661cb2645c79b18b322c43964c258c260f741ed805b01f929c63d587a90c66090c32949cb94e2272c3d387ab0cfa1ea464582030cea18643294a71939629c43d387a50f5232446498c2518b21b54645931f0422090c7568e470f4a0f6c1e482991c3e0a0c5f84c8b8f4e1eac747867c98b31eac3d487a70dda187c33a4af78fde23343f149cb8f521e9464887a71926272c36a926d1849272e3d387ab0cfa01fc3d28c8f0f36184c30083db079219d498f865d0cbe316457b8095139607cc15a849f0d5e227c3de87cf01ca02ac14e848917e202d46454c598f4a1e9c649879b0c1218041e883c903de16941b5876b11a61ef43f981a702d60d642c68c5902e63232992c7bb113549b63d387ab0cfa09d41eb83d124ab1b3c17b4a718f4e1eac33e87a90f4a3244649879b0c1e0f741eb83d124aa026c57b800f02d249b45388c250a720cac3d986cf00260bda936c7a90f4a324419287a719261b543cd860f07ba0f5c92a809b15ee05a43d9853914e149563d487a519221e9c649879b0c1e18241ee83d707a23a3c0088209184a05a40dd86d5064a29c457b85390f653a3e1ed83d104f135b63d587a90ca601743284c518f561ea46fe82550cb1312e32887ab0f4e312630c8676909322744244c418c360b7261dc013001930be020800c983f1eac3d482030cb12f063df88169727183c1ee83d702ca4ca456bc101001929663d587a90f4e1bac30d8650936f145c0a549318c5608ea45fc72d0d9e13da261c2b5093e03a202ac7a50f52314430786090986015429884ef188120ee2af8e8e90030ad424f86ae8ffb0d943b5405589861eac3d380550cea19dc3d2860907ba0f443fe880115ae027c0dd48018f4a1ea462887ab189e1e9c629879b0c1e0f741eb85a506d61dac3d988cb076a0ca419587b71726296444b81690d5e017424d8c2e8ffb1e943d48c510f4e314c30786090d9e1b4c92a47b386d61694396876b11621eb646688ca89871eac3d380550cea19dc3d287a918a2313c629879b0c120f741e887ad17260ca415987b309861cb445888b30f6e1ee446588990d5e17b424f876b136e0dac04c932489871e943d48c511262)) (q (ReplayFast.packedGroup 6 0x18bc395871d11620b2c3db8c2710421b5408582e68e2b037408d81ef0f4a1ea43d58cc50f36183c30483dd07ae00b4073816509ee1f2c53f86cf0f720cac4598728887b04140c74403825e05ac06e811b00921eac3d287a70c1e18241ee83db07ae0f440b2840314fe0434657865f09ee49646e6440381ba046c02487ab0f4a183c1ee83d702ca340c2018a7e825f037408d80490f561e9c3d2860107ba0f240f28b79025e33040b885c31a1622fc53f811d00aa100c0858c27087a374c33282cb0eb510f63d387a50f56331c3a282cb18ed100e3d287a90f56331419585390f4e331c1b585a503de01243cd861307ba0f6c0d287ef0f6e1f8c43f81590bf200b40709338825f037408d87a50f56183c1ee83d70f7a10f43d287ab0792180406e811b07ba07945bc87a70c1e182408f811d19720154097882b195e13042c585230cca1c543ac412f8f4a1eac21e8403025e32bc415c10d1acd10f63d287ab0792180406e811b07ba07945bc83d1038605bc63b882b195e22fc53f810d087a1cfc1ac48bf81ba046c9a9482b8f4a1eac1e4860101ba046c1ee81e516f205bc63b84030c1e0f5c09787bd82ca29fa097c7a50f560f2430080dd02360f740f28b79128a183c08f811d19720154260812f0a4510f63d387a50f56331c1b585a503de01243d48cc50f36184c1ee83db0da614c43b388cb119e234c3db87b90f7a1f8c43f88690fe617e427381a9087a272c2168ca5092a12444f18c8701fa309402c802d177a29fc19481588fef130427747c18f561e9c33e440387a20f243328358825f18bc38a862481bb1e9c3d287ab198e0dac2d287a9198a1e6c1eb83d101ba1edc465812f0ffa1dac92a8c26825f1e943d580dd0f6e04e40978cae864332bc152c60f0c1213da09cc7a50f56232c3d38cc706d616943d48cc50f361b4c3b5412f8c1e182492c84f681bb1e943d581ef0f5233143cd860f0c121f8c45880dd14fe14e41958155021a22fc65740df8f360f5c1e882a481bb183c1ee83d702ca01243d287a90f56184c1ee83db01ba278c07e805700b2196206ec7a50f521eac66280df19720374194812f177903763d287ab01ba309c06f8cb90f4a1eac3cd88b10f523314296860f07ba0f5c1e8816902720044152c2f70d9e1cb209cc7a50f5625145c9412f87ba0f5c307816926521e943d487ab198a14b443f87a7198e16940f789450f3601740288c87093a17e42e48b79025e003206fc7a50f5620ac3d38cc706d607bc3d48cc50f3604dc099813b02722de402a832107120efc3d287ab0f52183c1ee83d702d2037c15289e300ae1962152c7ab0f4a25141588bbd039b014400640df8f561e9402c805d13c60ac45de40dd90561fdc3f187a70f4a1eac663836b03de01243d48cc50f36184c1ee83db064a073453f82a50bce14b429a8cb9190e4d4c09b813b16f201541c483bf03a202ac07c89e301be1eac3d2860f07ae0eac15880dd177a074402e8b79026e4b0206fc7a50f561ea466282a50a6a321c2968cb90bce1f8c0e68a7f064a20ac3fb87a7198e0dac0f780490f36341c09b813b16f201541c483bf03a20ac406f8bbd00ba3342152c7a50f561ea466283250f4e331c36a8c8a839b0c940f7853902160552024c7a70f4a1eac66387a9198a01fc9ad8a7f03e214e41958ceb184e100c97d8403054a1e943d589b716f201249ad8a7f03e2251430483dd07a206dc0b5817d26be003463b88c902fe0e0c3e08cc10fea170c0e6535f8f4e1e943d58cc70f5233146758c270daa0d941528049128a1e6c0be800d18ee05fc66085990e8a1d9a201c7ab0f4a4d6c53f89b716f2047c65c811b054a100c02489450c1e180499e88af0a454cf63d487a50c7a0c44363871c99d7100c1eb83d114e20bdc3d487a70d821bac15280490f4a1eac4a28c318c1e18245e5c4ef115f04240064813913a204a411c1f126791f9607f800c8f5f22d43f242a58f4a1ea43d58cc526b629fc0098bcb0d9e0cac29c879b0f5e1cb445987b9105a22bc3e0882306d226dc5bc8403042a0a9402a811d07120bf25e5c7a70f4a1eac66387a9198a183c30483d707a233aa4dbc0490f4a1eac4a28bcb001a004c9ad8a7f0f4e331c3d48cc50c1e18241eb83d1136e33aa5e5c60107ba0f24080810503c926de1b486c124b21b3c02487a50f521eac662935b14fe0cac29c87a70f36183c304860107ba0f24001800f0f5e1cb4375926f116222cc27787b70f721fbc41682a505c22f2c4db81e497971e943d5935b14fe07c403f87a7198e05ac0bc8c3116250a9620187a50f521eac662935b14fe0cac0f887a7198e1e6c165822118ee30641b08381077e0aa415289e301222f2a3d7c00f0f561ea43d752fb9626169408581a915ee0552957c09b013a19f291dc60907ba0f440bb81b6880701243d587a5128a48ec56b840298b31edc62c44038f4a1eac9ad8a7f080601244a2923b001a1e9c66387a9198a18241ee83d1255e309c36a92fb1b0a042c08281b716254bee9ad84030f4a1eac53f8049128a48ec00692af0f521e9c37687ab0f4a183c30083d707921aec35f831b0a464d7a957c7ab0f4a18041ee83c9059a041402a81e5023a2de2936c3d707a20bda91dc7ab0f52184c30783db07ae004c0078259255e10846cfc6310ca533ae27b82f7195e49b461344038806) (ReplayFast.packedGroup 6 0x1a8c9ae8bbe8fc7068c02484930f4a1e9c1b489e7056a07cc3cd83dd0c020f24016801903d22dec05986ad01ce1c7e44f85bd910e1f3a1b4c3dd0c260f6c93141a3800e00043d387a500921ea4307860107b60f2433f8685183a0a7c9968225004a006c0148a8118a61c7c58740c18f4e1e943d48cc900921e6c367836926522a040f8832b0a721cb445988b50f9622640d1807f0182038c4f382b5093e1ab4074867f006200bc6448bbf098632a49ae87e28987184c30083ff091503060d1807f0f4e1e943d48cc90d9e0da49948a8106561e6c29c872d116622d444c87cb03e20124055838113ce03040618c1d19520aac24986850d590e0615a849f01c9068e3d387a50f523324367836926522a04195879b0a721cb445988b50f9607c402483dd0c1e18241e881bb162e0e044f382b5093e130c0d180ab0046039407380890062324c9818c88834701243d287a706d20e044f382b50f361ea466486cf26522a0419585390e5a22cc45a8899093e1ab433f86130c020f6c1e481a30b7a009c012848b053e4cca3f1c685183916f62de80db1a66054c69a45bd9a06054c68341a38f4a1e9c1b4838113ce130c024849f07a218241ee81bb162e1ea466486cf26522a04195879b0a721cb445c88870fd222cc45a888103e218041e48cd519a2335c0ab81a3023617e40f481cb16f5130e02482b50f361e9c3d287a919921b3c1b4932915020cac29c872d116622d444c849f0d5a19fc3e581f107ba184c30083db079200b400e801b0032005c07381e909160a7c5bd8ca9017a30721c0c3dd0c260f6c07e801701f10da636787a70f4a1ea466487ab0f360f7430786090c020f5c1e883c906d200b464887e30836130c0dd8b1703de0e04540832b0a721cb445988b9116a221c44c87e902ae046c2de8c250ca618bc293831b14fd16f602487a70f4a1e6c40089e687031e9c3d2860907ba0da42de87a9128e183c1eb838089870da42de87a70f4a1ea44a383dd0c1e18241eb84c315020e060b28d6d0c360e0437544c380fe0da401686cf0f4e1e943d48cc900921e6c0f8832b0a721cb445988b50f962d8c26189e696c71e9c3d287a9199214e41958369005a07c4367879b0e5a22e444387e902ae046c3f1841b0f560f743078601079203ac02d81e90ca62dec317811f14b3149c65e482d97262a023f1c7a714b21e942de8947186116f61b486cf0f4e1e943d48cc900921eac3cd87e31912196429a8051009a2a044f3832b0b791f8e3d387a50d9e1ea466480490f36014c0278a8113ce0cac29c85bd8e5a22cc45a889910010da636787a70f4a1ea4664879b07ba184c307860907b60f5c0b48a8116c60da408d882b08421f043f785bd0006004c12c86c1061e1bac0a5851709dd16f63d287a71502251c1ee860f0c120f443f281b7162e0434658838189de040c006436996c6184c307842116ea2d8c3d387a50f52332436783dd07ae183c0b48a8106561e6c29c872d116622d4416888103e201241ed87c10fde004c1b482590d824cf437585bd16f21f8c62982cb044231ec60e82ab07020efc1af835d162e026c5e64b7980921e9c3d2879b07fa13046548cc3092616fc2fc859b0b2e2c5c04e8c9296eb1e943d3860f128e1ea430486c117961baa5b1c7a70f520f5c3d586590ca2186c31986ed1572312a587c5270fc52bde194832b177e01745404ae5820a0032562c2590fdd29fe3f18c52936f1aec4a2c62f0c49232e1ff8650835316940d487f30ed51f0646587c10c261824229865f268d1f8e3d387a5266e1f8c65e48cb87a20f6c92c8278917f1354375482b83e20cac29c815526a21cb20d2c5a506d61dac0d287f391a6221c3f948218d761892206c3e10c6210323f7c7ab0f52367a3f1c1211b551efe31892c68a6314c45878ae502ea2a82298c53116c605c463947bd87c218c431247b98c5634323dbc04f01f91d6e1f081030d7e4902394c7a70f4a1824300858d0b12197436487588e2b1efc3fd45e9a5621aba298c17302de2dd209cc7a502722b12201c7ab0f4a18dc34e41398f4e1e9460e8c1326622f9a06ec34717cd01263d587a50c120f741e8804901ba06ec589412f8cba1d6a06ec0490f4a1eac30983dd07b60f5c1e883c901ba046c09c80fd259e278c53f812f1396022466881531a0504be3098049025e0c86304845282731e9c3d287ab198e1ea4662879b117e29fc29c832b02721b3c3d941398f4a1eac0168321025e037408d87a70f4a1eac663836b0b4a1ea4662879b0c1e182430083dd07ae0f243698531027205ac0f28b7902e233042c685890e7e12d43b388cf0f7221a4272810d0f7904e63d287a90f5633143d38cc701ba046c1b585a50c1e0f741eb85e8825f037408d87a70f4a1eac663836b0b4a1ea4662860f07ba0f5c097816b027200b42018caf0bd31ef429881ef065604340ac8af7034904e63d587a50272100c65741398f4a1ea43d58cc507b60f241e883d701ba046c9678a7f065614e43d38cc70f361b4c62c813888071e943d5812f080633042c085bd8c1e18242774403825e037408d87a70f4a1eac663836b032625143d48cc50f36183c30083dd07b60f5c1e883c90aa2100c2f385e90b7e170c2de8ca516f232e40f480ab018e033423b89e31832148429382a9020e1b1437a818f09a21c549678a7f0656))) (q (q (ReplayFast.packedGroup 6 0xf44060802d002e03ac00689e706d207cc15a849f01ce2c5c3e481b702fa48ec0bf88d902d631ec5bd8cc30fea0e0c2e181ce81831e9c3d280c10c1e182427b8cb10652036c4a383dd0c260f5c0b48a8103462c5c1b4810d001a35d466b8023084235e42088c88834703041e887a50f4e183c30484f719621ea466484030dae30a41ee81a30652036c03f89470c2606dc082800d004610846448c1f05ca2f344f380970e55100e3d287a707ba0f5c30781691502030430484f719620ca406d894707a233dc6c2810d02a62c5c6d381b707ff007c3f24329801e004c0d1422381821e9c3d283db07a20ca41ff801104f2088c5e68dfd1a5a099472343ff81b60ca400b87a70f4a251c0069327162e0da606087a70f4a251c307860909ee32c41b4810d10590da63d387a50182183c30484f7196236146ba84db02123602194c7a50f4e0ca4649861307b60f7407e89e703e6036c05580490f561e6c1e883c90cfa200413c8675263e227c538865f110e0a643e78c1d07024d2c21d8e391c320a0c74843298c260f6c1ee80fd01b61e9c3d5860907a20f24229865f0652008c23b80d308060a645388dcc865301243d287a70c260f6c1ee80fd13ce127c15a81f301b602ac3d487ab0f36183c1e4842124d63224328880114e218b444f8299110e30743e7934b1c2a104407342a5901608720b3c63b0549038e13c84530cf9036e06d816701c6106c0d1c0c10f4e1e941ee860f0c120f5c1e882f702d2088c27b8c29150236140878cb081c7059c3d587a901c5036e0b387a70f4a1ea43d583dd0c260f6c06d89e701f6106c071c6310ca1036e0b380db0836036c00880d901c6095403140db81c603043d387a5128e183c30480db0026068c6c284f71aea32c426d88af1b010a96362925283471e9c3d283dd07ae183c0b48a8101c6030430482a503450b963d287a707ba0f5c3078169150203043d48cc9009200c429a8cf707fe335a06dc7a50f4e0f741eb860f02d22a04060860907a206ec06d81a389c22c5a0b3c7a70f4a0f74309860f07b60f5c0b380fb13ce0ca40b48a8101b6068c1b4930314e24c7c17243698f4a1e9c30983db07ba059c07d89e70f561ea4538836881b7340c66b80db1a650ca63d387a506522c5c30983db07ba059c07d84c313cd14d629c849f056a07cc01880e9082a13c63e888351099130e3d287a707ba0f5c3078169150203043098609084213dc6448cb10062043466b432981c61e9c3d289470652003404e809b0e562f32194c7a70f4a0ca4644861307b60f740b380fb13ce038c00180c10f4e1e944a383dd0c1e182430083d707a205a40db8a810fca041c0bf803109e214846618cf1196212dc65e432982ce4d92152c7a70f4a251c1ee860907a22b940db41a381821e9c3d283dd0c120f5c1e881bb05ee2c5c0858c2882cf1e9c3d287a91992068c57b81a3098614d43d287a702ce279c0168329114220d440b889b113a22dc3d48cc90f360a945df805d04aa2a0429c82230e590ca6024879b0d5d0a9611987ab0f5208e410a936705c9059e0d184c3005a03043d387a50f5233241ee861307b603e402d805900fe2efc540832903e214e40b382a519621cac5e68095162e04342f6815906c61fa4614888724da20540fe823a8e571e9c3d582630cf90a9606082a482cf1e9c3d287a9199214e403f80c10c1e182404c8097179a2c5c1b381670bdb04342d088228a6b00b406087a70f4a1ea4664804907ba184c307860907b617c42f6849f092e279c64980f900b6016404c809700fe2efc5408bcd162e0ca41b3882309c304340b344c380921e9c3d282b3056a2efc02d89e687ff03043d387a50c1e1824271816683471e943d381a315021ea43d586590496015c4f38369a51e0b96309860107b60f241b441a38346046c3d387a50f5233246448535005a1eac3cd81f10656055c3f4888711721cb432c8255044703043d387a50f523324307860907ae0f4417b84f718521b5c65841cb8b02147a0d1c7a50f4e4d4c5408c89005a1eac3d4865904aa068c3d387a50182183c30483d707a20bdc61481cb1b0a043c0b341a38f4a1e9c9a98a810c020f241ee81e916f6322401680c118a236340d18d3e83971e9c3d2860107920f740f48b7b05ca359469981a3839607b43d387a50f52332429a8049093603043cd860f0c121804195811f197a149c37a872b116622e445a888711021fa42fc815909c2059e27b8cb081c71e9c3d2860107920f740b3801903d22dec0f6801b003a00b402487a90346322424d87ab0f36184c1ed80e30cb2279c02282b51502088c356867f06d3122c14f836884471e9c3d287a919920cac29a804909361e6c30786011136227c44e8887116e1f9c425872b02ae104c37a850114b1059e3d387a5034632241ee86130c1e18041ed83d7079203ec4f382230052009c0b381e915022dec0188cd5016233d414f8c1c84471e943d3861307b60f7407d89e703461eac3d486010792196467a848b06d2088c14f43698f4e1e946548049183a1a1453f41a38f56184c0d183ff098618b497287ab0f520f6c1e492e70ca5068e3d287a706d2279c65481a30fc64c3c53fc7a70f4a32a43d58c1d0d4602d46af47e38f4e1e9465487e303460da44f387ab07ba183c30083d70792059c0f48a8116f602cc66a8d5f005e) (ReplayFast.packedGroup 6 0x147c2938109003e20b417c81410e0a035c45584550d5920b630d83d107920b84416835881bb18cc06e478180923034382868511561ab642283fa84ff1d3495684be81bb18c406e41cb8c76041430e861908ee008c56b843681bb18bc1ed83c90c5a0a6406e810500d218741ee86130c1e18041eb81cb063609fc0e9801f08760034356851f1726051a356c581262509fe30e86190f4a184c30786011ac6357c6a18d610916354c141877f086e16046ad851f09f630320e5c3db079218b414c80dd020a01a430d87ab0f4e1e94307860105c21ab40e5882d0a4e09fc3c0827d1d0a36ac4018ea709fa30346038c0b0d021d0494348038c3a186c2c084d28f03180430785270c3a186c3d487a70f4a30a470a8b6305061dfc6c880c117c614041fd8c99197620fc21688c109a6217491a86d11c3e22fc25d427f8c02183c293816b0f561e9c3cd8ccb1cfe38747578da504fa140417d827f00aa311462387810e82310c2c081871d3e2d4425f81cf10ba1fe44608887107e200c44f83f924660872416c1051059072e30e86190c26183c3008d5f1a863584245828304fa072c21b46ad820a183c3008d630d5a3af413e8527105b074c00f882d08752dee07f81d3029d1ede07f81d3032106de30e861907ba184c304860107b60f2423b8023086e10cc06980d70b16079494f8517001a101c04987b681bb18cc31783db079218b414c8bd707a20d6403487a5189618c460e81b716f638746d980dd1c452dee22a86190f561e9c3d28c51184e0be462c8be70efe49d45bd4c59961e1ec63bf868d0f62222a628c0791b9d06de1e883c906b2187430d87a507ba183c30486011852314470e8db30efe0d1c5f1842d18e6157470d810909a60b842938141036e14c2628c28324c103763bf80dc989701e46e94c278c36183c30082e104fa04040848520983b187430d86190f561ea41ee861307b60f5c1e4843708664a74170831b003e034c0068093191e03f25f1c61924c92f5e1e883c906b218b43d283db1ac6357c14e8d390c6618bc1a38d431ac24a843bf8be697274d5459fc04b01f901a65c980691a9218b4319862f0c6239341ed83c905320f5c1e88e091c8238e4309860f0c0238cc241845b1862365c293831b05f61404619482d8c3a00341ee860f07ae0514025816880d32e4c0348d570c6618bc3168e911c320a0c1ed83c905323a6c31886130c1e18041eb83c9090630c4293831b04f901a631780688df72f8c3a18c168d5b3acc1418e2480d318cc03444578efe1a3213ec7a90f4a1ab2034cb930c5a01a43d487a50c26183c30083db07ae0f2414c8c270c62120c6188527063609f422b86ad905a1ab437c86f717ad1ab63d287a9105a015437d8c0c88af0f5c1e48c310636180430785270f4e1e949388dab17aa2ff45fd8bf50e82048c0828c1d17ee061c59f427d87ae0f241ed829918620c6c300860f0a4e1e946148e15020a307413e828316c61dfc6c88501193109f60b587ab0f4e1e6c6658e1d1b4a09f413f82fb0a0201546228c4718661e043a0845718861ab40c38895268a2d42618c01f03a6035a614ceaf0506388a613c7a90f4a184c3008eb31c4a3af4141863109063a249908bf917fa1be437b8af7a52e087a56bc0d7030e3072034c3db0792358c0348d5f1ac20a743bf8ad70f4a2bdc5fe4c1f99661d0c65a4c1d8c3a186c1ee860907ae0f441e482e10636007c0e9800d01a24c440c44be989f20fea5e5c7470e8a03025c9c6090c020f6c1e883c906b216345c98bcd1ca238e46dc855f0c5a39045f4863f0c760a645e58e4c97d3390471c87a70f4a184c3008e330906116c5edcbc9193e1d0c64e4bcd8c1218042c683d107920d64316807d1d3a3a441ed83c90c6618bc14c8e9b17971dfc5a14b938c1218042c683d107920d645c98e511c7236e42af862d1c822d8c5e68bcb18b52f36309860124d12f2e5b187a525461d0c64f4b9387a20f241ac862d00fa1824300858d1d3a371c748834705062d8c70c8b9317931e9c3d28c5b18c21d0462f4b438f4a0304609874517cd269634089a501662d0a5bdc7a71d662c3c5bd4b938c26180431c863f090501a6309860100d212225bdcbe10e822f925bcc2f9043d2dd65e1874317912d8e343868500912c3e6e583471d652bde22d86311aa52b5e95086331a8529fe6dc8e390f4a18243008e510b1a157c3bf8c9e80d31864309860100d218dc2424a5997d232043418c7c80d31eac3d283db07921a8c34e8639052d019e034800100cd278e0f7810d064e05624a3c37b0fc522ce3d1932e837718443028377037521f616080f890f317543cc484d8bb6147a416cbdb24ba30223fac30b05c20e5c0a247ed89660b2407d47c9801e06d21d8c1cf0fea23643e487ed01ca0ec40d34823895216a430b48178f461ab23fdc4b101f11fa637485b10ef51f9e3d383390dca1cf23f1c1f703751f461ef82e904f11f3e0a7814900320cdc0b447cd8d8e0424269472b86d61da22f6c5e3074a1e643cb85358d86138631792c6834704ec19881a2898714f42ec84a30c2d10ee00f80ce880717e443e81d086d321e43fd42a9855226a415589e285530ad41548c1886531e7c2cf86dd0ed50b961958539044717e43e68154834715040b240db80322b5a060c2230652036c05587a70f4a251c02483dd0c12)) (q (ReplayFast.packedGroup 6 0xb7a62fc34f18bd1dc635e86610ebe1d743c6877107bd318625680fa98bf0d541ef4c5d8b720dfc3f14c5b847a08b262cc6610c7249ea628c39d03d1312e27d84ff21a5311e149822c8edf1af43b7875c93c7091411649a58d96040418782e0928f0bc446c48c1804e0f8446048d98d960d5c08282de919b49dc25d48c180261f9245ac77d0dfd2276365810105c10ec60f783b08fa30dd43e848898d0e2692172c1f105c906a60f781a8910f1e7c74747b38f3e1eca431c67f10c517b63d285ec834b07bc0d242698f3e09a2441d2f725dd21ee29989e28feb04043fa472b8f3e1caa3fec7a10ff921de3d1934c906b0cd4964472d8f421cb20d3c1ef034d1e0e3ce87828f0b1e743c247658f3e1d92074c1f301d103960f980e48d571e8c35546af8f461aba0acc1f102b105560f8815482af07c40ab47678f3e1d9a3b5c79f0ed51d8e3cf87628ed31e7c3b44827906a209a425c88710ed20a6443884a8ff3221c3fc47e190521f823efc87b0fbd1f5e43d87d68f8f21ec3e34855913a215240fc89d103d21a645a886890e723344394853919a214a438c8d910e11f1646087c48bf322242fc4881910617e243fc8810bf120c643f85f8877f20c41df482f905e0efa0e7c1ed039d039e0f980e683a307b40e8487d893622ca3e4c1f70f91026e04d894690f31e9443c47e98f4e1fa23fdc1fb10f91f360fd87fa86cb0f943e6432986ca0ca21c0c1f3070120063d18800988b009c9864ab9866a2ae261bcb63254503f60fd80fc81f707ec07d40f983f603e20dac1f7036906ce0fb81b2837307dc0dc443387c610ca0f4c1f503d107960fa81e4899f0f9426744cd87ca1332613c7a32465102e1f0840a880f0f84203440987c21022268c3e509a1134e1f284d2886f0f8c21b416983f205a20b1c1f902c505960fc816488630f8c218443587c610d23ccc7a50f311cf63d4873c83cf07d40f347978f4a1e5a3cac7a50f291e4e3d287928f231e943c8477b8f4e1dea3f6c1fb0fd9068e0fc81a2981b16b497e4c0786f64b7a408c8b5102120ce1df85f925c220ca5fcc3bf106a20ca5fac1d301a12f7e31b847f17b7008c9824bd581d60292246c0eb019d121e27d8559250d0a8624685ff090d0a6e14d83c5054109f653880690f561ea43298c9124dd02e605c8b6304f9226e1108652836f127c2fc8883113a226c40040b981721ea43d281b681bb009406e486390c6116c6ab4bd188c64a1a5e6c025029d2f2613d8c3096d32f245e58b68961f01243d587a7161d2da63d387a517b52c3e62e8743194529fe034929293a3157425e482b85f213e457b46f78a020fea25cc55d097d0f765b480b113a102e63d487a50172496c02a40b98dee1bf461b40698c6618c425c80690156187430d86190f4e1e9430986010c5a122c05c8c2907ba160c3ab43dd80d202ac1ed83c9052e3114431862f07ba1be674d807d1c990f76300861300d202ac24587a917f212e430d87a70f360f5c1e486f517aa1be4606831b179a2fd408d82cb02761bb4603924317a2290c260882b021e2fca05cc0690c5a311430086130156122c25c810907b60f2414b861b0f4e1e941e88a7f184e0d6431782e105f202e45fe8bfb17be2f343a18ebc817301a405c8e8908c63aca05ccc4707a20f241ac83dd01564c0405c8b0f068e118c6e14c479c66118c72040b9988a0f6c1e480ab052e02e459c4bcd8f4e1e945fe8bfb17be30343a18e2515ee3a2253fc4b90c324a54034862d10c6311430086130156122c5e6862f1c8229fc7264c3387ba184c1ed80fb001e03e2614c581086d2f5637c8bd48da71b4c60246f98f521e945fe86f917f1309e25c861b0c321e9c3d2857f0ead22a6421888f911e22a2462c88f118912e631884b8981b1ea43d28bfd0dee2fe225cc633097130264d480b3168d06de0db8c98897318bc25c4c078c02184c03480ab0916187430c87a70f4a10dc4318bfd17f62fdc92187411d75218e6148c271cfd12e625c806900ea393225cc60f0c02147c03480ab07b60f2414b862d188a12e403a8c32897309f417c86010c2601a4055848b0c3a186c30c87ab0f521e9c3d28bf5180e30346058c090d02387473f8e9f043e11744048e9110f610dc43185510972135436986eb1d5931166228281050e3902622d3591c15310e1ee860f07ae00040088169028d30ce71f84fb1c6530a622f84631cf5309e22e8e90907f051c41f80ce9077309c41d8dc8984f15742ac8dc6983f1824300858d020e161a60ec77f0a612f9e3d587a7009232fc3a18c6c94b31eac3d28a5897c74a4410f48bf8f4e1e9445f8bcb18d61d04634480390060fea453c6ad1081222e453888a97af156c9444b7b96f637a25a8cb511bad2e4e3bf874c96f718ac72b4b518c56383a59fc62b1c012b5e6fb862b1ccd22fe3d387a5183e319a41fd35507ba184c1ed8b3e905b007c5bd480390821e063bf86ad914e222c34641cb994e2fe43418ca0836f30cc37c8c9681bb0c3c0a740698f4a186c30c87a700d21d641ab8dbc80d30f6c1e480690c5a03746a486ad0c7e0a640e581b68d5b18bc3198e411ca239343bf8e330f4a0f6c1eb83d107920a6470486ad105a0be418d810117c6200c71f84fb0f01200e30e861b07a20f242698803085a0d6460e482d80aa0bec6cb810110591ab6307860109f2) (q (ReplayFast.packedGroup 6 0x369c38e82dd0172148c01386d306861fba05cc1390e7e0f241e880df06b2041416e87a900d21e9438e88631b4e0f8405f87ab0f4e184c30480b900461b4c006845301c6082433e46d387c20f6c1eb800d0026003c56240b98c121cfc30085870f4a184c2448b7b0172304c74d85591d4d037e09c80690f521e9436980df0e3a0b849288105020220ea06fc6d30e7e04e443183e100d21eac3d386090c022b5c41f8029045a0c3c06f85871076041416f800d031e4abc1a1483b8c121cfc30085870c1e148c45f87a5107631cc1a38dcf1b9213fc6c440df907e0c3c0348863005208b4369813907c202fc3d587a70c2618041e4810919520d0c06f872903ca2d0c5b18b690912033c006852d8122024c33e40df80d2218c014822d06861eac3d38d33255e18041e4818f0312037c0f443438f561e9c309860908a64b4433e40df8c121cfc300858d02d601a44318029045a012409c87a90f4e1e941eb83d1015634cc10380e300fe4d5417b86eb09824c145f980c702f60d0c06f89df075f200438f83808687030402487a90f4a31e458a89e50686304206fc0c100921e9429680df075e0cac5018967182316940d38801264a1fc206fc3d707a20bdc36780c100921e943d980df12ee22dc992880097e7062404780ce907f2b5c369873f10c602fc03486130c1218041eb83c90636009c0808bf305062d0c2c68587188a145c24481d3107e34ca5f9c10110c6009c36980bf0e7e04e403486130c1218047078bf3188a145c24484d30b1a18ac0e98d331886375a5f9ce190e7e1e9430486010b0e386c5a1855916f631cc3db83471b652b5e369873f10c6182430081670622161c5a1828300fa3862369ce2d0da6391c92c862b1bb91b4e3138e2c86431a0c5f941cb982a1eac3d487a5039504e660881390f561e9c30f86770cea184c304832108a609d4465432180d2218c60e8029045a1b4c09c83210f561e9c30f86750c26183c3048601089a2b5c6a782851c5930763698139017e4d2a608c6c11821306e716807d1cbd304609c8e6c919718a46f146d3919604e43d487a51836030430786090d821b3473684ed0da5232e36581391cea0c8436388ca97e71d0c60848cb82721dfc73841398d9a218c09c802900461b0419087ab00d21ea4307860909da30745bd88cb17e530763608c05980a3a9426e8d84980b136c2718d8097e71eac3d28c0518021a045f94ad780d211dc0698c25081104e64318ad71b9a11dc3d387ab0c3e19d421686c10d961b1c22683210cee0f841ed83d104f204e40828d2900192dee1ed83d707a20f249508b7b1c1104e63d286090c020f441e481b906b2079c09c8c1d050a36e46fb8530983b0f2430081e70f4a358c6b08c1d1a7104e61e483d106b218240dc81390c4e3aec3bf8eb69bef39443bf8e4c9b9b2b5c36686010c1e1b1c4318069260a148c08087a70f56187c33a844d0cee0f841ed83d1001a09e4694c2050fdd2b5e3d387ab0c3e19d4309860908a619dc13a86c11b9a499c6f643218f561e9c30f8675017e0c84748844d1a5201bc7204321817e1e9c3d5861f0cee0c8413a8ad68643108c3d587a70c3e19d430983209ba71eac03487a907fa1942431cdbd10c602fc5a8ce9100fa3902431cdbd10c62d426e6c07d1bba18a47234b7b850a0a0c6a14b518f521eac03486530ca2184c307842104aa038a431c7a90f5601a432986511b7a184c05f860109064d9412a925f16a24a844318b7a96a31eac03487a90ca2194c13e936504aa2d42431c7a90f5601a432983db07ae085453f825924be218a64dc2550841237e99288de986f09045f74c1f986e1eac3418741183e326a6e5c7a717f61e945fe874117ee307e60f800c982b2d8c3d587a90f4a30543408c1a9b8f197497a40e38f561e9c309860907b60f440714dc38cbe11342194bef803608b252cc7ab0f4a29645b18beb0d022fba6dec65f00d21eac3d487a70c26183c1ed83d10ca219dc33a86530842113412a8278817f01a43d587a5017d0ed60f9888110fe1eec3d780e7076a05626d5c5a70b19369e01482309b4b0a6c14e8029057208ba6cfc3a103cd365e02e833b02d136462a1853b0809353e6a68d4f0c2d363608184ce9af31b242c1810709a135d606b80d11adb0aec07e4d678bbe120a6b2c6870e09357e0a28d5b8a8205a26a9c0b501cd34fe2c18107194d34ce1f2930a9a5b079406b4d2586ea0adc1ef4d238c6e1022685cd251a460f7a683c6bd0dd21d72681c4db212d319e36582ed18cd33de2a3816499eb223c4034cf185e20842668c63319a133ae0a285410a3d2df65be872c99af13ec1fc4cd1848608b2665c2f105b9332627c84ba998b103c27c840a998718c42044cc1801e003265fc45b0ded32ee28b8c450816128c65d4cbd801e03e265dc40b194e10642ba4cb98d92134426785030ae932d61cd829c99671d743ac839f10f132c61108658995f0ccc39e446d88da105c2044ca982120b7a424c415109222022bac56b0aea185a653c6c909a5329607680a0994309241164c9f8c660924182822e993b06ac0c44c99a48a48f264bc77d0e09324e319828b1923091c1164c8f831607dc0d686169917137c25d4c8985760a62643c2fb043d0cf632a8651067a320629f873c98f709041054c7787f231ae94184ba98d3074c21d4c67869a) (ReplayFast.packedGroup 6 0x32407c4c1d8bbe306e1cf8794982b10249828b518ba22d42609c5b70fc530462d987e284a300441288210981f001c00f8ca709a2302629d852694e300a45384bf7802209045fb4c05804218e4149823097ef083c1ba821097e7090c319820f17df00041174be780524c125f2c559097d2f860088c7a97ab177c3cb4bd3867605125e5c63f1b4d2dee0a9803c96d315fc6534b6384962fba5a8c53d0df52d0e2d48452967f0dc40c092fe961f0cbc5874b15873a05042ee81e88d4f17842f186a6961f0afc1b783de95c7090c56bc6330cad2ad60fd81f900362ad2562cd11064a341255ac01115690c960fa81f906492ad6120805e829b18ec0a64a8b89fa4a1a53fc6cd099d16d633b867906f216d43bd4a718c7e102252cc5ff0c0e4944991858893e304b41fd89e58fc2211a3f2c0190fc9277e29d89d98bb2185a4e5c6350f121c6a4d7c6cb05bd26a61cb85d7030e07924cec6cb05b925de1bd92fe91bf199421a48cb8a76130429148bf8cc218b497a48898206146436284ce910f04d40b242af855e205a431c5db073e1c643ca48578a9a0cfc0b4408d90ae0224046899c90af2ad4045896c907f0b2407e483b8a9a059241ac00f0fc50536013851d260905260a480070299208e30e86528ffb15fc21a47f18d864ada3f7c6b10c5a1f441d1869c8fa318b435886a08f8316a42d784d08f5702a405182c101f51ea635886788f4f0924183822e8093012469247a5809232ea3b8c0490ee11e6e0248c8e8e53012465c4575809215d237fc04918bd1bee02488228987012426146f980921f4236ac04925e51b4e02488348d07012497c46178092185a1efc04907bd0fd627d83f48c27154422a843687930f245b9460f82e22b8a304c8df102d180654b811d13f514b6545811f13e1125e08385830315110e5428b3502e62caa200c0eb00c10f763dd87f087b7003c69943d785f20a921e8c50105f60a921e4cc7102de2c321a1c51709a50c9618781448643003c5ea42a9805208ba13ec77f04fd072e00d800c82cf160421a40e3812603f205cc02908150156008805480d31dfc37f40558482083a024c04904f601a43d587a90c26183c1ed83c90ca6194402a827d08420a6412a80e308aa02e43158dd714fe37a205cc27d1cae29fc7074055817229c402a81670c56377403e8dec82cf015460d413988aa2bda071c0690f561e9466d40c18cb6189205cc04900d21eac3d283db07920a6414b865b08fe1a7202acdbd0cbe01241ed83c9018202e407188cb00a9038e313805481bf11dc6e140c180d21eac3d284750d39015602483db0792030402a8dc3265501563608054818336f423a8477053902e6538829880ab197c1f180548093012432f80b8817f042426940498092197405cc13910c60f8402ac0690c4901260248e7500aa18ac703405b827a079202ac04910c60f8409c80690c4a197473a862724b23aea024c0bf16a21cfc43180bf0f561e9c30986090c020f24024877f0172041402a8023004e00a424480c103d22dec02d86811112305c6b0874102ce161c607405b8e7e1e9c30486010df22fec0b387410b0e2fda02ac0b900921cfc43183e1017e184c30080550912037c5b18b7b183e4cf402d40df90c6012430980bf0c0202e402a848901be0414060877f0e7e1eac3d3860901c61a0460b8741181e161c0c3816711123582071c8630c2602fc30080b900aa122408280490efe1cfc09c83e11b961be41a1933b06221b4a06fc77f0e7e182430080df01c61a045b486f902ce161a071c7ab0f4e1bea06fcb630d062c3a05cc0490e7e1eac3d383d107920d6439480b917961d0463a868317c902e63d38be70d060c845f040558272218c1f080690f521e94082800d00aa034c02d8dd30e35016e024877f1ce2016c0098b3e80b70d0c43140558c260f6c05c40498e7e04e443180bf0c260f6c1e883c901be0d640248055004634cc02d80b98172038c00880fc81731eac3d3852c80b71cfc1e483d101be0d6443180bf0272012402a8023020a033c06981871ba6134a02ac1670e7e0f241e88359020a01a43098601091231140f4805b0596369c02a80c10172350c6b082fb1a6903061f0861307b603ec6198091803a003202dc601079207a4034861307b60f5c16e831b005208b420480910172016c07d40b98f4a02e46048bfc81731e945b183dc8123352403e8d5680931cfc1e483d101be0d6409c8863017e01a43d487a50c26183c30083db07ae02e416580490046009c00e8029091207a496080fb06362dec38d8bfd168e29344d48401016629640188cd4809318243008587020a0304024886307c21eac3d487a70f4a183c0e580ab001a0d0c03f84ef0de60244049809d0552110c35788010be227644d789e512ee044419288868887227c44b85bd0f5a0e044ec8329135d024603f80c100921eac3d387a50cfa272c04885a3092e0aa4357889f0b7a215c1c08443180a27621a1c7ab0f4e184c304845301c634a433e41cb820a030443180bf00d21e94309860f0c12180424481cb260a0d0c291831116f61b4c6098bd317fa114c3e086d51396109474b43438396030402487a50f360c3c09d814116f629345a38c1317a62ff40f885390b9a16643fe849304131eb441840b98e7e18041e483d101be0d64082813910c601a43d487a50c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x362410f484f8d9a001c00086110c060f540fd81f70c2a0f1c0fc8483109e38dc6768e791b46073c050866b1d320c6c2938d890a02270e16e8a5513662ae40178b8c93571cbc376484f8c0618542418455000210e40fd81f700fa10ac08f8d951c62213c05092450dee392c335c66b00121fde31a86c50c49073e03e806f1a41047e68a80711c6d04762088ce4810b184430186150c16353c26e8d58807b07ec0fa81f703f20004001803d002602144b689571306047408689c1023e1fdc0c589c502e228946dd411f83f607d44c181f912ae051c4e1811f1b1618ac6cd416d8b9e0e440e7411d807a004c088cd73079e0f541ec83c70221021601e801307aa0f3c1ec83c7010a35cc088c62b1ad5021600180010c22180c0fd81f503ee185430581f9010a27d450780ad02da294c08e89ab1a9e36ec08880d11b3638a403e8e5b0b0211dc7318e550a4213f45344a5383f207d40428a0f03ee27d401e816d0026000c3158db1031629ac53384dd14a637c2535c1f503ee062c308860b09de294e2c08deb14a301f46ed43dd834e0f740724a258c5636c24d8c62b1b15232e3158cde822307e40fb89f503ea051c0a287f714ce04441658a508163184430181fb03ea1854305827b0162232a4d5c1f903ea283c0fb89f50312296c0b78dba823b07e40fa8a0f03ee27d40c58a6b02e236ea042c0010006047401e800f19ce054c0428d9a9197033c6a7411d8002000c01e8013001e18ac08e40af83f607d413d80af019e334a3dcc72f0cad086636082dc823b0f540fd81f503ee0f640fc8cdf02a600bc6c58145023a2a3c55382590442033c10c8aba823b07e40fa8cdf02a6362c0a2802f07aa07ec1ec810b023a2e1c5a582590442033c5e78219816234f208ec1f903ea05141ea81f707b20c94165825903122e5458d816f1b6100f608e8d19000600041ea83cf07b20f1c680862b1a1a00446678ac902a63414192803c823b07dc0fc89f5007a04740fc8a5303f6255c0fa8a0f043228fc1138b9b042a000c0008603064a2b141888d2f1356232c3dc49ab83f229a420585011a3d1ee60fd81f9007a0474529895703ea283c10c8a3f0442019c68c8a671a02138c0888d1b0029047601e80030002184430181fb03ea07e417c81451a0a04741198067045e333c31e863f1a5e149c68f85011b4e00bc534411d8002000c0fc81f505f20514682811d007a090c68c83d5079e0f641e387b8823b07d40fc8b1b023a289201ec03d1a01086600081fb03ea086201ec1fb03f200f40338ccf1a22346430883d50c160f1c00a8c23136226ac6ee831b0c5e195c3978acc9bbb26ac5cd803d03f607e403380151a32000c00081f5028e1fdc53384e30222346e69582f114a11fde308860b0fed2e6e0fc81f5141e000c0fb818b14d605c468449ab807a07ec0fc8067199e344400a8c230006000430881f50c16043408581531a0a051c27c89ab005e2e6c15284ef0a2e347a4d5c61103f6182c4e089ab05e213da4d8c1fb03f22e24529802f1361308e68c8003000218440fa860b03f20be40a28d0505f6054c69786c705ba0bc4566c4f71a56138c533403d9a22001400180010c060f540fa83cf078e07e4680803d05f2051468282fb1a5e1b1c16e82e1040e0bdc31789b70e5e1c74328868f117b1d4c3cb403d846600040fd81f503f22b344ab8a0f007a086613d80b1019e33fa01ecd1907aa0f3c1ec83c7007a333c00887b8807b00f445e8218959b08cc68c8003000218441ea81f5079e182c1ec83c703f20434085862b1a1a00441038ccf1846054c2778d05028e13e428b82a51a3d2b260168003000218441ea81fb03ea07dc30583d903f225b44fa802f154e346c13d8acd05f2088412c8d11040e08646808ac91012054c08788451a0a2bac0a384ef09f2145c1fc8d1e959b07e40fb89f503ea2a3c0018001028a2b3408e8d049a3707dc0fa8a8f03f625b400080cf157602c467f4085864a000c000861107aa07d40fb83cf0c160f641e381f91a36383467380131bc209646b98235154e2c6c512816d02a604346dd8d9b1736062c3fb8146810707ec0fb8083010a25b26ebc6cb069a1d626e9c331045d307e2538c1e9b9f0cd4196822e9b9b004c13a82129b970d2c1ef4dc983a61edc07f8dbd831236e62d687e29b67106c00e84088dc3194c32a854906721b84363873c9b4f262408e895e9b13385c17d8da29b0b0cb41084d8185720af44114d63856a127c40b4d618c461bac3778379066a0f7a6abc32b0a72055c294d36301cd149629485fd0a4921fe058838d03a112161f083e3094612122cec4990b3a21fa49bc5e303d1247e48f893702e224326a4c019029d350e08486cd1a860b8469cd2bf072e079c2898d389a871b34084839d162a079c69cc5d709a534d630f86191a5308c411782dd05c20e5415c833505de0f7a692c5430a76102a3d5c43508d211cc3d585ad0b1509c6139826d07bd09ae135827107bd33561cf85db0e321e623f4c3790fd132ee23b84328d434c1435086a30cc2218a65cc7ad101d311e0108639188d323e319865498f7198c23d843298f313f425d403b846600ea63ac4a718e7174c2454c5f8c6608ba621c013089a09d40524c338482004400d863319a2084402a8c25845e0e6c196804897df18cc121833906662fbc1084c1f8576) (ReplayFast.packedGroup 6 0x6742de934f070206fc0aa41c3856a070a0e0c2b50a720cac1b581c1038707240e381c3077e16f49a78b7083830dac2d2849f056a14e419588330bf207140e0881d070206541724c2b926a07d45ad81f707220e242988c2b0c22180c1e3870d171a32ba676c6cf0e590d96363810905c21c641b24b5f83ea07dc0ba81730e8a2a7a570c1f503ee2d7c0b88ae08c1f07d40fb860e99d307d40fb81f913e605c45064b71870206540aa4b0b961605bc5b84b7382de16945b94ce783ea07dc0fc8a1902de27f23a1c1f503ee1d1c3a183c896c307d40fb87410c1f183c5b04ce5801618923b7c5a90edd33862d692fe99bb336484684dd22e525de2d6897699b3136c26f908499a704141a582de999f18749234a8f83de07cc0f6896900b22a3a611c4fd024d2f3e19b854702d12e6e0bd8b958b5a06e25c6c795117e1e625c3c1410bba07925a5c09f18252c3e16080fc95cf4c645a88d229577102c251930495731b0c32e875e94a710d42508436944f197435e876d0eb9277e3bd837305da32a24d9c003262d268e2f1879493230bc436086f091970f8c0838c290b021ed630f84d2892f041416f832d05c110be1c98213161e084216ac4a10d921f043648ca713be134214fc4dd0979073e3318436823b0d4c18692508223003c92340b18ab2020e25e92ad0e9500f63058603039e12d401e85890b0e020c08f40ad820a4c6a041c1fb03ea07dc04180a100064c6a041c275092d00f601e87b5085a073c2a880ad010602c403f81110aa2073c3da842d007a02b4058811d08aa000c00081f503f24a1c27c84fd028e26c208ec06f1c51020e056803d07e21ed4216861103f607dc30a89b30146003c21080831592104446540b188aa0f540fd81f7079e0f641e3928709f213f405880a31a1a18ac68c40b187e218440fa861503f2000400181471a0a366c007842119b2104404140ad807a1ed42168455039e154405689b308f602c4088928703f607d41ec83c703f213e427e84fb1a0a34bc21d814906320a62088c3e300da01bc08883ff1b6d044601e87b508aa073c2a8928709fa26fa058c0ad07e2184430a80110842020c058806f023a38a2058cd190822333a056c1fb03ee004c051403d807a02b44d940af848608ba056caa7157100f63da842d03f607dc0518013007a2a9c529408589fe09f201ec1fb03ee184430587b5085a028c00986030c2a00f455d8d4e807b1ed401e8075010a11d4718408580ea01cc3da842d03ee07ec0518003085e0f8c30181f50c2a122c31f8085179636dc0c482d50c4902161ec83c7053900f63da842d085e0f541e783d9078e00f465d80851a8201d470440858f6a10b42178cbb08ea073c4d983d9078e0a7c25a861107aa07ec0fb860b01460004009800f04b213bc513811103f607e40428d3d1bc2337c14384dd1702291401789a2810b07ec0568085132e268c11a828719a5021625a81fb010a13741438ce7046a2642056c4b503ea02bc04284dd050e02b46738235163102be0fa80af046a2c7c5c0862b016102be0fa8cd3015e02b45a04a279cca18ac6fa403d8f6a10b40e78ab91c2612d430883d503f607dc30a860b07b207e403f80a31caa004c00782591bce35dc2778ce9084208d426e803d132e00c45134a5394a6395255cce3100de347a3dac65f0f6929a60fd81f507b20f1c06a80d100420a62041c083007926fe682806f1b291ed65738dc3039e07ec0fa855113662a9c4df80d501a209ec01087b4936726cc03580751a2926ce67f806f1a8d1ed600f8a6916960f1c1ea831b096a1844301851f0f6a12fc42e9245247e26cc7108d2f1b522ae410f49b383f607e41fc89b319b200cc01a895e936707ec6438d1119c22ae401989b294d30f1c1ea831b096a1844301851f03f607dc68f8e831b3a384c27f82fb14d11ed625a86110c06147c5c38e831b3a384c27f87b4970f0f1c1ea831b03f62d2c25f885d248a1f6c91f821b1a22363c6708ab907f226cc018812a969713ec27e8da895cf0f8c566c62f25512b2630886030c2a182c6a780751c512b16313862b1bf52aee3158d3c957307ec0fa81f703f218040408da6937f07ec0fa929a810707ec0fb8083137e02045734aa783f607d4535c02308ee0342534c9b301022b42529c62b1bcd073e0e78a6914a629ac03c806f154e0f541e783d9078e342c2c08d08954f18440fd81f70c2a113432f80a31976003c210803d154e36ec2c08e62954f2a9c2c08e7d082233ba553cdc108223372535c1cf1c7a16046db806d1a2a07ec714862b1886376a534c1cf00e601d46db85811c79294e0e78d591a8e160403c8d36839f073c529807d00ee351a529ce3700ea35520e7c1cf103307ec0fb811f0146004c24bc81900fa294a0e7c497039d213e208803c839f213c08fc1cf023d213e335884f1d1a34cc0098a539cb6270e3158dea909f01f471e8d3300262066714862b1bb5125e24b866b8cd638dc03c8dc48cd701ec03e8db6892f001c0fa81f7031219ac24b8e8d00fa38f2335c341003e008c00b8021000e000430181fb03ea07dc30583d9078e15442c386cd109e035413d8299103201f408f80a10cd633941e383d907aa0f3c7048e311b2a184430181fb03f2392c18d85270a020bec4e14819800207ec0fb8e371c2e073c050826304c219ac40c8e99247e)) (q (ReplayFast.packedGroup 6 0x170454d85310d621e5a085c1f503f207dc4f48a9d065614e4367872d03ee07ec0fa8969116222dc3d6932503362a7c33688011535022e07081c10d9e17e40fd81f719d22b8429c832b011625ac085810f15b21cb445888b70f5a4c944008adf0cda183c0cdc5990ec5043e0fa81f7151a170c0fd896b19d20cac29c87a103d612642cb9334821707d40fb808b151a170c0fd896b0bf233a40708ae1065614e43d081c10d9e07ac2aa810b15b2126499a410b8bf215540fa81f701162a342e181fb12d633a40708ae10a721e840e086cf03d6042c45888b90f5a221424f8adf0cda19c43078ab30ed5042e2fc8ce901c22b84195853919da0702045c5f919d20384570832b0a721e840fd81f503d605c42cd89810216183c045855f0aae043c5ab866d036e2d72087c499011220c44298440811707d40fd89810382289c36785f903ee1cb445b932510022d74336866f014e2d5c221808b1a61042e2fc8ce901c22b84195853903821b3c3d940e18382289c2fc81f503ee066c0ce8ce9021e05c448c83d50a6203845b0810b16b204346c3410b83ea1b9c5a4810b1b0d03860fa81f70bf2289c0ce810f02e224641ea85310b821e740fd89810b3633a436781eb0dc61b945ac8b490a66043419180e0821f17e40ce8ce9144e1b3c0fd81f503d607dc484896b151a0f542e185310f3a09a437186e515b62b1c2ca85330646043c070cd870abe15746be84e50cbe0e0443788671a021a9441880e102b109a60fa81f7151a0e442e181fb12d633a40fc860f16c216643b188c911a2235c99287830f0a1bd433f880115be192c32486d91549067651386cf0bf207ec0fa81f703f205cc0ba8969120e27a41ea85310e8e17041c2819d153e0d843b288c911a2235c99287830f0a1bd433f88011536192c32486d9150506760fa81f903ee27a437186e5152a2a240878d868337070451385f90c0607ec0fa81f7078e066c673819d0cce1e8c13487950a620e1449d8971056a200417388a1112e1eb448f836106b61c24586493b8f4617e467386cf03f607d40f5816f06be262c15a88011142225c5fc87ad06462d3c37283c916e61daa48fc6cf03d607dc3b28bf9161a0c8c384c6e515950b9e0fa81f70bf2289c48983d50a622a641c18ce70d9e07ac1a287430dc61b9457f8acb0646043c97692d905cd06760cd81c1144e1cbc0ce466783ea07dc584816f16dd06760fa81f70bf2180c1e387950a62339c0fd81f90d62192c3248067033a199c0178035138906760fa81f7155a05bc591419b8382289c2fc81f503ee24d41ea8531033631b43978708833707d45ad81f70bf20704513893507aa14c42e7879d185607ec4dc81f914ca2b740f582b5093e200444f88a10b7a066c5cb864f18aa00c429b80e9033a22120cdc02f064e03a40cd8bf88e1307ec4dc81f914ca1ac43258649172e1b66033802f0ccf33ec67c877f19e50f5630183c70f2e1e54384865b104109a639781c187aa0f3c30583d9078e247c3bd81c10c52199c1e486d10db613b41348e050db20bdc61046d98bf20d1c6ed44ed8bf22ae4637426983820f3c305891f0ef6199c1e486d90db61e7c31485f903f607d40f581f703f213b4298893b15ba29944dc8c2b18420dac5668b970c9e09541348c55006233ea566c2b1005e0c9c4178813047509a60fd89b903ee2b741e4864f0c96080c62a8c6d16ea12740438268927707d40fb85f9123e199c0e083cf0c161dec1e486d909da14c43a18acc89db0f54308873d0c5e180c30583c70f2e1c1c32d862507ca13b449d4acd923e07043138e72879317e40fa81f70791199e0e08627079e182c48f877b0bf2199c5af8e728ccf07043138629079e182c48f877b0bf218441ea860f0da22b8439e8e730c5e17e430183d503ea07dc1e783d9078e2d8429887970e0e196c35886770cea4b5c30a860b0c4a09d41f184528383247c75c83cf0c161dec2fc860303f607d40fb83c70382197c32d8e951c8a1e5c2af83470a622b744dc8c7106d616943b588d1264a200463686690cce2dd405380871a55070648f8eb9079e182c3bd85f90c0607d40fb83c703821e5c75585310e861dfc5b08eb5126a2b320e0ceb9199a0f3c305877b0bf2184430183d503f607d40f581f7078e07e435886770cea2c2c36386cd0f2a1cf475185310aba1d0c6368c6f16b62b7453289b9038231c2585c3d5079e1854305928b07c6002c22982df04ea0bda48fc61107aa247c39e8b0b0d96326c6fd862b1cd52c2e1ea8611123e1cf431486271a0a2c2a64dc65d0c060f1c64d4d058cba180c1e386cb19371d7c3cc86110c2a4a2c31686b107c2194c64d865096170f541e783d9078e4b5a55cc1f503ee2c2a48fcab90f121b0c2fc81f503ee18546828eab0c5e4b1c1f183e11ace3a5448f8e809a0b189c55c87890d8617e40fa81f70c2a18bc9638e6507c60f8472d8d671caa247e22d891e8bf307d40fb818d0bf236da67fc65b0d624cfa677c635104131ae31a80c096e31b1428a84d293cf11ec0e749bd8d8e20ca4ddc2b5102d20ce32d928a8c131dfc38245f980de07d40fb818d1a1219ac1dfc65f0703113421a42e585ca1d143a089bc85cb26ec3a389e68393095410741c78e5e19420e2c72f0ca5070e63583fa837f1eb43b441998c121e120aac1c3093e0ad441983bf0332) (q (ReplayFast.packedGroup 6 0x4040829066982b040460a4c2b820a4322614c105218d308608290ca982b041485f4c0f86e206ca4efc44f13bd3036271909e97d301ec03c91ea97cf00f421b447d88fa11bc30b4bd58b0a0efa5e9c58508692d9e0378f8e9523001c5b3451b97be11fc28d8a909787041483b4b9781d6028a5c3c10520dd2df693b88aa937310dc4dc843496eb0e6c14b4b67997611dc5538b6696c32a9c5b04b738e422dbe1cf8bd48a131064284840a96cf305421b4b61997611dc53886e509312d7e26f84bc959704045654b5d820243e25adc10520f12d3e084810522852d2e5a58107020642fa5a5d11501fe435a5a4c24b188d2c8e8c2810722252c360f781f102252c2e1988160961304048764af58bc20792573c45517d12b6e544928318f11f3602f87cd00c9234e26e8ada9097212c46946a58d4a2352570c4df18f12b7e11c8add9782228256dc4db21452b661cd869e959b161421b4acb820a430a563c0eb0141219642388650c252ae62868556956f10441fb4ab384422ab6532805e954b0a0c2088be2953f0aec1ef4a91800e2a4254ec4fd251a31e2548c0eb24be0344546c3a103c92a2627e83f894ff13ec1fd4a6582c205942a5806294b3028405285b725fd277e228861693b3174c6d549cb80fa01ec80649c5888e185c2348432937710dc21985d10b52162a4dcc473088d268e0508c61015125c60038003083601924b5c67d0fda029249dc1f703f60282491c37706ea248c1e6837706ea03ec05044f78a7613da49bc313264524d660680a8924702a425680a088970e4c1ef4447888e112a48fc41107f1244e1c98395179524261b892fe8e9f1d3c1b9877a917310dc52989d8916300941828bd3045d221e1ca823090cf17ec2fe84f690a7181c30684f6907f1e243ab483b803608ba417d013202a116c80843db80360f6a40fc33102c91fc626787f109a51ff61d081e88fe3169c27b47ef8a06106405c47e583560f7a3e8c27704de0f7a3d9c10906220b723d3c475086e2b9c21947a5861e09a23d0c10905b91dc601384190a16102a3b5c5a70b5e10d23b2c507099d184e1fd8613097d1d0e2bf859105aa10da395c01d0836102a214c429097913d6013840a89e713d430284f28e130be4390444b8896185a372cb51086d1b8e2bf83be8dc311546e14323804a0c8a0dbc7a3036d1b661c98dca8d43186c37046738046303a336c6310f49199e36689de8c9318dc350460f8d9629621a2c0890ee106a61b581a8855718b41a240e5856a03920b7c2ab02dd17e61978d848bd3003c3f245c38cc21fc2200c00f080106963cf81a4838f18bc0e341c58c5e07122d1c6cd017d0d0e0818342823b1b1408e459d8cb61f422cdc331110d166631787a68b2f196c3f7432582020c922c8c6650ff9163e36192b28aaf1b0c4e5446d8c6e11b22aac3e5185114c62d2872a833f00940cf419d82020672085c399021513b61ce8b8689cf0dec5a544998c7e2f9a221c6311b6511061d289a287ab0e9449b40b98c7e02e21e4cab518650e16259883e8707042453f4381867e20ea1b3c54b1b2d0d8e366925086c3009464f435f8d9a32a204dc5b301350d7625380f886b70f8496543458d62194a195c2f504190c8e18783231b9e09a2191c30f020209a417082e786da0bda156c463050e2bda134c10105b9039624f80e50e3e26ea133c5910bf6163a0fcc50107f10706346888b1009067e31e831904610676363831305b9065e36086ee82eb16ac3bd4173802609d4107416f8d0a205a0aac2b90736088414b410b8eaa03862ea8796811716943b540898bf207ec0fa81eb03ee07e40e086cf144e038404584ed0f4205cc044893516b629944dc810b0a7214c42e7815506ce0d8c0cf819706d62f0c6108c710dd219cc6328c5707da167443484e682ab022c0fa808916b607dc2fc81c1144e24d408585310722038427681f914ca0cac29c81fb13721e8436781eb02aa2f0c1568c8c82ab022c04481eb0bf207d45ad81fb137205cc0fc8a6501c213b43d0832b03ee07045138935021614c41c8853902aa31b42e786cf0cde19c41e48c570b4a1dac24c8208811305cc070808b09da070436785f919ce14e419580890f660f22044c5f9011607ac07084ed02e60d7c673832b03f607d40b7898b03ee07045138923021614c41c281750cce1e84336866f16ce110c0538089055a34c44178347103e099a0bac7a1056a127c2f4417381c2022c27687a10382289c36785f903f607d40f581f703f2244c56e897113fa2a6429c832b021614c42e7817306ba0d841ad8ab7161a2b2c33986e915ea2bfc5be859c82e705d40fa81f701162a642fc81c1144e244c08585310b9e2b741c180e109da07e44fe832b0a7207ec4b887a10d9e07ac0ce82ad056a05cc55b8667079219c43b28af50f5a12642d18830833b1e840f58c8c82eb07d40fb85f90382289c0458913021614c456e8a990706038427681f913fa0cac29c87a10d9e07ac1a28743191a05ce0fb81fb12e22b742fc82ad056a2adc33786668217180c1e3819c8117070451385f90c0607d40fb83c7011605cc0ba890702161d1c298819d8f2e1e54087c6bb18d5042e2fc808b02e607d40fc81f702ea27a40708a9d065614e43d081fb12d2070451386cf0c0607ac1e3810b152212642cb872d116e22e499288851002) (ReplayFast.packedGroup 6 0x27c25adc76d0ced27c635e8d409027154414f475180f245722e0c45b17ad135e22a81c286d34a0c1fc4327886e1d4434e416d8d7a365205dc0bb064e308205dc32701762d6c193807d1a0902ee4dd8327001602ec690863319d902ee4dd842310260c9c5e98d1f09fa1cfc17d86271c0220244558c870e0a02ec54e8a8b13e2135c2e08567016e0da40b640bb84f6002c22a80bb0d0e2b3468888bf1c392f4e19389bb1c4a1994682807d16b52f0e3328bd2959b199456648b78cba3892409c7ab064e30845e1453993761994712432793761974193806d137618ac3138e01101201e4409807b115613f400585390d96189431688b7184a137454e8adb08aa1044678919f23da0bec6438d6523d133c60018e04984b002c4dd86cb0c4a189c00190a305e233c4322876d0dd922de001908309ba2a7456d8455082238148af48139c4a26ea29cc00b0c6649ea193c7ab064e137470343278f5626ec31586270016001c0018c250f5618ac3138e2309fe12ec42e87db247e228c03c919d05f6321c10e812b0e060c9c15385390e5a22dc409823b02a6426a711c7ab1376002c03c8e22984b085431992f5184938960058e209c47478c710c62f2599387e381840f0e4e195a62fc24318bd04560f781f1022938768a48dfd202d386e3bf82830d19386632f915e9c2f0c5414782309c2b01f48bc4e138cbe476a707d1db1c1b01c47df4e0b83da07c40924c25a37e45fc7408c249c13156422d8a8a9c03211493b8a8907d631e26fec47b0b3933be3318cee8e971d2c3b08b8693571aec4d54d2f8cbe26da680c63318492e1e35d872f0dd526ee08280030c56189c6978c211a0a2e1c83e89bb00de3d72610c7ab0c56189c6108105000613746fe8a9d15b611542088e091a0201bc03e8105000638046e189bb228938067ca8e011d85340608280031de638046804e09a21a01bc03e8f851b86444a6fed129228244444dd8d0b80de3e32610c1050202000c6858c21182a26ec0378f729a5f1eac6978dfd1c0e38241f592850aba01e48534e098f5637f40018e070c4e18ac54e8adb08aa104403d8079213a01b47024e0780f2426a6fec10100f241a2697c6270c56000c26e8dfd1a5e2a7456d807900f61154208806d1c0a457c78e8e0117d138167028dc31f8a38047634e059b863e6a697ce050cbe01e40808d2f21d5381608086270016381470386250c5e01e48794e078d8e1b048844e05820218ac31384dd1c0a37f400184fb09762174922891f00f243c47008eea9c0b01e48674e0184aa33c26fec6270c561eac001807922ba47844dd8dfb80da3efa6fbc25502e537a62ae855b24451eae25a87aa9b3b1db433a47498efe1d226a3c4ff1bd12a461718cba8f5718c43d549bb84ea37da3d5cd4700161eac3158627137637ec6fe8d9d0cbe189454886c100e641226cec1050236000c8af91eb02660bc46788d9d1e3a084c6e6825304ce47bc0a982731f8205842ae81b3032a27f26fec00b213a37b48514dfb820a002c8958ded1a0126ee03d86270c5604148868d0105e237340388f888f5701f403c86270c56041400587ab1bf6197c31286c1223204cc77b47ab8c4e18ac082800b005a37ec676865f0c4a2a444dd86c10f5537ee0829113228a0bc46e68b669bef0bc41094df599ea182249ac3bf089a09d449a8dcc81f70b1407d4df18bb61e42234c65f08d12dbe35d872f16dd37a617d8d8a9a8f18c46978101001637a4875865f0c4a1b046a34de980f237a26f6c65f1bd71b043124de9820a04040058c290cbe189436086272195378e1788dcc9a5f01ec6974d418eda35026f0c0752045377603c91609bb7113433d4dcb80ea40a26e2c3a50f3137060368f9a9b67189c8aa4d418de21bb43b58d409b6301dc8af4da980fa46226d3c62b22ad368e313916498df1ac46374d9d8016371a6cbc07b22bd32363b68c8d144d36563b686f09b1f01bc7ad4d8b8ab218245be84be99d3054c095497180fa01c47d6413399d21cac12a813312e13626121820e99771aec65d4d878c4e46226c2c627204d1c4632d87109afb189c8f54d7780de3d4a6b9c6271fdd35ae31391f28f57405c3d5806b1f291eae001844d0f551c4631d847f17be1ac4388869c88d311a42398617089215bc21a4b6f8c762dba6acc62724513556313912e9a9f16cc2774d478c4e43c26a0c54509dd34de2ed8796999b0be46664cbb8e5e32ec37685b109dd34c608291249a5f01f40808d0a9a57040483449bb800e26ea372c4090dca4c125b9cb730e35348e0828101219930ae0808c2a9a4304148384d1f820a41fa61bc88f0c112ad655a8c369a3701f403b902c8f0f1aec65d47158f0e074438a88e29a23041483d4d0d8cca4b3265dc72f0ddd1b9655384770dca32ea685c105218130a60808c289a0b04148394d01820a44ba4ddc9bb260933ee397871a99f31b2c95a4ce984aa106c674897099e7001c0018243045e0b341084ced8cca49ea674c3810cad30de5fb8c37048201541178211056e0e6c6e783de99cf11fc2214ccd89f21822654c477088530966688243042230941074c9f85f6087264dcdcf00912dbe390871b16de4c12646c75718e30e643cc4c6f88fe0a4c3248c0498db041489647a78cc61e9a632c283221931861bd81b298af464c083911a98ab040408290c49867)))) (q (q (ReplayFast.packedGroup 6 0x3aa47508345053928860f981ed144226142db800f0d2e25ec47482af0662036c52c890907820f344c0825b12fa055414b801b1afe072a510c00f0d2e10e40524697855e0cc40f981ed06f61a5c47481b3001e4bfc30281650032157a157c1f103e607b44a582af0d2f0dec04a8ead0c0e06e2157c1f303da07c44a580db0bee0eec1db83ad0bd607ac0168a071baa283412d8a0902aa0e6c15d829d052e281433f821505fe0f7c1bb8a0b03fe08dc4088be11b5e237444c83470f0a0abc5108697143537560f681f1140e07cc4a588f901b60e4c1b882d30596282c0d9808f01ea00340e58041052e28141058a091a7707fc69d82811ba93ab604a87fa9ccb025c7324eab8b7219f2753c5fb0369079e07580f503cd3a961ce817b0bae16b40f287c91d453a7e02f832f1d35238e3c18827904e238a65ec6f3099a138c4ae41e7873a078c0f38019027a17fc65e800c9cd30cb41284e578966395a726c1f303da16dc2d689851316360e1f384b71cc135fe0988a649ae3068c19881b50c0a16b40b281310999138e6b88e611afe138c7504d719b0635c426f8e689b07136c26e8d82943b23a4006455f8262003206dc0db1c7628742af8d6e9c171b041788e4c943b28746c981011d3e3924705801901b638ec6b781150fa6216c25d84fb1c5e0f840064ea3827a003274fca1d0626364a74dc37b07be0afc74d4e9d8582083a74dc2c100bd287606d8e3b05f228746b74e4f89fe12ea705c0111c4e2c363158dd8943b382c3ec87d3022a157e26e8e26831b189c721412983e207b450e8a0a824b0ddc3f140db81b60b8c6b786cd021207c40f781ed05f22c343ea87db0abe049426788b909f2068c2b681291c9e364c0a089e8824b35bc17c80db05c62c343ea87db0abe0494689818d0b0201c471a412587ca07c40f681249c9f0f940f881ed06ee1f8c092c5e9024a364a0c6c55f1ade036c1718b0d0faa1f6c16583e503e207b417c85a309f204a46c985e902820634608c3771821157e08483e50abd036e08483e501b6157e6da806d00e6344c0888d4481b70d7c08483e503e207bc0f981ed11b2393c06d855f030e3a5c4f48969007e00322afc1f103de07ac0f981ed0b4622e443181a30a7625244f48741162a17742d880f30c2d036e6b7835f0d9a334c06d8d9303e207b417c81810b4622e427c84d502521f643e9811481b70f942f480db0abe3a5c3f18db90b6622e274cc4eb1c95157e0e981410abe168a74bc1f103de07cc0f689e9009625a206dc3e501b51d060f881ef13fa28043a08a0288970cb42254d298d82187400580091a513a56141821a98b70a2462d4e918eda197451387590baa169c2c4488d88ae1dfc4464e8f8016188c16e82df065e1a0a746c319004a08ba744c6c105bd3a163d2830f0c3608ba741c2e31c893a0614582470455157e0c38d428ab73a042af855b0aba483a2afd2170abe481a740d13f226e156489a4e6d804a05125e7c4f711731b3408484d08ed71dac45c48c585d20c0c3d0488985e208320a4c10911121464189819d1a922f3c0a4488d8e9a231444648b185fe040401288b11cfa39b206ec10101b939fe961812c9a07340c8d791b309be424a681ce7f1a06425273fc4e309ba472273ec301066e051273dc5250a4614f42044e79820a04040f24e75820a0624739c39d05c12bd60678af501a51e8636687a09ce31b1c1704e6d8c3609a2735c6c70d961e4a733c5b325fd39962db81b89cbf009418782289caf0b2407c4e51800e000436082f105ba393621782de9c971afc2684e4787360af41ef4669848619a41064e4582a6045a285c0270a1639060b481449c7f186c30c843509a2134c2d788b98a7622e241fc661107d38f62d3853b0ba2185a71cd2d10ca938de5299307086d38ce19683330dd938c6315919a9c5b474c143919a981b136c6064e2588863bea711c6310dc938760358f9a9c2f027460941b783e606da339c6c90ce519b6013866c956b006c55a41338c6204ca679c63319e51d0e332874283531e7c0d44e078c7a385a284c6310a111ece36287b2939701dc4e5416f892605ba200c01708011dc631887708e5718c43954325804a0c92702c00f01d6005c0314e01858e0cd412c4d9587c6495a4e2c06f1f3d26e64e2857b1371032e06581909acb01ac8244d4180ea407a37dc4190df534ae80f8d2380ea45724e2c9b90ade2712690c62b22b9347e315914e9a230f8492b4d0d87c63432682c76d0ead33c67f3918902e6095479e4ced80e6408262ac41b0cad22de03d88b69867090c0b94c25984a45fa615c4af0a7a1082614c63308861cac20d824b0bb2195c29f852296c3197c5b04c2587c618cc5edc66525e920ee319824b10752f4e12a8011042126ee00280091a0122de03c91da8dcb11dc01186e48f570f8c9a4453988ee2f6a05dc00b0f5626ec05d8bd30a7230cc6148c5509ba22dc69184fb09762174922923d185630863168cf8982b1db496a453997a602ec29c8d230f56315427d8c3309ba12ec42e92450c5630544dd84b507f611545668627020230848654bd78d62194249ac00312692f4e03c80bb17a6040403d90ea97a702ec3d58bd302022f5a610c2f113e12f5e05d8d2b09ba26ec332800b1c4243cc27d81c300da11546e18f7697a7040487446958cea1a543ab49f18cca) (ReplayFast.packedGroup 6 0x36c19086dd140e10e442a837106ee282c48a8a0511d2283c021805c922b01040bfc17f020a0642474c23303fe212a42ac0db025201140f681f106421b74503843903e6252c47c81eb10aa1a0c225817d065e282c0218a0503fe212c507485581b604a402281ed03e20c8436e8a07087207cc4a588f903d6283412d8a0902ca0cb41978a0b140a07fc4258a0f008605fc69981911bde02ec510484b83da07c450281f3129600b420781b900ca286c00b8e568dbb0dec13c443983da07c40f9894b009a28140278a0f000600040f5802d144210e40d7837106ee28340c88a0b04b607fc5048d690372307c50d8a1309661b7450a8e3d142e101c412c3f31bc91b760f981ed03e2252c1f384dd142237bc2c08046887307c40f681f31296013c5078835182610e2190c1f303da07c4022894b01b60f3416082bb058a0b245038a09140a286c12d8a0d0642013c41a8a211826283c21cc5b314220f9c50a4321825207cc0f681f1008a252c47c802d02fa010c50782cb037207fc50541b987760edc43e8add047505961cd8a9e808f12b42294045808a31740238057009600fc02281b908720594108832082cb0cc40f685470b6605943f1813106f62d3234bc0f91cae12b433e4321887206e40238059009600fc0228129034607b434b87e306f60dc448a8b33166e2cc4595817f07062cd419084e3096e1d14256845313e23aa234bc1a3066218142db85ad035e059409884cd064215861608278864307b45998b2d06422cba21cc047008a0cc40f583770376304c0b2830b07be0b04157c2c90cf906e6023805900ae012c022833101b6098c0dc8377024a06ec60985b302ca083c0f581ed14420c2c16583df05760aba0dcc047009600fc094805d008e00fc022833101b61f8c60986050b66059409881b8855f2ca415783e70d2d06c64648825069101761b8810519a6188c0bf8190808f01140d183310252036c0f981ed1312011c02e897d036206bc1bd837106fe0ddc4bd89810872151c0b2813125d510fe11b8cb90ed110e60f681f312fe2634474816b0bde0ecc4c386dd087205fc4c587450652212c3b3417f82fe003221cc1ed03e625fc4c689870dba00440288a2112f207fc6b48df909ba37bc35f86f0865317bc2f58745096e15920d8c39b03d61f8c6098e4707be16e415b867c80bb011c02281a30662036c0f981ed08721f8c302816502620ca44c1805300ba06c221cc37b06e225ec12d8980865307b40f989890fc636e42d98987099a39320d8c33114ca04c4194404783da07cc0d18045066200641c081650c0a151c0dd87e3130e0e0c1bf86f309c501160d183310252036c0f581f303da06ac0d88439087e006c00c8047008a00fc1c086591c8e25f432b825b0c5e26042afc393063510fe094800f087e0414194443f82520cc40d181b1087206ac06d81eb03da03ac02c80f5012e1a0c1ef839b087e246412d8916887f07b406d8b29055e0cc421f86970a8e17a40b2443f87ce01d46a54439801e07cc0f6897b122a2ccc01f8059012e17a4699800d165a2cbc0bf8cf706432cd46c18b30836304a40d1833103e607b404f8095130a23a44c485e902ca152c2a389830706261c1f38d991cc213fc27e8e6f1ca6007431d840a825307cc0f681b1002e04a41908439001e03ac067897b04f60adc1bd8b6a887306c400b812906420cc40f981ed036606d41bd860512f624540b2804b0abd0c8609481f103e607b44a58a07012a3182094c1b104c604a41bb92ff036616dc190412984c606c400b81f103e607b4094800f01d60c844a583290b6e0cc40988cf707024bfc4c3837f0de604242714129825206d2194c1f303da2872094c5b70b66181409483310362005c06d81f303da068c6b88165026206e44748987131200340298e4d130506e613181ed0096015c02c820b144206e419483e7123a0032194c921001906e648d800c825306c406d81f103e607b44a58a0b01e2303c506825b14120e6c60f8129036a16cc2db8a15142207b40f8837f143e0ca446488d110e221540da843903da07c41bf8a1f142617dc2f785eb0b5a10c450c84250e8a35ec2b084dd087d04a60f681f1142607cc4a581eb1cca2e540dc83df142210c450c85b30b720ccc21286f302523a4a594cb5504b62cea510cd1704ca377a34bcb5904b62d021a2d2e305be0c6c30d822c855f2cf412d8b5683630abc1a2804b007e1a5c19880db03da288407a868303622ca41e092ff0c0a05940988b3904b62d3648a800c967324640064b2986621a0c0f583df06fe0ddc12e833103da2454006813119ee0e0459886f306be138a0d8c345144203d4157804b007e1a5c19881ed16d60f041bf837703622454594800d052e04c467b8b311afe36bc27141b1868a2884157803f009603d45b581b106fe0f04198868300b2015c34b80db03da082c5a6825f16712dae19881eb03da4bfc1ef86050736059448b855e969b0cc414b8b4d0a8e0594098800d07ca13ba5a6c1a3017207b46bf8daf09c62dac4908b1f039604c41888dd503fe2d326eacdef189637fa6d7c1a3070535fe37983810262072c31186f0944306cc0da83cd0c0e03e21a2c697055e0cc406d81f303da25ec51081a3036606d44c483c1079a0dc41bf83770b6616b44c0898d12fe261c6b8898b04b61b7425b874512fa)) (q (ReplayFast.packedGroup 6 0x23944a9894f12aa25344b281ff1d4a08dc4b0880f0e8a06fa02ec2af04be05f41b883cb037601041ce80c5068a05040e9805c855f05f41b881650376026c02280db03e207cc11082ae84bf05f41bf8371079a026c0b282150376011406d81f103e6097c0aa82af82fe01341f3425f8082011404b85ef07760edc1d981f103e600b43e680051d4a1a5c4a9894f12aa25844a6896503fe1d1421f417d813605940dd8045012e01041ce80db03e207ac5cd851b02fa2c5412f83df048a0dec41a85b30b72133421c82c9009e323a12fc39d07a60cbc18282d282fb025c02281b30082146c5cd809b02ca2f840dd839d01b607c40f581f303b6074c0be8333065e0c1c6238dc504be03144a9894f12aa258402f894d12ce20d40ff87470b7204bc701425f8a362e6c0f881f3065205fa0bec3df048a0a241a24165812e01041ce825f055e05f428d81b303a605920bec2af04be06ec0228041073a07c40f9837106fe05940a081d300ba2394752800d0f9216cc266843880bb06ec04d8045012e010406d81f1018a031c1f38005002201343e4804f0b6616dc203805d1d4a10c40be405d83e201741728a3c855f026c022809701b607c40f982af079a0dc41bf8b750d2e05fa157c041162a097c0dd809b008a025c1ce80db03e207ac5cd851b07be0dec41a8c130b6616e426682af087307c40f9896112aa257c4ae8965096e138c3a28a271d510dee21c837b05760ae402f425f8376026c02280970082036c0f881f307a60f2c199832f1736097c58a87cd106a181c2d985b901f232f212fc25f0a3705e40d9425f9736097c0628329818e07c419483e788720dee2b3800c865307c40088835009e304c2d985b908621bcc1948a2105ca296c52e83e714c10ca651c8a2d146628ec5178a31146a109436b83e724150b960f88a2104b6290451f83e71489097e0f881f3129e097c4aa42d383d217ec2ff883501f2017a0ddc09b008a025c020839d01b607c40f9801b0032005c0f481e30bfe05e40b283d316ea03e40bfc951129e096c4aa409b808a025c020839d03d60dec094817f01363a6c00c801702ca05e40f1409b83d601041ce8097008a0dec094817f173607c40f983df058225842f783b3013620d40d9895d0b7205ac0bc896502ca25543a28769028223244af8871065105fe1bd83df05860adc00d8e9b106a139c2dc89e30c3219d2094c3d31cd209e2022c09700820e740f58331026a05fc16981790376059400d804506f60f7c12282b706890116020839d066204d40bf82d302f2025c0dd8165042a07ac09485f307760edc0f9802d008a266c47581cb00a2166c1c0898f0a8e26844cf86d70e5a08e45e088ba808b025c62e8097008206ec1ce8331026a05fc169817902ca2f840bd81eb02520b9402241bb8376166a022c39d066204d40f981650036003402880530346166c1c08345017217f42a386f303d2133427180cd13a627044cb89ad008a2732172c3e30c4219dc33d85b70956114a169c041012e0e7409a820b9d4e07920b2d2e3063504a60bf813506620e7401f80570252078c07880c507be1a0c1bb83448253015c01f817f026a0cc41ce817902520f7c0b280f1068a04960f485fb024904a60bc817f026a0cc41ce83cd06ee0d142cd80c50c1a03e204bc041073a07ac04b8331026a04a407580f50fca078a094c041012e05fc09a83310252003c1ce80db03d607cc10581e503d205e40d5811111de0f7c53282bf057223ac12d88ec8417010404b81e7826a17f440f417f826a0e740bb859b0bfa079204bc129001e01041ce81f103d607cc04b80eb11ca017c1978ea5001a258409e817709da07944af85e30bc2497c15c822107be1a0c16b810906360a641bf851b107e0b946d68e8709fa3aa204bc041073a07ac0bf809501ea025c10583df03560dfc0f386210cf5082e06d804102fe03d41698095162a04a4007839d03e20cb4197820b0dba05dc21c800d1a660f8448288fd11f624042b381ff052e37946f78307060a13f462590da8dbb03d4007839d01b607c40f1813d060a2dd421c81e70acf23f412d88fe8873240c00642d3873a05e4341830103c505fe094800f00820e7406d81f103d607cc4728e9f00be253c0aa895104b62554169800c825301041ce83b3075a17ac0f881f30036006400b81e907aa078c2fe85d702d605e440f812907a603d418d896112aa259c37a874711c60d22094c04100320e7400b81e303d217f440f81ab02f205ac2f085d7162a0f5400d80db0bde0eb42f581f103e62dd4978832d065e04a44b0895b12aa259c4a887470d0e096c3c2894f11b6027c4398959084a159a094c01d001e07c404a80970086082c218817d00ba29045218a47149204a451f417d83e228e45198a37146228bc094c42507e639da02ec1f104b6296c5118a4f14c6297c022c1ff1049010606d81f103d607cc0f68129008a252c02e800f0356025407580f5140e05f400d8b751412096c506844b008207b40f88a0b140e28141058d3a82fb07c402281ed00ba04a400788f915c901760f981ed03e201144a588f9025201740fe80110bf205f450382c10d0610e44258a0f008605fa21cc25500b905f602e801103e607b40f88045129623e40948439008205f448a443984c60174190c011041d01760f981ed03e201144a588f90252) (q (ReplayFast.packedGroup 6 0xdf60838581060d0abe08282ae86f71b24963435da62a08721a4c80b043d0c960fd81f7001e028a12fc25f007a02240fa81f7079e0f1c1f183250202062c1ac86cb0cca10dc11d8624868b2e0c5d480bd164d0c960fd81f507b20f1c00f843b01a211ec192829886670f8c331863525510ca6308861507e20ca20f5c1fb03ee24ec0f580a286531084427430783ea07dc0c54305846a086a172c0791c510b5e32e882085a708cc20782a4859b1a3c32842af807a062a132c105031502be01480ae83ff090c319822a815f18fc057411f83ea07dc01e866b03fe047a09cc27b027107fe05681fe84bf07d40fb803d0cd603fc0c5425d9cb601f4714423b8c061854318862d091508e601a895c846f18ec954420b87c6491a0f5c27503d507fe04486110c0607d41e78615078e0d64082879a83d707ac22689c283d71854305842308a609d43158a5083cf1b1c16e41e387320d620e6c6c11995072e6ad8e6c828308fc17481410421065e1788196837f1b3408483971ce506ee4f283f88373307c03341b38a9232ba0d8c5d50b4506662d188b90a76176429341838c7a0c440be417f8a4e1fc20bec22f057208c20bbc79910f2176c2d141658a82151c26741418002000c620822e827b00947424131858a03f2094c6330461049610186f081e314ec2d8861681b70e6c1ca83c307820bdc36082e080bb0de43bd4059803e052a02bc0190289010e1a689ae80830f8c006403f83e607bc06d8041008600fc00b805d026a03c402c88e7039a010c198805d073a04d402b831b024a014c1c0862f0cad049602e8043066204d401f80f10082036c02c801714c9016600b81ef0096016407580c7001a0f841f2890b121a04941f989110bba1504290412580de347202bc1f303de0104021803f00ba015c09a801701e20034028805307022b5a02bc0170c3a239c02b80c5045903c61ce81e71cf1025e1f9841280bb07bc02081ed008600fc4838e97002e0cc4006813119ee2a54098833119ee0b5c166810907021bbc271403f8086010406d85f7077607bc0f981ed005a00fc04b8969151e015c72b8a8315360174549835d183e0b045438a8501e2204444c86ae81e30eec1db823904760a041328cfc80bb07cc0f681ef12d217dc2f983bb076e0174550839f01e205bc6138a870cfe0aec14e40f1873e0cc444f88a110522f04209823907e6085454b813b0e320c6a02ec5f70be60eec1db8681102e227c4508829178224c420a40458bee0eec1d685eb0d02066201fc043008a00fc1ce81350bc207a201fc1ef008207b402181f312d2015c07a80f700b200fc5478045001e036c016805d042a2dd454382810506357404dc6b10c5a195202ec1ef03da2a0c48385f70be617bc1dd83b70bd608e44068815102221c44148899082a104c1f8805d0542122c21185d3001a2a6405d80790ac501760f781ed150619fc61386b11535011602281ef03da0104021805d03462a5a022c4f9008a010c02081ef03da025c5478a9307e6354403a80da812f010c02ec39d026a079c0f4404580860cc4020801d080e4c1424c840f0c762a3c1ce81350635010e02080db03e207bc0f981ed11ee27a44a4839d008a2c544fd805d012e07a41ea81e30bfe175c2f089fd13f2026c07889ed013227dc21884251b42010c73b801d15c9010e0f881ef03e625241f984fd13ea3a2c0218d3281e307c402081ef03da27a4022839d012e078c06d8b1513f601741ea81e90bfe178404d81f3129203d44fc85d713fa280c47b83bb076e0eb42f580f113de0a5c14e8215039619fc0c189f30e8e1e1446e881102aa00b411c89ea81e301740f881ef03e625240f689e911ee096c4f98183001a072c00e804313ea0fcc6a882811c21026e0f781f113f2280c0f989491cae03e43fd89ff058a0aec4f686810d46349c132820f1be5025e06d8041008a07bc0f881ed13d22c544fd805d11ee0064751405d83de07c40f989490bee17cc1dd83b7005a003c026804f1cae27ac4fa89ff00ba27b40dc887d04ca228467e8bc10472195410a82810c5a0a6c4f7405d9cae27fc160835d13f221f41f9889f1052104a022c1ef03e201040f9894903da27a447b80db002e031c4fc8045027a05040e9800d13f6013c4fa840707e601e46df404583de07c4020804513da07cc4a481ed13d203144f7825d01b501160f781f103e601044a480eb008a0f2c0944045808207bc0f881ed13d207cc4a480c713f203144f780f1002e0e7447b81eb07be0df41b7837506be01140828e7909da175c2f189fb13fa280c3a0812f0d0e36b47548dd11d6213f45ef81cf1bd10116006804d06890106020839d012e011409e817704150116022809700820e7406d81f103d60174196837707be0b2c04d82c101e205941bd801902490596020839d00ba0ddc0f5832d07be026c16482c1012e20d46098eaa8137026c0228041012e0ddc5cd81f103e6258406d82cb073a07ac19683df07660eb42f581650572017c00c8017024905964aa817f12a23a6c00c801703d20f540f185e112ce05ac4ad87470d0e1e14413834881370114020809706ee2e6c0f881f312c20cb42f783b3075a004441a82cb05ee06cc2dc89550d9e05ac4b2874503621d9a02ec045008217bc1dd83b7076607c40f9802d013606ec0b2821502fa0dc41bf82af00ba) (ReplayFast.packedGroup 6 0x1ac03b80731a2638d46da87db8b020efa3eac7a7007e38ec1f292468f4f00fc0848e3a831b389c01f8e3b0d7e06321b8c3ab0f6e0dc43f144f582021e9a08ac1010d8e052c42b8720807f389c3ed8d9303e207cc01f8ce31ade137408a87d50fa61f1442d84f5110a38ba27acce303e207cc3188039081e332427a479583e207cc20880390f861e5201fcd6f09ba04543e9885b199222ec7178d6f09ba04543e9885b117a392401f86271c861aec397862f0e4122f627d84ba917735bc08a87d310b635bc26e87ed897613e439547db8c56376405d81f103da35bc08a87d50fb61fb444c8c231c5d226600883e101211fb66b781150faa1f6c3e284dd023612d40f881f303da338c44c80370072049c7178233081e13e427f86311c92102c32b865500461cbc19f87ed09e6257208ac4dd022922660f881f303da13f4208812700721f663e187d8910b104401c42258c3608bc108822d044a083a440c0211c0d21f613d82f903fd0ede22683b68cf312b433c48718cb621c243cc8c504d521ce084803c90e3370c2268275188611ec3f6867890ab20b40a2850d02d1213e6188ae71059212e172826b107f093c1074835863608f417248278c4e449a412c07d00f22d9a0a0c2ff028120662eb88190b16099c06685a9086520662eb8d9e902f074c07f881705ca0eec64e4817851a03b421d481580060004408c63b0a2a203e269880d899e4c1455d85d30b4e349419247258c3e18ec98287250bbe0e6434d88bc90171b1428a87f088970db422547fb8ba6128419247e58a921cf23e8c4e325891f3e3178cfa8f9b0a2411445ef8322062c1b88c12859f129c192422785960b3c6594225844a089c2f742a98c7e0aa23e5c6790cf61de434341e9831607a40c74795907a0fe23b3c5a30b3622e238fc30f17951c5608282df092e0122343c2c7065e0b92111c1f10b42043411145cf90fa00cc56f45378b9e02f4343871482df05bc05e838d0ecd119e249868502de4a9c23341d186a61d7c1cf82e0834f16941b581a6815300040544157871217340e8403180620c7c29b81568173183429f80b909150f061e083cd05391bce2e984888a530e8c3ca43bd8c6e0f8431243b99ac61c7c37943b580122fd201ec03d039905661da83b9077a14a40ac45e38f961eec3d788810772055a045c36b0115100e2e58491110908260f785a5041214c21eec73706490e162e68402808f18343028093008e09741c287cc867f0cfc2a692c083d30e5c0f44135826a178c0f243ab93660ffa1d4c3ab07520f72379c49f0de51f3632f86768f930db41ca82e48f4f18cc012830f0f371b041ef85f30c4917be1cd85ee8f331ac466d433d8c320cf23b5c2fb0a0204aa098c4a702611da627d8bd08ecf4d0c0e8474783a605123a2c5dd0a3d1d0e87090e509f6438a3a0c41706491cb631591668e5314fc5eb471b981a474426f90988e33234c8ea46ff80f2451a37dc62b23b11be63158fbc8de70ad407346dd866e05822a3c39b009110362e9840c893318fc24c8abb0ba60c920f5c147029e151c0f546d9803e074c0a346d38292146412f81870b4507de00f81f687b318c40138c450686145c1ec87710ba61b4c55d856d06491b5e2eb85dd0b4516e6242859c86ff16e41bf92fe8da7133c4ec84d28d470f941bd469788360074031468fa2c219b631591d08cd718ac89346178cca1b9230ac41115b5184694b821a8c170014312460386da0b9201ec03d1c15180601e8e508be700f469445ef807a326a078c03d01e117ae01e8e468b3700f43b54591807a38da2bac03d1c7d159e01e8e3c889700f42254563807a1bea28dc03d1371138e01e89ba899b00f44ef44c3807a3402234c03d08d111f601e847c888f00f43a1443f807a111a21cc03d0f4d10be01e87d084d700f41354425807a1b6220ac03d1ac109c601e8270882700f45a84407807a10ba1efc03d1a690b5601e82d4809300f402443d9807a19b21e7c03d0e510f1e01e8574877700f437f43b3807a130a1d6c03d0f9d0df601e86f8866300f49834329807a1b4a192c03d0c2d0b9601e83de855f321c95d84ba84cb4c8c365835705f2325c3af425f862639c212ec099161d08ee0ed8d7483f704041898d4883ef074c41681f5828e07ae1988168839318f4954411f8c761c6a040c60115a100f60fa81f7055e00f4040823b1a11020601e8081075a289201ec11f007a113403c806d1a290206040855103ea07dc17282651b75020608f81c90102398c3058615007a01fc229837d07b102063058615007a07ac03f84530cbe12d412f86110c062b245538e550a422f9c1d984fd03f607dc2168b050102276a0f5c25d03933464226803d839207ac6a6803d10322f0c0398dba83d7072440c803d07662a9c63d8a6911be164472a84550aa22a2c73141c9839200f408f8bc303d608ee0378db683d701b40e4c03d023e07245e18d0900f234520e4c11f007a19941f183ad08660724055823b25ea2b120e4c3ad03d60c943158328811300440e4403d83ea07dc15783bb021200f404443bb879e0f1c1ac83ba87cf18bc39243d980da36ea183c551151502261e783c701120c1c1ac43299a7a337c55383291bcd0f2e32d92b88777022430181f503ee182c2c5810503110ede32f867a8767097c4df825f1b3626c41d6c01303d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x264a022c09f0d7a1db4375865d008a190c31240458ba61af43b6816d0cba1bac19c8b870136089c33a852d0d9e1cfc2eb870b091e12b4022888303da08245d28b21173a2eb45db85cd0edd082610485c50b922c72104c20907ba2ea45dd8ba117060d141f9846684132e2c58f8b8117460ca45d741ed83da07cc4bc40458e16123c352809b0bae1af43b6816d0cba1bac19c8b87044e19d429686cf0e7e1d640248181071e01142e384850d561e7c10486fd15462e241d28b8a841308245d94045974a2ee45ce8bad176e2ed402285cb0edf14bc09a470b81361a943b6865d0cea2e1c16586bd02da1bac19c87370a5a0c942ea8759024a114a355cbbf0dfa2e42352c09b0eda197433a8b8705961af40b686eb067214b44698a27191a0e642ff870a8597197435e82ca8baf1db432e8675013e1af42f6875911a6175c6c689a880930e54024464180fe114a2e9c6bd0eda1bac39b865d0cea111422483250af210da2e7cafb194621ec35285308b2725b45778ae915da2bc4575849f0b8a0f722b8ca6f021a320a2b0c10d13a627344eb89c10b8a240a2a6c973021a275229fc531021a32b229bc95f1292256c4ab864112c906060c08c06856b0ad42b844858a6e2eb45c58b1f0246121229bc2090f06236c47087ad0ff20afc5db8b91164e0d145d4812302ad08265dc8bbf17562ef4558852b0f3e124c104448597662c7c5c082a71745065641781951ea6114603e8f4c88973b6c78a84631e210f762958134874b14bc10442bf8b3e1d8a09ac79f0b3e04d213cc6050c1a114a12cc5a90b1217fc229412586a610ba04fc6bd0eda05b437583390a5a0dd404f82c305ca0d4c092413590621eb43b14125813e1af43b686b1170e002c32e8cb305c1027e35e876d02da1bac19c852d07c6187432e8675013e049413881730caa12a422985a90ede0e64469409f8eda197433a86bd0dd61cdc5c3809f07c61874296816d067204d412c82bf0caa107413c842f08a60b2e2fd85a9191909e635e876d0dd6197433a83e507c205b419c852d0e6e096430e82bf0caa107429f8009001600141ba83c504f2114404c84cd00be04843c787590896153215fc52d0eda197433a86bd0dd61cdc1f2800900160f84002816d0672193c15f92d108a2113c04c84cd0a7e018409082cb0a990ca6091816e84b3197433a861d074a195419482bf25a2096426685370f1e1d621d2c3e1260504d63b6865d0cea0f841ba83a50ac24b4409a88f8874b10bc13784cd0b2e174c0904135805a19fc3b6865d0012001430e83750d9e1cfc13c92d1078a0a8c15b865500be1a7c2ce84a30f16121419880ab019e2bd42c988f5026a046c3b188c911a24d5c99286ab125e24944968355863a085c1c382fc813f0f8c0b6852d06ea1af43b686eb067219741ee86750b9e0d5448583a5013e10bc22983570edd23d64a183b911e9242e1ba83290406027a441c3a300910e96005827102e6304c1cc83a50311027e00583c507320e9413c809f03110d561f1865d0eda1af43ac88d306aa16a4385c42f08a5173e3b6865d0d7a1bac0b683390a5a0dd41ee86750952113c30e8e388ae30c7410b85ce87bb19743b686bd05860eec172875d0eb21e3c2b886b707b9175e32e876d0d7a1d6446985a90bae061c2c4453f8a7e180c469870b1099180e2d485d1064914b660a865d0eda19dc25586bd0dd614b45c386b10e6e32342d483248a5b19743b686770d7a1bac0b683390d7204842ea875906a61ba2090c8d3144e1e3c30140bd9106256c4a580bd12a10206040852d024604844f44907a0d201f483649058b52174c96d454d90ae15341c08d490bae0c92481c491041119062e284910f3e08221f3c6410c490b2e32e876d0d7a0f9c2ea82cb0eb10f9e1658a2682170424189825f0a32042c1f348bb8f660c4431e88ba87cf1b341f349018f12078a2c6c5d10a4e18142c64725804e0f8418986c704be18ec39286248dd30bac17782e486cb003c68841778b0635e446c835726461ba4683812f073e19841b2817691ff004c0b98935185e310a47ec01701d62bd2110c2b90736088414c48fb805218fc11642ad8a020bec15648f981360aac2548549084123de0688a8d01a523be1f286c518d5221e5678afd0dfa2c0a38dd13500fa449a1a7c34f0eb114de004861d0726221a153c38d0a6d00be153802f1aa5171e2e285c717550e3e1c7838b070e2e1211cc71b0472270238dc033005e299a38cc71b0e3247ca071c04f01c523b61bb8e1691d7041401e48e982060094366830f11cf22ec16e47298a7a1ca2472c5ff0c1a1482471c5db11a5237e3b68dda91bb00042e985d701ad0b1e3978619038e195c163825891a71af432e8d0491971e8445dc7fd06c522162b9865f0ecd1e66316879890731c8438e83991a6d1ff60be82311b9e1f223eac1eb0705028e051897701491f1613a844f18291e9e3158efa8f2b18ac78c42af89fe0aba066c5e1019a1ff20c6ce270faa338c0c684f90f2906360f887d519c607cc713841100721f0c41e8ab708aa06344428db50f4e07c43ea8ce303e6389c20880390f8a20e401f8e3b1196133c71a84d5084f109c1f7488583e21f5467181f31c4e104401c87c3107a01b403d8d131c6a370c22a8ab68aab197c2aa47d59c4e22146a287d500222c32442c03f1c76) (ReplayFast.packedGroup 6 0x234499288b30b9e3252017c44b005e22cc04b821701d100be44f88970b7a1eb4073802f01ca02cc5a241218a9a22cc44b87ad01ca0b2c05a410d8bee17d42f881210a6e158401a810d12dd048624e849f092a31f207cc08b02da1af43b686eb0a5a197433a8737013e2e1c09a8833044e03e4469410d8bee04342c9849b0922173a01ac239006a04342c940f9a6460ce409282d101f217fc2bc845281f30c9422292e881d3055c560409794ae30f40868ad2811705b435e876d0dd60ce42968081024a197433a84e706ea1cdc04f8b87026a011402480990c4a20cc11386430f7a06dc01886cf0e7e048c46986030ba2123c222851f0a4e35e4263811b06a60b941518097026e34e405580e901f2022c464935702ae048452b810d1879048618e8121042e0bf20abcc01021a292a090c3870716306207ccafb16222c4c577897316022b044ff859f0b9614bc0f980330bc600ba045c53f011629f2074c7a302ae22cc0f7889f112e1eb404580b5034a15c40d4810d0b42100c540409781aa03e40f78097021a16840ac80b5032a05bc05e87a303da215c44a889f114200b49ab85bd0302048418e81ef05fa085c5fc89a7034203a20c0cc2d18a614bc201415983de1e7c1b585311192234446a88d7264a22cc0ac8bf9063a313c61a8bd90b9649e43c241598242313c1c88b5282430e1c1c4838b168d025e0d28531119223449a093251166025a07cc0f902422bc44ba8b1115860ad456a41238bb631c2040c09f0d7a20cc3b68b870cba020409188d30bb63232091c0810d7a1db4375816d067214b41ba865d0cea1cdc04f8b87026a011402480990c4a20cc11386430f7a06dc01886cf0e7e180c2e887550302123c28f8527096a35e4263811b0246056405a81a50b42066c09b81a909ca21bc435881d264a22cc4f08c17005e29f20d4c5330a5e29ba0cdc0d5033506966418cad187e275c15a8c02833707bc36785a102de0acc0f6889f10da13942978bed063e27220b7cb77190a278460b8cc7071a02cc297879d0709056608d85a50a62232446788d126824d5c434932502b222cc04b84e50bce14bc4e38beb10fe2d9204bcc9516da30f404b89d482b3046c09b839705ca0a8c357815918020d5461e415989ca14cc2978a6c8247046c3678123026e0e5c69c82e501560a8c0ab8afb16222c4c5778973160227fc2e5852f0066167c0ac41578d5e225444f889711ae16f43d6816f057e055c05a416f92de08e40734157962e2b541c585cb0d021e12091c6cf01aa03e409080b512ea2c4418f8ac282431d8c15f85e516022be455f816f152903e646488d126824c944598afb15a62a6c4b980978166055a040c6bd0eda1bac0b683390a5a0dd432e86750e6e027c5c38135008a012404c86251066089c32181b70d9e1cfc04b80f9091e17fc222844f191a175c3aa81810242048c44382bf11a24c9404083bb05461abc5898ad30dfa2c1a040c58925d2000c003810300c60cfc040890682471db432e86750d7a1bac39b809f170e04d4022816d067214b41ba8049013220cc07c84450bfe323404b86cf034a05ac1c1858882431db432e86750d7a1bac39b809f170e04d4022816d067214b41ba80991066175c06a86250c661ef4367812100d63ffa090c1a91fe23ee47ef8f59050e118c55e40f98a5a1db432e867501f2027c5c381350d7a1bac39b83250af215f41e3816d0672049412c40f98eda197433a86bd0dd61cdc04f8b87026a05b419c852d064a0484137845311a61db432e86750d7a1bac39b809f170e04d42c840e583360afc0458afe813312b4160825d013203e419282e503c2005c06b409782da1af43b686eb067214b4024865d170e027c3128833044e190c33a8737026a01140db8031016a039419285bb012d03963b6865d0cea1af43758737013e2e1c09a804502da14b40db80310c4a190c19c86331066089c02480b50f7a123c2ff8445191a175c3aa80d501ca32dc60b8c4d16ee331c09186fd054d039615982cb0d5e227c4148222816b31fc61c8bfb139e0ad465140978d7a1db4375809f0cba189432186750e6e2e1c09a8045036e00c40728c8513c232dc6568c170a5e124401982b1016a025c27880e681cb1af43b6816d0cba1bac5c3809f0c4a18cc41982270c861ef433a8737026a01140db803101ca0b2a111c223063f1a1405a8ffc859727244ee89b5134e0fcc10b86852379039615981ed113e20a444a885909260394111cc0318162fb42958033012d03962498685016a119407284230c8108263ae85d50eb107b624986ae836f19146e341358d7a20cc165404589421fec19888d280631af43b686eb0e6e2e1c32e8675013e05b4296837506721b3c39f80450c4a1ef44198643044e0b2c0db875911a601240c086030ba2123c2568527023604d409b839705ca0a8c01881ed17622efc5d08b91155e28ac3ce852f063e2ea42e5822283db0afc0458aaa8063233c46887af264a1abc5cf8a29133200c45c741b78e7e17b444185db109a0c942938d79091e12b408d8c07026b04d42f281b7112e1eb43b18ba90b9a2c9a0dbc1b70b9a26544008ba6836f2c9443b8b18826b04d45548b99132a2e9c5d18ba90b4a14bc0db413583da04d45dd8b8302de2c9a0f6cb1f170205bc5d7413583da0afc09a88c90a5e4d0458d8b7f10fe)) (q (ReplayFast.packedGroup 6 0x419224dc5df0935131631c84c48a930e5414c454598623224049453fa5322de229bc45508ad058e0b2816289971b5c6d541678996059a040c39501020d62235c1070f6a059a13ec46b04f90a1629b8287050a467a29bd0330506410a137c6cd021209ba299c5430a7a0e0a0fac1f5029d14c608180fd803e07aa049c01f17e9013616284ad0126013407e452d81a6035400f81e5837e0792295c5b71211132e30f84d0867f105c19f8325086210fc3e08107099514860098040893f041c24f450ba20a3cf40a990b889e333a43ec8b7a89cf22ac3ef8ce889cb0a0c24744cb91ee03f46b683c51a59132631892f4898f18c435144c58d7e030213fc34704fd12de08081d30f6e062416c83771b7109be31f84cf04de134a259cce92502322a242c6311576121420544b18c7a2dc428a826f099d127e2c08574893b12fc9408ce884ff157413f449b8e26306a24cc2e106da0b7219fc573067d112622484450649123e17d848f190d124e17d8c9f091f33d4382447580ea0a9e03c900e847f01d403c9008839f20fc172416d88ea16743cc86b1047e073c294816d054d121620c8324839f11d43cc823f0cc60f8c0e784330796158c38381b6847f11d42ea81ce847b08f411f82e488e70bfc55941978d820bc40cb81cd05be1e1c39c855e87531b0401483df19260bfc18482e50dd20b7c1b986f0834f14c43f981a683bf31ec4f3847b0b5230c41d481df0b1511c60828f8b08cf01e47de44658212111a225c0731e9510e62a2838288071764068426f805209ba1f9c21f08aa2f221f3c50f09d60c92097c6cb05c21d74097866119a90916001835711b22f0c2c288ed031d07c612281f087bb218c60e930487b322e4083835f1822063a1dec45d090d0eee27d88648763003c02041b5836a16b474c43ad80421ff2194c32905b90ea600f80d6866b0cd43e443a5866e05a21d0c04f096203f21ccc32f066a1e821c8c53d0a410d561e28354871f196c3d4438d889a31ea1c5c4630ded010e021899d05fe0b921c3c6cb05c21d7416f8379065a0b92032ca53070e10d2030c061010601921c4c4fb18ed09f623c8324810701e48ad406584fa018604180bb07120184082911480c302ec3178c570c6618b45a581072222445c8858061101231946434061820e02ec5a5862d222e18bc62b863322160ab480485010c32001c00188450fbe1bdc0fc891f0ed611542078ef102a210dc0328061098e13142b485730c8a03cc2a783248713042405d8ddc870b054420040838106197c3188385000e002c31284cb099210dc5298435081611cc20c838788920c921c2c631001645bc32f8deb0703189c8c842818cbe4aa2041c083017609f6082910e810702ec041838709aa45cc13e8477070909f605d8631070245dc2ae84230502001c98284f922b612e41a3885f04fa230c3a59174870f0e1c04180bb001645cc6979174870f020c05d842322e60a04318838122ee15744e8877f10be230c1c4874c8703002c5ed4083870218c41c380830176108c14086db071649fc8bb438b8aba2744956874881070e1c1c08631017645d468691770aba0e2436d808287130d1c8ad43878dbe0e063188cd907010e1680e807522b50e0605d810124fe4344842917713a2216c3e98e451dfa110c23b807320390cee19d816086d701e46854355858a2bd219dc33b1ba50a060038280868b04048734281a2e210e48b640b5850202d481742819c5a0a0414291b0867f15a4192433189aa00bc38c40e18e5e07cc390839f01c10ca63fe82e0864f009c285814e863f1ad49b3431d82ae094c12782e480b70e7402d431982564a9410f42fd86322f32137c5a71a4a09ba168c2df080e079a165c72f0c5e071432b82c1895e108215fce91005d02e62a480b8856b0cbc41a41f781fe07da11dc5ff047505b630d816c8567040439242a78cca0ef20e8c6cb03a10a8e08183d884df00a424c425f87c633ba12ec1011cf909661a88e7484730e541384223804231ba10bc62d0e5108261f188fe81c712a407141f38d761f3a0f8c0210f9907be08086d283db03fc36c41e18042316a0dbc62d17ad06a63198e80834b004455a41a18d8a20520cdc5a90ff506562d5874e831b040412f41818c662d8a01fc03f1c7505c60c68e2e82df0ea41d8416d8cc60c9a0acc7210bb61c720abc2f50ef226aa09bc8e50acd04d603c91ce821b0434890412580fa466a090c0792131043603c919a81f30e841cd814481d3390429340e78bb2176c34e40e5896619e205ac0b520a902f616282e4816b0a0c81f40b380ea406204fd179013301f48ae403181a2120401840978e6e153a045c4dd0c2902061e68298808b1d0c02291c109fa472a022c4ff0a0246ea01ac629245900ce3149218806311c4192402f805e1af43b686eb013e19741f3402f813e05b435e876d0dd6197433a8b870e6e04d44198227005e1d741048325088a183a017c6bd0eda05b432e86eb06722e1c04f86250c6620cc11386430f7a19d439b8135008a14b40db803106ea1b3c39f804901320204273808b01f217b41cc8755171a0b942dd82a305a20eb41c08067021a00bc05e8035264a00cc4598962806b234443a80e514f606945008a1f14ee165425b81710ac900ce3dd932501ce22cc0198a6c805f043406a81f1006a048401780b501ca) (ReplayFast.packedGroup 6 0x19d23c0ca270246234a38dc65d0d961db42f189b71965178e32e86cb0bc61db41cf8758825f34fc2c1817711b24c8c1ab812f065a1a5a0d9c62f0e3505560aa81b28ef318a4315920a8edf18ac90444cf8c563caa0f5c1eb099d1bce28a8b711016133c30686f31b211dae31490fc8ec718ac87c475b8c5642aa3aad2bb193d1c6e39781f310561c7237ec62922091a5e3ba82f68ccb18bc3dc45df8c56481a1a6c65d069903de00784430e561a5c2ec80f709110f2e1f083ca8b2318ac828409187c2003c04844db8c56473a15fc6bd057d13261f0865d09910ce6314920a82430f8419c408389ba136c85c406181060484030844701050916447859080c31b2433280608107048412285df01062f5488a45df8bbe091409086f980de3e8a2efc2450242458216ac06f1f15048616a80cb08ca0484122864285ab0b54371824502420b545ea864285ab091431585df159a2f0c2c282d520a6091431585df00ea16145668bc305aa47422efc1210bbe1cdc03a85df82424034090806b1f110b5608382d4848b09145ea85de813b0ffc04e83aa8c2f18ac8e645df8dfa177c88786fd0bbe41bc37e85df0c2e444412283e30df202ec0888ef1082213741c4871a8c2f185c37cc5df0dfa08fc886466b89ba41ba2efc6fd048a177c315866507c638846e183bf0e4644f22efc6f90cd618ac23a42458bbe032c122475380de3e12122c6fd048a3e1403785df0196091437e910c8e371c6c88d45df848a177c3a9824500de177a3a9c0751e911d3e6c2901c8bbf387480d42458bbe1d3c065c1050b0a2b341f1824506ae032c572474f8dfa1d3c037866b8dfa19aa37cc6fd0cca388c32245df8bbe1be403a862b1e9d1d3e3158f8a8bbf01bc0358728827f16145668665020a04fc2ef474b80ea3e223a1c74300ea1baa2efc1050d960d5c3a585df0ebd1d2e991835718a20642264c6290992415a3a1d03f00d63ef209fc58507c609149918357001a04fc0c8473780de3d1a37ec4b501051b9e6e183bf08aa154455b9283053d185e3328e228c27407c0b690248abf3e7c0b68fa4877745740b6916281070eec0908082891b49dc42284fb0c250eee1dd81211bb90eee05d855f077604841f18617022201e433283e31df6123420884fb18ee1ace26e90828c2f048403c8dc08abf0eec09086651c461d421ddc12100e60eea246ce2122cd119e20782f9069101860308ce4877701e480d434d8dd21acc5ad43398d961efa090c4670dc60484315807923a1080617d85010abd028e1df844d0145048637384670c2e19941f18201024218ac19c80790df90ce627e83bb05f601e43f09299025a087c6748f19037a09ec00b848c84031b9c23386170c56080403c866507c6475c873862f136e0ce2100c66507c60eec3ff929900f2439c1a281110d963c6411a8629043a475417c826905c6080413188de824318ac09043398d8619940ce818d06260d3417b833902b21c7439087550a1a10fc21a46e780f21b9a394c62b207d1c96315921c8e2718ac38947238aa21154944446780da18ac233471b8cca0f8c71047138c52484a385c62924391c0622a855e8dfb38848eb46eb80de3d3a36dc62923a91abe3148f308c2f01e435786db0c2e1b9e3158073207d1b7e315862920ad1b6e31886ae8db3189c7e246d380da01e40398f4c8d6b1db417b46af8c5601e48e646ab8c5618a490046a5803a0ec234dc01907611a1614384568d0301c403e8f888cf313fc5f2465780420a2464846458c5644ca2c4c1010d9600941878589134911b622a840f0b210f9e1258c54875300a423686450fde042413783e70751191635f87bc8c8718ac89b4417864a105c20546038a2a1b14301800716dd1476363883905c1053639786bb0c861aec3de814d0a3a1a6c0f94643829a14745b9464192021c72307c18d062620e2301c51501c22dc20a4c519029117de0378ec28beb116c24345178a2e1c6a272c77f09c917c62ce8c1d19fd17b636080c08baf09ec1198cff05561df439387008a2f168431585d6804f145c01345e788b6174e3c0880488fb15442e9440b804611f420545e58c5644822f1c65d005e0bac37486e70d722d6c411842f25a1175e03e910c8ba713e42d1449b99fe126c2ce45cf89fe139a123c1410b1d067e31e8e8d033e06740c682470669173642d87d31c89172e61b884289cf139c30445c98d8e0c4419445c78496106c04d45c589f6247a0d9c09b03660aaa2dec6e91d110c76397831c85671474159431d8e660bda0abc157063a0b9435c81c48b1f09c4444423984860504178860111120d7c11c8cd0899714040fc89e519d105262d1838302160c4c0a4858f0995015631982430ca630ac57140498482006c02a8049045107fe0ff804917e516ee084849906c6078e38e875303c5009e35f8103004e20343ad447d88fa10221a1c1090d9a145c013880d068516862d091348b4b1b3447345a18b42169488945a790ce36aa2d2c627228a378c412912a8b4318ac89a44078f42101c1af44b18d8a12c22cfd23d08b6229a2c9c3e31a5d16460db87990e4e22d2183c455060d16263fe82dc8afb087440487c70fbe2dec6628ce88af31c8c172457580ea475a2b8c1db01a1159e3158f0e8acb36f40c8447d8a0611f22b1c06f1f6115862ef87908abf4a5c10e454d80ea))) (q (q (ReplayFast.packedGroup 6 0x1394868483f9f3601c48af48358e560424013844308aa0f3c27c841b19ce18ac19f8835107e213603e90f8907f1dec2728780906b18c431591d323b2439c3bf82fb0926182411988a50caa222c35486889063473c0b691d2834704240138365067e068c418883500e218ac8a84835867e18c48cd914d0c5246cc28187568347106c221872b0c62009c01188cb0193092c0c081a3019120c67cc862b1f5d20be6c3916c9057189c3158fa68f23167429487988a1f1e4487c433f804e008c242863108ee388c29c8cc30886187c287833e9053189c8cd432180fa46b2126c24d0641209603e87ef80f216823c0c07d24111dee03e920e8e97473c2d2c0711f791456313862b1b51140e083802700461692151c07d00de3fa2137c65f0dc90686313862b22c903260648066804f140c01341638052130a08fc06b0e95009e28a80270d9a09bc1f084c70c6204cc0d0811f05463b848038ffb02a6058c060906120c641740d8829b0efe0a14526416382121b340b145919a7e160c3c04027804e0f843668832804f14542c8877b0c6201d401347918c4e4412013d0eb004e35f22c8c26f03420a6c28a84c70b2204cc08f81b100ea046c8f791e91e3a47b484e828705f61dfc0a98bdd161629322c8c51504de06842c84419802221ca1bdc37b0c321062301c12f1045164603a919e868718c41a1426f84de140e36684058cbe1ef21adc079227906c66f881b10f210cf62c0876684df1b341f088330d9a0a8c28a87ef025e16448c3902121aa45b41379151067a462c3018d86867b0a1c0978405231909be28a81090d9a18fc01488bb04de0ca4281850f0c4e0d6c19e91888b2316443f7812f0a2a18ac90686030ef1164641285150fde04bc2c885150c56482487c91ad241e0a1c202c2fb0efe087c247880509f2222c29b8404904b1fbc01486cd0c7e0424194826f0a1e140c45d851507c21de419e8624904701cc28b481d8c5646b240bc65f0c49205603a9166902301e4887480d80f24472405c07523a520068ec8079227d1ffe3f28652877701d41dd47ef8a2e1454676851500e616423bdc075239d1d7e810874f80ea457a3a6c2dd09320bdc1e183588b4f168c2d383828a2b042428a874d007a004c228474d80fa01dc82486270d011d061a0874c8a2b01dc28a807d2035145603b862b0a291bce315862900ea4752362c6c50c561daa362d0d90c4e43422ebc2fb190e175c64f46998dbe1d3a242c6050bfa140c242469385fe0c2402182e506f2089a348c1731b9a0bb411e445180e201dc228468180ee145603e903e88331b342c18d3f06ae4c8c66a875e859b1ac432d838f0cea09cc3bd41a18c620f8412187ef005202bc11684c303421b3411c81410c4a1ffc329866905da17aa08fc6c507c225140d085150c62042401e880b0de61cc420c82cd023d04ce099889883c7187c0f1405587920152070c62f01c107a62fd81e8899318ac26446038c5e180a307c6c70c1d15e61978578870f07441c3435585720d52168c6c705a110262fd8408829b18c40a642cd8c5a0b32032c65f00c9010e9698042817317f405c440d8ba21032326c6c5102104be082812e8b9301ec34041ef8c7a17220a4c1ef029111ae2c0846a898b0f94262464987ca22ba260c65d16b504de2608136827f082443840cb819604fa19ac2b9066916ae2d68b3e826b07f409a4115862604522d2c6bf0ff6203c20bc503082d12c66d9914c891338c48a543e78c620f9a1fec07720350cf619e87fb0e810ea63188109005216943f784b104de1b341d487ff07f90cf65388489094a200419e44058c620e0c2d184050a8615dc2b6874083d304242b681e9117110262d580f111710ff620483fd0c921a64658464987fa18fc324869106b5192619e869e881300a431f84090c9219341ad869304591926014863f11361922400c30905fe323c2bc82ef19a51ffe39e8caf04920aa23fdc1070ff51ff6315902e83d316cc0f447fb8ada3a623fcc1070bf606b42b681e88fe703ac04947d982a600da3e7cfbd02223c623e6c4d509be00bc90541a780e23f0a09ac13500c2069c3e4c1050f591efe03c83448eaf01e428b4385881e0e1209ac1a700c204d43ab47bb82a20c623abcb4f02121d5a09ac061034e02ec08281350a2d1ee60368fd88f6b01c47e947a38c5242ba20bc6310a1e105a0d3c7a3025e069a39fc62b0e3701bc7e646d588aa184234bc23305950eae1d585b306e10f3e673844308360f3a2f1c06f1fcd0cc665282e4834f18ac2f187a302d62364991835700fa01c419881a68bc701843d188d926460d5c314920b0bc61a5a0d3c32d0e7e1a5c2f184f305ee0ddc3ba890f034e24f234bc65d065a1b2c4198e21044e1c6c34b45af88b60a0c57b441f8b5e13ba1dac017198203ac007932311b20cb41ab80171c0a2ab420f841d03a61edc1da86d501591ebe99188d9065a0c2c40b47ad80f6145a3cfc8b70a2d1d5e03c91e68e8b01bc7f1456b80f604d2237c0790f3d102e10b8744879f11bc31886c9081614541e7856b0b621974091c75702461d72019c62b00651b6e31586da8f5313ec27e90fe8f47018428b807900c2145c03d806109b51e7e0368fc08f3b1cbc17b478f80fa164216bc62f05ad1e2e15089288f0b01dc8e747838c563f32209c65d0eda07cc46981c70826) (ReplayFast.packedGroup 6 0x5f48b691851e0201d481082fd21aa0e0430a42fd82fa45b47808411230a0bf4780841108cd0bf60e984f909f60bf4416918b22a20be418b828317c611542a2446787f2210c43084bb0703137484442fd89f213ec17e918a82fb05f41c08de1112a119c44b861509ba01d47fb446780ea40021e7c84d23260a0631783e305010e0606583e307e20f3c8b78f0321ae4654208846722a60a0c4269193063a13e41c084ad8c5e1b1c4db872f035e07cc28e82c7073e1e5c2ff85fd08410c7631786c706920be40f3851d09320c72233c3e30c4e203c8c843cf81960f8c1e7885910de13f431384ad1e163be478384e505061b04784862f136e1cbc0d7851d08ce0b1a256c0cb10b221bc27e86270c2a135426e806f095a3eac7cc8fa7255613943c38fa890df01bc2568f748dc31b8440148598f5612b400a480f8cbe1b763198dea879f032c1f190d109fa0f3c8a68859101e45d22b0c2f910dd0f3e8bb90d109fa3bf41f887ab004207bc29291750efe005484283cf02a60be46e184550ac22a7453c8cdd0dba0862256cdc3077e11542a88a8b0c4e4a2486c859321b505f606584ad113222540be86e1112e2adc42080751116221c173902891371b0434c45dd80de3e72256c0cb07e2072c44d854905ce115423c84ad11420be42ee8f03154a454a2eec89f07f62adc2ee489f9086211c43092992472227a450c01f03a633ac416489fa102455c26e88bc895b45348bb82830959226e1f185c6896f007c0e980d701260aec14c8351073612da059c0610165226603a806f1e91225e03a8ed8912b01d480e481390260efa2a4c01f07c60ffc0e980d70126023c0768549031112b6256880322e9177627d8f08895b45bc27d917483cb000446e81e501ad066e256819b01250ea628083a8826f04dc29385dd0315221e80c8e1b2055220e31988e890ff0be431988ca8b5f140417d85ae90f718cc93e487780ea40aa43ac93705cd072e18781d3105a22c40e54871820a2092437c72f0a390eb631983ac827704ec8c2486d80fa4612434c2f904f604a23bec07520411d3627d86088d5b1df435643618e9a0b820bec633020a0d84012830f09ea218c118817d07820a7417b835105b1218e010810506c20c3c0e98d5f1059215641c83890ef520e603c91148ea701e43a9473385c2183e397883885cf18bc307819d031a1ccc39782e6909b140427243f39f323e8c7ba84fb10c50bae13482f90e0a22ac456884525320fcc1fd4269803e074c360810504d220b40a282eb1ab520fe2318287100520d6036910c8d0b118c342480f8c5e0a023d1c46314fd1dee03c911a84ff1dfc13f473b8d9a13a4175873b0ddd1dae26e8388835f0c0c0d7472ba64624dc17c90d509fa0d2228cc105033a0c4c00f81d304ba21521bbcd6d0125051e32f827d089210ca063c65f0ece15a408486cd1b86113413e850702ca1fd40a581470602031c21780a725fe16ac1bb82de8217042436685190216134a387c07100fa3d8a334c4f90c9b0be46c545c980e201f476345c7802a0ffa263c027098e04ea2d2c62b235d131e03e80270cd90c9e66683268837039c3c8441780de3e821a1d1cf067f18ac8af40f780e23e6a064c0c90e5620ec38783e681a3009c049930501a2076c73d40c9819203da0dcc5a90b5a2e5a09dc07d22c10326395841b0886032441d40f7804e1cac20d84430b8e30a441d824b030204ec07b81b8804f0d0c01341e18c4e18ac8c441a388461eb2013c0270046068c084864c8347009c0118109067e068c1f084171876078415191ec83c3105c01380230212068c1f08c3b03c1105e19f81a3082e4834315918a882f068c20b807d22cd105e0d1862b00fa475a0f0c07d00e23f1a0d1c1e1042a131c013802302120f840d18c3b0d9a18c419f880f082e16942e486271fce01bc8f545c98c4e01f4242c0711f8911be2e4846f0b410786013802302120f840d18c3b0d9a18c4242833f0c4a0784281c9710a05169608484eb032d140e7d9806f233d131e0d18027004604241f08c3b067e0f761e58fcd00de473a1e5c07d0b4907860a0824319a2078411c873d0ca60a3c17282ed0cd10c8617c84e6835f0bac16e41a38d9a0f8441981a3098e0c8419f81af0c5621b401380230d9a0424318880f09f221a20d1c4c706421b3431881af03460f84419802700461b34084880f09f218ac8b490831df6433c8b183a985f6139a190c6cd079604240d7833f098e0f8436681a3004e008c318880f09f20f7442c8321046a0ea442643dda2b647648738f19046a124c3bf883323a50ea617d8c9f0f02202440387df111e33a430490b2864301f479541af835e0ea4318832107ba140c31384898c5645521eec33f0ead0c860d7833f06420ea624481af8346131c01380230d9a0424318880f082e181c20484f9067e0ca417c830907ba20d41d4886f0ed606bc41281a0835f04242b6834b035e063a3b5c3cf107e1e04357877b0ed6139c3d1486f8d9a13ac17786f0907f476484c91d321ce139c78c48358c62008c19482ff0af20b9414488fa879f3bf48b8917721a2139c842435580460a241aa88fa83470424013836503460cfc673872b09f20f3c41a883f10b221a4436c07d21a921a6434886b80fa461a434c63109ca01e431385170a06465a431cfab09ca3e9242cd17122ee)) (q (ReplayFast.packedGroup 6 0xb5e66b83eb11790ab624688ab0e9909fe28082fb0b961bda0f2c07722d905763178654821701ec8c240dd8032042400c80b301ba02ec082883881bb006405980c7820a2042059d15b0176458201cd17504fe443a00cc03922c60064435807900de445c3ed8fa48073006401c86c907ca138405980190072111c8af915b034216443d640398166456c8b48039219e031c80d80dd22ce0c5c6d840dd88c60ab41c585010efe0b9c8a5883d1082210c13d87c31116223c34480690c66060435487271df6194c208823316f6420a063c0b30032031c8af83e501ba02cc01c90cf018e457c8ad801922d205748b383cf021606820aeccbf0a021dfc421888f0e0a0be417d87a106c60eb48a540c7803202cc01c916922b6031c214410b8c5e1cbc28e82f92296456c00c83e507e23bec256841109f2141434b82a4818f433c8ad85010efe025c8a5848f05f609ec30488ab108a197c37b891f067a1d9c22a8efb03ca082a04bc6cd07ca0bf201cc0b322d2456c00c83f10216459c0d8877f0072406c231888322960a6c1438685107e2ff444884f9108a168c1fb83e917e210b41504039816645a400c810b22ce0f9404b80dd08b6108c00f80b322b600641f88efb08222adc41e88410f86222c03d84570a2e09ec0e98c31019e036425380390906054428981ec812f456c1f2915f2496027406388850342197c3b38569028e14cc274815d0a0e025a063c01f018e005206ec11101ed02761f2924b013a03720bec6bf09d21d92059c07d0165048e32e86c9194e048c26840b3803205f405983b121aa0b5c3be42e78a02200a16bc2d705cd0bae31986a285af20941f281e105ae1642173c3e505d646341f88f0108220b9c8a88283109a462c20184f90639100e1f284ad03c10b9e01083cf2316140448f8843111e0b9a1f9c8b91812168a1d8c01901660ed414083b0879f008445d43b1888e20341d5877b0d9a0f94426807905fa442a1d5c079217d059e2c084d109a614ec29385d90aa902ce0b3877d02ce02cc00c83e505d7044420b416781661a6c0b388988247048c2d8876d09ed059e059869b003203743a9412f8b36134a06ec3e50b02074c2f783ab02cd02ce059877d02fa02cc00c80dd22a220940a4918b003e04bc0e9918d0efe189c8c482eb09f21f5206ec883003102ce00c83b101ba0f3c11f810b01660fc424f85810b4613e4289850710ee10fc21884550916128c25283fb0ca2195442188470e4e08cc447929900d23a548ab43cf80321d4c1dac65f067903764748025061e127c6a180dd11620514283816887630f9400f924d0762027406343b187ca005492642fd8c66205a04ec3e50b0202744d9417d803205f48b642e790fe18220bec07900de443c3ed8f9c813b02740d6846b0862141c13e40198032458c03e817d0032458c8c383e300ea01bc81281111f4900660be801905ce458403e90d7230a0bf48a98061079e465217ec01b07621be2173c01902fa0b9c86784fd05fa433c8ad915f076a452c030916908520bec3a688ab0cbe12321dac4fd22b6006c1da83b122ce3e6c84184dd18f220ec42e806d05f2228c8868609019645a2173c07d05cd0ed600d81ee85cf100c23382e700ea01e403783f300de01d427e862722a246247d0882520420a0c239918b0e5e135c991872b11b20c3420782ef076a1a1c0e344d7801e333c18e851d081e0be43dd840088e70a0c27e82fb055e0fac1a443f387c611cc1f982811f520444814447380c2032c88543f387e6044480c884d20550b9e03a806f05cd119e03780750036119c8108fa101d620ec0c0800f08e5119e313801b07c60ec44078fa68807100c215c07d22d9100e1f18075203a04442ee42e7a1aa40047ba80170761006600c916110da00648b0817d0d361be200cc01905ce100c8ad908309ba067c43a9166880701ec88642fda2b6116c31381c3250e459426a8559005e45a20cfc4fb033d0b9e03e8018833f12ec64c885c803305f400c916d22be067c43a8756833f2094844918b09f613740e1845508c601bc81087f31f41006617e8019033e452c03082e6803305f434d8f9b22b6420c26e801910690bf6140817d05fa05f4201817d08561a6c03a806f1ebe3ea47a484dd09f6135c25b42198dd2086202bc1d300ad10ae187883a8853459c18bc5930341006600c80410d360fc48b384fb0976217492288a30f46406c0e98057062e0be43a6916888071a6c3a940578032015c6a4815d0096100c28f43ed8cbe20821c0c05100ad0c5e5e185850bdd0bf634d85dc82fb05f48b1807d02fa461c0be918f1e0a0bf422a917122c62adc421806f10c23e94409908a85fb05f48b1806f1b863e920bec17d22b6458477d82fd219e1acc30a42fd82fa456c77d916105fa104422d8ab7107a20dc3139165108621844208851062e45a401784d508520fba18bc55926120fb421542fd82fa3bec8b0915f05fa44340368f9b22b61b9c84142fd82fa457c77d916122b6032c8b4831722960bf455b884111160684140916709f61a143bf82eb20350c5e8ad84f503410bf61f1845508c6406c1ff8549002905f603e817d062e204417e88388077036401d42fd85fa01e485f866b0c290c5e0be882510720bf44088411062e01e4885806120de0b9c26e8854862f189c03c84f522310bf603c8ef082fb) (q (ReplayFast.packedGroup 6 0x1e0c201821914aa18a4285440385fe109420182e4854707bc3198129045a328417c842506120ec42bc82a30dfa100e0d5818f031215440de82ba8547100c37e84fd054601bc7f28ecd09ce3da220bc41700fa1cfa20bc0eb001e2ab220ac0eb001e017a201c06f1fd504ee026813b01ba0134201916922be15648418c0505f20a4c0c08efb081a218c867440d89fa1272201c0dd009a311c602863905260f0c0c083ed110233fc32d86b10b3a126c386865109461894210854300fa105441743ed852617c460243eb8b2647821f4c3e307d90f9e7e2806d225d04ae03c913a809b1eac026812b055e0f7e1f186330cbe0d966f586aa825704ac3d5804d0c6603741f1865f1bd618a4315913b00f24752095c7ab009a04ac157802107c60f0c35583558c6637ac0fc83de855f0fac8be41f986120bfc1d8412b87c618cc32f8deb02561eac026871301b904b62808e1f03f104ae01081ef07020f8c319865f1bd614940958dc306ca0efa095c3e30c66197c6f5802103de1eac02680dd070213cc1e18015049620ec1aa82f905fe1b1427e88650fc204b409581bd02a20abc2a8857b0ade4a1425f8325081e21742a788a30e4e1c0c3148724878718cc32b43b1884a16f20ddc1bb19d10eae3ff865487030c3c41d81ca809b18e423d8293009a31ea1b2c4550aa22a2c36241f183e20b921aac60d083a03cc40f806685eb0bd437842bb89fa39fa026c02101a6013411642af83221a0c0c5423f8b1617fc23c8d7482cf399c45c40398072009c33f80dd22ba100c33f80dd0072009c8ae807d02cd07866fa821e82cf00e4013867f01ba0ed48bc4099813a059a01cc67f0132048401c41a380fa105a07cc2fb011f13fc04784b8807300e48b08839007245846f0803922c221b404c802307c22b9423b8443076100e607c803908d600e407c823e807303e41f48099055e00e407c809910ee068c3be81e108ae0a046e541e18132226403a82bb2001068e8a8914d080a189c360915481f303e40d180f9007202640f082afa2b6189c8b286c11c321ef20f0c099055e078431d826f0ead078621881e108ae1dea157c099075604041578ca90ead0abe1e1875683c309a48c640f98132008c01c810501f20abc8419169229615640f090cf1a8e459c0388f9b06ca3bec8ad84dd053e189c42d91650fa614245488e4483c345a42ac908308460414159916722b60a7c42f88c303c22e4a157c07d01f107861a081d300461edc0c4840d07cd03e604c803901f2420c8b4914b22be0d5486781e10702459a0f0c47709fe0bec2738e2481f30264011810500720abc07c84670c760e048449151050601bc7d083651e0245b40a9846909f22dbc0f044698c4e0c642b0918888cf10c422b82692315115e27f84e4886309a48a840f9813203e431d82b304de435207cc039013203e48c5835521b503e604c80f921aa09a6318826e81f3026401c82af06aa42248a8916d0506137407c8269105d03e63bf802307c203e422a868d112249dc3f64269a11245b426e826905f21dc410f81f7101213e4466435588ee0d52157d08f231a456423b828306aa43741579199070318ec13742af855e13748bb4355820a152425b403980720fa401c84230f5a00e404c80290c7e04140f780e300fa45a486791670ab213fc25f8d8b10ba217c17c88a311860ca403487490d821b448b240e380520f84572810503960c3c0e98381055100e601c875f0132038c8ad862722ca08ee360840481c7026420286c100ea1a6206dc63f061e1c7c04fcda51226036c16c40398132027c07180bb22da08ec01c80b2847711dc538863f0dca187c29c831111020aa469b864f246d00e631f853909f202ec01c917681c711a4068c02903de18fc6ca86e50a7211dc30f8a71065214f418784ed0a460d5453585d101c610c204fc04f231a4224014810503de462c31f916d105e1374360832905f20c3c86a84ff1c9e023e5be8608809f00a408281ef07c22b9431f86e50a7211dc30f8a7101a20ca429e804f061e148c2bd81db0476023c0c5409981ba026404f43f786f21ad204cc0dd013201848a7845722d5026604c80dd22ba03746a080dd07ee03748bc828101ba0fac8a7915d0506421c8bd916b09ba02ec1f19181055e434c00f846719822712233c3e301ba0fac8a7917b210e45ac26e915d0506460415790d3249a460c3bf80bb002a152422a84790d1a228429f889287d703748bd918322d602ec1f5917900ee407c01081ef2302189c8bf86330d8213d41948c4b0c990fae23380dd210e45ec8b584dd0176460c01081ef22ba46042399111068e15741f589d088e703748c1917b22d602ec01081ef23021dfc1f1908709ba11cc32f8181107618cc147830f1bd61e4c2928c4b09e632aa239c0bb004207bc8c08eff0396434c62584e70c4e18cc17c917f07be37aa020c105008111ae80d8073221911a63ab915e88cf037469544578c4e309221fc073222110a603b9178880701e488843fd80ea45821fbc75122210fae42f88c317250fa603e83fc87cf16b42c3409981ba026215dc7710cbe146a05cc44307ce02e423440f981fe0ffc61880930576012c07c8298878734441d8c0df00290dde1bb8c30862f0f0c18b43ad83a614c218ec57709050c5e1e98301043106ce10f81b30d5a201217ec5cb2479) (ReplayFast.packedGroup 6 0x220c05b809f01720ed403b90ea817301d41ca40b780ea18ac3c28281016e02e404f83b50c5602dc039913c816f01dc1c082bb0252140404f91e923de4274231838b05ce210c3ee80b707b6049c0a98f1c872b0aec41143818576180c04f42bb813e197c15d42db8d9a0a761f288328307248c669412980ee027c03a80270c520ec48f0409f8c56027a056c8d903560de405683d51bad027e04f846908ce027e04f83e30cbe1b74389409f813e036e1f1880f0dbd027e140809f01b618e433183e31bd61c2c33184fb091a22ac03a871909764a0c20e40db813e15d4405876900ea01ac2a883bf1f7902e603b91ec813f0e048278381013e05b4234409f80520e0409484c920a6415482d863f20b240fc340847520a2041405c8ff91dbe036c80284ff09ce0be404f8bca82ab05542f8412986221b1c0c1859902520f0414e83a3072a0b6c91b438188da0e041ef846d88da119a239cdeb0e250b6e3ce82da88db101436086f288d701d470e44698d024142233c0750f090aee15d86da87b701d4039807700d6145c1ed8fc0851747ac3c391ec83530a2c24d81a88863228c23644259b861c8c1df441d89f629fc2368cd6882f26dc8fa438f890a47aa13bc38f0cea09dc0ba440d87c618e4331862488073e2c1fcc6271f290fb67a0841124250f2e03b874e825f160409743b19c260aea1c0c07700ea476a097c6bf025e392a1aac07d1aed0d3e0358fc0831f19740c7434780de3f7219dc07d20410c8e91e83f91e4210448e943078c560f2a07bc07d01ed06260e9818885b3197c15dc3e50d7e4b12021c0ed14b1003615d800d060e010a15dc00d05b2003432e82ba860f002c62c42d9801621ea021c6390b1219846238c05004207bc96983c30d6215e4021877506ea19da132c62104c90aee01081ef0d9618cc1e1869306510a8e387909c846303748ae422381ba06f601c917c831f1dd41a7405b89aa00bc04187cd2155013e12d8926806b3f0c036912c801b00d4027822302d619b4027800d006a088c0de816a80af01e489b404f806a1a3c027800d006a015c02d818e821701f49034057801a013c02d80570216145a027c035009e19b40068035009e06f608280790c8505ae01c918e821700d40854057801a05ac01a804f22c2016c03e8b22806b003401a81bd00ad072601c917080af02ec02b41bd820a003201acb6100690216285811680af15ac28b4035801a0414042851700f600340828085006a20948ed4035806a02143e4800c806b02140e4800d020a16842ae8035104a06f201ac00d020a02142d08101006a0a4c60282f90612015a0e4c00d010a1f24082882523dd038e03e91fc810b003402d8105020202ec005823101c647348ff90f722660d1c2ae80852406197c0e440e3854602ec071855d1b86115454587be81c702ec07142a3820a0a8c03c80bb055f01b47de42a381763e2c03791268463041405d880083f301e489940e381c62b2a0c2c55325b9038e1df83071b85034627d84fd1f01016e01082930c7230144f3847b0cc6035c0c286a700b5032687c90fb0bea43fa047c4111da5013e06e917a809b18ac06e403581ba0aba006c00d006a18fc02684c704de479a026c07d006a0034111863f009a09bc913404d806a00e406885de806b003402780350a2e008431f8223009a209403d81ef23d247b48f7862923d61b0419482f9061e023c8754035801a013c01081ef009a088c31f80e3006a0324852909d2142429c83484ff1b160be431483290d82428a064c04f046100d60268035004218ac31481f923a903160388fc8806b0034026822300fa013c064804f0576008415184cf006a0b643b740358042013c0f783c3018a00d216cc63f09fe139c17c879b0ef10aee07180210c7e18a488286c106520bfc1848322854718ac907424b80f6473a118c07d0eb508be03e806f1ed103465b0800c809f013c068404d801a088c01c916316c221aa006c04d001a072e30b915c809b01340068e1500fa04ee31591fc826301bc7ec400d801a0134098813b0a2e06f603d84da827704c4026800d1b2e4432098c04d001a209202bd08921aa1034780806d11fa3e82006c02103de0034098813b009a015c1178b4904960a8c26d4131804207bc1188c470466301417c800d027601340e5813123ea427c78f90ed0a0213c420891d08263301418482f9004218e41498ca1188e0b6419d83550ab20aec0de80d7019e04c4076840286ab13f418482f9214e3c9c259832323f50cee27e830905f2427478e84b323d60c8e1e183b085b3072c16c4231804207bc11842d98c56439a118c021001a04ec02681cb0a4a08c48f391f523e2427c8fb8f1f21da14043bf84e710d2167a118c24b04620a8e37d8e090c56474a118c24b09fa47a48f691ef213a3c743bf84e702a60be43198021067608c41948a79051e39aa125d0eb21e643d42fa90ee801b00840f7800c849301f43a2400d87da0034026818f027508be010871303f30f0c062418f80fa177a02bc02103960c3c02b8ae5199e188c2f98322801b04ec026802103de0e04292802107020034125883b05fe105a006c07d001903161aa81f90be500360108381078618cc151828f0ec601bc20e82f9065208bc3118249001a0b9400a834b03560b640c7818906ea076c06280a70b52161a20ec4fd0676))))) (q (q (q (ReplayFast.packedGroup 6 0xaba053c6270076010c256403b8086009c1b580a70086019c00080790c4e02e42088109042a02f433f828300ea01bc7ca8f47039a0bc417c835f24722f8c1c983590102202422a836f0656034c3e3803a817b010c037846f1f2a0b9c7c940b9808617da05bc04305a902a6413912e814f010c252406790e6010c03383e70959025631390a280cf010c439807900de100a021c01310e6010c05381090d9a0f9404a85e9016e13842bb8066814f1b341ab8d790b0634fc32e84a2812b004c02186cd07ca085404a83ff030613240f14095802602e4439802707be1b34084801310e6010c10a8d33004e00ac04a84e10aee05fc30680b91b9a0bb40b983990466030c1f28833039e06c424181bf06a20d8c1d382f90736202406a87c701b202f43138f23214643c48fc8411099502566e682ed02e60e6413a80270186004c69983e5028626f4269833109ae0b942bb8221089e03b4652848302f5010e04a8df70212029c633801302e609d41cc804301520b941628a588087009c0098215008600ac324404382e60e641198275017204240538c67002621cc0218a5906a603641b182f9043a20243e380bd0c4e2fa489740bda1323c643ec90e681530424366830b06a60b82053c11d002621cc2d384f10a26141c36681731b9a09d4266839905da05a40b380a9014e1fd405e411d87ca004c43986cd0c5e251420382ed03c6047418685a706fe16ea05cc0b9012b009c061406782fe14cc0b28bd304aa0224174806704d6025412c40b7802621cc1f285e9021204443fc80b7118a050c135819106be0bb42674191869616ac17280f50141050e08486cd061a131a05ccdf7002621cc1f28191104a4c8c1bd8d331af2160c69f85c30286219c33980b883c7004c20382e910950646009840705da0ba44258013080e0bb41f2810910e61b340c88945061a0b841a881e30b4e0dfe398851102e609d4266864b0cfa0e8c333416799c2059a0c8c3c5002621cc10a81910992169c27885130a0e004c13a84cd13460dfc4b54191837e004c1f28027021221cc366924d09e20d440c884ed06c605fc17c839b0c1a05cc41982330906087406a880901b21f1c27a86271e7242d43ec910289eb42a487b87d91e5113c627080270b1a169a276c01310e60f94926807f0d9a20cc03e850f03fa139c3138cf1245648b485c83a9245d139e9069209109a483a272d0ad0c4e42ea270c8b910ce0f5226bc0a9014a06ac07682e48663042436682e1093216ac198417f804e05fa269c01307ca49340848c3b10e61b3445c80b710ce1f042d983d510f202a20bdc17b01a9010e009826b00860b92264c0271a660d44264802a832306fc08483510aee0642267c2e504d60932264c30b06c5131e1a882e0806b12b408f820b017600d2256c4ad1f790fce1f990e68973005c06781d3155912de0378fca896301bc76444af80f21cda256c06d224d129603c82d489471d743b984f686ef3f24035904c833711ec63d89e703360dda24fc55916bd0e061f1883308f6279c6fe879904f61754294870707010d9e42b81b706ce0aaa173c66305cd04be32f812e86770f9419d44478006111a20fc06f1d9509e613c841e81c31afc07084d2891701f479d44458cbe111421944378cbe122c21b449d80de3b3a24dc47b0f210aee0378ec081fb1b3c208861518ee0e2427c82bb00e243ac14581d301f911162228376891f01bc03c8f90891715ec3c84485936e44c21f3c62707cd11e60368fc488db35947e2446b80fa1c6a234c07d0bc5119e257865287db189c91283ed220e0f44918445180f6449a21fc62723f510363aa86788187103449a85211b86030c62144298f9e40fa20ed1cf08b6474a20ac09b0fca0aaa206c13f1b86310c63a83be8813074c00f814487fb1ea425f43f3817643b21aac35505750f7e8f0862723990f6e3139220839f09c40e743a7843a086c17c827b074d0d3e31a931d02721a7a15dc451069e410a0f1c61903c5038635d80e0823f047c15d418981fe06220cdc60d03350f5601383f2879719746ce4199804e06621aac07506a90eee00b841487630f8c925409d81fe02720d7c6bb035d047e039811e8373003c0dc437b87ca0dea1d1c60708110e568a9800d801a027a173c6bf05cd0cee35f883283cb198c94540db81b6079480f80dd20360cec03e838b20410cee06d869883cb036c80d83f100720cea06dc0db1a46079406d807700720eec8c341e582da0f2a06dc0db03ca0ff21c5c3e304ef198c12fc62d1bd5079603b81e50e9e11ac1df8dc30aa21154944881483cb079406e825f079507960f2809f0961079603b81e500c220ba0f2c27703c90e0692782aa83cb0e0431381e4870301dc8c4427781ba198c13b8381034201bc41543818bba456a0dec3e50cc61fda06dc0db0702009c0de8027087e19fc2c083bf00d6157a1c0c02701b610a213bc6b1089a09dc1df40db80ea036a173c3e52515036e8ad80db0d7e068206dc29d01b9027e04f82e7203a036c80d809f0c4e409c03e86c1081a408219dc61306750b9e173809f07950b9e06d86630c72027c03a83e322b637ac6d140db813e036c01c902481b7027c01c807522c5027e173809f01b61e3a173c09f0e510aee369900c825318e436683e5018102e60f480b7979e168a04fc0b705b6027a05bc075013e) (ReplayFast.packedGroup 6 0x20c047828100f201bc08a80b10296189c7ee414b89ba189c7f98ed301fb10441c440b19fa23f547c58fcb050613ec401809588aa1112047c28100de02c407e808f1fbe115c7bd408f89ba0344313808f18ed00ae02b802b00060004041803b0666025208ac075022902560a580950cc6066c4f38c7b03be16a440c823e829701d403780d513ce1544045885d247e0e02045c29f16be0ff4900402b8056022c85e86272165022e0158083011604040a5408b80ae00ac0378fd71fc23b5c0458f8282970ec40a1c0751b1d04760378f70805700ac02b8041817601bc238402b8082020c02b82d10426047403a8273023204541f18215249a059c0e7802b00de02c403c83f901f90476020808300ea0454109827308f6059c2cb81ce8083010408cc06f1eda189c7b2404180ea010408ac06f01ab3d5c3138f4e8083015c020808305020f8c92680d500f201bc17482ed042a03f43138f95039e00ae1a8802a81fb3b247ea8f7907523f2a06ac06f01633f447688fdb01163dfa020c0830666198c17486b1082a080c2da402b808215940ec81d50055015e02b8de3016102e61788bd2816300ec04180570d8202c4062848f000607341788e8907260d0417c86c101aa0a0c91c8805103602e413040d5807601bc7f640c587c60792058c03b11d6123a02bc057010602c40d880c2818300ec24740b180ae00ec0378d7280af020c05880c50076004c02b803b07c6050c06040c58162030c04140c180ea414a058c03b00de3f3a04ac36702aa052c2058144810700ec10a808301aa02548f391ef017602c436082f1007a07347448005002600441c98fc100da168406291db0c6203048f4811d0c6200f40088f1d039a0be41788601213a479c87581971a4a32ec2e791ec818b3c747e0909d09ba02ec07e40b181aa020c6be809581aa020c04a8115017600f400982a3012a035408a80bb007a004c04180c509ba02ec0e682f11d120e4c1a0803d00261b0401d80b10ec226443768e3304f209c433e864b1111045604a8de3010600ec0d3409581aa020c04a811901aa0454041803b0e3210fc6fb930910b61f4c00980bb02c2344403b89cb1dba23046e68e8320050586984885b106e217492286271e4647842088427156d046604180d500e21b6208ac083007635ac06ac08323b203546f1874a81ab473c01d91d12132475438c849f10b61f4c3a5909902e6373417182ed05d2095412782e51e32391408c807b0d02439c0c9912706a20622041c03b010601f40b080d5216e02ec01e8013045d0356041807d02c20354009803d017605ea06ac08300fa058417886c101aa02ec26e803d039a3a241c9811511120cbc0468824822b01bc04182f100fa058405d8e89039a0e4c01d8215022a3df418b8270822b02ec01e80111d9a07341788e8907261804360811b0c2a065c7ec8631022905ee01e8079169d05860378fcd002623ac3f7413380f241d208acd25197613bc18d87771c6502e61318889065e0232041c17b010602e4009807d022a02ec688813300ea417a099c627022b00ec03e80b9010605ec279920b2156137c00983e1007604cc0b38f2b00ea41446888143249a2d74133855b02c20642041c07d036a0f6c0da817b017201f4041801300fe07f4313807519e2417c0168615082244141c48c77249a007c91684f90c3a04520dac17b017201f400991fd2156482c6fb8f2b00ea373482882e305da0ba40e7813716ba43e403c924d0616168431184c6817302e423441b18c4e00ec37f801307c200ec0a1854c8323054c53a4187820a33020bdc03b00fa05ea0c1c2e904a105ee6ac920682cf0ba4129821082bb01bc7b3413180fa04c20a1c02315c904de26f85cd15c1035601d8248814f1e643c884410bb617f40fa40438f221e642fd81db0baa17bc166403b808600ec05383570b060f6205ec11d21d102de0378f50814f00ec1da80bd008602dc06a80a7071d035602180b7017a00ec462814302ae0e3a05bc0b701aa029e16d803b05e20d7c1a886cd0152010c3fd87e3021208540ae80a705e20d7c1a888730212073430086cd0152009c15a831b032e22241e98e330e721cec3378299026e19642d183a1030e033a0aec04306a9047618b80d9811a163a053c317014e0b9206ac043017a11a205bc03b118a050c0ab80b7007502f601d83b5008602e4313874a8173189c23540b78d9a02a401388c5028618bc0e782e504e2004404686b90ca6057439884210c0e12a4333867c81530bb4669408d840e093c66982e480cf189c7eb403b8076106403380a90086019c01d841908f2189c02184ad00cf00ec20c804300f2019c0378f9481030b94138824c8077010c01d808d016e449c3138081225d02de046803b008602dc03680811f8902de04680430c4e12b2046c0790076019c037808c814f093c1368888811b010c7ca808190e6111c237406780f2189c05b403b8086009c01d80671f1244a48938ef31aaa104402181090d9a073417881b505f20d7c1c9835906de0dcc19582f50dda08cc26a864f043a0d7440480d90fd602341f740678076010c0138dfb0076019c000804302121b341f28215014e02e405e841108de047c0368fc5039a0bc417c835f07260d641b7837306560bd411984eb09d20d740f2827d01b2020406940bd808601b476340b98086)) (q (ReplayFast.packedGroup 6 0x18b42f640958ba63a52046c15306320be416e87d9024e0b8c08b811309b205ba042c2f90c5e1cca019c109006602140468095013204bc173835b00f20f940888135227e3bd489c823505063a54060c805111614dc6e14099812a1afc04c84a480cb051c2b48064812b038c412846b011a04d419d809500fa139c87c40958ff60f9408886bf062e007c0e981eb09f2144c2838169064a1d1c07782f9012604e421d408d87ca00ac00c8277011700ac2154031802e0c94079803081130a74111403380660224314865f067a04aa019c08507ca022401981110c521ed43bc403381121aac04582db0065022e09a82830d5e18a411a920b243e48742f38e9481131b34015829d0031021e0158086810b0a04042408783ca088a042c08507ca04240444085810e23bc1f2802b042a04240a481af010a1e0474a88090f8e01f487c8f2b21562dec20782c7136d0226088846a810f00ac4778109003201f43bc4019803245aa042c2330cca14cc165408388221daa040d20d021e482202dc72f0c5e1af455c87890aae0b2c38e84f904660f5a021c0eb002e12042b8403b85e6010a01acf350d364402015c03b005600d4020c2f113e21b2c178876d0dda00bc6f18947057e0d4c13c8c150e7209c201ac041006a015e1048056806b00ac02080cb0076016c0088085006a00ac0658011010202ec105806681030204015405b80560104042805b00761c6404181210185016e041802b0082032c02d40858106010401d8d6b0056032c06040838056010406584ad00560104040c0cb0949019e03a84ae80b701e403783f8808301046fb805b020a11ba02dc02b00820854040846f03060224138806704aa05cc082808c808300ac32e803b012a004c6e6817305da0ba4119804100b61c64090824f039e0d4c041808501ca11448e74085820a4c8c1c382f90aa2087495d84bc80b7016c41240838d96034202dc041012a05cc1198dcd05d20bb4171801301aa00ac32e810526460d5c17c8121049e073c1c38067010e154410e88090fae020c313807d00b6021485c4083843a202493b808b09ca42ac85490b10b5e41aa020c03b010647cc01d80408107020c41240d1928a002c0434083812a373417482ed02e6004c0158083024200ec01582330216073c03383ec810702540098082812b11bc0158095042a04140688354812b19743658945000a002c04a8c67010e073a06ac02b0cba1b2c610862d0d62002c63380d5000a02540e740d586a61e3456c8d0e81a30d5c6338dc9011902f603381ce812b0ba42fc82dc8103060c633808701010236633932311b20d5c2b282e9073a0c6a043c353061a343a041c16700561b2c01d80a926460c34172824f041e09ac124406786a60c2c44e404384a60832015c0430172010c17886c10d9e00ac041803b1b9a197c0338095010e023405d803d039a3a2417c839301a218b420291df1f7e3c6c84d91e523c601b489485cf0179034631d83ea811b1ef48ee4087812a020c02186c100ce00ac04380bb039a0be43168593011a429c8508ee5214a1714454874c811b020c02185930d82019c3168095017607341788e8907260be401e865f1b9a00ac1f184dd011a104430a83891f8e43cc036831701b21212046cf271e420ab47924087812a010c1788dcd005600ec04186c100ce197c1f1909f23ee3c7c7e184110c5a164c20b91f10efe0ea458490ed007a0734744831706160be41388793111208cc3e5808d0c8e0d742958bc5010e2bca04ac0430056020c360865f012a1ef48e64095805600ec04180431e32474484c91d90d82019c32f862d0b26474c8eb848d075222ac1a2874d05f20732021c08300860824021808300af004c49a805680870344041802b0076010c38c80950022035405d820b0239035606a820b0e8503560828034812b025485186272131025604a865f01aa045408ec62708d904563138e2323c103568e68e230e85025606a91d923a63c6408a87430502475c27d81c3012a12b208ad0e707520a048eb40d587e2030e313828101a9023e08280bb224d015e0618c4302e609d432f8d1100ad010e041813f005600ec0218105011e02ec256408f9f8601b46364043811e010a07dcfc700d6412a021c043005600ec38c80d1010605b419980e58c4e03568f08f2301fa47e2021c02b01060ccc256874308f6010a068c03b005602468f980418c4e4742015c083005624d404180410056004c6888091188605cc13a865f00af039407d40418106030c015c083008208ec015404180820474020802b00ae020c068838b01aa057400181cd05f201bc7b581151edd034601e88eb017604ca020c02b0d82015c04183e3029601040018011018a03540e682f900de01d47eb80d11fc1010602b80410055052e01580570106010400180110716035403a81cd05f20f8c037811901a23d447ed8fdf00f20a0c22b8f8d043e3dec4028445111614da068c4dd00f2052c91c880924ee0a7c25d88bd0aa213e40688f591f2e0dc430281f682973b4407e8ff082333f2c7e88fd5022b0a0c27d81e081ab000c058c1cd05e23a241c981af02ad0106020803c805700ac02b8083022a0044020820a811f0044041825502ce0ccc20a402b80ea01bc06a802b010618c4711861f0106019e1f1881680570464015806f00ce3fd2015c02b00ae) (q (ReplayFast.packedGroup 6 0x41c0938627025e40e2099c3c9013d04ae0a083110f6607fc1b141279a3640ca08fc02b026a036a08ec4d5005e340a08dc62d120a162c2ea8cda80cf019c08f41198c4e46fa08bc06f223d045603a8d1b233d03fe07f840880c300ac03040f18d9203c442984d081e31b242688ca710ce03c2089c4f30a4a340c02289388207040c0be410b837a279c2b9849a81e70be462f40e38fa21b0c07140ed834a0032071c7d104861af41558bef08290386006914a81b30da45f240d58c56036a064c14306ed030630d86190d29023e03a8077233d022e21a8c7308650216036912080b718ac8d540338066402c0358f86806701b4225401d8066007400a833309b500ce00e80150066016c03d808e80b718ac3588307026a18d436391d9239a156436d872f038e103c94290e7031a0c4c0ce809506da1902019c015003a18ac47791d0803b1b1c00a802b0066457c1f1801c806700cc00a802b01b6021431a86c722ba016c8ad80bb2492022c3c4862722ca1cbc0f9871d09f20be4358834e811700ac06d915b01760444075802d084612d4055867f22d202342ac80d880b700ac8ae80850c6a1b1c77d808b0f12456c208862722ca1cbc02d81f30e3a433c27c82f90376420a045c02b1df618d48b4855922b602ec208862700f64a148b2910d012a433a042c02b01ed00ce00a802b05b6458200ec1e522bd005600a862b002a00cc06080c90116021400e83e1030e11d2045c033002a03040648085003a0f840c38ca91049021604280d501150216318826f0c5218c403e8023026a0f8441290ab1e56483c9058105046a17b49048e95100e223c04290f90566074c3b88317241a0c9c0fb4085a4121b04907863108ae15f4042920c81ab18c41f080751bda1b7a064c033002a18a40378fd30d82101423540c18066005401387130d8210140854015806600ac06d80c108ee370c01580c901aa036c05d8d9508ee110c00a40d582da00ac0e440c9805605b4013816a818300ac060803910d5030601580db0066021e1f0863717be11fc67c89bd0d62196c20d4033806618ac04340958bda1cbc0db82ab0d8206740c6831301820cd40ac85b8810f00ac019809501920f8c313917f0d82021a064c02b1c290256019862b0056025403080dd018a036c23d89e70d8e1e642ea849a812b00cc3158094818718bc39780e10a3a13e4288850505f20c9435b81c705a6071204ac0330056037432d809500fa097c00590890056037435882db230a1374063918b01861e2420940c789f622f41c481c308622172061c02b01ba1ac416d918501b6071c20781a3104a2b6c86a80c18d820c4c0c685190932030a04ac02b0a2a00ce019809500ea00ac06d8135042a416c82780c120a60a0482c84fb018e02d482a880308aa370c37540c787c6226c41940c18cbe0cf415340958066022e03e807520a100d6015862901b500ce01a8033020a022c0fc8079020a04d4565913f094a0e3489c884d050244f2045c871006500d6019802b018d00ce019808b026a00d490280c107c6032490180d523fe0a0c0378fcb0222370c7948455046a025206ac03501820f8c331862d06c9032614080c1806a038a040c01f09320b840a7882d03ba0d62025c6b10cb618b408940378c5e183a01ac13501020f8c06480c101aa012c08880ed0236045c1418079006e13ec07986e1006900de141807f01563ccc08a913d1b8608d427c84551d2a07b4404880502a21f1c4458037075e1a2a08bc425243503b609a87a901da0a0c08a80f31dda115c79a41159e6603ce6e182350da903b690d90fb1e5e0bec6e182350e01012e09a80ed076201bc00f802b1faa3f5c7e8811909f60a0c03c82f910063e2c3a3801508aa012c04940ed826a01bc7ea8fd71fa2115c7bc40d5871a18a403783e304ee3f4a060c3e3026a485c90a80d524220a0c0378fcf02223cb411a80c10435035633183e30c5a11ca064c281010304d410a810b010201f4907920d09f611ac06a920909ce032414181e1003e01e440182f90b4211543a3882d012630c42a080ed0a3e0a642e883510f6d0356235810b010201f490684fb026a045408880eb011a188c03c85a101e6074c06a8c690f6e062c180828d0d0503ce075802d0cfe02ac29288f1077203ca08ac08100fa483479582350c5a196c07286b100f243e42d080d10227085c073851e81b323cc1dc86b11281035606c82e081a30d9c0f6408d84ce06e40218586810304d4363807d01020c4c0c6808d0c5e183c19c408d833a1b1c00f818d06da04d418980d1066e18d438d80c301a90206085813500fa1b1c05590f909fa0204904828300de3f3404681110c3a1de4397851d05f20c641c28348811b0a0c27e8135241e396472e8f2b046a18a403c8e950c2220242308459108a1f1c3eb87df24ee02345448c79097e14bc0c24081821601f43638081022a0b8418687790b7a1cbc0894115904a0d2c1a88779035e1cbc08982e4810318d433f90f909fa1b1c37a8f2b046a1de43978081036e103c95e83910e120a92089c257063d036624c80d881e71ac449f40e58a02327c1e88201100e103c22a8244818703ac06c408b80560064061838d01150366072801f01a2056c06c40e5852a0e5c21d40d986b20b941468c6881ab05a442b850d0e4103463fa874706b1030e01585dc8133) (ReplayFast.packedGroup 6 0x378c68f40938fd205d445c4067872a009c8a740638012017c036809a80bf045c7c3404f8042027a022c07d1c19002632e80ed11b24c8c19680cb0d960d5c02280f107ee1d641cf800900620dd41be82c305ee0f2c13c802e806319ec33b84ab16850026991865d06ae1b2c46c832d008a0fdc3ac839f01da0034004831b044e00c446c9323065a10bc365865d0c5a1ebc1a6860b12460bda004c8d926460cb421780450d96197402780090f120d340c782f6809f0f8411b400986ae063446c9323065a10bc32e80ed008a003406586cb020a088c09a811d00120a6417285bd06f202b427980eb01064aa404c892b009e24ca004c223026a0cb432e83cd05ee1db460a84c10eb203ac22782bd0592359c410800901a6018a022c0450cba1b2c3e8802b0196140a022c10518ce2364991832d0026024c05e81730cba03b44a384f3020a319c01586cb06ae4c8c15a92d300ce047402f92c70c6209d401580450a4a37dc5ff8c63178e096c04c40938026041463388d926460cb404981ce81e3197446c9323065a1b2c1ab8105144e1d740e887730eea0bdc07887e30026073a078c357087903b63658357020a05dc2c180f10eb903ae11387170eb1035603e919c819b040418b40c980de3ed205bc06f1f5d02668ce919b1e1a437c30a91a08033068436d801880d70264318826f00d502be31380a5a36612240528095015e015c7db40af80de4692052c07d2349028603e8094813701e47d6406b80d600ca04ac0952359026603f8502806300c42f440958c56454431391c71bc6140a049c6c7061a041a046c03301070444018cdf70061018e1f083e300660a8414d8063125201dc14291c480c7018c8dc845f2379018e231845d2389017e1f283e10225010e06e914e806300c41f1851700f6010c00a83e306850126315839480870f8c018851700f60f8c1f2804922a20f9402483e3103900c602183e5009200c401983e3022900c600a804301b60f8c018813909b6117400a80988063005402180db0e52010c00a80db07c6136c021811f01b600c41f2804907c20f8c031805f016a1e2a031c04301a9017e00a83e500160f8430e91cd23a247641de855923ae2a2c36d809521cd010e02183d3006203ac00782570971010e004803101d6033c0ec800b0c46003c02182df092e0b940d58375158d010e004803101d6033c0ec925f0bc231a4311862107ca0f841f1861d001e0d5c1a5817905ca2e5c56384a109061334338869f02be110420083030e6a0e4439040318c4618841f2804900160f8c30e800f00ce017c1e98497052e0a641ab8043011a018c0188b970316133433881d3019a057c34e83bb0a52242c19781e68063188c03383e500920f4c14b82990086125c0d6803080c7188c03383e500920f4c14b8299008603ac24b800f014a02842db803182f200c40af83bb066a3a3a02fc62300ce0f94024800f00be0a5c172834b03561c54563405f84f618841f280490012002c1f1861d001e0ae415e80f5056e017c03180a501422994207854b095216dc6a78d81064a19dc0eb808301b60a6c0738d4903f60be465787e70d9e1304049809b006601dc8e1409b87ca0054336409387c20f8c049801501320d2427d904b00ee0a2a04cc3e10c2d024e019881d00fa46748d383bd2351020e254832503ae103c13d83e500920f841f1828d0126088c22a83b3105a07ec17c80830136026403e881c813342448cf919d2336468c04c91a681370f845f180150c2d020e2d28be3002a4772033c39b020d012630e80ec808305041848e9d05c9006e008801b048208940a08101061e04f402482e0807700d404f803b0082090c0b98121016d00ee09f812f0136027c000801300ce090c0578cd1024e0f04106803b0bd61a84202835480cf027c00980b70083010404f8067002604fc0978147010618f41f483548107027c00980010266020c037814f01f6054407980c882a3026c823414f813e004c3a140f3813e053c2e28843111e03cc3a6414f82663b72041cebf1eb23d3c0418f44829707341218309048d051e04f806700263d54037904480cf04fc097809f1bc623ac033413f813e30cc3138742824f027c136820511f632d4154412191f60aa410782110bf2151a071c14119e60c4436381e703fe0b8205bc0b72081026e04f8243013e026c09080e3028209c2071c20f0002000c0f7409b8242038c32d809f0fa206a4155809b17de1f94138832b05c904860718639052208ac18a85f081c7196c071809e8083010404f84e30c66371c09f4041813e090c0b987428067049c8178033206a04843138edb025e164c81d86c10082101442285c52061048631580db1bee3d2c037902c813313740cf40418d8222ac0199035017640ec04c903109f618ac06d803d039a001417c883300821c1481b877f2079026681d83e10242026481b41218d8210148198033206a231c05d862b01b60484178903d05be1dfc2ac8740827f189c0974035829e04fc01a812b8256027a09fc13f028e04bc0998035806a00ca09fc14b027d053e0a3812e8297009c04f8141028e18cc12183ab02922b8c29982c08293320421c873c828f04fc0a1c239013d04fe019802b01b604e600a8728825f1a640159039048605cc7ab806f2091041e08284c680671ff406d8127020e015c0194107a05e)))) (q (q (ReplayFast.packedGroup 6 0xbe0078015015d009e00780150d9a0f9432f86250c6602ba00cc3b500ae0172007c2db004e00640078045005e38c431380dd08320292017c3c90099009e00c800f008a1b3401783e52336476407691d705b6474c3bf88830c660604873862504f6140432f859f239d006616d804f006e03b401a86cf008a1b34017802707ca47648e991d70efe220c31990e70c4a140432f91cf05fa167c43e8018809f189c01a4037806a003c4144035801e00d4052800f0d9a38c40448de31f5a01b4038911f076a025201ac045006a037402780370f29011e04f8863010100de31591d3213203b48eb802f23b2011436688830c66439c08e8501064100d607686cd004e05040a3814900aa2b8c2998104801f00dc17c802b008a0b6c06e8215015a00ac02282db01ba18ac01791d323b2003c023803500b2475c14083dc80b3474c0228059083a0ed40784059805e4764022827f21ce1ec413d80bf01e1011e9398463050e2014069888b0d0a475a007c02b008a0b6c06e862b008e3c641f2807f0106003c09e808b0f09011e015804505b60374315802f005a08d410e8809100e2114447805923a647640338047224e0ed43fd91cf018601dc19191d7006a13e40038383075a439a023c02f23b20b6c8e9804500f601cc8e78035050201948eb8047000e439a02cc02b00b2011201bc093008a00ac10a82db01ba02b4015804505b6037401786fb005e0d8c16d80370056011406e862b06c60d0410a804523a6475c04d8035016a118c41f847d1119026e84c807f06c61b3408c87a1008a00bc1f28083024e0ea48738103003e0e943fa80ff06b1022e013865f089a370c1da808b094e028a049c04500560b6c06e862b00cf12b41da83dc80b3026c06e4045808a00ac013801522ba085405340458d9a019c022805901260ed404686910225024e02c8067008a024c02e82d90225017604f8083010203b4366802f01d6051427082ff061215a421783b7005e01740ca835e8103013c04f86cd005e0c3c04081448127011403380ed028e015c06a80eb0c3223a202cc067008a30cc2118067008a04a407686cd013e013c02c80e9011a024c07a80a9869602a4067828902ae0bfc09540cf804e033c06b80ef063a066207ac6cd011a0f0c09940e98846009c3cf408181da1b3401780270f4a0c3c09c808102060334177836301d206fc1ac405980ce009c0948155044501160338027008a0162075c02f09e102a636b89a907a9024e04687a5061e218c0e9825d023207c2018c6cd011a00bc0a080a9047209c411e82e50062083472f88e901260af4624408d86a203e2018c0eb005e08e436680a9028203b4138823d041a024c270808d0ada00c422986190cfa04742f5822c81d71b3405481410002008401281e90fc60964138823d041d016607583b500b103ae01380f50b4203ac322911081eb025c01387b881d7197c06ac6cd0fa1011e32f80470ecd030603e80ea80cf009c03380c101d6197c02b833d01ea3ec2060c02701a9029e315813e80cb01941df409d88aa029a023c103008d016601381311c1d00ee03a803a805f00bc060865d0d9201643e8802b015d00be1f28535005e13a402c809d0676042c09187c5078d02762bf810111c60272085c00908dd030602c865d0d921f4402c802b0012043202cc0c10c560bac09a919b00b201fc05b4059818204d4175810b1f5e1b8c04a800900f60162085c62b01831b24044c0270111027601784e90eda0f946e3857f0892030409140598a2e1b8c7c3404788ca042c02380650a0e119401386cd01020c3c0568222808f02742b4857300ca04bc00881510a0e197c23286cd0cce01640408883061609c433d8677085a011c35c82990a59055e144828f05c9055601386aa82a7036c4f380dc8297052c06d415188ca042a032c57300c9053e008811482970e3406e41118042044205fc7fb0d7e040c6188c69059e144c2bb80be82731b5c2898138827f009c8e68015235504ee010829319a1019e01384b500cd044e013813b22f1016636681130602141c02c40f9861203e2046c5ff0c1a04fa033c05b00cd000e001808c81d3000c074401980060062058c0030161051e001814a8187000c061414580060d82040c003010104fe001817e827b000c21440a78006029a02cc00300b104e600181ea8267000c2de412f80060ec2095c0030431048e0018122824f000c3e741218006147208fc0030d49047600183288233000c24c41178006073201ec00300790456001820a8227000c0b24111800630ea084c0030f55041600187f08107000c041410180062da207dc003028903e600182e0810b02147d740f580da448a059c0b3236d00de35d803681e72b3421b40f1894a12b2076c3cf025503ae0158094807f05c4013803e81a71aec0d940b3816618ac8ac805701a63eea059c0b30129034e03791a88197000c68840bd801a453a05dc07d1e1902ce03e91a880173cdc03e8f1a800f0bec28086088007042400380030196041405980bb00160432059c00b017a02cc08480791a6102ce08480b28197130c00640bd8212002c8d080b399e60032005c01500560424059862b002a0414893810923a204041f9862923aa1b0409a91d9001620cc8e980f923ae164c125408d80de01d40468fae815b18a4052809b802a1b6a04cd1ab0232) (ReplayFast.packedGroup 6 0xc06580da8003001400380030002036c01c91630c5a20cc358865b002200243138bdf08fe1c448b280e70d3a165c5c640118002000c01c91630cb6001400b9083000e13740639167136e368a000c0130022000400f8023848618cc62f8cd1028200dc0a383ab0bd60bb4022401f8056005c00390911e1a3eb426e806b001210443138389014a02c48d34017801e000c8b0802b2342051c0078090800f003c8e88003000e466c015915a800f003c003800d003e3c6400b90e7213213fc011800118be0be4259803123a9008e007800d0486426400b90e7000e3c642618211007a00a417191d5026e002200fc00f001a038c8eb40038c56007c1ee862b005e003c0168009000607f4006801907c6008c00f81350c563ef48ec8f19046a1b6c01291d700da13ec01391270b8e439a016c02d0c5602ac017c01f0e8500b63158269207d000e007802d003e07f4006802f0c561d0c05686c105021014001402f803e18ac1ee402383fa00ba00fc00f03fa003400c81350c56476400f8009006a475c011903f00ee473c418811f1b861dfc1438f1908aa07041824023801e18ac01a91d7003e00241f081fd005e1b6c0068019026a476403f80df0106008c09391cf046a103403d90e70a2e1dc4066808703a607dc0b491d30cd203ea01ac00f003e002431883e103fa1b6c315800d003204d403f814d0e5e164c08790e7239e01dc84c903f027a008c11a857d05f2048200fc00f03fa00bc36d862b001a006409a91d9003e40fc01a91d70b261e1201ac3bd0069007e00781fd001a006401786db0c5604d48ec80831e3208d401291d709f6009c873801f000a1b0441991d30bea00d621291ce804f124c072877f23a5007e007862b03fa00bc36d8083004a475c0068019026a476400f812f239e17d4243809d23a5009600781fd001a006478c813523b21aec317872f0b26473c2ac802509aa1bbc013840f250a036487384f906261c82013c00f001a199470081c6804b003c31781fd001a006411a83f100f64c2428b885d248a48fc182821d04f60be4427872102b213e41c881b7064500663158019024a025200cc62b004e009400480191b860efc22a855105024a248da40278c563ebc037919a804b009404a807d1c610096314823b0149006600785a4801701bc7b040098012003c00c800b001a016a00cc019004a04c40158c3301310096015919d0032476c12181731c1900660158019004a051c8ce40258032051c01580191bc6158a00cc057004a189c00c402580ae0d1c8f04019896e473200bc025004d002e00780bc8013005401581ca800f003c02640038012001c1e48002800f003c0068003800e002404180030a0500260078007001200342b38ef88013001c001800901760252004c0170006002c00480350032138c08885c8806b04ec7a1400980123cfc03e8f248013008400c8009004f0c3c62f4019804202ac27183c3004e130c0888f2b05f20064773400989f617d422d85c100122a2c65f85511086172403e888f02223c9c1328ef280133ba40048eee802f003c0038003002e122c78f4017801e005c8d78049001e46bc00dc0b9015d005e007800d0022060c00b824100362fdc5568157008208a2003c003002a00ac01a800701060cfc01fc02b0c5603da01ac01507ba020c78c4003800600d401f801500561cb201fc3e3007e053c78b8f25022201bc76a403f801e00346d34035800600fc023804f006a003c00686270c5602941c580dc806b011c27d8051006a004c008805309ba189c45e80a510ba1b0408b80c51146018c17c8f150e0a1dfc059405380223b8a028c3e301560f0c08483c9004e044417c801905763b9200cc2430c6613ec26e88bd10ba4914451812d0e061c9c57180550032103c1d0854b0a860fd44e98bad14e612541588d56809f003c1f1804f1e263c7c00681110939013e007811500220122026c3c90019011e00783e3008e3c4478d800d0222107a023c00f022a00440068d1e807f000c01580151a4200540158003005e0184015803f101218ac1c080dc807f211493b82d6800f005401587a68007000c00a8047007e001c8e6403f801e4742003c4fb00c20054015821507c6456c01f91d91e32049c715811500da449c0268809115602b41c086c123a61d34034800705f21c9c873810701fe04ac02980510d721962026c4fb108a49dc66b83fb117a12fc29784910b7e16544244003801e013408a8011001a000c8cd404d801e0f8c7878f19001a04442584047808e3ccc0078115236a00440064047802a475a022c273041900de00780e3001900d601e80ae8063003c0a3800c805f003c34740278042317a00cc3c915c61084121863308ce2b8a007c0450032009c262814701ba18ac01783dd001e00be00c82d9004d003e0078825004e03b400c81470286020c0238021098a1b3407a808d0151009e00780150142009c0078015076a01e402f4027876a003c00a8045006201e42f24019803203b40078015006a0a0404a4019805e003c00c802708d500be00c8027005e00d43bc8c3322d900d603e800e805f00640078015014100660138045005e00d400c80ad006100d60078015012e3eba018c057029500be32f80270d9a0f9403f86250c660ed400780150109009e02282db004e00bc441862b01ba090c07581730061)) (q (ReplayFast.packedGroup 3 0x442a003c095001e197c1f180db001a189c71180a50012010c0a98c7b117e1ac400785a902350016007800d0c4e0294007865f01b600347118593008611ec0794003802a00060018001007a001c31380030056000405284c31b1209d4010846c8007001c0d0800f000a0024003801100063bec208823101b6038400b86c10026459c66b8843108e223c94c80c50096175c6cb90cf01a24432009c00f00060014118801d01c100460078001000e000c00880e101b6020c08a803f22bd004601580070792006a002c001000a058c002802b002200cc04780050056004c02b8fac80270014015806a8023000406540058002) (q (ReplayFast.packedGroup 2 0x3040004007800a00ac31380a500ae001c000802b0015001e004865f0056388c00380328013197c1f189b70012003c0008057005603240158057000e00cc0a7800109ba01bc76280fd1f71001e03a8000800b003c0008003001a02840078007001a000c002914c800f003c0068003229a001c007800d00f6) (ReplayFast.packedGroup 1 0xc002801900010016002800f001900160fe80018002001c002803b0042008a003c001000a00ac003800900ae0282004c001005602da003c005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33952 : (runProg 6 (evenMask 217) (s33952,get4 s33952 0) p33952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h74 h85 h89 h98 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s33952 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3498,Z7054,(R u65 Z19 65)⟩,⟨(R (R Z904 u2 2) u17 17),Z4919,(R Z7738 u98 98),(R (R Z904 u2 2) u17 17)⟩,⟨Z1800,Z5568,Z1800,Z1800⟩,⟨(R u112 Z2475 112),Z6396,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u5 Z249 5),Z3760,(R Z7202 u74 74),(R u5 Z249 5)⟩,⟨Z1160,Z5056,Z1160,Z1160⟩,⟨Z2023,Z5767,Z2023,Z2023⟩,⟨Z2795,Z6590,Z2795,Z2795⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4072,(R Z7361 u98 98),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1389 89),Z5174,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2209,(R Z6034 u74 74),Z2209,Z2209⟩,⟨(R (R Z3021 u51 51) u57 57),Z6798,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z654,Z4773,Z7537,Z654⟩,⟨(R u32 Z1574 32),Z5333,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2339,(R Z6208 u74 74),Z2339,Z2339⟩,⟨Z3223,Z6930,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,Z7087,(R u65 Z126 65)⟩,⟨Z967,Z4936,Z7773,Z967⟩,⟨(R Z1866 u98 98),Z5603,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2516 113),Z6442,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z294 u69 69),Z3832,(R (R Z7234 u74 74) u85 85),(R Z294 u69 69)⟩,⟨(R Z1200 u85 85),Z5072,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2058 112),Z5832,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2836,Z6641,Z2836,Z2836⟩⟩,⟨⟨Z522,Z4228,(R Z7413 u98 98),Z522⟩,⟨(R u32 Z1420 32),Z5202,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2237,Z6070,Z2237,Z2237⟩,⟨Z3049,(R Z6825 u85 85),Z3049,Z3049⟩⟩,⟨⟨Z688,Z4810,(R Z7571 u85 85),Z688⟩,⟨(R u96 Z1606 96),Z5380,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2361 48),Z6261,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6951,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z173,Z3645,(R Z7109 u85 85),Z173⟩,⟨Z1018,Z4970,Z1018,Z1018⟩,⟨(R Z1948 u54 54),Z5692,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u116 Z2659 116),(R Z6480 u85 85),(R u116 Z2659 116),(R u116 Z2659 116)⟩⟩,⟨⟨Z332,Z3868,(R Z7295 u85 85),Z332⟩,⟨(R u96 Z1241 96),Z5111,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,Z5865,Z2110,Z2110⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z6714 u74 74),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z557,Z4696,Z7458,Z557⟩,⟨Z1466,Z5228,Z1466,Z1466⟩,⟨(R u112 Z2275 112),Z6118,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3108,Z6866,Z3108,Z3108⟩⟩,⟨⟨Z736,Z4861,Z7603,Z736⟩,⟨(R u96 Z1643 96),Z5453,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),Z6314,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3341,(R Z6974 u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z189,Z3703,Z7150,Z189⟩,⟨(R (R Z1064 u17 17) u53 53),Z5005,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1994,Z5731,Z1994,Z1994⟩,⟨(R u113 Z2718 113),(R Z6541 u98 98),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z366,Z3885,Z7323,Z366⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5145,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2155,Z5978,Z2155,Z2155⟩,⟨Z2976,Z6740,Z2976,Z2976⟩⟩,⟨⟨(R Z612 u74 74),Z4746,(R Z7505 u85 85),(R Z612 u74 74)⟩,⟨(R u32 Z1523 32),Z5266,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2316,Z6164,Z2316,Z2316⟩,⟨Z3158,(R Z6904 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z770,Z4899,(R Z7657 u85 85),Z770⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5537,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2436 112),(R Z6362 u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3430,Z7008,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,Z7068,(R u65 Z27 65)⟩,⟨Z926,Z4923,(R Z7744 u98 98),Z926⟩,⟨Z1814,Z5574,Z1814,Z1814⟩,⟨(R u112 Z2479 112),(R Z6402 u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z262,Z3764,(R Z7207 u74 74),Z262⟩,⟨Z1180,Z5060,Z1180,Z1180⟩,⟨Z2027,Z5788,Z2027,Z2027⟩,⟨(R (R Z2808 u51 51) u53 53),Z6600,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4148,Z7395,(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1397 89),Z5183,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2223,Z6042,Z2223,Z2223⟩,⟨Z3030,Z6804,Z3030,Z3030⟩⟩,⟨⟨(R Z665 u69 69),Z4778,Z7543,(R Z665 u69 69)⟩,⟨(R u32 Z1578 32),Z5353,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2343,Z6236,Z2343,Z2343⟩,⟨Z3248,(R Z6934 u85 85),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,Z7093,(R u65 Z130 65)⟩,⟨(R Z983 u81 81),Z4948,Z7800,(R Z983 u81 81)⟩,⟨(R u5 Z1880 5),Z5652,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z6454 u85 85) u98 98),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨(R Z298 u69 69),Z3855,(R (R Z7248 u74 74) u98 98),(R Z298 u69 69)⟩,⟨(R u32 Z1209 32),Z5080,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2067 112),Z5837,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2840,Z6649,Z2840,Z2840⟩⟩,⟨⟨(R Z535 u9 9),Z4392,(R Z7425 u85 85),(R Z535 u9 9)⟩,⟨(R u32 Z1431 32),Z5208,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2241,Z6088,Z2241,Z2241⟩,⟨Z3075,(R Z6839 u98 98),Z3075,Z3075⟩⟩,⟨⟨Z697,Z4825,(R Z7577 u85 85),Z697⟩,⟨(R u32 Z1627 32),Z5395,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2376 112),Z6286,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6957,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z177,Z3656,(R Z7115 u85 85),Z177⟩,⟨(R u116 Z1024 116),Z4974,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u118 Z1958 118),Z5697,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u116 Z2671 116),(R Z6485 u85 85),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z336,Z3873,Z7303,Z336⟩,⟨(R u96 Z1247 96),Z5117,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2125,Z5872,Z2125,Z2125⟩,⟨(R u113 Z2936 113),(R Z6721 u98 98),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z561,Z4733,Z7483,Z561⟩,⟨(R Z1489 u25 25),Z5236,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2285 112),(R Z6124 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3126 u53 53) u57 57),Z6887,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z740,Z4866,Z7615,Z740⟩,⟨(R u96 Z1647 96),Z5501,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),Z6324,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3392,(R Z6981 u85 85),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z193,Z3710,(R (R Z7176 u74 74) u85 85),Z193⟩,⟨(R Z1121 u54 54),Z5015,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2004,Z5741,Z2004,Z2004⟩,⟨(R u118 Z2764 118),(R Z6557 u98 98),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z379,Z3984,(R Z7334 u85 85),Z379⟩,⟨(R u89 Z1335 89),Z5149,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2165,Z5994,Z2165,Z2165⟩,⟨Z2991,Z6764,Z2991,Z2991⟩⟩,⟨⟨(R Z617 u74 74),Z4751,(R Z7511 u85 85),(R Z617 u74 74)⟩,⟨(R u32 Z1534 32),Z5291,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2326,(R Z6177 u74 74),Z2326,Z2326⟩,⟨(R Z3182 u54 54),(R Z6909 u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z775,Z4904,(R Z7663 u85 85),Z775⟩,⟨(R u50 Z1724 50),Z5543,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u48 Z2458 48),Z6368,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3437,Z7014,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3510,Z7073,(R u65 Z64 65)⟩,⟨(R (R Z933 u81 81) u114 114),Z4928,(R Z7750 u98 98),(R (R Z933 u81 81) u114 114)⟩,⟨Z1822,Z5579,Z1822,Z1822⟩,⟨(R u112 Z2483 112),Z6413,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z285,Z3824,(R (R Z7215 u74 74) u85 85),Z285⟩,⟨Z1192,Z5064,Z1192,Z1192⟩,⟨(R u48 Z2035 48),Z5815,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2816,Z6616,Z2816,Z2816⟩⟩,⟨⟨Z478,Z4168,Z7402,Z478⟩,⟨(R u89 Z1401 89),Z5188,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2227,Z6050,Z2227,Z2227⟩,⟨Z3037,Z6809,Z3037,Z3037⟩⟩,⟨⟨(R Z670 u69 69),Z4785,Z7549,(R Z670 u69 69)⟩,⟨(R u32 Z1582 32),Z5361,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2347,Z6244,Z2347,Z2347⟩,⟨Z3258,Z6939,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z159,Z3618,Z7098,Z159⟩,⟨(R Z988 u81 81),Z4957,Z7830,(R Z988 u81 81)⟩,⟨(R Z1919 u69 69),Z5679,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6458 u85 85),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z308,Z3859,(R (R Z7255 u74 74) u98 98),Z308⟩,⟨(R u32 Z1218 32),Z5087,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),Z5852,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u118 (R u116 Z2867 116) 118),Z6697,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z541,Z4512,(R Z7432 u85 85),Z541⟩,⟨(R u96 Z1445 96),Z5215,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),Z6098,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u116 Z3086 116),(R Z6845 u98 98),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z717,Z4839,(R Z7593 u98 98),Z717⟩,⟨(R u32 Z1633 32),Z5401,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2386 112),Z6294,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3322,Z6962,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z181,Z3665,(R Z7129 u98 98),Z181⟩,⟨Z1029,Z4981,Z1029,Z1029⟩,⟨(R u118 Z1970 118),Z5706,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z6492 u85 85),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨(R Z348 u69 69),Z3877,(R Z7310 u98 98),(R Z348 u69 69)⟩,⟨(R u89 Z1286 89),Z5132,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2134,Z5956,Z2134,Z2134⟩,⟨(R u50 Z2957 50),Z6727,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z565,Z4737,Z7493,Z565⟩,⟨(R u89 Z1504 89),Z5252,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2295,Z6133,Z2295,Z2295⟩,⟨Z3143,Z6892,Z3143,Z3143⟩⟩,⟨⟨Z749,Z4882,(R (R Z7645 u85 85) u98 98),Z749⟩,⟨(R u96 Z1651 96),Z5513,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2428 112),Z6345,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3399,(R Z6997 u98 98),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3733,(R Z7189 u74 74),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1138,Z5028,Z1138,Z1138⟩,⟨Z2013,Z5745,Z2013,Z2013⟩,⟨(R u118 Z2776 118),(R Z6564 u98 98),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z385,Z4028,(R Z7340 u85 85),Z385⟩,⟨(R u89 Z1342 89),Z5155,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2185 u74 74),Z6004,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z2997 u114 114),Z6779,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z622,Z4763,(R Z7527 u98 98),Z622⟩,⟨(R u96 Z1548 96),Z5304,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2331,(R (R Z6193 u74 74) u98 98),Z2331,Z2331⟩,⟨Z3191,(R Z6916 u74 74),Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4909,(R Z7669 u85 85),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,Z5558,Z1765,Z1765⟩,⟨(R u48 Z2465 48),Z6374,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3455,Z7032,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3519,Z7082,(R u65 Z116 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z4932,(R Z7763 u98 98),(R (R Z957 u3 3) u17 17)⟩,⟨(R u116 Z1852 116),Z5583,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2511 113),Z6420,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z289,Z3828,(R (R (R Z7228 u74 74) u85 85) u98 98),Z289⟩,⟨(R Z1196 u85 85),Z5068,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2045 48),Z5827,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2823,Z6622,Z2823,Z2823⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4212,Z7408,(R (R Z484 u2 2) u9 9)⟩,⟨Z1406,Z5194,Z1406,Z1406⟩,⟨Z2231,(R Z6062 u98 98),Z2231,Z2231⟩,⟨Z3044,(R (R Z6819 u85 85) u98 98),Z3044,Z3044⟩⟩,⟨⟨Z678,Z4795,Z7566,Z678⟩,⟨(R u96 Z1602 96),Z5374,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2351 48),(R Z6253 u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3262,Z6946,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3633,Z7104,(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1014 u52 52),Z4961,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1924,Z5685,Z1924,Z1924⟩,⟨(R u113 Z2614 113),(R Z6464 u85 85),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u5 Z315 5),Z3863,(R Z7269 u74 74),(R u5 Z315 5)⟩,⟨(R u96 Z1232 96),Z5100,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5859,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R u118 (R u116 Z2879 116) 118),Z6706,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z547,Z4652,(R Z7449 u98 98),Z547⟩,⟨(R u96 Z1452 96),Z5224,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),Z6112,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u116 Z3093 116),Z6853,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z721,Z4854,Z7597,Z721⟩,⟨(R u32 Z1638 32),Z5407,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2390 112),(R Z6304 u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3333,Z6969,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z185,Z3680,(R Z7135 u98 98),Z185⟩,⟨Z1036,Z5001,Z1036,Z1036⟩,⟨Z1983,Z5724,Z1983,Z1983⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6537 u98 98),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z353,Z3881,Z7317,Z353⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5139,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2143,Z5966,Z2143,Z2143⟩,⟨(R u50 Z2963 50),Z6734,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z591,Z4742,Z7500,Z591⟩,⟨(R Z1516 u85 85),Z5261,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2312,Z6142,Z2312,Z2312⟩,⟨Z3153,Z6899,Z3153,Z3153⟩⟩,⟨⟨Z764,Z4888,(R (R Z7651 u85 85) u98 98),Z764⟩,⟨(R u96 Z1655 96),Z5528,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),(R Z6353 u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3422,Z7001,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z3741,(R Z7194 u74 74),(R u5 (R u1 Z211 1) 5)⟩,⟨(R Z1142 u85 85),Z5046,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2018,Z5751,Z2018,Z2018⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6570,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z403,Z4056,(R Z7354 u98 98),Z403⟩,⟨Z1360,Z5165,Z1360,Z1360⟩,⟨Z2189,Z6022,Z2189,Z2189⟩,⟨Z3006,Z6793,Z3006,Z3006⟩⟩,⟨⟨Z647,Z4768,Z7531,Z647⟩,⟨(R u96 Z1558 96),Z5309,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2335,(R Z6200 u74 74),Z2335,Z2335⟩,⟨(R u118 Z3202 118),(R Z6922 u98 98),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4913,(R Z7685 u85 85),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5563,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z6389,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3465,(R (R Z7043 u74 74) u98 98),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R Z7056 u85 85),(R u65 Z21 65)⟩,⟨Z920,Z4920,(R Z7739 u98 98),Z920⟩,⟨Z1809,Z5570,Z1809,Z1809⟩,⟨(R u112 Z2476 112),Z6397,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u5 Z251 5),Z3761,(R (R Z7203 u74 74) u85 85),(R u5 Z251 5)⟩,⟨Z1161,Z5057,Z1161,Z1161⟩,⟨Z2024,Z5772,Z2024,Z2024⟩,⟨Z2796,Z6594,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z447 65),Z4080,Z7367,(R u65 Z447 65)⟩,⟨(R u89 Z1390 89),Z5177,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2217,(R Z6036 u74 74),Z2217,Z2217⟩,⟨(R (R Z3023 u51 51) u57 57),Z6799,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z656,Z4774,Z7538,Z656⟩,⟨(R u32 Z1575 32),Z5338,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2340,(R Z6221 u74 74),Z2340,Z2340⟩,⟨Z3234,Z6931,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,Z7088,(R u65 Z127 65)⟩,⟨Z968,Z4941,Z7775,Z968⟩,⟨Z1871,Z5610,Z1871,Z1871⟩,⟨(R u113 Z2518 113),Z6444,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z295 u69 69),Z3852,(R (R Z7235 u74 74) u85 85),(R Z295 u69 69)⟩,⟨Z1201,Z5076,Z1201,Z1201⟩,⟨(R u112 Z2061 112),Z5833,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2837,Z6642,Z2837,Z2837⟩⟩,⟨⟨Z531,Z4236,Z7414,Z531⟩,⟨(R u32 Z1425 32),Z5203,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2238,Z6074,Z2238,Z2238⟩,⟨Z3050,(R Z6826 u85 85),Z3050,Z3050⟩⟩,⟨⟨Z689,Z4819,(R Z7574 u85 85),Z689⟩,⟨(R u96 Z1607 96),Z5390,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2362 48),Z6262,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6952,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z174,Z3647,(R Z7110 u85 85),Z174⟩,⟨(R u116 Z1019 116),Z4971,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1950 u54 54),Z5693,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u116 Z2662 116),(R Z6481 u85 85),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z333,Z3869,(R Z7297 u98 98),Z333⟩,⟨(R u96 Z1242 96),Z5113,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2113,Z5868,Z2113,Z2113⟩,⟨(R u113 Z2930 113),Z6716,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z558,Z4716,Z7461,Z558⟩,⟨Z1475,Z5231,Z1475,Z1475⟩,⟨(R u112 Z2279 112),Z6120,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3109,Z6879,Z3109,Z3109⟩⟩,⟨⟨Z737,Z4862,Z7605,Z737⟩,⟨(R u96 Z1644 96),Z5459,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),Z6316,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3351,(R Z6975 u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z190,Z3704,Z7151,Z190⟩,⟨Z1095,Z5006,Z1095,Z1095⟩,⟨Z1996,Z5732,Z1996,Z1996⟩,⟨(R u113 Z2719 113),(R Z6542 u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z374,Z3886,Z7325,Z374⟩,⟨Z1307,Z5146,Z1307,Z1307⟩,⟨Z2156,(R Z5981 u85 85),Z2156,Z2156⟩,⟨Z2984,(R Z6751 u74 74),Z2984,Z2984⟩⟩,⟨⟨(R Z613 u74 74),Z4747,(R Z7508 u85 85),(R Z613 u74 74)⟩,⟨(R u32 Z1531 32),Z5267,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2317,Z6168,Z2317,Z2317⟩,⟨(R Z3179 u54 54),(R (R Z6905 u74 74) u85 85),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z771,Z4900,(R Z7658 u85 85),Z771⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5538,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2437 112),(R Z6364 u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3433,Z7009,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3506,Z7069,(R u65 Z32 65)⟩,⟨(R Z930 u81 81),Z4924,(R Z7745 u98 98),(R Z930 u81 81)⟩,⟨Z1815,Z5575,Z1815,Z1815⟩,⟨(R u112 Z2480 112),(R Z6404 u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z263,Z3821,(R Z7211 u74 74),Z263⟩,⟨Z1181,Z5061,Z1181,Z1181⟩,⟨Z2028,Z5795,Z2028,Z2028⟩,⟨(R (R Z2810 u51 51) u53 53),Z6601,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z471,Z4152,Z7398,Z471⟩,⟨(R u89 Z1398 89),Z5184,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2224,Z6044,Z2224,Z2224⟩,⟨Z3031,Z6805,Z3031,Z3031⟩⟩,⟨⟨(R Z666 u69 69),Z4779,Z7544,(R Z666 u69 69)⟩,⟨(R u32 Z1579 32),Z5356,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2344,Z6238,Z2344,Z2344⟩,⟨Z3251,(R Z6936 u98 98),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z139,Z3615,Z7094,Z139⟩,⟨(R Z984 u81 81),Z4950,Z7812,(R Z984 u81 81)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5658,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R (R Z6455 u85 85) u98 98),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩⟩,⟨⟨Z300,Z3856,(R (R Z7249 u74 74) u98 98),Z300⟩,⟨(R u32 Z1210 32),Z5081,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),Z5842,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2862 u52 52) u54 54),Z6690,(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4396,(R Z7426 u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5211,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2243 48),Z6090,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3077 u52 52),(R Z6840 u98 98),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z705,Z4828,(R Z7588 u98 98),Z705⟩,⟨(R u32 Z1629 32),Z5396,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2377 112),Z6288,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6958,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z178,Z3658,(R Z7116 u85 85),Z178⟩,⟨(R u116 Z1025 116),Z4975,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1959,Z5701,Z1959,Z1959⟩,⟨(R u116 Z2672 116),(R Z6486 u85 85),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z344,Z3874,Z7304,Z344⟩,⟨(R u89 Z1281 89),Z5122,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2128,Z5938,Z2128,Z2128⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6722,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z562,Z4734,(R Z7489 u85 85),Z562⟩,⟨(R u89 Z1498 89),Z5237,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2286 112),(R Z6129 u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6888,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z742,Z4875,Z7616,Z742⟩,⟨(R u96 Z1648 96),Z5505,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),Z6336,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3394,(R Z6992 u98 98),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3712,(R (R Z7178 u74 74) u98 98),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1133,Z5016,Z1133,Z1133⟩,⟨Z2007,Z5742,Z2007,Z2007⟩,⟨(R u118 Z2770 118),(R Z6558 u98 98),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z380,Z3992,(R Z7335 u85 85),Z380⟩,⟨(R u89 Z1337 89),Z5150,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2168,Z5996,Z2168,Z2168⟩,⟨(R Z2993 u114 114),(R Z6767 u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z618,Z4757,(R Z7522 u98 98),Z618⟩,⟨(R u32 Z1535 32),Z5292,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2327,(R Z6178 u74 74),Z2327,Z2327⟩,⟨(R Z3184 u54 54),(R Z6913 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z777,Z4905,(R Z7664 u85 85),Z777⟩,⟨(R u50 Z1726 50),Z5547,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u48 Z2460 48),Z6370,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3439,Z7015,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3512,Z7074,(R u65 Z67 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z4929,(R Z7751 u98 98),(R (R Z934 u81 81) u114 114)⟩,⟨(R Z1843 u52 52),Z5580,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2484 112),Z6414,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z286,Z3825,(R (R Z7217 u74 74) u98 98),Z286⟩,⟨Z1193,Z5065,Z1193,Z1193⟩,⟨(R u48 Z2038 48),Z5816,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2817,Z6617,Z2817,Z2817⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4172,Z7403,(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 Z1402 89),Z5189,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2228,(R Z6053 u85 85),Z2228,Z2228⟩,⟨Z3038,Z6811,Z3038,Z3038⟩⟩,⟨⟨Z671,Z4789,Z7550,Z671⟩,⟨(R u96 Z1599 96),Z5362,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2348,(R Z6245 u85 85),Z2348,Z2348⟩,⟨Z3259,Z6942,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z160,Z3619,Z7099,Z160⟩,⟨Z989,Z4958,Z989,Z989⟩,⟨(R Z1920 u69 69),Z5681,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z6460 u85 85),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z309,Z3860,(R (R Z7256 u74 74) u98 98),Z309⟩,⟨(R u32 Z1219 32),Z5091,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),Z5855,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u118 Z2870 118),Z6700,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z542,Z4528,(R Z7444 u98 98),Z542⟩,⟨(R u96 Z1446 96),Z5216,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),(R Z6104 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u116 Z3087 116),(R Z6846 u98 98),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z718 u74 74),Z4843,(R Z7594 u98 98),(R Z718 u74 74)⟩,⟨(R u32 Z1634 32),Z5402,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2387 112),Z6300,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3324,Z6963,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z182,Z3672,(R Z7130 u98 98),Z182⟩,⟨(R u116 Z1030 116),Z4992,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1972 u98 98),Z5707,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z6533 u98 98),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨(R Z349 u69 69),Z3878,Z7311,(R Z349 u69 69)⟩,⟨(R u89 Z1292 89),Z5134,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2135,Z5958,Z2135,Z2135⟩,⟨Z2958,Z6728,Z2958,Z2958⟩⟩,⟨⟨Z567,Z4738,Z7494,Z567⟩,⟨(R u89 Z1505 89),Z5254,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2301,Z6136,Z2301,Z2301⟩,⟨Z3146,Z6893,Z3146,Z3146⟩⟩,⟨⟨Z761,Z4883,(R (R Z7648 u85 85) u98 98),Z761⟩,⟨(R u96 Z1652 96),Z5520,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),Z6348,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3412,(R Z6998 u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3735,(R (R Z7190 u74 74) u85 85),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u118 Z1139 118),Z5036,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2014,Z5746,Z2014,Z2014⟩,⟨(R u118 Z2780 118),(R Z6566 u98 98),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z386,Z4032,(R Z7341 u85 85),Z386⟩,⟨Z1348,Z5156,Z1348,Z1348⟩,⟨(R (R Z2186 u74 74) u98 98),Z6014,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R Z2998 u114 114),(R Z6781 u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z628,Z4764,(R Z7528 u98 98),Z628⟩,⟨(R u96 Z1549 96),Z5305,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2332,(R (R Z6194 u74 74) u98 98),Z2332,Z2332⟩,⟨(R u118 Z3192 118),Z6917,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4910,(R Z7670 u85 85),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,Z5559,Z1770,Z1770⟩,⟨(R u48 Z2467 48),Z6385,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3456,Z7034,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3521,(R Z7083 u85 85),(R u65 Z117 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4933,(R Z7764 u98 98),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1854 116),Z5585,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2512 113),Z6424,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z290,Z3829,(R (R Z7229 u74 74) u85 85),Z290⟩,⟨(R Z1197 u85 85),Z5069,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2047 48),Z5828,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2827,Z6624,Z2827,Z2827⟩⟩,⟨⟨Z512,Z4216,Z7409,Z512⟩,⟨Z1411,Z5198,Z1411,Z1411⟩,⟨Z2232,(R Z6064 u98 98),Z2232,Z2232⟩,⟨Z3046,(R Z6820 u85 85),Z3046,Z3046⟩⟩,⟨⟨Z679,Z4800,(R (R Z7568 u85 85) u98 98),Z679⟩,⟨(R u96 Z1603 96),Z5375,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2352 48),(R Z6254 u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3264,(R Z6947 u85 85),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3639,Z7105,(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1015 u52 52),Z4963,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1931,Z5686,Z1931,Z1931⟩,⟨(R u113 Z2615 113),(R Z6465 u85 85),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u5 Z316 5),Z3864,(R Z7287 u74 74),(R u5 Z316 5)⟩,⟨(R u96 Z1235 96),Z5105,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5861,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2921 113),Z6708,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z548,Z4656,(R Z7450 u98 98),Z548⟩,⟨(R u96 Z1456 96),Z5225,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2269 112),Z6113,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3094,Z6856,Z3094,Z3094⟩⟩,⟨⟨(R Z723 u74 74),Z4857,Z7598,(R Z723 u74 74)⟩,⟨(R u32 Z1639 32),Z5413,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2401,(R Z6310 u98 98),Z2401,Z2401⟩,⟨Z3335,Z6970,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z186,Z3697,(R Z7136 u98 98),Z186⟩,⟨Z1044,Z5002,Z1044,Z1044⟩,⟨Z1989,Z5727,Z1989,Z1989⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6538 u98 98),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z354,Z3882,Z7318,Z354⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5141,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2144,Z5968,Z2144,Z2144⟩,⟨(R u50 Z2964 50),Z6735,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z599,Z4743,(R (R Z7502 u85 85) u98 98),Z599⟩,⟨(R u32 Z1520 32),Z5263,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2313,Z6144,Z2313,Z2313⟩,⟨Z3155,Z6900,Z3155,Z3155⟩⟩,⟨⟨Z765,Z4889,(R Z7652 u85 85),Z765⟩,⟨(R u96 Z1656 96),Z5529,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2433 112),(R Z6354 u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3424,Z7005,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3756,(R Z7198 u74 74),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1148,Z5049,Z1148,Z1148⟩,⟨Z2019,Z5752,Z2019,Z2019⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6572,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z404,Z4060,(R Z7358 u98 98),Z404⟩,⟨Z1380,Z5168,Z1380,Z1380⟩,⟨Z2203,Z6026,Z2203,Z2203⟩,⟨Z3009,(R Z6794 u85 85),Z3009,Z3009⟩⟩,⟨⟨Z648,Z4769,Z7532,Z648⟩,⟨(R u96 Z1559 96),Z5312,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2336,(R Z6201 u74 74),Z2336,Z2336⟩,⟨Z3207,Z6923,Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4915,(R Z7686 u85 85),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5564,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),Z6390,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3467,(R Z7045 u74 74),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R Z7058 u98 98),(R u65 Z23 65)⟩,⟨Z921,Z4921,(R Z7740 u98 98),Z921⟩,⟨Z1812,Z5571,Z1812,Z1812⟩,⟨(R u112 Z2477 112),Z6398,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u5 Z256 5),Z3762,(R (R Z7205 u74 74) u98 98),(R u5 Z256 5)⟩,⟨Z1164,Z5058,Z1164,Z1164⟩,⟨Z2025,Z5784,Z2025,Z2025⟩,⟨Z2797,Z6596,Z2797,Z2797⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4100,Z7374,(R u89 (R u65 Z449 65) 89)⟩,⟨Z1394,Z5178,Z1394,Z1394⟩,⟨Z2218,Z6038,Z2218,Z2218⟩,⟨(R (R Z3025 u51 51) u57 57),Z6802,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z657,Z4775,Z7539,Z657⟩,⟨(R u32 Z1576 32),Z5339,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2341,(R Z6224 u74 74),Z2341,Z2341⟩,⟨Z3235,Z6932,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,Z7091,(R u65 Z128 65)⟩,⟨Z979,Z4942,Z7779,Z979⟩,⟨Z1873,Z5624,Z1873,Z1873⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),Z6448,(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩⟩,⟨⟨(R Z296 u69 69),Z3853,(R (R Z7236 u74 74) u85 85),(R Z296 u69 69)⟩,⟨(R u32 Z1203 32),Z5077,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2064 112),Z5834,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2838,Z6644,Z2838,Z2838⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4300,Z7416,(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5204,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2239,Z6076,Z2239,Z2239⟩,⟨Z3051,(R Z6827 u85 85),Z3051,Z3051⟩⟩,⟨⟨Z694,Z4822,(R Z7575 u85 85),Z694⟩,⟨(R u96 Z1608 96),Z5391,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2364 48),Z6280,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6955,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z175,Z3649,(R Z7111 u85 85),Z175⟩,⟨Z1021,Z4972,Z1021,Z1021⟩,⟨(R u118 Z1953 118),Z5694,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u116 Z2663 116),(R Z6482 u85 85),(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z334,Z3870,Z7298,Z334⟩,⟨(R u96 Z1244 96),Z5114,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2116,Z5870,Z2116,Z2116⟩,⟨(R u113 Z2933 113),Z6718,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z559,Z4720,Z7465,Z559⟩,⟨Z1476,Z5233,Z1476,Z1476⟩,⟨(R u112 Z2280 112),(R Z6121 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3115,(R Z6884 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z738,Z4863,Z7608,Z738⟩,⟨(R u96 Z1645 96),Z5472,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2406 48),Z6318,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3352,(R Z6979 u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z191,Z3706,Z7155,Z191⟩,⟨Z1101,Z5007,Z1101,Z1101⟩,⟨Z2001,Z5733,Z2001,Z2001⟩,⟨(R u113 Z2724 113),(R Z6554 u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z377,Z3976,Z7330,Z377⟩,⟨Z1327,Z5147,Z1327,Z1327⟩,⟨Z2159,(R Z5982 u85 85),Z2159,Z2159⟩,⟨Z2985,(R (R Z6752 u74 74) u85 85),Z2985,Z2985⟩⟩,⟨⟨(R Z614 u74 74),Z4749,(R Z7509 u85 85),(R Z614 u74 74)⟩,⟨(R u32 Z1532 32),Z5273,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2318,(R Z6172 u74 74),Z2318,Z2318⟩,⟨(R Z3180 u54 54),(R (R Z6907 u74 74) u98 98),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z773,Z4902,(R Z7659 u85 85),Z773⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5540,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2456 48),Z6365,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3434,Z7012,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3508,(R Z7070 u85 85),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R (R Z931 u81 81) u114 114),Z4926,(R Z7746 u98 98),(R (R Z931 u81 81) u114 114)⟩,⟨Z1817,Z5576,Z1817,Z1817⟩,⟨(R u112 Z2481 112),(R Z6410 u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z267,Z3822,(R Z7212 u74 74),Z267⟩,⟨Z1184,Z5062,Z1184,Z1184⟩,⟨Z2029,Z5810,Z2029,Z2029⟩,⟨(R (R Z2813 u51 51) u53 53),Z6602,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z472,Z4160,(R Z7399 u85 85),Z472⟩,⟨(R u89 Z1399 89),Z5185,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2225,Z6046,Z2225,Z2225⟩,⟨Z3032,(R Z6806 u85 85),Z3032,Z3032⟩⟩,⟨⟨(R Z668 u69 69),Z4782,Z7545,(R Z668 u69 69)⟩,⟨(R u32 Z1580 32),Z5357,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2345,Z6240,Z2345,Z2345⟩,⟨Z3252,Z6937,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z141,Z3616,(R Z7095 u85 85),Z141⟩,⟨(R Z985 u81 81),Z4953,Z7815,(R Z985 u81 81)⟩,⟨Z1899,Z5670,Z1899,Z1899⟩,⟨(R u116 (R u113 Z2602 113) 116),(R (R Z6456 u85 85) u98 98),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨(R u5 Z302 5),Z3857,(R (R Z7253 u74 74) u98 98),(R u5 Z302 5)⟩,⟨(R u32 Z1215 32),Z5083,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),Z5848,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2865 u52 52),Z6692,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4408,(R Z7427 u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5212,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),Z6092,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3078 u52 52),(R Z6841 u98 98),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z706,Z4831,(R Z7589 u98 98),Z706⟩,⟨(R u32 Z1630 32),Z5397,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2378 112),Z6289,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3318,(R Z6959 u85 85),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z179,Z3660,(R Z7117 u85 85),Z179⟩,⟨Z1027,Z4978,Z1027,Z1027⟩,⟨(R u118 Z1960 118),Z5703,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u116 Z2673 116),(R Z6488 u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z346,Z3875,Z7305,Z346⟩,⟨(R u89 Z1283 89),Z5128,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2131,Z5943,Z2131,Z2131⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6723,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z563,Z4735,(R Z7491 u98 98),Z563⟩,⟨(R u89 Z1499 89),Z5240,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2287 112),(R Z6130 u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6889 u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z747,Z4876,(R (R Z7643 u85 85) u98 98),Z747⟩,⟨(R u96 Z1649 96),Z5508,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),Z6340,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3395,(R Z6993 u98 98),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3713,(R Z7180 u74 74),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u118 Z1134 118),Z5017,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2009,Z5743,Z2009,Z2009⟩,⟨(R u118 Z2774 118),(R Z6560 u98 98),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z382,Z3996,(R Z7336 u85 85),Z382⟩,⟨(R u89 Z1338 89),Z5151,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2183 u98 98),Z5998,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2994 u114 114),(R Z6769 u98 98),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u5 Z620 5),Z4758,(R Z7523 u98 98),(R u5 Z620 5)⟩,⟨(R u96 Z1546 96),Z5294,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2328,(R Z6180 u74 74),Z2328,Z2328⟩,⟨(R u118 Z3189 118),(R Z6914 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4906,(R Z7665 u85 85),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u50 Z1729 50),Z5549,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u48 Z2462 48),Z6372,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3451,Z7018,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3514,Z7078,(R (R Z87 u74 74) u98 98)⟩,⟨Z936,Z4930,(R Z7752 u98 98),Z936⟩,⟨(R Z1844 u52 52),Z5581,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2485 112),Z6416,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z287,Z3826,(R Z7220 u74 74),Z287⟩,⟨Z1194,Z5066,Z1194,Z1194⟩,⟨(R u48 Z2039 48),Z5819,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2818,Z6618,Z2818,Z2818⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4196,Z7404,(R (R Z481 u2 2) u9 9)⟩,⟨Z1404,Z5191,Z1404,Z1404⟩,⟨Z2229,(R Z6054 u85 85),Z2229,Z2229⟩,⟨Z3041,Z6814,Z3041,Z3041⟩⟩,⟨⟨Z676,Z4791,Z7551,Z676⟩,⟨(R u96 Z1600 96),Z5363,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2349 48),(R Z6246 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3260,Z6943,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z161,Z3620,Z7100,Z161⟩,⟨Z992,Z4959,Z992,Z992⟩,⟨(R Z1922 u69 69),Z5683,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u113 Z2612 113),(R Z6461 u85 85),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z310,Z3861,(R Z7262 u74 74),Z310⟩,⟨(R u32 Z1221 32),Z5092,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2083,Z5856,Z2083,Z2083⟩,⟨(R u116 Z2873 116),Z6702,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z544,Z4536,(R Z7445 u98 98),Z544⟩,⟨(R u96 Z1450 96),Z5217,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),Z6108,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3088,(R Z6847 u98 98),Z3088,Z3088⟩⟩,⟨⟨(R Z719 u74 74),Z4847,(R Z7595 u98 98),(R Z719 u74 74)⟩,⟨(R u32 Z1636 32),Z5404,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),(R Z6301 u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3328,Z6964,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z183,Z3675,(R Z7133 u98 98),Z183⟩,⟨(R u116 Z1031 116),Z4996,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1977,Z5712,Z1977,Z1977⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z6534 u98 98),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨(R Z350 u69 69),Z3879,Z7312,(R Z350 u69 69)⟩,⟨(R u89 Z1293 89),Z5136,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2136,Z5960,Z2136,Z2136⟩,⟨Z2959,Z6729,Z2959,Z2959⟩⟩,⟨⟨Z588,Z4740,Z7498,Z588⟩,⟨Z1508,Z5258,Z1508,Z1508⟩,⟨Z2305,Z6138,Z2305,Z2305⟩,⟨Z3147,Z6894,Z3147,Z3147⟩⟩,⟨⟨Z762,Z4885,(R (R Z7649 u85 85) u98 98),Z762⟩,⟨(R u96 Z1653 96),Z5524,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2430 112),Z6349,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3413,(R Z6999 u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z3738,(R (R Z7192 u74 74) u98 98),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u118 Z1140 118),Z5037,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2015,Z5748,Z2015,Z2015⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6568 u98 98),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z391,Z4044,(R Z7342 u85 85),Z391⟩,⟨Z1351,Z5160,Z1351,Z1351⟩,⟨(R (R Z2187 u74 74) u98 98),Z6016,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z2999,(R Z6783 u98 98),Z2999,Z2999⟩⟩,⟨⟨Z634,Z4766,(R Z7529 u98 98),Z634⟩,⟨(R u96 Z1556 96),Z5306,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2333,(R (R Z6196 u74 74) u98 98),Z2333,Z2333⟩,⟨(R u118 Z3193 118),Z6918,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4911,(R Z7671 u85 85),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5560,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2468 48),Z6386,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3460,Z7035,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3528,(R Z7085 u98 98),(R u65 Z118 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4934,(R Z7766 u98 98),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1863 116),Z5586,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2513 113),Z6436,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z291,Z3830,(R (R Z7230 u74 74) u85 85),Z291⟩,⟨(R Z1198 u85 85),Z5070,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2048 48),Z5830,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2834,Z6628,Z2834,Z2834⟩⟩,⟨⟨Z518,Z4220,Z7410,Z518⟩,⟨(R u32 Z1418 32),Z5200,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2235,Z6065,Z2235,Z2235⟩,⟨Z3047,(R Z6821 u85 85),Z3047,Z3047⟩⟩,⟨⟨Z680,Z4803,(R Z7569 u85 85),Z680⟩,⟨(R u96 Z1604 96),Z5376,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2359 48),Z6258,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6949 u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3642,Z7106,(R (R Z165 u2 2) u3 3)⟩,⟨Z1016,Z4968,Z1016,Z1016⟩,⟨Z1937,Z5689,Z1937,Z1937⟩,⟨(R u113 Z2616 113),(R Z6466 u85 85),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z320,Z3866,(R Z7291 u74 74),Z320⟩,⟨(R u96 Z1236 96),Z5107,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5862,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2924 113),Z6712,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z550,Z4668,(R Z7451 u98 98),Z550⟩,⟨(R u96 Z1457 96),Z5226,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2273 112),Z6114,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3101,Z6860,Z3101,Z3101⟩⟩,⟨⟨Z724,Z4858,Z7601,Z724⟩,⟨(R u32 Z1640 32),Z5414,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2402 48),(R Z6312 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,(R (R Z6972 u85 85) u98 98),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z187,Z3699,Z7148,Z187⟩,⟨(R u5 Z1045 5),Z5003,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨Z1990,Z5728,Z1990,Z1990⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6539 u98 98),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z356,Z3883,Z7319,Z356⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5143,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2145,Z5970,Z2145,Z2145⟩,⟨Z2965,(R Z6736 u85 85),Z2965,Z2965⟩⟩,⟨⟨Z600,Z4744,(R Z7503 u85 85),Z600⟩,⟨(R u32 Z1521 32),Z5264,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,Z6153,Z2314,Z2314⟩,⟨Z3156,(R Z6902 u74 74),Z3156,Z3156⟩⟩,⟨⟨Z767,Z4892,(R Z7653 u85 85),Z767⟩,⟨(R u96 Z1657 96),Z5531,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2434 112),(R Z6356 u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3427,Z7006,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z3758,(R Z7199 u74 74),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1149,Z5052,Z1149,Z1149⟩,⟨Z2021,Z5764,Z2021,Z2021⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6574,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z405,Z4064,(R Z7359 u98 98),Z405⟩,⟨(R Z1381 u25 25),Z5172,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2204,Z6029,Z2204,Z2204⟩,⟨Z3018,(R Z6796 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z650,Z4770,Z7535,Z650⟩,⟨(R u96 Z1560 96),Z5328,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2337,(R Z6202 u74 74),Z2337,Z2337⟩,⟨Z3211,Z6924,Z3211,Z3211⟩⟩,⟨⟨Z883,Z4916,(R Z7733 u98 98),Z883⟩,⟨Z1796,Z5565,Z1796,Z1796⟩,⟨(R u112 Z2473 112),Z6392,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3488,(R Z7049 u74 74),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3503,Z7060,(R u65 Z25 65)⟩,⟨Z923,Z4922,(R Z7741 u98 98),Z923⟩,⟨Z1813,Z5573,Z1813,Z1813⟩,⟨(R u112 Z2478 112),Z6400,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z261,Z3763,(R Z7206 u74 74),Z261⟩,⟨Z1167,Z5059,Z1167,Z1167⟩,⟨Z2026,Z5785,Z2026,Z2026⟩,⟨Z2807,Z6597,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z450 65),Z4124,Z7380,(R u65 Z450 65)⟩,⟨Z1395,Z5179,Z1395,Z1395⟩,⟨Z2219,Z6040,Z2219,Z2219⟩,⟨Z3026,Z6803,Z3026,Z3026⟩⟩,⟨⟨Z660,Z4777,Z7542,Z660⟩,⟨(R u32 Z1577 32),Z5342,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2342,(R Z6230 u74 74),Z2342,Z2342⟩,⟨Z3236,Z6933,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,Z7092,(R u65 Z129 65)⟩,⟨Z980,Z4945,Z7799,Z980⟩,⟨(R u5 Z1875 5),Z5649,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R (R Z6453 u85 85) u98 98),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩⟩,⟨⟨(R Z297 u69 69),Z3854,(R (R Z7237 u74 74) u85 85),(R Z297 u69 69)⟩,⟨(R u32 Z1206 32),Z5078,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2065 112),Z5836,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2839,Z6648,Z2839,Z2839⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4344,(R (R Z7424 u85 85) u98 98),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5206,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2240,Z6085,Z2240,Z2240⟩,⟨Z3052,(R Z6828 u85 85),Z3052,Z3052⟩⟩,⟨⟨Z695,Z4824,(R Z7576 u85 85),Z695⟩,⟨Z1624,Z5393,Z1624,Z1624⟩,⟨(R u112 Z2375 112),Z6284,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6956,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z176,Z3651,(R Z7114 u85 85),Z176⟩,⟨(R u116 Z1022 116),Z4973,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1954,Z5696,Z1954,Z1954⟩,⟨(R u116 Z2664 116),(R Z6484 u85 85),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z335,Z3871,Z7299,Z335⟩,⟨(R u96 Z1245 96),Z5116,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2122,Z5871,Z2122,Z2122⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z6719 u85 85),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z560,Z4732,Z7471,Z560⟩,⟨Z1486,Z5234,Z1486,Z1486⟩,⟨(R u112 Z2281 112),(R Z6122 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3121,Z6886,Z3121,Z3121⟩⟩,⟨⟨Z739,Z4864,Z7609,Z739⟩,⟨(R u96 Z1646 96),Z5488,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),Z6320,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3357,(R Z6980 u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z192,Z3708,(R Z7173 u74 74),Z192⟩,⟨(R Z1119 u54 54),Z5014,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2002,Z5738,Z2002,Z2002⟩,⟨(R u118 Z2763 118),(R Z6556 u98 98),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z378,Z3980,(R (R Z7333 u85 85) u98 98),Z378⟩,⟨(R Z1330 u25 25),Z5148,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2162,(R Z5990 u98 98),Z2162,Z2162⟩,⟨Z2988,(R Z6756 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z616,Z4750,(R Z7510 u85 85),Z616⟩,⟨(R u32 Z1533 32),Z5280,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2319,(R Z6176 u74 74),Z2319,Z2319⟩,⟨Z3181,(R Z6908 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z774,Z4903,(R Z7660 u85 85),Z774⟩,⟨Z1723,Z5541,Z1723,Z1723⟩,⟨(R u48 Z2457 48),Z6366,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3436,Z7013,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3509,(R Z7072 u98 98),(R u65 Z62 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z4927,(R Z7747 u98 98),(R (R Z932 u81 81) u114 114)⟩,⟨Z1818,Z5577,Z1818,Z1818⟩,⟨(R u112 Z2482 112),(R Z6412 u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z284,Z3823,(R Z7214 u74 74),Z284⟩,⟨Z1191,Z5063,Z1191,Z1191⟩,⟨Z2030,Z5813,Z2030,Z2030⟩,⟨Z2815,Z6604,Z2815,Z2815⟩⟩,⟨⟨Z475,Z4164,(R Z7401 u98 98),Z475⟩,⟨(R u89 Z1400 89),Z5186,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2226,Z6048,Z2226,Z2226⟩,⟨Z3035,(R Z6808 u98 98),Z3035,Z3035⟩⟩,⟨⟨(R Z669 u69 69),Z4784,Z7548,(R Z669 u69 69)⟩,⟨(R u32 Z1581 32),Z5359,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2346,Z6242,Z2346,Z2346⟩,⟨Z3253,Z6938,Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z158,Z3617,(R Z7097 u98 98),Z158⟩,⟨(R Z986 u81 81),Z4956,Z7816,(R Z986 u81 81)⟩,⟨Z1911,Z5671,Z1911,Z1911⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z6457 u85 85),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨(R u5 Z303 5),Z3858,(R (R Z7254 u74 74) u98 98),(R u5 Z303 5)⟩,⟨(R u32 Z1216 32),Z5086,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2073 112),Z5849,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2866 u52 52) u54 54),Z6696,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z539,Z4500,(R Z7431 u85 85),Z539⟩,⟨(R u96 Z1444 96),Z5213,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),Z6094,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u116 Z3080 116),(R Z6844 u98 98),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z707,Z4837,(R Z7590 u98 98),Z707⟩,⟨(R u32 Z1632 32),Z5399,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2385 112),Z6293,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3320,(R Z6961 u98 98),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z180,Z3663,(R Z7128 u98 98),Z180⟩,⟨(R u116 Z1028 116),Z4980,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u118 Z1966 118),Z5704,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u116 Z2674 116),(R Z6489 u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z347 u69 69),Z3876,(R Z7308 u85 85),(R Z347 u69 69)⟩,⟨(R u89 Z1284 89),Z5131,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2133,Z5954,Z2133,Z2133⟩,⟨Z2946,Z6724,Z2946,Z2946⟩⟩,⟨⟨Z564,Z4736,Z7492,Z564⟩,⟨Z1502,Z5242,Z1502,Z1502⟩,⟨Z2292,(R Z6132 u98 98),Z2292,Z2292⟩,⟨Z3141,(R Z6891 u98 98),Z3141,Z3141⟩⟩,⟨⟨Z748,Z4881,(R (R Z7644 u85 85) u98 98),Z748⟩,⟨(R u96 Z1650 96),Z5511,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),Z6344,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3397,(R Z6994 u98 98),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3715,(R Z7188 u74 74),(R u5 (R u1 Z200 1) 5)⟩,⟨(R u118 Z1137 118),Z5019,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2010,Z5744,Z2010,Z2010⟩,⟨(R u118 Z2775 118),(R Z6561 u98 98),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z383,Z4008,(R Z7339 u85 85),Z383⟩,⟨(R u89 Z1340 89),Z5153,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R Z2184 u74 74) u98 98),Z6002,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R Z2996 u114 114),Z6778,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z621,Z4761,(R Z7524 u98 98),Z621⟩,⟨(R u96 Z1547 96),Z5303,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2330,(R (R Z6185 u74 74) u85 85),Z2330,Z2330⟩,⟨Z3190,(R Z6915 u74 74),Z3190,Z3190⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4907,(R Z7666 u85 85),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5550,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2464 48),Z6373,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3452,Z7019,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3515,Z7079,(R u65 Z115 65)⟩,⟨Z941,Z4931,(R Z7753 u98 98),Z941⟩,⟨(R u116 Z1850 116),Z5582,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2487 112),Z6418,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z288,Z3827,(R Z7224 u74 74),Z288⟩,⟨(R Z1195 u85 85),Z5067,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2044 48),Z5825,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2822,Z6620,Z2822,Z2822⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4200,Z7407,(R (R Z483 u2 2) u9 9)⟩,⟨Z1405,Z5192,Z1405,Z1405⟩,⟨Z2230,(R Z6061 u98 98),Z2230,Z2230⟩,⟨Z3043,Z6816,Z3043,Z3043⟩⟩,⟨⟨Z677,Z4792,Z7565,Z677⟩,⟨(R u96 Z1601 96),Z5368,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2350 48),(R Z6248 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3261,Z6944,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3632,Z7103,(R (R Z162 u2 2) u3 3)⟩,⟨Z1010,Z4960,Z1010,Z1010⟩,⟨(R Z1923 u69 69),Z5684,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u113 Z2613 113),(R Z6462 u85 85),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u5 Z314 5),Z3862,(R Z7265 u74 74),(R u5 Z314 5)⟩,⟨(R u96 Z1229 96),Z5097,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2084,Z5858,Z2084,Z2084⟩,⟨(R u118 (R u116 Z2878 116) 118),Z6704,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z545,Z4632,(R Z7446 u98 98),Z545⟩,⟨(R u96 Z1451 96),Z5220,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),Z6110,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u116 Z3092 116),Z6848,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z720 u74 74),Z4848,(R Z7596 u98 98),(R Z720 u74 74)⟩,⟨(R u32 Z1637 32),Z5406,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2389 112),(R Z6302 u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3331,Z6968,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z184,Z3677,(R Z7134 u98 98),Z184⟩,⟨(R u116 Z1034 116),Z4998,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1978,Z5720,Z1978,Z1978⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z6536 u98 98),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨(R Z352 u69 69),Z3880,Z7313,(R Z352 u69 69)⟩,⟨(R u89 Z1296 89),Z5137,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨Z2141,(R Z5964 u74 74),Z2141,Z2141⟩,⟨Z2962,Z6730,Z2962,Z2962⟩⟩,⟨⟨Z590,Z4741,Z7499,Z590⟩,⟨(R u89 Z1511 89),Z5259,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2311,Z6140,Z2311,Z2311⟩,⟨Z3152,Z6898,Z3152,Z3152⟩⟩,⟨⟨Z763,Z4887,(R (R Z7650 u85 85) u98 98),Z763⟩,⟨(R u96 Z1654 96),Z5526,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),Z6352,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3418,(R Z7000 u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3739,(R Z7193 u74 74),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u118 Z1141 118),Z5045,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2016,Z5749,Z2016,Z2016⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6569,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z392,Z4052,(R Z7353 u98 98),Z392⟩,⟨(R Z1359 u74 74),Z5164,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2188 u74 74) u98 98),Z6020,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3005,Z6790,Z3005,Z3005⟩⟩,⟨⟨Z645,Z4767,(R Z7530 u98 98),Z645⟩,⟨(R u96 Z1557 96),Z5308,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2334,(R Z6198 u74 74),Z2334,Z2334⟩,⟨(R u118 Z3201 118),(R Z6920 u85 85),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4912,(R Z7672 u85 85),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5561,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2469 48),Z6388,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3462,(R Z7039 u74 74),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3531,Z7086,(R u65 Z125 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4935,(R Z7767 u98 98),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1864 116),Z5597,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2515 113),Z6440,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z293,Z3831,(R (R Z7231 u74 74) u85 85),Z293⟩,⟨Z1199,Z5071,Z1199,Z1199⟩,⟨(R u48 Z2050 48),Z5831,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2835,Z6640,Z2835,Z2835⟩⟩,⟨⟨Z519,Z4224,(R Z7411 u85 85),Z519⟩,⟨(R u32 Z1419 32),Z5201,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2236,Z6066,Z2236,Z2236⟩,⟨Z3048,(R Z6822 u85 85),Z3048,Z3048⟩⟩,⟨⟨Z681,Z4806,(R Z7570 u85 85),Z681⟩,⟨(R u96 Z1605 96),Z5378,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2360 48),Z6260,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6950,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z172,Z3644,(R (R Z7108 u85 85) u98 98),Z172⟩,⟨Z1017,Z4969,Z1017,Z1017⟩,⟨(R Z1945 u54 54),Z5691,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u113 Z2617 113),(R Z6468 u85 85),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z331,Z3867,Z7293,Z331⟩,⟨(R u96 Z1238 96),Z5108,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5864,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2927 113),Z6713,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z555,Z4680,(R Z7452 u98 98),Z555⟩,⟨(R u96 Z1458 96),Z5227,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2274 112),Z6116,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3105,Z6861,Z3105,Z3105⟩⟩,⟨⟨Z735,Z4859,Z7602,Z735⟩,⟨(R u32 Z1642 32),Z5417,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),Z6313,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,(R Z6973 u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z188,Z3701,Z7149,Z188⟩,⟨(R u5 Z1050 5),Z5004,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨Z1993,Z5730,Z1993,Z1993⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6540 u98 98),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z359,Z3884,(R Z7320 u85 85),Z359⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5144,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2146,Z5974,Z2146,Z2146⟩,⟨(R u50 Z2966 50),(R Z6738 u98 98),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z611,Z4745,(R Z7504 u85 85),Z611⟩,⟨(R u32 Z1522 32),Z5265,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2315,Z6156,Z2315,Z2315⟩,⟨Z3157,(R Z6903 u74 74),Z3157,Z3157⟩⟩,⟨⟨Z768,Z4893,(R Z7656 u85 85),Z768⟩,⟨(R u96 Z1658 96),Z5534,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2435 112),(R Z6361 u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3428,Z7007,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z247,Z3759,(R Z7200 u74 74),Z247⟩,⟨Z1159,Z5053,Z1159,Z1159⟩,⟨Z2022,Z5766,Z2022,Z2022⟩,⟨Z2787,Z6588,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z443 65),Z4068,(R Z7360 u98 98),(R u65 Z443 65)⟩,⟨(R u89 Z1388 89),Z5173,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2205,Z6030,Z2205,Z2205⟩,⟨(R (R Z3020 u51 51) u57 57),Z6797,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z651,Z4771,Z7536,Z651⟩,⟨(R u96 Z1561 96),Z5330,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2338,(R Z6205 u74 74),Z2338,Z2338⟩,⟨Z3222,Z6928,Z3222,Z3222⟩⟩,⟨⟨Z894,Z4917,(R Z7737 u98 98),Z894⟩,⟨Z1798,Z5566,Z1798,Z1798⟩,⟨(R u112 Z2474 112),Z6393,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3496,(R Z7051 u74 74),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33952 ok33952)
