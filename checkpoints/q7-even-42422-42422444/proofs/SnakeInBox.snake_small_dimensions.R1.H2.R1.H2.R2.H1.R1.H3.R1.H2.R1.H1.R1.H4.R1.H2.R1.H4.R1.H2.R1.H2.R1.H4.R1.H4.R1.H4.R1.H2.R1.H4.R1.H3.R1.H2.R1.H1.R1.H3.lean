import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s34924 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 1071941381092048922) (lf 57349)) (node (lf 1319065) (lf 6862900447727854010392) (lf 1319065) (lf 1319065)) (node (lf 46734412161093) (lf 7896161319033439420456) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 90170758889508) (lf 8523603999) (lf 8523603999))) (node (node (lf 15944059559941) (lf 3391789) (lf 909818391442309158) (lf 15944059559941)) (node (lf 90673421238059478307602444) (lf 8855337958876459368472) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990906280989769868) (lf 9150512897748741242926) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136355549855944) (lf 1157559258746617938) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 97316510998665) (lf 3408241) (lf 97316510998665) (lf 97316510998665)) (node (lf 16443154597) (lf 9371765730346996776988) (lf 16443154597) (lf 16443154597)) (node (lf 12544308438262711230532) (lf 8043735291414593568844) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16846315731) (lf 1098953083654602760) (lf 16846315731) (lf 16846315731))) (node (node (lf 85231410240267290920763402) (lf 1144021519950659638) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094074925) (lf 9150422816960100646942) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978131) (lf 1098966829160628236) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204713140443) (lf 7305658328797149446158) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 1543577607) (lf 3293455) (lf 9002758795676143108132) (lf 1543577607)) (node (lf 1368103) (lf 7527028270378879615000) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 7527109346167288709164) (lf 127007486189767) (lf 127007486189767)) (node (lf 1056861) (lf 1071947981584711718) (lf 1056861) (lf 1056861))) (node (node (lf 112710479126669) (lf 3473729) (lf 111057922768964) (lf 112710479126669)) (node (lf 97318524477583) (lf 9150666008041444212760) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532717255) (lf 7896107282434980642868) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389500973) (lf 1157560360539963508) (lf 8389500973) (lf 8389500973))) (node (node (lf 14228553880) (lf 3506553) (lf 14228553880) (lf 14228553880)) (node (lf 16577405111) (lf 8855355975473992138780) (lf 16577405111) (lf 16577405111)) (node (lf 47834326425623) (lf 9371927890719907987540) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641074869) (lf 6125057699778824273932) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 981886983818403978) (lf 6420169578360718196752) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1564735) (lf 9150512888952648220702) (lf 1564735) (lf 1564735)) (node (lf 138003542139083) (lf 909815644944941070) (lf 138003542139083) (lf 138003542139083)) (node (lf 9372076526007534436538) (lf 1107963581578444814) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 40133852274697) (lf 3522841) (lf 9076689887159191650340) (lf 40133852274697)) (node (lf 1384489) (lf 7379481339386699038744) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 8855364991469339918380) (lf 1663051) (lf 1663051)) (node (lf 2105553) (lf 10805411908) (lf 2105553) (lf 2105553))) (node (node (lf 43433863667727) (lf 3342667) (lf 1108019656671526980) (lf 43433863667727)) (node (lf 7583703085) (lf 8043492070646436053020) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 9371909859828724056118) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735783) (lf 675614715459846152) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84023517546404981246148614) (lf 3383707) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825639449) (lf 6862945487022662680606) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068487) (lf 141303753916449) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672215) (lf 1071933684510654476) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8117414157133615939724) (lf 9371720687753653223440) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292319) (lf 6641611585233067819048) (lf 12819292319) (lf 12819292319)) (node (lf 9224362949183415074970) (lf 88520753250326) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089087) (lf 747680006079299606) (lf 2089087) (lf 2089087)))) (node (node (node (lf 106507) (lf 3211559) (lf 1125990074984267812) (lf 106507)) (node (lf 12416524453) (lf 7600878297068635340824) (lf 12416524453) (lf 12416524453)) (node (lf 8634004080183119200394) (lf 8855274920576303972398) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1958119) (lf 1157555959406379078) (lf 1958119) (lf 1958119))) (node (node (lf 927837191354310794) (lf 3318163) (lf 1126034055449444460) (lf 927837191354310794)) (node (lf 16308986037) (lf 6862963500321660567580) (lf 16308986037) (lf 16308986037)) (node (lf 1522266157846528083) (lf 8043735281518988918842) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9372022478413690945710) (lf 9224110701968642834440) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10268893321) (lf 878301993364799516) (lf 10268893321) (lf 10268893321)) (node (lf 4228341787) (lf 7600842271570151194654) (lf 4228341787) (lf 4228341787)) (node (lf 5973385241) (lf 1157503178955145228) (lf 5973385241) (lf 5973385241)) (node (lf 66528440393785) (lf 6051225688587089690638) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 105014032031887) (lf 9298275985030361579536) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564833) (lf 9150404808059149271080) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 141297579819034) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 7453223280784909303834) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 155655) (lf 3449251) (lf 909811794372542490) (lf 155655)) (node (lf 24741763391493) (lf 7822131139562495524888) (lf 24741763391493) (lf 24741763391493)) (node (lf 5704884293) (lf 9372062974519473537064) (lf 5704884293) (lf 5704884293)) (node (lf 14967070879) (lf 1157559255659610148) (lf 14967070879) (lf 14967070879))) (node (node (lf 42333143932933) (lf 3375413) (lf 9224317884044176670758) (lf 42333143932933)) (node (lf 103365905588388) (lf 7600977376260437671960) (lf 103365905588388) (lf 103365905588388)) (node (lf 44535523139655) (lf 9298140893534214635566) (lf 44535523139655) (lf 44535523139655)) (node (lf 136355549610152) (lf 1157562557281550418) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 7674638256168252850316) (lf 3506545) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058213) (lf 7822257242551085383708) (lf 12685058213) (lf 12685058213)) (node (lf 16443416787) (lf 9372026965513663807564) (lf 16443416787) (lf 16443416787)) (node (lf 8389599349) (lf 639588117464072204) (lf 8389599349) (lf 8389599349))) (node (node (lf 87421711769739) (lf 1135014320964337722) (lf 87421711769739) (lf 87421711769739)) (node (lf 8389107757) (lf 7600959365160463040542) (lf 8389107757) (lf 8389107757)) (node (lf 52232909905947) (lf 1157562552583929868) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578857179) (lf 945833992576860174) (lf 140204578857179) (lf 140204578857179)))) (node (node (node (lf 2617368583) (lf 3490065) (lf 909817289648930852) (lf 2617368583)) (node (lf 1324083581899038726) (lf 8043537104443686584344) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1035945575462789314) (lf 9371783753541599313964) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 106390194915959185433296928) (lf 1157560355305472038) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 918820095555379338) (lf 3178821) (lf 1126010965704917060) (lf 918820095555379338)) (node (lf 131403384938639) (lf 9372080980121890029592) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439662223) (lf 9371909858729212428340) (lf 122609439662223) (lf 122609439662223)) (node (lf 1957999) (lf 5682227753418909384712) (lf 1957999) (lf 1957999))) (node (node (lf 17044108140563) (lf 3244411) (lf 17044108140563) (lf 17044108140563)) (node (lf 16577454263) (lf 8043735265026314502172) (lf 16577454263) (lf 16577454263)) (node (lf 103367511432038939215151174) (lf 9372026971011221946454) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1117027414004367540) (lf 7748371178268217606156) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 51129237069837) (lf 8043483056850111528976) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341883) (lf 8043744273325080887326) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356819) (lf 141296774512654) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727329366109) (lf 693636810550755350) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 92919001391241) (lf 3293467) (lf 8781559996377811468324) (lf 92919001391241)) (node (lf 10920724719606218145800) (lf 7895990173451506008088) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1486237360290619402) (lf 9298140892434703007788) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1990887) (lf 134151224066116) (lf 1990887) (lf 1990887))) (node (node (lf 81605370723245044522893318) (lf 3457359) (lf 945864780647383110) (lf 81605370723245044522893318)) (node (lf 11879702701) (lf 9371657643955939688476) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 9372080996614564446262) (lf 7583965201) (lf 7583965201)) (node (lf 140203773485263) (lf 6051225685288554807304) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 118209782161559) (lf 3539327) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639513) (lf 8043537107742221467678) (lf 8120639513) (lf 8120639513)) (node (lf 8191327264458147414166) (lf 725157614459142152) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805995245751) (lf 891789699281633292) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 52228882915351) (lf 8855220860888101011472) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325151) (lf 7379508369780556333096) (lf 17114325151) (lf 17114325151)) (node (lf 6241869901) (lf 1157559254720086038) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711704186634747966) (lf 1071939182068793366) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 5033287691) (lf 3326247) (lf 9076897052742051069988) (lf 5033287691)) (node (lf 3959808045) (lf 9150404799263056248856) (lf 3959808045) (lf 3959808045)) (node (lf 59928820162635) (lf 7600959373956556062766) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577847527) (lf 945866983227408458) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898509) (lf 3473761) (lf 44531361898509) (lf 44531361898509)) (node (lf 16241868980) (lf 9371720694350722990108) (lf 16241868980) (lf 16241868980)) (node (lf 120410953392339) (lf 9298140900131284402234) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323012656) (lf 945830694041976840) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14563877001) (lf 981891931754414110) (lf 14563877001) (lf 14563877001)) (node (lf 16845873339) (lf 9371729702649489375262) (lf 16845873339) (lf 16845873339)) (node (lf 14564384981) (lf 738678858970333196) (lf 14564384981) (lf 14564384981)) (node (lf 13872528070710125068344) (lf 9002704740385986658318) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 7010483411371519295630) (lf 6346382606463792283672) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548449) (lf 7822257249148155150376) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 1107974029354909722) (lf 16980353229) (lf 16980353229)) (node (lf 1056881) (lf 9002749782979330211866) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 1589386) (lf 3383707) (lf 1125984577426128922) (lf 1589386)) (node (lf 3020201989) (lf 9150296712871999160344) (lf 3020201989) (lf 3020201989)) (node (lf 1630279) (lf 7600842279266732589100) (lf 1630279) (lf 1630279)) (node (lf 17114587343) (lf 1157562554194542628) (lf 17114587343) (lf 17114587343))) (node (node (lf 81000834017453136196747268) (lf 3359035) (lf 909835981346619460) (lf 81000834017453136196747268)) (node (lf 846773498580074636) (lf 9150512885654113337368) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 43435743043599) (lf 9372026949020989390894) (lf 43435743043599) (lf 43435743043599)) (node (lf 137454927306954) (lf 141303753916524) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 5570224147) (lf 3277175) (lf 5570224147) (lf 5570224147)) (node (lf 65424767508503) (lf 9150422815860589019164) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 9371909873022863589454) (lf 1761367) (lf 1761367)) (node (lf 66528305913909) (lf 6051207673089068548108) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120407060603019) (lf 1135026965952036954) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685107373) (lf 9150485867354883948574) (lf 12685107373) (lf 12685107373)) (node (lf 50033349713947) (lf 738678859104550926) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578660539) (lf 1107963581578117134) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 4765048839) (lf 3277079) (lf 1098968476817063972) (lf 4765048839)) (node (lf 127005338443943) (lf 9371702677753190219800) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101460473106039078920) (lf 9150485875051465343020) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2105567) (lf 108862456250436) (lf 2105567) (lf 2105567))) (node (node (lf 1171471) (lf 3293511) (lf 1126015363751493700) (lf 1171471)) (node (lf 1071953480082833550) (lf 6641539521041959993372) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8191291231262545068174) (lf 7822320307239519846454) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438094895) (lf 9076428662987640897544) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47830836387863) (lf 3375485) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 9371927859933582409756) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 9372026973210245202010) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827109511255) (lf 9076536751577721241612) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 85837127663781805736280076) (lf 7526983229984559317008) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228243487) (lf 9371927861033094037534) (lf 4228243487) (lf 4228243487)) (node (lf 138003407855819) (lf 1157559254183215118) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792886373586534460) (lf 7305649325995941199894) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 92369178460297) (lf 3440925) (lf 945846088949710884) (lf 92369178460297)) (node (lf 11342766245) (lf 9371729699350954491928) (lf 11342766245) (lf 11342766245)) (node (lf 129207314784459) (lf 9298276000423524368428) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990851) (lf 137447141310497) (lf 1990851) (lf 1990851))) (node (node (lf 113811198713999) (lf 3293523) (lf 1107996566927278154) (lf 113811198713999)) (node (lf 11879686313) (lf 6862945485923151052828) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 9150485882748046737466) (lf 14027448465) (lf 14027448465)) (node (lf 140203773452463) (lf 738665110243147784) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117659959230615) (lf 878297595049787416) (lf 117659959230615) (lf 117659959230615)) (node (lf 16711622839) (lf 7379472335485979164702) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 1157540562082611208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372063017957968363734) (lf 9076870017950147264524) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 34636696838159) (lf 8043618164838932889616) (lf 34636696838159) (lf 34636696838159)) (node (lf 516145) (lf 8043591156435308150824) (lf 516145) (lf 516145)) (node (lf 8389369941) (lf 1157515274522755098) (lf 8389369941) (lf 8389369941)) (node (lf 140204578889967) (lf 909809595349286934) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 9597722763) (lf 3506473) (lf 909818389160558630) (lf 9597722763)) (node (lf 163831125213194) (lf 7600896311467144855576) (lf 163831125213194) (lf 163831125213194)) (node (lf 59928551710733) (lf 9150485876150976970798) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781927) (lf 1157559258209747018) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398537) (lf 3178861) (lf 44533509398537) (lf 44533509398537)) (node (lf 1387172460931514421) (lf 7600842270470639566876) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1089990970954113218) (lf 9372080998813587701818) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153054011731607728) (lf 1107960283043233800) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 32437673631771) (lf 963877534184423468) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001528610971) (lf 8043600158137004769310) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368585) (lf 88520081833996) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 7453223274187839537166) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843072142) (lf 7526974227183351070744) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105529) (lf 7600959370658021179432) (lf 2105529) (lf 2105529)) (node (lf 6376087639) (lf 90170758561828) (lf 6376087639) (lf 6376087639)) (node (lf 2105585) (lf 7453232287984164061210) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 2483134469) (lf 3244301) (lf 7453232293481722200100) (lf 2483134469)) (node (lf 98967590600869) (lf 6641584554839210524696) (lf 98967590600869) (lf 98967590600869)) (node (lf 1468216364308684806) (lf 9371729710346070769708) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 778329) (lf 909818394999078950) (lf 778329) (lf 778329))) (node (node (lf 95118293049483) (lf 3350935) (lf 1098987168514752580) (lf 95118293049483)) (node (lf 7449468967) (lf 8043744270026546003992) (lf 7449468967) (lf 7449468967)) (node (lf 114912858300615) (lf 7379517383576880857140) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930637) (lf 1157560360137310318) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14295670937) (lf 3408249) (lf 14295670937) (lf 14295670937)) (node (lf 11437260579666835849238) (lf 7896107269240841109532) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 48934106488855) (lf 9372026966613175435342) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576213) (lf 6125012663782550487052) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 120409073868939) (lf 6346364587667236257808) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685058205) (lf 9298077834343338311710) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357961242) (lf 88520216051726) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372081034555501134010) (lf 9002920913168100835342) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 22541129293829) (lf 3408153) (lf 7748524313849688014884) (lf 22541129293829)) (node (lf 1035927981531660455) (lf 7600833261072361553944) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 13490512009) (lf 8855355984270085161004) (lf 13490512009) (lf 13490512009)) (node (lf 1810593) (lf 111059332055108) (lf 1810593) (lf 1810593))) (node (node (lf 25840603750411) (lf 3195211) (lf 137447141638212) (lf 25840603750411)) (node (lf 3288719377) (lf 7526983236581629083676) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092016033906830) (lf 9371846809433940754486) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1648386740299874350) (lf 6124958618387998687240) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 47830836371463) (lf 3473789) (lf 47830836371463) (lf 47830836371463)) (node (lf 1515577) (lf 6346436652957855711262) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 9372081028500401651824) (lf 122609976631447) (lf 122609976631447)) (node (lf 1684415537923154006) (lf 891789696731480076) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14832345243) (lf 6862963493724590800912) (lf 14832345243) (lf 14832345243)) (node (lf 12819325103) (lf 9298275992726942973982) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675210) (lf 1157562552718147598) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975676) (lf 8781388851895389683734) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 900812294652559497) (lf 3359007) (lf 9224317882944665042980) (lf 900812294652559497)) (node (lf 12416524455) (lf 7896017195049270280216) (lf 12416524455) (lf 12416524455)) (node (lf 129206509461643) (lf 9371765740242601426990) (lf 129206509461643) (lf 129206509461643)) (node (lf 892965) (lf 1157536168196784198) (lf 892965) (lf 892965))) (node (node (lf 783713206245908618) (lf 3359063) (lf 1098993765584830546) (lf 783713206245908618)) (node (lf 16174686353) (lf 8043537106642709839900) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 9298077849736501100602) (lf 14027399313) (lf 14027399313)) (node (lf 9372026984762366017710) (lf 738665112927502344) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 48929945346057) (lf 927848735823216664) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416524441) (lf 8855211861385427648542) (lf 12416524441) (lf 12416524441)) (node (lf 8120901719) (lf 1107974028146950152) (lf 8120901719) (lf 8120901719)) (node (lf 9372063017957162926262) (lf 6051207674188580175886) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 86441664369572614550798358) (lf 8855364976076177129488) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 96718788214909369626001440) (lf 7600878305864728363048) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 141297579491354) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099734106334) (lf 9224470997635414523926) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13624270987) (lf 3244331) (lf 1098969576328691750) (lf 13624270987)) (node (lf 4094009381) (lf 7600959361861928157208) (lf 4094009381) (lf 4094009381)) (node (lf 100344827939109294114897932) (lf 9298077843139431333934) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712081609) (lf 115459526328402) (lf 16712081609) (lf 16712081609))) (node (node (lf 79724190736521) (lf 3285391) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443187381) (lf 8043591149838238384156) (lf 16443187381) (lf 16443187381)) (node (lf 64327135158341) (lf 9372062992111659581512) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007283) (lf 8781541966586139164680) (lf 2007283) (lf 2007283))) (node (node (lf 50029859659795) (lf 954870335466537012) (lf 50029859659795) (lf 50029859659795)) (node (lf 4094124085) (lf 7600896314765679738910) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 1157536164304470028) (lf 14564270233) (lf 14564270233)) (node (lf 69827243499579) (lf 9002749776382260445198) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270361) (lf 6346391613663047041048) (lf 270361) (lf 270361)) (node (lf 9445588753034933305504) (lf 9150485872852442087464) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604055) (lf 909817295487451172) (lf 8523604055) (lf 8523604055)) (node (lf 3252619) (lf 891797393312874522) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90117) (lf 3326211) (lf 1098962979258925082) (lf 90117)) (node (lf 1319057) (lf 7379409281792660979736) (lf 1319057) (lf 1319057)) (node (lf 5167980613) (lf 8043744278822639026216) (lf 5167980613) (lf 5167980613)) (node (lf 14967070935) (lf 141298250907684) (lf 14967070935) (lf 14967070935))) (node (node (lf 24740957921293) (lf 3440941) (lf 9224281855247157641254) (lf 24740957921293)) (node (lf 97318390243469) (lf 9150485864056349065240) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769868) (lf 9298086850338686091310) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136355549855912) (lf 1108000967859552338) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 114908697043081) (lf 3441009) (lf 114908697043081) (lf 114908697043081)) (node (lf 2007221) (lf 7379535384781250838556) (lf 2007221) (lf 2007221)) (node (lf 14564368595) (lf 8855419052257054507084) (lf 14564368595) (lf 14564368595)) (node (lf 2056435) (lf 9224470989938833129480) (lf 2056435) (lf 2056435))) (node (node (lf 85232590831888008332066826) (lf 918841538850160698) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094074909) (lf 9297996769550045495326) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978075) (lf 1157559254048997388) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067163867) (lf 747675610717143054) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 2617319431) (lf 3408145) (lf 9076545771971115532324) (lf 2617319431)) (node (lf 30239724216359) (lf 7600815246673852039192) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489772093634) (lf 7600896322462261133356) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 729169) (lf 1157555957258895398) (lf 729169) (lf 729169))) (node (node (lf 112711552868493) (lf 3506497) (lf 1071967769371164740) (lf 112711552868493)) (node (lf 131403519221927) (lf 9372026936926361485336) (lf 131403519221927) (lf 131403519221927)) (node (lf 113813078204559) (lf 8043681235024925491252) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315497005) (lf 1126034058066739316) (lf 7315497005) (lf 7315497005))) (node (node (lf 14228553884) (lf 3539321) (lf 14228553884) (lf 14228553884)) (node (lf 101717107859607) (lf 9298077833243826683932) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003799) (lf 9372026969911710318676) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664330421) (lf 738667309266403340) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 981886983952621706) (lf 6862891436130552741904) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228341815) (lf 9298086841542593069086) (lf 4228341815) (lf 4228341815)) (node (lf 121510733373595) (lf 1157536164438687758) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 1125977980356362254) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40134926082057) (lf 3195163) (lf 9224263839749136498724) (lf 40134926082057)) (node (lf 31338833174565) (lf 7527055291976643887128) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033081294923) (lf 9371873825534146887724) (lf 50033081294923) (lf 50033081294923)) (node (lf 1712289) (lf 17247862852) (lf 1712289) (lf 1712289))) (node (node (lf 81604190059559036492267526) (lf 3391821) (lf 1126034055449444420) (lf 81604190059559036492267526)) (node (lf 3288670225) (lf 8855148809891132719132) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 9150666024534118629430) (lf 5436448785) (lf 5436448785)) (node (lf 140203907735759) (lf 7453160220494521352200) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 84023517546408279781031942) (lf 3441023) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8120639541) (lf 7379454321087469649950) (lf 8120639541) (lf 8120639541)) (node (lf 122609976533143) (lf 141304022384673) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204444672183) (lf 1098955282677530636) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1302559) (lf 6862972500923845558288) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 7379481348182792060968) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956382669815962) (lf 141297311383574) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 69827243729007) (lf 891795194289618966) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 5033271307) (lf 3227943) (lf 9003083054849314373668) (lf 5033271307)) (node (lf 11342749833) (lf 7822239225953552613400) (lf 11342749833) (lf 11342749833)) (node (lf 8634058123378647646346) (lf 9297996778346138517550) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023655) (lf 1157559257941311558) (lf 2023655) (lf 2023655))) (node (node (lf 1187857) (lf 3375457) (lf 1126035154961088620) (lf 1187857)) (node (lf 12483739828) (lf 7379472334386467536924) (lf 12483739828) (lf 12483739828)) (node (lf 1522263958689046546) (lf 8043744288718243676218) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 1974385) (lf 747672309497905160) (lf 1974385) (lf 1974385))) (node (node (lf 12416393367) (lf 878304192388087836) (lf 12416393367) (lf 12416393367)) (node (lf 8254873627) (lf 8043564129339985739806) (lf 8254873627) (lf 8254873627)) (node (lf 8120901705) (lf 1157507577001721868) (lf 8120901705) (lf 8120901705)) (node (lf 13872528070710259515480) (lf 693632412504244238) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 122606218076303) (lf 9372080975723843518480) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105535) (lf 9371765736944066543656) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 1157555956453589018) (lf 14832804045) (lf 14832804045)) (node (lf 1056895) (lf 7748371185964799000602) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 945840591391571994) (lf 155659)) (node (lf 3020234789) (lf 7895918115857467949080) (lf 3020234789) (lf 3020234789)) (node (lf 5167947781) (lf 9372080988917983051816) (lf 5167947781) (lf 5167947781)) (node (lf 14967038159) (lf 1157560355171254308) (lf 14967038159) (lf 14967038159))) (node (node (lf 42334217674757) (lf 3391797) (lf 1071947978162143270) (lf 42334217674757)) (node (lf 96768634421388) (lf 7822347312344609701912) (lf 96768634421388) (lf 96768634421388)) (node (lf 61028331806735) (lf 9371927869829187059758) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846282987) (lf 141303216980076) (lf 16846282987) (lf 16846282987))) (node (node (lf 7674638256168252850312) (lf 3539313) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16443154597) (lf 7896044218846057807900) (lf 16443154597) (lf 16443154597)) (node (lf 16443449557) (lf 9298276018015710412876) (lf 16443449557) (lf 16443449557)) (node (lf 68727597867093) (lf 639588120148426764) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 102815008792731) (lf 963883583041880142) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107741) (lf 7822320294045380313118) (lf 8389107741) (lf 8389107741)) (node (lf 52232909840411) (lf 1157507577135939598) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578857147) (lf 78072573886478) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 4764852231) (lf 3522833) (lf 945846087204765732) (lf 4764852231)) (node (lf 1324087979945549830) (lf 8855193843688383250456) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1035945575865442498) (lf 7527172396562072010796) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1827037) (lf 1125991177113255974) (lf 1827037) (lf 1827037))) (node (node (lf 918828891648401546) (lf 3211591) (lf 115455969345604) (lf 918828891648401546)) (node (lf 131404458745999) (lf 6198817663272125448220) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532684431) (lf 9372026952319524274228) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574799) (lf 6051162634893771505672) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 47830433718291) (lf 3277179) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282290327) (lf 8855419025868775440412) (lf 12282290327) (lf 12282290327)) (node (lf 103366625961301253300994070) (lf 9298276023513268551766) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135041812513849524) (lf 738667311950757900) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10478020867438799962124) (lf 9371648630159615164432) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4228309039) (lf 8855419026968287068190) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356811) (lf 1071945231530573838) (lf 138003676356811) (lf 138003676356811)) (node (lf 68727329366077) (lf 9002704744784033169430) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 110511187435657) (lf 3326235) (lf 9002920925262728740900) (lf 110511187435657)) (node (lf 10920724719606218129416) (lf 8043564126041450856472) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 120410416455883) (lf 9371927868729675431980) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892547) (lf 141303619682372) (lf 1892547) (lf 1892547))) (node (node (lf 96216999387275) (lf 3195219) (lf 1071965570348187718) (lf 96216999387275)) (node (lf 11879702697) (lf 6420223628153316507676) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 7822320309438543102010) (lf 14027448525) (lf 14027448525)) (node (lf 140203773485231) (lf 693629113969360904) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782210711) (lf 963877532305375248) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 9150341752166807830558) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571222) (lf 1157507576733286408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323415) (lf 909804097791148044) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 34636696870927) (lf 9371729694952907980816) (lf 34636696870927) (lf 34636696870927)) (node (lf 9371806279240076607646) (lf 7600869298665473605672) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369947) (lf 1157560354231730198) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711704186634616894) (lf 1098960780235669526) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 221195) (lf 3408169) (lf 9224471005331995918372) (lf 221195)) (node (lf 1342104577880981514) (lf 9297978751853001097240) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 59928551710789) (lf 7822320302841473335342) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911047) (lf 141300801044554) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854089) (lf 3490145) (lf 26939175854089) (lf 26939175854089)) (node (lf 16241868982) (lf 6862972507520915324956) (lf 16241868982) (lf 16241868982)) (node (lf 981902380739748034) (lf 9371927876426256826426) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 13577380161132188794928) (lf 74774039003144) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7969822190145161576584) (lf 900827139132686376) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001394393243) (lf 7379508364282998194206) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384969) (lf 1157515273583230988) (lf 14564384969) (lf 14564384969)) (node (lf 16712130805) (lf 6125057700878335901710) (lf 16712130805) (lf 16712130805))) (node (node (lf 8191075032088930599054) (lf 6420169582758764707864) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105533) (lf 7896044225443127574568) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 1157560354500165658) (lf 14832738461) (lf 14832738461)) (node (lf 2105599) (lf 9076536759274302636058) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 872488965) (lf 3211529) (lf 9224470999834437779482) (lf 872488965)) (node (lf 3557072901) (lf 9297870665461944008728) (lf 3557072901) (lf 3557072901)) (node (lf 47834058006599) (lf 8043564137036567134252) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 91270270189606) (lf 14966972575) (lf 14966972575))) (node (node (lf 86321394720907) (lf 3391803) (lf 945864778902454340) (lf 86321394720907)) (node (lf 1433647) (lf 9298086838244058185752) (lf 1433647) (lf 1433647)) (node (lf 61028197556239) (lf 9298276001523035996206) (lf 61028197556239) (lf 61028197556239)) (node (lf 8389533805) (lf 137449758998636) (lf 8389533805) (lf 8389533805))) (node (node (lf 5570256915) (lf 3309943) (lf 5570256915) (lf 5570256915)) (node (lf 34638307581975) (lf 9297996768450533867548) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587207) (lf 9371927887421373104206) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566549) (lf 675616914483101708) (lf 8389566549) (lf 8389566549))) (node (node (lf 120409073885339) (lf 1144046259834699888) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 9298059819944828796958) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694811) (lf 1157515273717448718) (lf 67626072694811) (lf 67626072694811)) (node (lf 138005018534075) (lf 1125977980356034574) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 1122313) (lf 3293463) (lf 1107975676206022692) (lf 1122313)) (node (lf 127005875314855) (lf 6420241640352802766872) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027399367) (lf 7600977387255553949740) (lf 14027399367) (lf 14027399367)) (node (lf 1826977) (lf 108860308766788) (lf 1826977) (lf 1826977))) (node (node (lf 25840603766799) (lf 3342663) (lf 130849266565188) (lf 25840603766799)) (node (lf 1071961176731410574) (lf 6715326497336932417564) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8781587041621250719886) (lf 7896107283534492270646) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1648386740367253582) (lf 9224002615577585745928) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 47832447000599) (lf 3391869) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322647) (lf 9150666010240467468316) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441649815) (lf 9372081016405773746266) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827109511223) (lf 9224110704167666089996) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10478164998020239958028) (lf 8043492064049366286352) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8523341871) (lf 9150666011339979096094) (lf 8523341871) (lf 8523341871)) (node (lf 120410684874907) (lf 1107974028549603342) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245789) (lf 7453223278585886048278) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 109961364504713) (lf 3473693) (lf 8781596025174830497828) (lf 109961364504713)) (node (lf 97318121824393) (lf 6715425574329711493144) (lf 97318121824393) (lf 97318121824393)) (node (lf 120410282221707) (lf 9372080991117006307372) (lf 120410282221707) (lf 120410282221707)) (node (lf 133056612319426) (lf 137449758998596) (lf 133056612319426) (lf 133056612319426))) (node (node (lf 96217938911371) (lf 3342675) (lf 9003083075740035301450) (lf 96217938911371)) (node (lf 16174686381) (lf 7379454319987958022172) (lf 16174686381) (lf 16174686381)) (node (lf 14027432137) (lf 9298059835337991585850) (lf 14027432137) (lf 14027432137)) (node (lf 131407143362735) (lf 7305649318299359805448) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 963870386419859607) (lf 878300893584719896) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416622761) (lf 7527046288075924013086) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 141296371859464) (lf 1777753) (lf 1777753)) (node (lf 9372063017957968363702) (lf 9076897039547911536652) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 52228882882575) (lf 9371783738148436525072) (lf 52228882882575) (lf 52228882882575)) (node (lf 499769) (lf 9150395800859894513704) (lf 499769) (lf 499769)) (node (lf 6241820701) (lf 747686059164614682) (lf 6241820701) (lf 6241820701)) (node (lf 140204578824415) (lf 8781559988681230073878) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 10403029131) (lf 3522857) (lf 945847186716393510) (lf 10403029131)) (node (lf 163831125229578) (lf 7896044216647034552344) (lf 163831125229578) (lf 163831125229578)) (node (lf 44535388872717) (lf 9298059828740921819182) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 1157560357721391178) (lf 15503777959) (lf 15503777959))) (node (node (lf 82209907429036952849072140) (lf 3211631) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11363716799950966136868) (lf 8043564128240474112028) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1744981) (lf 9150539933640156676168) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 1125974681821151240) (lf 16577896691) (lf 16577896691))) (node (node (lf 50029859676187) (lf 900827139535339566) (lf 50029859676187) (lf 50029859676187)) (node (lf 16845856923) (lf 9371765731446508404766) (lf 16845856923) (lf 16845856923)) (node (lf 16711885013) (lf 141296639967244) (lf 16711885013) (lf 16711885013)) (node (lf 69827377979483) (lf 7748371179367729233934) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1318945) (lf 7600761203478323494936) (lf 1318945) (lf 1318945)) (node (lf 1450145) (lf 7822320299542938452008) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 141298250580004) (lf 6376087631) (lf 6376087631)) (node (lf 3195139) (lf 7748380193164053757978) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 4630618117) (lf 3293453) (lf 7748380198661611896868) (lf 4630618117)) (node (lf 11544101029) (lf 6715371531134182948888) (lf 11544101029) (lf 11544101029)) (node (lf 1468220762355195910) (lf 7527091331768779194412) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 778321) (lf 1157536166049300518) (lf 778321) (lf 778321))) (node (node (lf 112710479093899) (lf 3375425) (lf 1107994367903711300) (lf 112710479093899)) (node (lf 4228243471) (lf 9150548914451132366872) (lf 4228243471) (lf 4228243471)) (node (lf 131405666967751) (lf 9371765743541136310324) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930605) (lf 1126030759531855982) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295670941) (lf 3424633) (lf 14295670941) (lf 14295670941)) (node (lf 11437512784544570728470) (lf 8043681221830785957916) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 65427317907539) (lf 9372062995410194464846) (lf 65427317907539) (lf 65427317907539)) (node (lf 139104664576181) (lf 693631312992616460) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 837756402579759242) (lf 7526956208386795044880) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 16980091061) (lf 7896134291938117009438) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439179) (lf 141296774184974) (lf 121510733439179) (lf 121510733439179)) (node (lf 9372081034555501002938) (lf 945833994321805326) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 40133315338245) (lf 3424537) (lf 891802893421166628) (lf 40133315338245)) (node (lf 126455515512999) (lf 6641611576436974796824) (lf 126455515512999) (lf 126455515512999)) (node (lf 14027399305) (lf 9150503889449974857772) (lf 14027399305) (lf 14027399305)) (node (lf 1777873) (lf 141300800766020) (lf 1777873) (lf 1777873))) (node (node (lf 43432789794827) (lf 3244363) (lf 1099009158747635780) (lf 43432789794827)) (node (lf 7583703087) (lf 7600770212876601507868) (lf 7583703087) (lf 7583703087)) (node (lf 5436465225) (lf 9371864823832450269238) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735787) (lf 639585918440816648) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 47832447049751) (lf 3506557) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 6420223629252828135454) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 9372081032898448162936) (lf 135804116164807) (lf 135804116164807)) (node (lf 1684412239320891446) (lf 909804095509397516) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 12684861581) (lf 7379472327789397770256) (lf 12684861581) (lf 12684861581)) (node (lf 12819325087) (lf 9372080983420424912926) (lf 12819325087) (lf 12819325087)) (node (lf 8191345281055680184474) (lf 1157515274254319638) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345000124) (lf 9002749780780306956310) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1138699) (lf 3408159) (lf 1071946878650515492) (lf 1138699)) (node (lf 11342766217) (lf 6863008534118911098904) (lf 11342766217) (lf 11342766217)) (node (lf 129207314768011) (lf 7527109347266800336942) (lf 129207314768011) (lf 129207314768011)) (node (lf 958533) (lf 945864784204152902) (lf 958533) (lf 958533))) (node (node (lf 927828394321764490) (lf 3424599) (lf 9003083080138081812562) (lf 927828394321764490)) (node (lf 8855234388183685070992) (lf 9150341751067296202780) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948497) (lf 8043708259921224646714) (lf 16174948497) (lf 16174948497)) (node (lf 8855513644349823500462) (lf 8781388844198808289288) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10330573028833030774806) (lf 963877532842246168) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16711622825) (lf 9297933719155262193694) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 1157560353292206088) (lf 5973401625) (lf 5973401625)) (node (lf 9372058511608756486326) (lf 6124994650483552600078) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 86441664369572614550798350) (lf 9371900831738748370960) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564861) (lf 7822239234749645635624) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 891801247240732698) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099733975230) (lf 6125057707475405668378) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13624369291) (lf 3260715) (lf 1107976775717650470) (lf 13624369291)) (node (lf 3020201997) (lf 7822320290746845429784) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082829) (lf 9371864819434403758126) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712081577) (lf 141301337915474) (lf 16712081577) (lf 16712081577))) (node (node (lf 97316511015053) (lf 3309935) (lf 97316511015053) (lf 97316511015053)) (node (lf 1548469) (lf 6863008536317934354460) (lf 1548469) (lf 1548469)) (node (lf 12544200349672429731908) (lf 8043708269816829296716) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16846348531) (lf 9002920909869565952008) (lf 16846348531) (lf 16846348531))) (node (node (lf 50029859659787) (lf 1080971125033140276) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094124077) (lf 7896044219945569435678) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 945844441829752844) (lf 16711884953) (lf 16711884953)) (node (lf 1702428837122097210) (lf 9076536752677232869390) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 270353) (lf 6420178589958019465240) (lf 270353) (lf 270353)) (node (lf 1630403) (lf 9298059825442386935848) (lf 1630403) (lf 1630403)) (node (lf 6376054815) (lf 909817293339967524) (lf 6376054815) (lf 6376054815)) (node (lf 3260675) (lf 909811792090791962) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 1107970178647883802) (lf 155653)) (node (lf 1351717) (lf 7526983234382605828120) (lf 1351717) (lf 1351717)) (node (lf 5704851525) (lf 9150548923247225389096) (lf 5704851525) (lf 5704851525)) (node (lf 14967070927) (lf 1071946882073083940) (lf 14967070927) (lf 14967070927))) (node (node (lf 42333143965709) (lf 3457325) (lf 945847188461338662) (lf 42333143965709)) (node (lf 103915460010125) (lf 9298059816646293913624) (lf 103915460010125) (lf 103915460010125)) (node (lf 120960239378572) (lf 9371873826633658515502) (lf 120960239378572) (lf 120960239378572)) (node (lf 131956832010408) (lf 1157560358258262098) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 114910844559497) (lf 3457393) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416622757) (lf 7527109337371195686940) (lf 12416622757) (lf 12416622757)) (node (lf 134705007206611) (lf 9298140910026889052236) (lf 134705007206611) (lf 134705007206611)) (node (lf 1990867) (lf 5682236762817187397644) (lf 1990867) (lf 1990867))) (node (node (lf 85232590957988797898440714) (lf 981891933633462330) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8389107765) (lf 9371783745845017919518) (lf 8389107765) (lf 8389107765)) (node (lf 52232909905995) (lf 1157560353560641548) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067163835) (lf 891790796243107854) (lf 139105067163835) (lf 139105067163835)))) (node (node (node (lf 4764803079) (lf 3440913) (lf 9224119724561060380708) (lf 4764803079)) (node (lf 10846928735012546469894) (lf 7822176175558769311768) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 963883583378350274) (lf 8043618180232095678508) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1056857) (lf 1157559255793827878) (lf 1056857) (lf 1056857))) (node (node (lf 112711552966797) (lf 3522881) (lf 1098989367538040900) (lf 112711552966797)) (node (lf 131403519221903) (lf 9298275989428408090648) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532717199) (lf 8855337974269622157364) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792233005) (lf 1126035157578367094) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 116560313417880) (lf 3187075) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819292327) (lf 8043708243428550230044) (lf 12819292327) (lf 12819292327)) (node (lf 65427317907479) (lf 9372081013107238862932) (lf 65427317907479) (lf 65427317907479)) (node (lf 1135043461982863572) (lf 7305649320498383061004) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1286173) (lf 7379400270195359711248) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 9371873817837565493278) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139035) (lf 945844441963970574) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732084845) (lf 9224470993237368012814) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 79791760605864921497911300) (lf 3244315) (lf 7748542328248197529636) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 7600842268271616311320) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486230763086635018) (lf 8043744281021662281772) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 9445732885817342951584) (lf 130852689133636) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 81605370651179753903570950) (lf 3457357) (lf 1126035154961088580) (lf 81605370651179753903570950)) (node (lf 7583703081) (lf 9150296715071022415900) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 9372026953419035902006) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735727) (lf 8781325793804024987656) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985504407) (lf 3473791) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825541145) (lf 7527028273677414498334) (lf 3825541145) (lf 3825541145)) (node (lf 135804116066455) (lf 137449759055994) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775308983) (lf 1107962482066489356) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 17044242358287) (lf 7527055287578597376016) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819226783) (lf 9150368779262130241576) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 1157555956185153558) (lf 1810525) (lf 1810525)) (node (lf 69826975227999) (lf 909809593067536406) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1812062219) (lf 3260711) (lf 9076870031144286797860) (lf 1812062219)) (node (lf 11879653513) (lf 7896026202248525037592) (lf 11879653513) (lf 11879653513)) (node (lf 8634058124478159274122) (lf 9371783754641110941742) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1892551) (lf 1157560357452955718) (lf 1892551) (lf 1892551))) (node (node (lf 9346855575561) (lf 3408225) (lf 9224480056511715786868) (lf 9346855575561)) (node (lf 133053390700724) (lf 7527046286976412385308) (lf 133053390700724) (lf 133053390700724)) (node (lf 1522266157712302098) (lf 8855419042361449857082) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 13577380161132323242032) (lf 891787497708224520) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 14563877015) (lf 981891931620196380) (lf 14563877015) (lf 14563877015)) (node (lf 11585104751533025091610) (lf 8855220868584682405918) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973286937) (lf 725164211797442572) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445950812216) (lf 7748326143371455447054) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 122608365592731) (lf 5829873772398985314328) (lf 122608365592731) (lf 122608365592731)) (node (lf 1548473) (lf 7379535391378320605224) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 1098966830100152346) (lf 16980353237) (lf 16980353237)) (node (lf 1056893) (lf 738675008532152346) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 1161938600137375748) (lf 3514795) (lf 1098962979259252762) (lf 1161938600137375748)) (node (lf 3557105701) (lf 8043492068447412797464) (lf 3557105701) (lf 3557105701)) (node (lf 5704818693) (lf 6862972516317008347180) (lf 5704818693) (lf 5704818693)) (node (lf 17114587351) (lf 1125990074983677985) (lf 17114587351) (lf 17114587351))) (node (node (lf 42334217805837) (lf 3424565) (lf 1098969576329019430) (lf 42334217805837)) (node (lf 103365905588364) (lf 7896134288639582126104) (lf 103365905588364) (lf 103365905588364)) (node (lf 52232104534087) (lf 9150666020136072118318) (lf 52232104534087) (lf 52232104534087)) (node (lf 16040943819) (lf 134151224066156) (lf 16040943819) (lf 16040943819))) (node (node (lf 7674638256168252833928) (lf 3211639) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499191) (lf 8043618171436002656284) (lf 1499191) (lf 1499191)) (node (lf 16443482325) (lf 9372062994310682837068) (lf 16443482325) (lf 16443482325)) (node (lf 68727597867061) (lf 9002650696090946486284) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120407194837147) (lf 981902379597906006) (lf 120407194837147) (lf 120407194837147)) (node (lf 95509714816837451367415836) (lf 7896107270340352737310) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 67626341195803) (lf 725164211931660302) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578791643) (lf 1071934784022282254) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 2617434119) (lf 3211543) (lf 90167201792036) (lf 2617434119)) (node (lf 1324087980348203014) (lf 9150341748868272947224) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1646665) (lf 7822320301741961707564) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 1157562554328760358) (lf 1827033) (lf 1827033))) (node (node (lf 918828892453707914) (lf 3227975) (lf 1071972167417741380) (lf 918828892453707914)) (node (lf 855780697969049742) (lf 6346391615862070296604) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131406606491791) (lf 7379535399074901999670) (lf 131406606491791) (lf 131406606491791)) (node (lf 69826572574767) (lf 630578719186059272) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 17044108140551) (lf 3309947) (lf 17044108140551) (lf 17044108140551)) (node (lf 16577388711) (lf 9150566931048665137180) (lf 16577388711) (lf 16577388711)) (node (lf 103367511432038939215151126) (lf 9372081014206750490710) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135043461982617780) (lf 8781388846397831544844) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10478164982626875817996) (lf 6346391609265000529936) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4228309023) (lf 9150566932148176764958) (lf 4228309023) (lf 4228309023)) (node (lf 122610245001371) (lf 1157555955648282638) (lf 122610245001371) (lf 122610245001371)) (node (lf 114852675792889672658288700) (lf 6125057705276382412822) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 110512261177481) (lf 3375389) (lf 9076707901557701165092) (lf 110512261177481)) (node (lf 101716168335525) (lf 9150368770466037219352) (lf 101716168335525) (lf 101716168335525)) (node (lf 129206509478091) (lf 9150666019036560490540) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990891) (lf 135250735710276) (lf 1990891) (lf 1990891))) (node (node (lf 113809185431691) (lf 3227987) (lf 945866979670638666) (lf 113809185431691)) (node (lf 11879702673) (lf 6641584557038233780252) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 7896107285733515526202) (lf 14027448521) (lf 14027448521)) (node (lf 131407411798191) (lf 693629116653715464) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 100066162573463) (lf 878288798956634136) (lf 100066162573463) (lf 100066162573463)) (node (lf 12416639145) (lf 6420241643651337650206) (lf 12416639145) (lf 12416639145)) (node (lf 9076770979996205891734) (lf 141296371531784) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323383) (lf 9002920912068589207564) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 52228882915343) (lf 8855247882485865283600) (lf 52228882915343) (lf 52228882915343)) (node (lf 516157) (lf 7822230227550390878248) (lf 516157) (lf 516157)) (node (lf 6241869853) (lf 1125988427595989014) (lf 6241869853) (lf 6241869853)) (node (lf 115457138711704186097745982) (lf 1107967979624628246) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 5033385995) (lf 3424553) (lf 9224480012531250675748) (lf 5033385995)) (node (lf 163831125229612) (lf 9371765728147973521432) (lf 163831125229612) (lf 163831125229612)) (node (lf 42336231399437) (lf 7896107279136445759534) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911015) (lf 1157555959674814538) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 3514795) (lf 44531361898505) (lf 44531361898505)) (node (lf 1482805) (lf 7379481341585722294300) (lf 1482805) (lf 1482805)) (node (lf 1089988771796639938) (lf 9298239979323086733370) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 16175194321) (lf 1071931485487398920) (lf 16175194321) (lf 16175194321))) (node (node (lf 1269787) (lf 878300894926897196) (lf 1269787) (lf 1269787)) (node (lf 12819325083) (lf 8043591150937750011934) (lf 12819325083) (lf 12819325083)) (node (lf 16711885015) (lf 747686058225090572) (lf 16711885015) (lf 16711885015)) (node (lf 16712114361) (lf 738668408778031118) (lf 16712114361) (lf 16712114361))) (node (node (lf 8191210140627843104918) (lf 6862891440528599253016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1515697) (lf 8043618178033072422952) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 1157562553523453978) (lf 16980353181) (lf 16980353181)) (node (lf 2105597) (lf 9224110711864247484442) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 2483101701) (lf 3227913) (lf 747687702660694052) (lf 2483101701)) (node (lf 10773132750418941878276) (lf 9371657641756916432920) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 47834057990151) (lf 8855220876281263800364) (lf 47834057990151) (lf 47834057990151)) (node (lf 17114587295) (lf 141298384797734) (lf 17114587295) (lf 17114587295))) (node (node (lf 95117487743115) (lf 3473723) (lf 108858899480644) (lf 95117487743115)) (node (lf 4228243495) (lf 9371873814539030609944) (lf 4228243495) (lf 4228243495)) (node (lf 61028197523471) (lf 9372062977818008420398) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584194637) (lf 141304022384748) (lf 7584194637) (lf 7584194637))) (node (node (lf 12147990681) (lf 3342711) (lf 12147990681) (lf 12147990681)) (node (lf 65425170161687) (lf 9371783744745506291740) (lf 65425170161687) (lf 65425170161687)) (node (lf 65426915254355) (lf 9150666037728258162766) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389566517) (lf 9002686724887965515788) (lf 8389566517) (lf 8389566517))) (node (node (lf 102815008776331) (lf 1144052856904466556) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091067) (lf 7600977379558972555294) (lf 16980091067) (lf 16980091067)) (node (lf 67626072629275) (lf 747686058359308302) (lf 67626072629275) (lf 67626072629275)) (node (lf 138004481663163) (lf 7748542316153569624078) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 13745036271623) (lf 3326231) (lf 1125990074983940132) (lf 13745036271623)) (node (lf 127005875364007) (lf 7379472332187444281368) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614601) (lf 7896125292435443646508) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810649) (lf 141300532297796) (lf 1810649) (lf 1810649))) (node (node (lf 43432789811215) (lf 3375433) (lf 134148204101700) (lf 43432789811215)) (node (lf 8781505959783715618958) (lf 6862900449926877265948) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297806) (lf 8043681236124437119030) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1648386740367253550) (lf 5534662808028219293704) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 47830836371475) (lf 3416479) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968320663) (lf 9372026939125384740892) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631495) (lf 9298276037806919712880) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440148023) (lf 747674508521160716) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10537361549) (lf 6346436645261274316816) (lf 10537361549) (lf 10537361549)) (node (lf 8523341855) (lf 9298239963929923944478) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855771) (lf 1157560353694859278) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245757) (lf 7748371183765775745046) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 109962438246537) (lf 3490077) (lf 9002956954059747770404) (lf 109962438246537)) (node (lf 11879653543) (lf 7379508360984463310872) (lf 11879653543) (lf 11879653543)) (node (lf 129207314800843) (lf 7379508373079091216430) (lf 129207314800843) (lf 129207314800843)) (node (lf 958573) (lf 137447611514948) (lf 958573) (lf 958573))) (node (node (lf 113810124955787) (lf 3391829) (lf 9076897073632771997770) (lf 113810124955787)) (node (lf 11879653521) (lf 7600815248872875294748) (lf 11879653521) (lf 11879653521)) (node (lf 16174948557) (lf 8043699252721969889338) (lf 16174948557) (lf 16174948557)) (node (lf 140203773255855) (lf 7453223270889304653832) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117659959279767) (lf 878301993096364056) (lf 117659959279767) (lf 117659959279767)) (node (lf 12416622745) (lf 7600833264370896437278) (lf 12416622745) (lf 12416622745)) (node (lf 5973401685) (lf 1071945231127920648) (lf 5973401685) (lf 5973401685)) (node (lf 9372063017957968232630) (lf 9224470992137856385036) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 52231030431767) (lf 7527172381168909221904) (lf 52231030431767) (lf 52231030431767)) (node (lf 1056829) (lf 9371756729744811786280) (lf 1056829) (lf 1056829)) (node (lf 8389369933) (lf 1157516374034399258) (lf 8389369933) (lf 8389369933)) (node (lf 140204578824383) (lf 9002920917566147346454) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13624254603) (lf 3162411) (lf 91266713419814) (lf 13624254603)) (node (lf 1417261) (lf 8043618169236979400728) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 7600977388355065577518) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175128777) (lf 1126010968322555978) (lf 16175128777) (lf 16175128777))) (node (node (lf 82209907429036952849072136) (lf 3244399) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622757) (lf 8855220867485170778140) (lf 12416622757) (lf 12416622757)) (node (lf 48933972369477) (lf 9150548940839411433544) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846332147) (lf 7453376393276635529224) (lf 16846332147) (lf 16846332147))) (node (node (lf 50031738724379) (lf 927848737299611694) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004373065261210) (lf 7379535385880762466334) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368537) (lf 1157533965281181708) (lf 14564368537) (lf 14564368537)) (node (lf 69827377979451) (lf 738668411462385678) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270367) (lf 8043483061248158040088) (lf 270367) (lf 270367)) (node (lf 2105521) (lf 7896107275837910876200) (lf 2105521) (lf 2105521)) (node (lf 8523604059) (lf 891802896977936420) (lf 8523604059) (lf 8523604059)) (node (lf 3219847) (lf 747682207786909722) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 4630814725) (lf 3211535) (lf 747687705345048612) (lf 4630814725)) (node (lf 12080971941) (lf 6862945483724127797272) (lf 12080971941) (lf 12080971941)) (node (lf 1468220762757849094) (lf 9371765739143089799212) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 761945) (lf 945847192018108454) (lf 761945) (lf 761945))) (node (node (lf 112711552835723) (lf 3408193) (lf 1126008766681628740) (lf 112711552835723)) (node (lf 7449468943) (lf 9371909843336049639448) (lf 7449468943) (lf 7449468943)) (node (lf 114912858267791) (lf 8043618184630142189620) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722466349) (lf 1157562559160598638) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12080873624) (lf 3449251) (lf 12080873624) (lf 12080873624)) (node (lf 12416639143) (lf 9150485866255372320796) (lf 12416639143) (lf 12416639143)) (node (lf 52232641470487) (lf 9372081009808703979598) (lf 52232641470487) (lf 52232641470487)) (node (lf 139104933028053) (lf 693631315676971020) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 981871590655615114) (lf 8043465042451602014224) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12684992669) (lf 8043708244528061857822) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139091) (lf 891801246435426318) (lf 138003542139091) (lf 138003542139091)) (node (lf 9372081034554964132026) (lf 1071934784022609934) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 40134925950981) (lf 3473689) (lf 8781541981979301953572) (lf 40134925950981)) (node (lf 126456052383911) (lf 6715398552731947221016) (lf 126456052383911) (lf 126456052383911)) (node (lf 14564270217) (lf 9298077842039919706156) (lf 14564270217) (lf 14564270217)) (node (lf 2105561) (lf 115459526115396) (lf 2105561) (lf 2105561))) (node (node (lf 43433863536651) (lf 3260747) (lf 1108016358136594500) (lf 43433863536651)) (node (lf 3288703017) (lf 7822131141761518780444) (lf 3288703017) (lf 3288703017)) (node (lf 7583965263) (lf 9371873831031705026614) (lf 7583965263) (lf 7583965263)) (node (lf 132507192090831) (lf 6051207670890045292552) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84022336846697872777953286) (lf 3539325) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3825655833) (lf 6641584558137745408030) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 88520216551438) (lf 118211661586583) (lf 118211661586583)) (node (lf 1684415537855774774) (lf 945832893065232396) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 14832345229) (lf 7527046280379342618640) (lf 14832345229) (lf 14832345229)) (node (lf 17114325179) (lf 7379472340983537303592) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675162) (lf 141297311055894) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606779068) (lf 9076536757075279380502) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1006739467) (lf 3490079) (lf 1098968476817391652) (lf 1006739467)) (node (lf 97318121808009) (lf 7379517368183718068248) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634058124478226456770) (lf 7600896323561772761134) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 958501) (lf 108862456561734) (lf 958501) (lf 958501))) (node (node (lf 927837190414786698) (lf 3539287) (lf 9224471030620763357266) (lf 927837190414786698)) (node (lf 12550856885) (lf 9371702679952213475356) (lf 12550856885) (lf 12550856885)) (node (lf 1728595) (lf 8855364999165921312826) (lf 1728595) (lf 1728595)) (node (lf 9372026984762365821102) (lf 9002749773083725561864) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 84628054252200188107210760) (lf 878288799225069596) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622809) (lf 6862972508620426952734) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 1125988426656464904) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 675618013994729486) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550765582) (lf 9150666003643397701648) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564857) (lf 7896026211044618059816) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 1157536165243994138) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099197104318) (lf 738675005847797786) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 909811796654784651) (lf 3309867) (lf 1125991174495567910) (lf 909811796654784651)) (node (lf 7315234853) (lf 7896107267041817853976) (lf 7315234853) (lf 7315234853)) (node (lf 121509793849485) (lf 8043708253324154880046) (lf 121509793849485) (lf 121509793849485)) (node (lf 16174882985) (lf 1071972170840522834) (lf 16174882985) (lf 16174882985))) (node (node (lf 97316511015049) (lf 3342703) (lf 97316511015049) (lf 97316511015049)) (node (lf 16443220149) (lf 7379517370382741323804) (lf 16443220149) (lf 16443220149)) (node (lf 12544308438262711230546) (lf 8855365009061525962828) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16577880275) (lf 945830695786921992) (lf 16577880275) (lf 16577880275))) (node (node (lf 50031738740763) (lf 1135014320561684532) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124061) (lf 8043618172535514284062) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 141296640294924) (lf 1794139) (lf 1794139)) (node (lf 1702429936633724986) (lf 9224110705267177717774) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1319071) (lf 6641539518842936737816) (lf 1319071) (lf 1319071)) (node (lf 1663171) (lf 7822347321140702724136) (lf 1663171) (lf 1663171)) (node (lf 8523604047) (lf 1157536165915082788) (lf 8523604047) (lf 8523604047)) (node (lf 3285391) (lf 945840589646626842) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 1125984577425801242) (lf 90119)) (node (lf 29140078370853) (lf 7600770210677578252312) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899512325) (lf 9372026945722454507560) (lf 4899512325) (lf 4899512325)) (node (lf 17114587355) (lf 1157555957124677668) (lf 17114587355) (lf 17114587355))) (node (node (lf 42334217707533) (lf 3506477) (lf 8781596026274342125606) (lf 42334217707533)) (node (lf 846773498580074636) (lf 9371846792941266337816) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 8855419035764380090414) (lf 1695823) (lf 1695823)) (node (lf 136354878521512) (lf 1126015366369067090) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 7674566190327676371080) (lf 3482023) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134702591025317) (lf 7600896313666168111132) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832804051) (lf 9150666036628746534988) (lf 14832804051) (lf 14832804051)) (node (lf 2007157) (lf 6051171644292049518604) (lf 2007157) (lf 2007157))) (node (node (lf 85232590957989897410068490) (lf 1080971125435793466) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094009373) (lf 7527172388865490616350) (lf 4094009373) (lf 4094009373)) (node (lf 67626341195859) (lf 1125988426924900364) (lf 67626341195859) (lf 67626341195859)) (node (lf 139105067032763) (lf 909805195021025294) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 1543626759) (lf 3457297) (lf 891802890871013412) (lf 1543626759)) (node (lf 1324087980348211239) (lf 7895963151853741735960) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1035941177416278210) (lf 9297996777246626889772) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 729121) (lf 1107976778603741222) (lf 729121) (lf 729121))) (node (node (lf 774704907479523466) (lf 3547567) (lf 1107996566926999620) (lf 774704907479523466)) (node (lf 131404458746023) (lf 9372062965723380514840) (lf 131404458746023) (lf 131404458746023)) (node (lf 131406606491847) (lf 9371864822732938641460) (lf 131406606491847) (lf 131406606491847)) (node (lf 13429788193594314162220) (lf 5239505895649074839560) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 12819292311) (lf 8855364982673246896156) (lf 12819292311) (lf 12819292311)) (node (lf 65426780905495) (lf 9298239994716249522262) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135043461982863540) (lf 7453223273088327909388) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 33537051025421) (lf 7600761199080276983824) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 8043735266125826129950) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066955) (lf 88520216379406) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727732019261) (lf 6051225692985136201750) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 79791760605869319544422404) (lf 3277083) (lf 909817291930681380) (lf 79791760605869319544422404)) (node (lf 89462576903014139050622984) (lf 7822203197156533583896) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1486237360156401674) (lf 8855419034664868462636) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1925351) (lf 141303216980036) (lf 1925351) (lf 1925351))) (node (node (lf 81605370723237347941498886) (lf 3490125) (lf 8781560015069509140550) (lf 81605370723237347941498886)) (node (lf 7583703057) (lf 9297870667660967264284) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 9372062982216054931510) (lf 5436416017) (lf 5436416017)) (node (lf 132507191861423) (lf 9224047651573859532808) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 118208171548823) (lf 3506559) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639529) (lf 7822176178857304195102) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571270) (lf 1157502079175065608) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310421719) (lf 1125976880844406796) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 34636696870935) (lf 7600842263873569800208) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325167) (lf 6715425583125804515368) (lf 17114325167) (lf 17114325167)) (node (lf 6241869909) (lf 1098966829831716886) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186634747998) (lf 82470620397590) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 122891) (lf 3309863) (lf 9224443983734231646244) (lf 122891)) (node (lf 6789194545579406164104) (lf 8043600154838469885976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679437) (lf 7527172397661583638574) (lf 1679437) (lf 1679437)) (node (lf 1892519) (lf 1126008769299300422) (lf 1892519) (lf 1892519))) (node (node (lf 26939175854093) (lf 3440993) (lf 26939175854093) (lf 26939175854093)) (node (lf 16241836212) (lf 8043555121041219354652) (lf 16241836212) (lf 16241836212)) (node (lf 1522266157846519826) (lf 9150566947541339553850) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 111225898279995991998988336) (lf 909801896486141960) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12416393353) (lf 878304192522305566) (lf 12416393353) (lf 12416393353)) (node (lf 12685107355) (lf 9297942726354516951070) (lf 12685107355) (lf 12685107355)) (node (lf 8120901657) (lf 1157509776025010188) (lf 8120901657) (lf 8120901657)) (node (lf 13872528070710259286072) (lf 693632415188598798) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 105014031999119) (lf 6198808653873847435288) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548465) (lf 7600896320263237877800) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 1157559254988521498) (lf 14832803997) (lf 14832803997)) (node (lf 1056889) (lf 8781388854094412939290) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 1107970178648211482) (lf 1597579)) (node (lf 2751766533) (lf 8855148807692109463576) (lf 2751766533) (lf 2751766533)) (node (lf 11953868503918762827780) (lf 7527055302971760164908) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14967038111) (lf 1125990077601628196) (lf 14967038111) (lf 14967038111))) (node (node (lf 81000834017446539126980612) (lf 3359031) (lf 1125991174495895590) (lf 81000834017446539126980612)) (node (lf 103365704188044) (lf 8043708241229526974488) (lf 103365704188044) (lf 103365704188044)) (node (lf 61028197556295) (lf 9298239972726016966702) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250187) (lf 141303619682412) (lf 16846250187) (lf 16846250187))) (node (node (lf 1812127763) (lf 3252619) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 8855274910680699322396) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269854716114) (lf 9372081008709192351820) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 8121131093) (lf 9224011624975863758860) (lf 8121131093) (lf 8121131093))) (node (node (lf 102814874558603) (lf 1080981571400237142) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685107381) (lf 8043681222930297585694) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694859) (lf 1157509776159227918) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578791611) (lf 1098956382189158414) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 4764917767) (lf 3227927) (lf 1071946878650187812) (lf 4764917767)) (node (lf 100617059377319) (lf 9297915701458217795608) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 7896107278036934131756) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827025) (lf 108856349327393) (lf 1827025) (lf 1827025))) (node (node (lf 918828892453732493) (lf 3260743) (lf 1098993765584617540) (lf 918828892453732493)) (node (lf 1071961176731410598) (lf 6420178592157042720796) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8781650092566125297862) (lf 8043618185729653817398) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856700463) (lf 9002641686692668473352) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 30238650343447) (lf 3342715) (lf 30238650343447) (lf 30238650343447)) (node (lf 16577388695) (lf 9298140883638609985564) (lf 16577388695) (lf 16577388695)) (node (lf 119311441748167) (lf 9298239996915272777818) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 9002749775282748817420) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020239958042) (lf 6862900443329807499280) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523341879) (lf 9298140884738121613342) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356763) (lf 1098966829294845966) (lf 138003676356763) (lf 138003676356763)) (node (lf 114852675792889672121417788) (lf 738672806824542230) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 110512261243017) (lf 3391773) (lf 9224281854147646013476) (lf 110512261243017)) (node (lf 92919941079177) (lf 9297942723055982067736) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813212455051) (lf 9372026947921477763116) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925315) (lf 141303753916484) (lf 1925315) (lf 1925315))) (node (node (lf 113810124972175) (lf 3277139) (lf 1098989367538319434) (lf 113810124972175)) (node (lf 16174686383) (lf 6715371533333206204444) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 8043681238323460374586) (lf 16174948559) (lf 16174948559)) (node (lf 140203773452495) (lf 6125057697579801018376) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117658348617879) (lf 878294296514854936) (lf 117658348617879) (lf 117658348617879)) (node (lf 12416639129) (lf 6862963501421172195358) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061472918) (lf 891801246032773128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310192311) (lf 9003083041655174840332) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 52231030431771) (lf 9371765723749927010320) (lf 52231030431771) (lf 52231030431771)) (node (lf 516153) (lf 7896017203845363302440) (lf 516153) (lf 516153)) (node (lf 6241820749) (lf 738678859909857306) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711701987074490430) (lf 1125982378402545686) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 614411) (lf 3457321) (lf 891803990382641190) (lf 614411)) (node (lf 163830319906826) (lf 7379535382582227583000) (lf 163830319906826) (lf 163830319906826)) (node (lf 59929625469003) (lf 8043681231726390607918) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577781959) (lf 1098989370558283850) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361882121) (lf 3539297) (lf 44531361882121) (lf 44531361882121)) (node (lf 1387141674337476644) (lf 7527055294175667142684) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 1089990970819895490) (lf 9372026955618059157562) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 16175194289) (lf 1098953083654275080) (lf 16175194289) (lf 16175194289))) (node (node (lf 17044376608787) (lf 927848737165393964) (lf 17044376608787) (lf 17044376608787)) (node (lf 16845889723) (lf 6863008537417445982238) (lf 16845889723) (lf 16845889723)) (node (lf 14564384921) (lf 1157516373094875148) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812229816) (lf 7305649321597894688782) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8191210140627843104910) (lf 7379400274593406222360) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515681) (lf 7527172394363048755240) (lf 1515681) (lf 1515681)) (node (lf 1826911) (lf 1157516374705487908) (lf 1826911) (lf 1826911)) (node (lf 2105593) (lf 747682205102555162) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 4630585349) (lf 3178765) (lf 7305658340891777351716) (lf 4630585349)) (node (lf 99517413531813) (lf 6420223625954293252120) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757857351) (lf 9297942734051098345516) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778333) (lf 891803996489564198) (lf 778333) (lf 778333))) (node (node (lf 112709673787531) (lf 3277117) (lf 1071965570347876420) (lf 112709673787531)) (node (lf 3154436111) (lf 7896161310237346398232) (lf 3154436111) (lf 3154436111)) (node (lf 100949364644900102929432590) (lf 9372080992216517935150) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194605) (lf 1157559260625666158) (lf 7584194605) (lf 7584194605))) (node (node (lf 14295474329) (lf 3375481) (lf 14295474329) (lf 14295474329)) (node (lf 65424633159703) (lf 7527172387765978988572) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587159) (lf 9298239990318203011150) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329169461) (lf 6051225687487578062860) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120409073901723) (lf 5756068777307456864272) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058221) (lf 8855355976573503766558) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357961290) (lf 1157516373229092878) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9372081034555501134042) (lf 909805197302775822) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 13745036271621) (lf 3375385) (lf 7453376408669798318116) (lf 13745036271621)) (node (lf 100067236446375) (lf 7527046284777389129752) (lf 100067236446375) (lf 100067236446375)) (node (lf 14564270279) (lf 8043699245025388494892) (lf 14564270279) (lf 14564270279)) (node (lf 2105565) (lf 111061479538756) (lf 2105565) (lf 2105565))) (node (node (lf 43433863553039) (lf 3162443) (lf 135247849947204) (lf 43433863553039)) (node (lf 1071961176664227982) (lf 7379409283991684235292) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092566125265038) (lf 9150485880549023481910) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1648379043718479918) (lf 6051171642093026263048) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 47832446984211) (lf 3441021) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651826838) (lf 9372080982320913285148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068499) (lf 9372063014101892137072) (lf 135804653068499) (lf 135804653068499)) (node (lf 69826975031351) (lf 747674511205515276) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12684861595) (lf 6420241635954756255760) (lf 12684861595) (lf 12684861595)) (node (lf 12819325111) (lf 9372026940224896368670) (lf 12819325111) (lf 12819325111)) (node (lf 138003407790235) (lf 1125988427059118094) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606975708) (lf 738672809508896790) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 109962438312073) (lf 3522845) (lf 9076743930354720194596) (lf 109962438312073)) (node (lf 101716168335497) (lf 7600869289869380583448) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410416439435) (lf 8855256906177794457646) (lf 120410416439435) (lf 120410416439435)) (node (lf 892997) (lf 141304022384708) (lf 892997) (lf 892997))) (node (node (lf 113811198697611) (lf 3424597) (lf 9224471026222716846154) (lf 113811198697611)) (node (lf 16174686377) (lf 7895963154052764991516) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 8855355991966666555450) (lf 16174948553) (lf 16174948553)) (node (lf 9372026984762366017742) (lf 7748371176069194350600) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1253401) (lf 900827138058944536) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 8043555122140730982430) (lf 16711622837) (lf 16711622837)) (node (lf 5973401673) (lf 1157559253780561928) (lf 5973401673) (lf 5973401673)) (node (lf 9150697582724241866934) (lf 9224479999337111142412) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 52231030431759) (lf 7600977371862391160848) (lf 52231030431759) (lf 52231030431759)) (node (lf 466993) (lf 7379517376979811090472) (lf 466993) (lf 466993)) (node (lf 6241755165) (lf 88521021358106) (lf 6241755165) (lf 6241755165)) (node (lf 140204310388927) (lf 9076870023447705403414) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 10403045515) (lf 3195179) (lf 1071947978161815590) (lf 10403045515)) (node (lf 3288702989) (lf 7527172385566955733016) (lf 3288702989) (lf 3288702989)) (node (lf 100344237589254090412032012) (lf 8855355985369596788782) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15503794345) (lf 1157562556744679498) (lf 15503794345) (lf 15503794345))) (node (node (lf 82209907429036952849055752) (lf 3260783) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1515701) (lf 9371729701549977747484) (lf 1515701) (lf 1515701)) (node (lf 51132995625029) (lf 9372026963314640552008) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 891787500258377736) (lf 16443662547) (lf 16443662547))) (node (node (lf 32437673615379) (lf 927848737702264884) (lf 32437673615379) (lf 32437673615379)) (node (lf 1548349) (lf 7527109338470707314718) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 909815644810723340) (lf 16711885001) (lf 16711885001)) (node (lf 68727731871803) (lf 8781388847497343172622) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270365) (lf 6198817661073102192664) (lf 270365) (lf 270365)) (node (lf 2105505) (lf 8043681228427855724584) (lf 2105505) (lf 2105505)) (node (lf 6376087583) (lf 1157533966891794468) (lf 6376087583) (lf 6376087583)) (node (lf 3227907) (lf 9224119719063502241818) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1006706695) (lf 3244303) (lf 8781397866791225835556) (lf 1006706695)) (node (lf 12081004709) (lf 7379454317788934766616) (lf 12081004709) (lf 12081004709)) (node (lf 118211393167559) (lf 7379535393577343860780) (lf 118211393167559) (lf 118211393167559)) (node (lf 761937) (lf 141298385125414) (lf 761937) (lf 761937))) (node (node (lf 95118293082253) (lf 3440961) (lf 945866977925742660) (lf 95118293082253)) (node (lf 61026049777679) (lf 9298140881439586730008) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439695047) (lf 7822320306140008218676) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389501005) (lf 1108019657409740916) (lf 8389501005) (lf 8389501005))) (node (node (lf 14228357272) (lf 3473785) (lf 14228357272) (lf 14228357272)) (node (lf 12416639127) (lf 7600977378459460927516) (lf 12416639127) (lf 12416639127)) (node (lf 65426781003847) (lf 9298140914424935563348) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028021) (lf 9002704739286475030540) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 981886983952629915) (lf 5829873768000938803216) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091037) (lf 8855364983772758523934) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439131) (lf 1157533965415399438) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298289549712696230074) (lf 1098956382189486094) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 22541666230281) (lf 3490073) (lf 9002902910864219226148) (lf 22541666230281)) (node (lf 126456052433063) (lf 6862972505321892069400) (lf 126456052433063) (lf 126456052433063)) (node (lf 972891882211819656) (lf 9371864818334892130348) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1777825) (lf 141301337702468) (lf 1777825) (lf 1777825))) (node (node (lf 25840603750407) (lf 3293515) (lf 1126030756914511940) (lf 25840603750407)) (node (lf 3288702993) (lf 7895918118056491204636) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 9371900852629469298742) (lf 5436465169) (lf 5436465169)) (node (lf 132507192090799) (lf 6124994647185017716744) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84023517438318590189256710) (lf 3359103) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120639543) (lf 6715371534432717832222) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164759) (lf 17247862817) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775538391) (lf 76973062258700) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14832607389) (lf 7600833256674315042832) (lf 14832607389) (lf 14832607389)) (node (lf 12819292335) (lf 7600833269868454576168) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029609626) (lf 1157540563022135318) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609204125884) (lf 9224110709665224228886) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1812045835) (lf 3178789) (lf 1107975676206350372) (lf 1812045835)) (node (lf 11879653541) (lf 7527091320773662916632) (lf 11879653541) (lf 11879653541)) (node (lf 8043708269824413548682) (lf 8043618181331607306286) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 565285) (lf 141300532609094) (lf 565285) (lf 565285))) (node (node (lf 927837191354318991) (lf 3359067) (lf 1099009158747635820) (lf 927837191354318991)) (node (lf 16308953269) (lf 6420241642551826022428) (lf 16308953269) (lf 16308953269)) (node (lf 50033618231379) (lf 9371873833230728282170) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372026984762097385646) (lf 9076536749378697986056) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10330573028833030774792) (lf 878300893853155356) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1531963) (lf 7379481342685233922078) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 725157614727577612) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393817) (lf 9002686725987477143566) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 87421577519247) (lf 9372026932528314974224) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564849) (lf 8043600163634562908200) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 88521021685786) (lf 16980353243) (lf 16980353243)) (node (lf 9445881518900173848766) (lf 7305649328194964455450) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1155085) (lf 3326251) (lf 7748542329347709157414) (lf 1155085)) (node (lf 7315234829) (lf 8043681219631762702360) (lf 7315234829) (lf 7315234829)) (node (lf 120960239378634) (lf 8855364992568851546158) (lf 120960239378634) (lf 120960239378634)) (node (lf 16711753897) (lf 1157555960211685458) (lf 16711753897) (lf 16711753897))) (node (node (lf 114910844559503) (lf 3375473) (lf 114910844559503) (lf 114910844559503)) (node (lf 1482917) (lf 8043600157037493141532) (lf 1482917) (lf 1482917)) (node (lf 12544308438262509879364) (lf 9298086866831360507980) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023667) (lf 8781596009781667708936) (lf 2023667) (lf 2023667))) (node (node (lf 50031738707987) (lf 1135014320695902262) (lf 50031738707987) (lf 50031738707987)) (node (lf 8389107771) (lf 8855274911780210950174) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278219) (lf 1157555955514064908) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204713140459) (lf 747675608032788494) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1319069) (lf 6715326495137909162008) (lf 1319069) (lf 1319069)) (node (lf 1728707) (lf 9150512894450206359592) (lf 1728707) (lf 1728707)) (node (lf 6375989279) (lf 945846092506480676) (lf 6375989279) (lf 6375989279)) (node (lf 3293443) (lf 84669643653146) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p34924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17cc2888519206e19cc2154dfd85d60b9c1c791952032413c6fe8df906de0bdc1fc82c905a208da8dec175034a071401b80e3002e005400280030002029c13a826b10ee1fd440e882d019204f4186801107f60ff41ff8651237a16442489092a37b465481451bb83fa0eec0f451b9800600040648445236f20748dac927117146ce091811d063a466a8d8c64b002146be62b8860a35b22ec46651ab91c224b28d4c0c9234f465c45651a5a1e222e28d1cc5909cd46863358652a33f112486e88b906be1fd4175882d061a04f28cec2ff0246047410e857506b205aa8cdc57502d546660648863232f243c40f451d8a3a145c314519585fe0b9a8c9c6690ca5464645587f5117211128c7c941112120c60028001062e20c28c6c68b0ca5462e33087d10eb5108e1fd8422a3131f8c2fe87cea30f1f8c3e75185926a213a8c1c7e90dd245fe1ec8905120e228286ec0050006061c42387fd117a1122494c8cd0b2f243c49445198a4214642cb862911be25044714831827a20c43fe886504553a7e17f83031e5d249637f865291e3250446c462185c60bac37f870305fe41b2294c92511e10c4e89490e8861f0c3c01c829700060004440826e861f00e401b81c5052e45fc189830f062e0c3407581fb002600541c385290366213c42988071016227444283d90502195414b803900021884175835f22de220689288768c431be437f8e9e8c2f0c2c10f4529838a00dc000800500720a5c8bf830d062e0c3c1899183027e0e1c00a801303f603ac00186210b9a0f6444e880711020a0411488610fea210c465818706be0d8c29485210caa0bac37c87030e0a4372294c5cd0c420f6444d881111b2174c30e8617000a13942945183852e00e400088310ffa21941145181911622344038809113a21441ec8621036545fe0028001044a04f48bec86522f723e441851798fe21fb43f58d1d0d5a345a63dc7f10fda1fac64b8c910d3231ea8b8c5931cc51c3e11087f10fda1fac31b863107ea0f8c387868b0e061e5c8b886d70db20ab4252913b0b7545de8ae8418916323844585175889245ce8948272a2e31984387516f80ce0a5c1394805900a21fa8b6c87d100300343ffc8010ffd45ae2249129222144ce8998418a2d32014434516790d210748b2c8051165458e493881ca2c314f40aa515f80621fc43f786810d0610b412084190452457645888e110cd456e3308680a247139c62c841ca237198432950fd8d1643e63f887eb0cc21b5a731c51f083a43ac62cc8ab18af249c46548bb921e22ea387c7ed0fd6315c38788798e061e5a387c70f0c6e18c462c85bb07fa315c389c7030ca51c3e62c86490e1e448c87c470f98ae1fb43f586490f321fbc89090fd06be15f43878de721da21e43fc88cd1cc643aa387c35f0afa195411083e307ea0abc3f787ed1bc2446c089829910f21fe446684e50e1e1c4c6494e638cc63a8428f86651cc5456647088d0a2af23e44675155806208aa8a9c29904dd454632a8e90a29f00a414f822ca29b3a8427c8e4e98b3315c3f687eb0e0216c462c8798a29710fc34451498cca12ba42fc92510bd205e4928816a28f1fbc3f685090e4945162239143801a22ec880c90f0fed31661af857d07ea0fac62c8e6d1d16450c8808288a287378c035914304e221f440088bf21d211ac723514384fa381c8a0c2ff043d44968788228a20344fc8964c59a2760d7c2be8c58a1d301bc2234dd180de43a262cd125227e3744332910118b201ac71d887d091e44f289fc7ef0fda0c04393513da21a1122892ce3b18b221f440088bf05320fac1fa828904420f8c157806f088e112424791170cca397a88bc7f10fda449488b513b87fe194a894c87d221b238445f510780da112262cc29921da09cc0378ddc98af1fb43f5864d0d1e441c3cd8e3b0c6e18c42dd857d04420f8c1fa82af0c9e193432387f10fde44a46f08e8b00da0a6462b844911721fd4430910d05d5315e11087f10fd60fc41f18487091e397c898842b1d2214f46e18337062e315c3558c58a273123c89bc449226b1074899d10b117122a649288a8a25338ec11083e307ea0abc89486571c8d44c63f787eb0a761d42897c07101f20372896c6551d2d44a62be864d22520baa895c27504dd44a614c91290fea218432387f10fde4436186910d044d44a60378877117209bc22391258fe21fb434e86a5191d38ee73586571c75445e60b86991829441e347864d0fde1fb43ca91071cd6195473887270602445a883c64d06be191c3f78dd10fe2449487e910d220d449e32a8ea0a1fb43f474b510780da08841f183f5055e0a64876887710fa1fd44008861117e08a40168031224e441c88090ff1b9219546e15101a202398a893c7f10fd6321c64586ab0891449632691238fde1fb4890c3030e4d447e3279118a23b09f4703511ba1da3a2a88cc0710021445e32b91158cb237ca6e8c7ef0fda378432a8de70e4e0c0432c8dd0a22743cc139511180d609ca887c87d04e544361208682a217249c4555109921e21e2883c59121f144166f18e6d0b2239fa881c03121e9440632a8e5ea1ff193c326853d09e143f632a8e8aa1f71a743528d2ea1f33a0432a8e7aa1ef43b487ac22d21e721dc878c92710c143be247841ca1db01ac14c8272a1d7044c27350e9891e1122873c0310459) (ReplayFast.packedGroup 6 0xf141e491bd0742184c5c38b930fc614944f991f523e6285c05b8a22a3eb290405b8a78a3e70f7c01982ff04ce19dc11f51cf8e661cdc54d51c1a0b21644827452586f20cec1ec852505dd2e4e52880b715292e1e51e80b714c127ce51d80b714ad27ae4f580b713e52d4609380b10402470c2a9862d0c6a18f42ba85790af615bc0f58b43171a2e2c5c88ab70fce04545b5871106860a6c18785cf0ba22e1c5c9839f07f207041d080a516a20e048c0c2f307b21496445893511390c3e3f3850111aa201c47289190c5214943b2429b85a20b2c5a88dfb07020bcc4458807113a0a6c1ec426b838a05b40938037007203ac0fd80b1002600541358771061e0ce41ee83e5237e47044fb8353069a27f44ff918106ea46ca8e0c3e507ba0d648e78375168121160c388cd0ec7243c422430f806600dc09391c1038a00ec00a8013002e07ec076803904d60c3c50189f70ec60f7c8f782ff04ce199c33f82ff14220d8c50083b7077a0b844ff8a150ea6472639990328ec700cc01b91c1034a04748e4838f0ec547263b8816d2391474e6f98df107f147261ba876386c62802187c771034a049c8e185530c6a18f42ba85790af615bc8e48123171a2e2c5c883db0ba61f9c17f830f0e0e140446a880711ca246431485250ec50c3e3dd90310e162e4a135c1c502da049c01b80390162005c009801504d60c3c1ee91bf034a474c1f683e506aa0d648f882191e4547c610e8286a3cb194c37a850ea3b719f4507430f80660054009801703f603b401c803700760c3c1358127238247940d281c523b6047417f8f3323da3c828f7c1a5023946d68da882ca3db0dbc19291eb8e060baa8edc1a5024e470c2a985750af215ec2b7812316862e345c58b910ba61f9c8f48b51070e476a8f4c2171e4547960e291e4a3cf19fc50851e5834a472408e91e385fe3c8a8f0c2d1072e085c8efcd6b1ad20fe28eec217050d47260d28127238647242a985750af215ec2b78b51171a2e2c5c883870ba61f9c8edc1b3109e2144403880911ca235c28e84faa3030e0c8c04e119c1e38441fc51d98402470c31e83f8a3af085c14451d58df6194a8e0c16d016207f40f4816d237a05d48e051d393ee47461a9811ca39f0df419c835506b20d3c59e8b3f23030e8c8c082eea39b19cc32951cb85a20a228e4c201238618f42ba857902462d0c8e3c39705a20fe28e0c3e1016207ac1e2862d0c12184c8e18a4b016e2a3a8dfc1fd03d146f61f080b103d60eec1e2862d0c26470c8dcca71016e28fa8d9cb4106b228028cfc85507b22034451519d945e47145fd519b860a44ae126821c9ceb047473a81229bf72d7c8e289fa8ffb0c0c3df426b84d606940e28127006e0054019800500021ff437f87030e0a37ec83690590a4604fc62bc4e718ae20b26fdc2ff023a048c10e83591ce9207642388f910f51ff613581a5038a00dc0028003000220743fe80b7233d1ff601b80e3000a000c00087fd061a04f441687f510ee22e48cd800322551ff6071800500060bac1af8187108e1ff443d88bd23360d7c6fd519b815e119c223481d861e005440e919b001e01d480c904f2366005440e919b00ea09ac0e2919d23820d7c174830320961954823519d800a000c175835f030e211c3fe887b04e5466e40e8017002a40a48a0c3fd0021207613581c5006e00140018001232a0c3409e882d0fea210c0c3835f05fe0ba2135c30f034a049c00a8033103a164413587030e0a416484482ff043a0474091824d1ceb15d48e1426b903a164413580b7052605d42be830f034a07140b68127006e02c400b8015006639d400791411be24054815829d09de40bc281866d047e0c7419291c303d2047416e8a00a28307140d2817504d602dc40e803701c600140018001232a0c3409e882d0fea21dc45c919d015e119c222512985fe047273ac0e3014e02a413a8467000637f6222912904e120761358293061e069409380150066207432487031d0e01d48418e75209e466c6fe4e878ca200426fed0831cea08e417f824d1bf920761358175061e071400a8e87001e01d440e91412032413c8d9c29d20921a2c3368652a3370bfc8d94dfd823a466c091481d806e00540028003000209d440e8dfca33b09d48dc4e8784d605d418781a5038a00dc0718017002a00140018001014e09d4743881d233946e60018270a33b0a4c1758391202a0a7481782890cda0b4411c4e87834a038c053827502ea071401b8005000600048ca881d861a04f441687f50a3321dc138426b834a049c00a80330a32164413587030e0a3a1c8ce905884d705d40e28037000a000c00091bf0a3216448de800f02ea15f418781a5038a05b4093803701c602c400a82eb05ce46ec13580af08ce46540028003000209cc8dc8877090e124c24887f5105a04fc28884f12036414c81c866d085509ae01d8037007200cc001800104ea02748e38443019220743fa887704d5471e5a28a05170e0d4c8e2c2010af205aa8e1c20102d514668de807502ea0c3c0e2816d002a470428c86490e06420c827823f05fe087c171828507720dd28e0c037000a000c00091bf861a04f441687f510ee09ca6fdc00304ea09aa28cd1bd00ea003c2e68175061e071401b80ed03f60054002800300020b9c17f90191bf609cc43b87f5103a20b4064813f090e)) (q (ReplayFast.packedGroup 6 0x2b3456783af240e1aa415942ef802a213c42888071012227444683d905de2f541d78bc68f9f0f344218add15ae2b3c56d87330ab20acc35487cf128623163b388c39012246a421c38317a22f4c5e785cd0ab220b60d687f58c52213c49a88e4862b07ec18a87f5070606ac4288809111a0bba3facad5016e2b2a18acbc1016e2f2a0c0c1fd024e470c2a9862d0c6a18f42ba85790af615bc0f581f107420eec1e083c507920c540c681150fea1ff40c087e30fce33e20c0c82d0b8e06046508525196520b6651852519691ff66798c9f19621f9c29247f599a21f9c6658ccd199e1c5e2e38180862b0e8418a8be517f22f5c569837d0fce0cfc27dd19f03550c5609183df062a2bb457e8b19163a2c0c39a84fb042e09a457144fb84ce199c3ac9032862b0f7c1ed83150356213c42888071012239446b8477042e0c2c38b85d309f614043fe87f504d21efc638870b18e51fd661787f518611ff66668cd10feb1f9c28e4717985a332c1348c6a88ef099c1e9c667047d0c561ef83db07a60df41c58387199633346688cd3183e174c18782170e0e099c8f687ba84d717142f085e7141a28240c0c5f1242d04f60fd80ed01d600e401b81c504d604f4058812702da0f748df831513ee0d6c5088001000a000c00a835313fa0d344ff87e709fe060442187f5105a04fc2ac89e507e20f9419c847703d21c1c388870d1412284c2f387be89ff0e8c292447783f603b40758039006e0714135813d0162049c0b683dd237e0c544fb835313fa27941f783e507020e144fc8a130bda07041eac099129a004218ac3e5067205b400b8015000a000c000835506b20d3c1ae8aab167e2cf45a58117168e1c442af81e907020de459c81810796210c5a287f50b9e20b4187813e83d31f9c179888b100e227448c83d9062a1d9209ec13d0ffa0f6c0e2803700660054009801703f603b40758039007605b41358b5103d227940ff8a0313ee046c504847713f213fc502871707120f5450985ed03811c5e23c91da87ab038c27f8033002a004c00b8037007607ec07680eb007205b40e2826b16a207a44f289f70ffa04f423b80ab00ea06f408d8a09140a173c4fc8127000a000c00083d506f60e24500818114260ef41dc8843142a37ec3fa80b7105a281c09f85f9242e283430287870b7d13fe0e280370066005400b81fb01da03ac01c803b02da09ac5a881e913ca1ff41ed81ff129a47ea23bc1c5129a085c9068f22879707fc2f580a5038104f601980150026005c0fd80ed01d600e401b803b02da07141358b5103d2280c09387fd13fa482c6fd80b7140e0f8c1ed89e503fe27dc09e89f9070219f4507920923fe07042f385eb141211e4502413d8ffa0f6c0e2803700660054009801703f603b40758039007605b41358b5103d227940ff920f141204f40e085c50bc217ac2f68a0d140a284c46187e50e2e48443bb87ad126e24e4404880b11ae231427f859108ed04f60e2803703d200cc00a801703f603b40758039007605b41358b51241e282450181270ffa482c6fd80b7140e13341f189e503fe00140018001037a029450285cf118648441af9213142a0f2c3f1830d027a20b43fa8843030617d490b8a0b0ad6182c32252178aaa137c31484fb242b239446ac93511a9484e26683e307420f0c30889ff0c8a14942bb87e7142148461d08005000600045008181076e0ef442189ff142a1fd419d87e3105a0f6409f88a30aaa17e4475c80d11d618a2905c3b924162802461c5cf0ffa0e840f48033002a004c00b81fb01da03ac01c8037007605b40e2826b16a2049c002800300020f541bc8a0103020edc1de83b9108627fc50a8dfb0fea02dc416813f0aaa17e439b862911c623944088807127e230c3e5847721bb165486e520f8ffa0f6c0e280370066005400b81fb01da03ac01c803b02da09ac5a881e913ca07fc4a685e70382483604c8010a4170e841df83c713fe2854443c7e30a491ff60e2803700660054009801703f603b40758039007605b41358b5103d22794443839903fe27dc4a6811b1412231c4fc888307f20b5c50787fd08f228148fdc5eb23f6070223cc5cf0d3a11e28fdc09b00211ff601b803913ee27941cc8015002e231c4fc8389142617b43fe48838fda1fbc3f88a131422283c2e883890e16157c34d85010502235c48e8882918f0e64168821723a5221e0e2803700660054009801703f603b40758039007605b41358b5103d227948fd839d0376087c7914479850211e444388ed118d47ee0fd80eb006e07141358033002a004c00b80ed007200ec0b68b5103d227f48fd89e503fe280c4fb812707f20b4416b82cb13f2283c6fd83810fd202dc503920923fe07042e285e70bd617b45048a0514261c5c35282810f6222144838938a3ff07fc0de91fea4131fa41c08005000600042f786110c16285450583b30d5a481c09e882d0fea210c1348180a40f0cec39b920587b2461c901c89b2403250449f51ff899a19148fec571024147ee00a8005000600043f087eb0fda1fbc50a8a1314220e14386834305e6222c403889d07b20ea41d78181027a47e642191f7924e20b28f9c7e10fd61fb43f78a15142628441d991bd870a0d0c4f9c70d230107a60198015002e07ec07680eb007200dc01d816d038a09ac5a88127016207f40f481eb0782) (ReplayFast.packedGroup 6 0x79609391c51062079403982e1023d20c626683bf143604ec513856b0b33107c21f41e5824e4714266811f05c201d42cc82c903c9166605785e308fd0b862b884cd10a610fa0c4c181027a00ec01b80eb03f602c400980150312210c1708a03016607440e980b5148229e44f78957023a2a7c2cc83db07c60f1c1dc83bf106116662cc91e114692a7e0398010946322ac20d46218c0a1912170c1891086060451880330026005c01b803b024e18841708073002a3c8c17f862085c302c40cd819d07720b844f5c9eb11bd28c63108843002e004c00a8a30948b180c3224a3181c628c4791825f061228f66b88d7307f119de318863307f10b8630284cd10a612c41fe84550cee0b843294a3195b60b4410b839723a5287630284cd07c60f842ee844b0c8a10dc25849eb816e02d46fd493f89a6214c302844b09610c561e383b9077e0c5246fca0701662912426c89d07b107966ec8fdd1e36375c0f248438c4204f400b80150eb30bfc7ee46218312047230ac13b14c116661658387035621344278811100e24fc44e82ad056608bc35486d514ba2a1c3f1918706220f621e4c9ff016628f20f2c28507f106260c0813d024e00ec05880170026005401991c30c5a18ec2ba85790ade06242cc8615079207940084615824606b41dc819b00e6478a2cccfdd09d70bfc091428189d613b438085be831300cc09391c30aea18f41008181027a00ec0718017002600540c48123238e2b6c14043c987f60ff42584281802e004c00a91e28313470c2bc857501c602c41408123031206b20f2c00f00f60792140d1c30ade15e42ba863d0c7618b41008123238e3c6c053800f00ea079625884b50cd610a20d6c1ad016e02d45af41ad971202cc6344189859647641848fdc830304f4093803b006e00e407580ed03f602c400b8013002a00cc0fe818103ca0ce41ee91bf03e217bc304860f0c2a06b40c58189050228c45148a27143a1f8c1d4877907920d441a58a2d14321cc41bc85738f96147690183d8879328c43f18a270e2e289450d84ff02362862140c1fb06a60d3418a80110c5e18b41fd843e835b049c05881fd07ba07c430a860f0c1218ac2f783f107ca07ec8e889e7146228a451387e30b9a1c5c0d68a25109a213c408880711be2394314851d0ab2166451687710ee6210c51741e5830207f40938037007202c414083c50eb207944a78a17016e288c30981eb031200420f2c75905020f241e283c107760f8c1ed83a1030207f4093803b006e03ac07681fb0162005c00a81e50c2607ac0c4818d13d62a1c5378a4114ba29fc3f1877903722a7c322857315061ccc31045738ae615b453d871714f92a7e2fa87e3099e2a0435687cd11ff24fc40888ff0dd127ae2668853228212c20f2c28107920f141e08181027a00ec01b8017170e47d45c989eb0c1e079433f91cf0eaa40124f5c03703020a041e283c1079200ec8fa875903fa049c0588017002607ac0c48b93170e19fc54f89eb0e6622424f5d1b11d0e1d4a448c1b51e891d6614083c9078a0f041dd83e3074206040fe813d007600dc01c80eb03f6004c3ac8a1f13ce28c450e8a1b142e1f8c1be80b70356288c426884f0c2613344088807112222741ec833f145a0d942bb87790eea191451485df145d1d6614083c9078a0f041dd83e307b60e840c081fd038604f4093803b006e03ac0fd80b100262b3441889eb0c261d640f549eb87920f141e083bb074227aa418c9ef150e29bc52e87e306fa06ac426884f1022201c448889d07b20cfc54183650ee21de43ba8a7f150a1c7c2ef87ba8eb31d642b8811e8eb31334322883115fa133403d84b10cee19fc20f875890632bf401b8039002e004c0398677047e3d144188f3495fb06842ed811e93d707ec5c391f5172646e44f587e306fa06ac4278807113a0f6419f867f153f2a4405b8a4c862b0c54543485387f60042140c18103fa049c01d8037007203b40fd80b1002e00548df81f10c5618c4304860f0c26185414081890316214c54f8a311452289c3f187170236289254fc39907f2049c16591f5153e19fc16f8add15db095419b4adda3621d4254fc2cb23722e4c1cc8b870cfe473c31047558eaa19243ac462185d6188437c87030ef21dd43dd8a9e95ab0cdc442c6ff05d1214e74382e88503049c05881fd03e2185430786090c6218ac2f78181027a00dc01c80ed03f6005c0098acd0502279c5188a29144e1f8c2e68717035a2894426884f1022201c46f88e50c5214742ac8599145a1dc43bc87730e422874517838f0f750a0600a801301d600dc093813d03022b3407180b1237e07f40f88631238e2b6c30981fb15ba0b2c4f58ad5070e06ac429880b110a0a0400980150caa3a7a56ec017002600541fc83091e452b6e03980a695af1bec3a84ad5946602dc51c4aa78fc61f9c5534acf901e23ba566c1810239210e38e87ba862b1f8c177ca5d14aa13fc537418183fa04f4093803b007203ac07681fb0162005c00980150066060419c83dd07da0d541ac834f06ba46fc0f885ef0c12183c3098615062a0bbc0c5811710862b3427f8bdf17ba1c5c5ed4acd97d62fb438b8be890872f445e68717179d0bbe01c831505dd1f3e15682b30cda08f218ac7e30fce3022177c13d007203ac07681fb0162004c00a83150f9e0bbc0d58add15ae))) (q (q (ReplayFast.packedGroup 6 0x74c0e8812703f602c41d086150fc21fb43f7811b0bde24fc5488a93151618862af86208bdf17bc3f787eb0eaa23145328a9d239e27ca462c7ef0fd604ec5368a690e6227bc802488394c604ec54b461585960e640ff812707f20f1c1dc83bf0cfe2a9c30a893f152a29c45308a910e660cfc08d8a8b0abe279c54785e10c0619142698a890b9e1ff631488c511cd18561cc81ff05960fe41e383b9077e19fc5538615099a15cc08d855514ca2a6c54e8a73152e2a642af91cf13cd155609d8a630e2e299a1d0c1d30166049c0fd89eb0a4a292408d8a470aaa0e843f087ed0fde293c52686218e1617441d7c629242a14021d0c4cd0ae6292c38b87e70cfe293214dc39903fe07ec0588883059617bc4ff83a10c7a15ac2bb83f9141628441e3873505350e862f789ff0742281c49f8a0b0cfe284439a87fd0c42282a1d0c5ef13fe0e843f087eb0fde1fc450a8a11141e17f41d787330d5623fc8c343a18bde27fc165839903fe0fe41d083c70772285450085fd12e619fc5088733023628242af895313ce28342f08a4493cf1f8c2e38779118f18a446387ca92e70e640ff82cb07f20f1c50a85ef13fe282c39b867f0535254e2fe87e309a6135c5028a0f0b9e1aac3149187118f48044714883929a07ec4f588830c5a18d42b585770ae2282c5088a090fce1c5c506888b8022064422b8280910713342928a0b0cfe28443f3811b14121c5c506857307c6220c46389f88ffb1fac3aa89f28c4328443f384cd0ae6283438b811b141115ce0ff862084d700cc00a8013002e03b40758039006e00ec0c08189035a04f40fd80b104d607440e980b50ae61ff42a9863d0ad615dc2b889730c2a17bc16581ff1116299454d8a9706761f9c38884ff03d229cc1bb8acc91170b2c0ff813b14d2298c3f3834311161c4438b83f9061e299c2e78a1d14bd185654685ef0c291ff6165812712a61ff4266867f127e17bc4f3493f8c16107c49f89fb87fe15224f3c1ff13ce299454d87e709fe29cc1c983b907f21fac3aa8a9d0e6627ca4f3c13b14d2222c4f387eb14da1d5439889f39bd627be0da8d8493cf07fc1fc83c7077229b452d87310796299c310c5e10c41222e1a187e706ee0e7c1ec8a6b113a1c34403888791160bca3fec2cb03fe17bc530833b110e19fc54887e709fe29c41c983f90fda1ff45494887878e0ee454a888714e1254e093895314ae24fc4b9ca590276294c2f7c3bf0bdd24fe266860b083e15242a784b70dfa198c36686528ae702cc09381fb016227ac51d84cd0ae6154c31a856b0aee15c45248a4d148e1f9c1a187110e2e0c3c52585cf14861fe62258481013624fa2b9c4cd0166074c0e881fb0cfe29343f383430a4a292409d83c90ff215cc3f68a4f0ffb0e144f9457383fe15cc32247f98bc2179c5258717148d15ce2ac83430fce18143088a4b14a21cc41e58a3f0f9e0b44519838107b2231444f43cb86861f9c2b9426b80660054009801701da03ac01c8037007606040c481ad027a07ec05889fd04d60a4c165920b0bde27fc8f3818903fe060401b80eb03f60054002800300021f9c1a184ff079628040648393103e0fe43fc87ed105e284c09f83850e1a15640f445ef8596166611782ac87970d0c3f381ff09fe28041c983f90fd61fb43f88a151426283c1d78733070a1aac28e918884d7049c0fd89eb1bf647f413543ab87962812135c1ff13fa47cc33f8a110fce13342928a0b0756166413586448b330d0c3f385ef0c0a18445068a150e620ecc2cc87cf140215ce1bc87790ae51f3e0ff8393076e0fe22ccc3b306861f9c16882d713f2283c1c086ad240914962668598875727f40ff91f30cfe28443f38343099a282c2ac83ab14121c4418787170b8a188450643ab942227fc5058735099a07fc2f386450c220a6e3aa81e5912240120d6c12703f6470c8e28115022e154c31686350c7615ec2b781e5016607440d682cb0a4a13ec14d83ab06760d0c65b44fb877e08bc56a43ab85360eac27d87e719ea04ec65b452587260ee48ec44fb8a4a1ff41bc8cb70e2246021d5ccad0276333214dcc99027632820d6c1fb035a31ac636897318aa31c438883430fce0c3c38b85cf18de319c2258281036a1202140c2810b75079609391c30ade15ec08b8115238a06945c68b8b16a22dac5c88711036e0d0c3f3829b0e2e47645c783a103262dd41bc91808313060409e803b006e00e407581fb0026062419c81e50756287c5a18ad306aa0d740e88bc913f62fe21d5c33906a60d641ad8a55140627bc57e8a8283cb06241f683dd0672060409e8037007203ac0fd80b1002607941d589f713ce02cc0e88a17145613ec1c18a1906961f3a515c7e70fd228b433c8a2a87570ce40588355069e0d741d583ed07ba1f3a58ec3e507ba2c661ba8acb8e060b9a1d5c1fb075602cc0e88bc1159627ec5e243ab95562cf45a58b3f16760e0c3f383ab09f52bf60e889fb87061f9c27d482d816e02d44fd41e583120d648e84189830204f4093803b006e00e407681fb002600cc0c481e5143e2d0c56991c303a6154c2ba857b17e62fe42e987e7105907960c48181027a049c01b803901c6005c0098015006647144fb80b3016a285c0f28a22959b0ee41fc48438dea194a0f2c127238a27dc0f2811d1e460c2410d883185920a32170c2ff0439) (ReplayFast.packedGroup 6 0x201c42781b28b8b01fc05189cf03f617122e7c7eb0fde331c3f88cc50fda33243f08d53087217bc30a89031012246c31085cf197e1c2c36ec55f0ed1173e3f587ef198e354c31084390fe233142f78615120620244368e430b9e159c536804f17c6197c1254621868e0d245f1804f14d9173e6a984390fd61fc466285ef0c2a240c404891b107634fc3f78cc70fda33243f087690ece1c342e78c9b02ba154a30ac7eb0fe233143f086410c6e18c437586e5098212f426486a9197632f44e7848501f212da2f7c2c5058e2f8c02689ce8b9f049c39787eb0c7a18c421c8e5f0a9e149c66045c5899203da2ccc2c709921baa2b9c38b0bb21da43d889190aab24d44994553823229b2292c64107ee0fd4051810c89ff1c2c2af85d10ed213f446a891888f31bdc8a34421901e21021eac2170d050f2e0ba87771bd90f266be827b1c050eae36f86470db90e86381837305d50e06034844486733a2c14c8e1e862b1be489f430f80ee068a177c4e70537003446788f90ff50a0633486d684d70dcc0cd424d8cd6060210cd109119907a643491650835079629e818083a701dc00841ad8b1e13920cac5e1032207020c9c3bb032a07ba0c4c2d1042e099a0c0c3fb085504f61f1863103dd00e601d8037007203ac07681fb0162005c0098015006604f40c08189035a0ce41f881e5032627dc50f80b3016a285c5118a2b099a074c512826b0aa618d42b58577144e28b409d8717143628a41a58a190e220c3c2e787f91441074e26683f103fe179c2b886450c16289c09d8a1b07da0f7418e82ac832707940fd80b106a60d341ad8193053607440e980b503d2255c54187e705de0a0458e41e986b60d341a98339024e08641d081e9062a0d6c54d834d14ca0fb41ee82ad0566093436a875523922a7218ac56b127d07a61ad834d06a60fb41f283dd0672256452b8a6115222a2c2af871103d20e0418a8a388743144409d888314c2294c534855f0e220c3c26687e70b8a173c2aa87f914bd08661ad834d06a6049c2b883a1075624fc4ad8a6514b22a6c3f384ff043229ca1d5c35b069a0d4c4ac8a5714c22a443f384ff043229c21d0c5710bce0d6c1a6835307e207fc09d8a6112aa294c53484cd0ae61914533861114da1cc41e5821914b50a6e1ad834d06a607ec4fe89ff14221f9c27f829b23650c56156824d241a0a1a14dc94d04330864140c18f002108661a683531639064e1a681e5105a0f2446f8193016604ec5208a490ad614920c9c1e5105a237c1a683c906b60d4c1f883e5067207ec50189fd14221f9c27f91b3043228242af871103d20e044fc82810ad6282c38b830f141a173c0c983aa85031334292857314161c5c5064219905a237c266834d07920d6c1f881ff0bce15c432285250c22282c50a87550e6e22442f3835307ca07fc0e08feb07aa087a0f2c3ed07ca0ce40fd835506b20d3c1ae821903a602d41408bc917ae2fe43f384ff17ca045c5f9855f0e2207a41c081e517790a061ae834f06b20d541f883390af2045c14084cd0ae60a6c2928bcf180a300460187e70abe1c442e383ae853704ec5ef8bc717b62f842e3855f0e220c3a140c3ed07ca0ce45ff8bcb17b22ff43f3855f0e2213fc0f48be7070207945df421986ba0d3c1ac835507da0f9419c8b3d167e2d2c3f384ff022e46cc5a3855f0e2207a41c08b3903cb2c740da91f0835b06240c0813d024e00ec01b803901d603b40fd80e30162005c0098015006606b40f289f7143e02cc0e881d3016a285c511821905021f843f687ef233a28b408d862114490a061cc894f03fe28ac08d8a2504d618b431a856b144e04ec38b8a1b14520efc1fc82c9074207fc14081c108ae112c0554219824e286410c87e10fda1fbc8ce91bd1459086650c8a1f099a253c0ff812714560864512826b0aa618b42b58577144e28b409d871706861c4450d8a29061e0efc2e885cf145e28841cf844b07f212c425a84210d9a0a8c32986ff066d09ae51284cd0ae614945148717144d086650f8571143e13340ff85e70c8a182c513813b14360efc13583f9059208647ee81b51e4509ae1ce8219036e3f720f2c1ff024e07ec05891c3238a045408b85530c5a18d431d863d0af615bc5a1896b17922fcc5fc8bf5016602d438887e7068604ec38b8bc317e20c3c5eb8bf70ba2173c1df8bfb17de0e7c22583f9096a0a0416486d5054606440da8219066e3cbc37c8adc835b06240ff8181027a00ec01b803901d603b40fd80b1002e004c00a8033035a07944ab8a03016607440e980b5148229e4165826b07320c541fc829b078e0ee41df8553150e29bc52e813b14fa15a42b68a7b15061ccc4f38a7f0eb20e860c88010862b1f843f687ef150a2a0c08d862114f50a6e1cc82cb03fe0fe41dc83bf14ba04ec53e860b14de07fc08d8a7b0eb206e432284cf09962a0453b829b146a06d48f4429b86f611e2135c2cb03fe295418a826b07f21f843f687ef150a46f4541426b862a0b2c1c9839f150a1f942cc82ee83cb00cc00a8013002e03b40758039006e00ec0c08189035a07fc09e812704d60e6414d83a10c5a18d431e856b0aee15c42f782cb07f20f1c1df87550c2a299454e91cf03c918561e383bf0eaa04ec5368a690e6207922f7c0b3024e07ec4f589511492293452387e70e2e222c52543a1816a)) (q (ReplayFast.packedGroup 6 0x201c1238d2290df241c43748d583f223524aac7ed0fd61fc469c85d90ba22cd408d8d2292a7247441d4951918a253e3f587f11326004249fcb350bb223fc1c4815a913f227c1ec48c587ee01c446249318fd61fc44c980110fe21fac1fb83f507c601c4039893f055a04f46488bb70166277c04b809508021d644988e1e929b1994341493f8fda1fac3f88d390c6e18c41f583e300e201cc03a8d970e1e0dd42df8db919de1ddc69849318fe21fac1fa83e301620a5c1568c9090d71984341484183f2057c07b88239076247441248119a46046c65542478236213c47f8b3483af1fac3f8864107ea0fdc08589df0c7a131c21f8cf6822f075c3f887eb13260044038807300ea045c59a87f50c2a091a3fac7ed0fd61fc469c87ef1a6e1c2c3868d23023232aa261c29d1c450af64a0888e848f1fb43f587f11a720e2c2ec83f7027a2edc09387ef1a6e1f8431b86311bce36c40b981cb1a6216fc3b8870f0f5a3894498832b1022027c447833f0631075e1fa83f107d60f8c0eb91d8822f1fb43f587f11a721fbc08b8d3683af1fc43f5899300220fdc3f687eb0fe234e43f78d370c620f8c03881f1176e075c59a8117822e210404d80991a461004627870b040f1a9474741d783ea01c4019807f0fda1fac3f88d390fde34dc3f083f507c617641c588ff109e201c435889d0986313c0eb8c07068e0af41ec83b1075a0e9c648809f19de0ab411082dd048e081c65541d78fd61fbc3f88d37009e012467b89df057e075a261c7ed0fd61fc469c85d903ea01fc47f884f100e208c038803307ea0fac1f18095013a277c20084c301ee0ae41618c91180e0ab4127828883af1fc43f587ed1a72176426387e10ac607dc47286290bf634a444e8823071618f41f880f701e600cc02081d715460f648e1833f0292027a0d8c1f702e617dc3fa81b0923723b441f490d9c8e0a6470a490580f20042481c149238523fe1c581b291bf2164471482790762474473480b9016209a42cc94110b123560af83890365233e493890c91231fbc3f58890918b01cc09e48918a8a1d42445c16102a1221e131821c901f025400847598fe21fb43f58759101e34e230ac7ef0fda1852441c10d13bd21a6727846b1ce521063f787ed022e0454396482d8fde1fb43f58d3b0e6a34b2415c6290ed2230c473480f8d3a314a3acc7f10fd61d623fcc7170fe21fbc31e864122951d6634c86a5189d1c5e3f887ef0c8218f41fa83f104ce10fc333868088031fc43f58d090fda343c34984010e23380c372c65f1c851b7e3f887ef0cce096c34146158df244822f7c80f105515ce1fa84010fd61fb468787f11a120fac1488c3f0d360f222a9c7e112321da2292c64107ee0fd4026810c88031fac20082ff194d13163f887ef0cce094434144018fde1fac68687ed1a1e1c3420083151d1d10063f587ed1a1e1fc43498d088713213c49a8838870b202c48241d587ea0fac1444189834a09d434d8083015e35f2052c7f10fde1a0c0278680813f1fc43f787ed0fd61f846648cc5198e029465c84c50ac60e1453681f90692027c60e82c10d361bac48188091076057c0c4807f0fd60e1453680a5197219041fb83f50066010408689ce83131fac3f88cc5014a32e426287ef198e1fb4664809f183a1a6c3f082c10dd6241440588e91142240c404883b1202201c42781891d1e1c3464d838514da0d240fc84010ac6046c0ad81d51601027e3f587ef198e02943f68cc907ea0fac04f870d19360a243f887ef042e1a2204fc7eb070a29b40c487f1198a1fb466486410c6e3a3c34c8cbb0712027c24243898fd60e1453680a5197200cc0208525139d0e1620087eb0fde331c0528cb90ac61fb466487e107ea0fac2a983890232045c64d8b01070a0d0c3b4857312320a444038205110d0e2620087eb0fde331c3f683891991154e0c484010fd61fc466287ef198e1fb46648c1d0d363a3c1c4c70d0232326a0c4c4010fd61fc466287ef014a32e426287ed19921f8438386810c921c9c0c48c1d05821a6c1c486eb1202201c49987b10bb2046c58041898fde1fb43f880a50d02192439386670d121c1c20087eb07ea0fc41f58189042e00cc1488553013f01fc3f587f1198a1fbc66380a51972158c26287e106921da448d88090ae607e44128b01013e273c16380f68ae701fc3f587f1198a1fbc66380a51972158c3f68cc90fc215cc2f78699139e028c65d44018fda1fac6648cbf0fe233140528cb91302190431b84010dbe32ea200c6990802390a2e7c6af1d1502963f586e519760294019864107ee0fd430a810d0b9e273a30ac0a5006618f4320843f0c2a1fac3f88cc50fda33243728cbb0d320294019864107ee0fd40398071027a37840858da916e6273c0e280b51b8632f420f81548dcb1fac4c086410c6e1b7e23f84850c4301d400846158fd6260400845ef8fda1fac664838b0bb21fc466284c9058e07ec3f78cc70fc20fdc3b489191236201c404884f104a239c0d880f30c5205b40e680b1027a2dca2e7c7eb0fe233143f68cc90d320fd41f58d7d010e0a3460e45c580f600420eac1270fda1fac66487e10c620fdc1f185d9071618a40d883d903aa05b40f68b72814b1fac3f88cc50fda332432086370b9e1a6c34c8c1d1976121403f80a3014a273c58081fb058e17641c585c51046) (q (ReplayFast.packedGroup 6 0x11cc5988b1502fa2b22239c473170a05cc675452587f6199432945018cbe477a27fc6f906060ba227ec17d1bd903b6200875901d912068bf86ea88e705d40b88bb087970fac1c4c3f50519045e3f5811715ed0bce1b18270836719ac36b41178fda1fac64b8c8b07963192077c1751bd903b63f583f507d635f414680e781ce26ac04689c081cf02140438ae8813f18541f581170c6e0fdc3f587f1013e2cd407381c1132600440d98e8e81cf1fac3f8809f166a1fb469c87ef1a6e1c2c3868810813f045c3f687eb0fe234e43f78d370c820fdc1fa83f107d60f8c073812701da04348ec89df1546027c20080851a8e00fc60386151b061c3465580ef048f1d646be40ef87ea0fac8ee409f8c82045c04f8637090503b63f587f100660bcc69180ed15461fb469c85d90716091c3f78d370ace03ba0d8cddd08e2359a076c247013e1fb43f587f11a720e2c2ec81f7022e1fbc69b87e10c8218dc1fa83eb0fea046465581af10a22154404880d111a24ec07687b1040a0a440d84247813e039c09381170fe21fac32086370c620fdc1f1816d03da2edc0b8817319de34c42df85bb0f2a1e4c1238aa30fea451c6c18e4b1ce21204236840085e7027c07381270fda1fac3f88d39071617643f78d370fc218dc31883f707c61c2c2af82f302da07b45db81731a6216fc2dd877109ba1eb449b880909f90bce3f587ef0fe234dc2af87ed1a721c2c04f838b0bb207dc08b87e10c8218dc0d7885110aa202440688d7127614043d884810802185423a8d8281df07dc1a4815f071206ba04fc09f00f6253a04fc0e7024e045c3f887eb0c620fdc1f181ed176e027c69881730bee359c1798aa30fd61fbc3f88d370692159c3f68d39071617640fb81170fc219041fb83f5035e213c403883911ca057c314803301de220a179c7eb0fe20f8c31880e7024e0fdc0f68bb702e60bca04fc7eb0fe211cc04f8aa305e71fd430a8de6813f11cc3f587f107c618c4073812707ee07b45db87ed1a721fbc69b863d0c6e04c40978d29013e0bcc27f8d2309d216f42a5868f0e921e6227fc7ef0fda13cc27f42f38fd61fc43f78d3708e61fb469c82f3048e348c27fc70b1bce0c0c39644fd91ae13f2239c7eb0fe20f8c31880e7024e0fdc0f68bb707d607240b88cef09fe348c239877106e913fe3f587f107c618c4073812707ee07b45db817119de0bcc1238aa3038a1fd44a780790c2a36c2123c7eb0fe20f8c31880e7024e0fdc0f68bb7132618f4098812f1a52027c27482470a9511ce3f687eb0fe234e41c585d903ee045c3f78d370fc219041fb83f50e16157c3d68933126e24ec4038809101a20e447288d710aa18a428088ff08e615cc2258d19097e12ec4ef8cf7021a14940258033180e2a8c1a3815e867f0fac1fa828708021d641e442f387d60f8c3478374848f198c3a4865281d702346be40e7822e190431b84850802091c0738807109e03aa123c1170fe21fac1fa83eb011a0a3462741b38c8218dc1fa83eb00f60a340d8c4830eb21002076c70d06860bca075c7eb0fe21fb469c838b01d317640fb81b281cf1fac3f881f70fde34dc41c80e71546159c1a4815a81cf1fac3f880e7195603a43fa83031b9103a608b87eb0fde1fc432083f707ea03a44ef810d0092012c34440e98fd61fbc3f88d3701d634a42ac88e510b61fb469c85d903ee045c3f081b1079e0cfc04f814502c22edc2fd862903ba03b40748d46836324643f587f101ce32ac3f78d3701d634a42ac81b1113a1fb469c838b03ee1f841ec87f50eca1cd404f8145176e0e9c16e8cee83630f5c3f587ef0fe234dc3f087f50ed103ae3f587f101ce32ac48c87ef1a6e1f840a4809f067e1fd408c86dd1a45039e44e885b10721fb43f587f11a720e2c0fb81170fde34dc3f0864107ee0fd4386834303622a8c12386190ab2158c6948cf709fe051c0a48bb7013e0eb41ec81dd016204244ef80e701d513fe30a8dc881cf1fc43f5863d07e20f4416180e7180e07740278bb7028e470a075c7eb0fe21fbc69b82470ac633dc2ac8d290c3220e40d88aa30686227442d87ed1a720e2c0fb81170fc2358c0a38149176e027c1d683d903ba0b0c0758c07009e351a123c7eb0fe21fbc69b83430fda34e4386855283630d0c0fb856702b5045e3f687eb0fe234e43f78d3700fe045c55181f90ace0d24123893f0fd61fc44c981b10021081e0fc85d911fd06c63f687eb0fe234e43f78d37036232ac38680990136313c2008615040d091e3f887eb022e2a8c4a88bb7026234a409387ed1a721fbc69b81b119561c3449889930c7a18c40eb854b0e0a00448f78b350132026c6279147040e10020ebc7ef0fd619c419686ff0ea506c63f587ef0fe234dc08b8aa30692264c181801100e601d40eb81b11a45075e3f687eb0fe234e43f78d370fc218dc318870b09fe379c73884dd0b2216ec69841b18fde1fc449886670d021b7c0eb87eb0c820fd41fb899306060044038810b13be25544a88bb71a6e045c55183490ace07e403f87ed1a721f8431e86370236143c59a838b11fe213c403883902b604c4694841f09d2346469884bf0361075e3f587f10c820fd41fb899306060044038810b13be01d44aa8951176e1fbc69b81171546159c0fc807f0fda34e43f0863103ae12c468c85ff016a18a46d888e50e16) (ReplayFast.packedGroup 6 0x223c41b88c501dd20de3f68641088218dc2418401106e20fa46fc4010fe2340c66a8cfb0d56223246cc4410c6e18c42df83eb07ee07043f887eb10d6235c1b1859519b633945868ceb184a1aac0468d7e91af06c46f04883984a1dd4624486b9b1211c474a484f91aa11041fa83e3100e0acc6d6886b00e6220c46a83f50882201c1f182b31b5a21ac0398d8f0c6e18c41f5884e90d736a422086410c6e21ac2418d61053209fc2388c0e91ab0f2c038807311aa220e387888291ab0f2c03880731b1e198422086370c620fac1f1884f86ea16fc6dc884f06c6165466d4313862609c2462c667055d03be077889d8d621abc04f40ef8fe2045c3558c6115ea1de4077488f9bc6165474e488d9bc60d8c74e48838cce365a439c6671c3521c64e289d7018226c2435c6410c6e120c3188d611b46365c6d4866d0ce611c425a8dad1b3e123c40f485588e619c43e18e7290a302d405b8b62909f1fac1fa83e31b5a363c6dc848f0b2a367c339866f056a36d43e1809f0d5e322a41fcd890c8218dc2418e9508e2207a41dc7f10fd62e945cf86ad16c120de3b98cfe905b192432387ed0fd61e640cc87969053044c27248279a0a340c34d8c36903f10043f887ed19fa20263558c330d3633fa04bc8c50fe21fb463f8b9f1a2e02cc4ec8097012a33f43528c40900f191c32086310f7619ac25847f9821e071401387f581920034880881e8f771fc43f583f507c60eac36b866d05591e4e0fb834502bd1c6638c86528eab1adc222910d11f51cd630387de8dd343cc1364623864e0bac1dd814c8c3f134c2ee86448baf1fa4374455989b204222a9c7230bca1eea295c7ed06ae1c7c3b743cd87161eba18cc6790cf60152123c62911be07720d5c6f707fe1424277416b8692159c314882702b5051e03a845e814703f412e80548093051c02480710145051e31b8641090a01243f687eb132a0fdc31b83f507d6343c1468c53048e023459b81d303810516320863707ea0fac146848301d9028e3f687eb0e69024e0f4822a809f19bc02740498146220c02487ed0fd626543f783f70c8218f431883f507e20f8c04984390216278c0d5816b063207bc0a3814519921d544168d5b01ca2a7c6c2431981460124049843907e20fd43c987ed0fd62eec04980490c820fd41fb84390216278c05a8d1d083e0fc431e81ab02d605540598c97045e15620d5c7eb0fda19041fa83f70092024c21c810b13c6028c31e863107e20f8c554852b0bae00fc605826703ae06ac0f8854b1776154c0598cc9045e325a0d5c0a307e20fd4024809308721fac3f68aa90c820fdc08589e30a56175c01f8c0b04ce088407287ef1a76159c1a481fb0c620f8c093832b02b633240a68837107607bc4a0891d02da223c4288319079a0e8c0d58cf103162cda295c7ed0fd61fbc69d8aa90ace0d2402480930872027c32083f507ee042c4f184c9058e07ec33284110fc218c41f184dd0c3e049c29e81e502b634b40a78837107e07bc4a088ed11b2242429586e90be21aa469985b30969187e3f587ed0c820fd41fb8049012610e408589e30c620fc41f181f1177602cc05a8c971a3a107c696861f0262154c6a58cc9007e0cdc1178c0a814718540518db10cb6366a051c4c50fda1fac4ca80110c4619041fa83f70146042c4f183e301ca1fd4462885517751fd630a8d730cb6360a311c0a30c2a355c32d8d4c8c3f1bf440445d79a9a18546ab87ed0fd618f431b8d510a1e13e469242c5868e092a051c0490872024e02487f10fde1994340404f8dfa44c2024c7eb0fda19041fa83f70092042c4f187f10fde18f421f87f9098a2272025c075015101263f687eb0fde34ec02487f500920b1405187eb0fda012c4f181fb0066024c476882901ea03dc30f890b114e21cc41f87ef1a76175c605804f1552159c0af461f80fe027c3f687eb0fc2190431b86e90dd622344038e348baf09043f887ef04920884435884e81271fac3f6804b13c6012405182c500661fbc69d809f0fc221c448486e90d52213c110825b18160d1c124404b809200cc3f687eb0fde34ec1fb864107ea0424026804b18162aa41a387eb0fda187c68787ef1a76159c03f89950022024c04a8b3718a6175c46b461f8fda1fac4ca8097002113062e988d4814700cc3f687eb0fde34ec04f83f70c820fd4311861f099213044f18d0f0212013402580a3014201fc6058aa918a62cdc1a388d7870e2352162c09f0fda1fac16282c7181601344f1488d8fda1fac32086310d52125425b8d1c80931fac3f6888d15521fbc3f8868904b601244f1889da2b6213e320863107ea0f8c427488d8fda1fac3f789950fe2055c344825b00a6004432083f507ee04243f887ed0fd618c41f18097012a01d468784b1055a1d6464b83ab0671220e6c987ed0fd60754629827d1b51215605982ad192d213e25b82b50fda1fac68e809f192e1abc3f687eb1a3a1fc464b83ab016e36b241cc909102323b4414480d858e132407948098fde1fac3318750900f11d42428d0e8feb0d1c1a48c0b009e2aa23d8c45300211e4e13385588e931bcc33186528e6b2654008472d8c8218dc23f46dd8bb223fc36e87b0848f091c20045538fda1fac41685531a591b7649d85fb91da21522b9c6f30ca5157e1fd8665085515663f887ef1299154e0998dca88e7))))) (q (q (q (ReplayFast.packedGroup 6 0x2c13944fd8eea1dcc8ba444f8f861ae21fbc1df01c10f2e45c86b90313249c4794145890e112209ed1670459034e06991b081df144420e40ed8ef21ddc02440eb80de37f2069c6490c8e1fc43f687eb07ee190431b863107ea0fac1f180d301621b4c15980eb0f321e5c416819301de01d422b84530212070414680ed031203ac416870f0da6237a077c0eb105a1c3c0a2887281d70fd406980b107c61b4c15981450fe2190431b80ef00e601ec6bc80eb1cda0a7409e84831cd631ec13f883a827b0f2c07741178fde1fac0248709192903be1fa80d301620f8c36982b30fe21fb41fb86410c6e18c41f5837509fa1eec03a8109038203bc25b844f08ae19cc0768807106e0a7446c80d30da618c432080b109fa1eec07784b70ce601d41fa83e30566113c22b83eb06ea0fdc0848637038203b441b883f0052201c14e848700b61924175830d10aa453a077c63707d60fdc03a81c101620fd4320810907c60dd409e82b30fe21fb44278453111a0a7407781171076271c5788c5d1266020c6c4488d8c6e0fac1fb81c11bc6223419f8ae1169e05cc612484f8c6e0fac1fb81c101620fd4320810907c60dd409e82b30fe21fb4076880703130a7441d884f18fe320c4e3818915e1213e35589c9016a2d9241dcc150d563042403c63707d60fdc0e0888d1afe0cfc6108ae1010a26e23ddc4fd07d60f8c1ba83f501a602c436982b3028a37740758e6d1cee01f4735829d109e0d8c88b809b18b513f606980b107ea0fac27e87bb01d513f640383eb07c60dd41fb80d3016204f41fa86d305661fb431b88d700ea070447d811711aa03bc41d8c8318fa13f462e48d58fda3a7444688d481df045c3f880ef0d56321a47dc6d311f6034a46bc3eb07c60dd41fa80d301621b4c15981451cda01f404c884e900f18dc31883f507d616fc3ddc07505191b4e06980b10c92191c3f887ed0fd60fdc320863707ea0fac1f1866d100e1eec369807500f6113c22b810903821e5c146837501da20dc41f829711ae23666308aeb18c606244e148d781a619b4058880700ea1fb432387bb089e1b4c03d84570fd619243cb83f507d60a341f1837507ee19040848637038203b441b883f00520a5c243805b05d60c34116885590ce238441080c7019221540be87791bd921563f887ed190e32240c48af2907f35bc13f8e1e906f0fdc058813d106e0a5c6078c13169a303488b817d1bc120de3f68e2d10aa37520a2c0d301621fb43f583f507c6110441b880705662364039882d028a246446b8199067e0a7441f8c8519061dcc63e41998fd624c4621414581a602c41fa83f70c8223640398109105a0f8c2208807056620dc3f683eb032a066448c814511ae24c419f883f12660a7462e493384d21dd464149318c82110431b84830fe230cc6208c110d5a231246bc8d900e61904220863709060fd406980b107c6201c159849311ae231419f8297181d246646c83cb80e60f2a47dc29d052e237e3338e2291b30fd406980b107c6110440382b3106e016c32486470fda1fac03e888f0e1e1e643cb835f0afa235c22488bf11c221f41388273053a3a2c34b809691af124c2488e230ce63982447c3f501620f8c15984410c6e18c41f583750b7e235c46c8c5d19b60a7444748d9888218dc31885bf07ee02c409e8493111e2df40608c5e91af110431b86310b7e0fdc058813d0fda1fac446829d092620ec6428c8318fa13f63ba84fc81a7034c41b88d700ee01e446f8e1b0e1e236246fc6410c6219b433984ae91b3235c03c80710c8218dc1f5807701a620dc6ee83f7038203543f5863107c60dd42df8e7708e6198473684af0f8619bc73948d781a620dc32486470fda1fac1fb86410c6e0fd41f583e31b4601d403d844f08ae04246b081c11b1e1e5c1468da91b720dd4076827f10ab0d8c4418773184d20de3208631088219848a4438988e209fc18940eb8c8218c440384b481a703ac1c4807700f220dc069870f10e5034e03c8e6d00ee377431b83eb07ee01c40e087eb0c620fd41f183750b7e39dc42782af01a62152427cddd1cee0d8c31b86310b7e1fb442787c31ce619c470d829911ab317c3b98c62909f1fac04f81170d5e337a41bcddd0c921fc43f583eb07c619b433583ab1c363964149870f00620dd473b8363222221dc3acc92705d621842e7c30d04590e2607586490c8e1fc43f687eb07ee190431b83f507d60f8c3dd82b31b5a368c03a807b021235840e083891b5209fc2e787590f2e114c076880918711d666c787eb07d60f8c6dc837506c6303461486b11845173e3f887eb01ce445c35886ad18810e261f58075071103ae02d86490c8e1fc43f687eb0c8218dc22088d5109e01c403b84830cc220dc38787990f2e0d7c2be80eb080243a445f88e110fa09c4139833f0d621ab467e433f9afe09fc74540eb8c6e0fac1fb81c10882016c1fa83e311ae23140758293055e45ac339848f1aea11c472f40eb8fe22314220805b0b9e0cfc075916b222e1aac6be808d15e903ae3f886b10d5a45e459386a501d50cfe320863709060fdc1fa81450eb20cfc0868e1f049e086a2e7c7f104e221f447088bf0892173c35586b1182923166bf84711d15173e3f5809f0eb2173c60c48378cc218dc1f583f700e201dc0e086410882120c31883f507c60dd42df88d911be) (ReplayFast.packedGroup 6 0x3ebc7b68f23142201c43818fdd0ca6077c1b980d9033602844c148c9852e144428f8a6314c920ce32c866100de232418b802d14b200b408883170a46049c34584dd00de1cbc14982970cae19547b690310dea29a48138a1f10ee232c13888ed06be3f7436e8077122622c441988e50286121c0e180e094d31a2c53184ab084e1b842b587d30a95232632c806f14d2147c464826f10ee21f4878915921ce23b432b830d07423f72464c51f006219843458293052e195c32a8faf1be237cc7b690310dea23248858a1f083a0c3424382eb05ce1b6c1b4836f05f21bbc1fc48c980de21dc45c88cb04e223b41af88c91fb929a632c866114d129ae32b8655204e40c41fd884294d3299434583fb14cf195c32a88432061299632b902694c709342558a618cae3db252fc9110db9287e88588cf143e107252ec7691186250a52dc297005208b252cd0f504dd23be018841a919312cc47783f6892f125c46488e294af1bbc2be8a3494ab1a14340835b14a715b43b74a4d90fa45644764a4b8cb2292632b9014948f058402b4a458b223fba521c01d002a3b8a41bc35f106d2906381868b07f6468251fc29704dd28ee07c8054947314440c08487089211142c8847108d6400447f8f40946b0dac3da4a3390fa09ba518c02b092244d422247d5877e0fe21b8c01f10010dae1b583708f6b1bd434587a10f3e1f543da83f8860f0c1c895437186e20fe2517c57b024128b61af827094570f040f84a2981ca023a513c02f0835289675e80171f5d288e181890e9443147c2918fb0943f121c39e87c10dc1287654f8f2294370c3411f4a19861a0e8250bc511090e060250ac591084e10a42438511142711248d688ec942316444768a0fa35a43a2505c02110012826154823a9033007c07280130fee20640474a07865608fa502c70306560baa501c32b074127fe34583fb0cd6210a4fec391051927e64758946932b0bfc4874981861a1cea49ac3f70966249e149835f04e52476180890f8e060dcc17447bb8f761fca474c02b11d1241e03981b5034123fe1fd8a9e91f309d430b48ef8afa0512476c59121d523a6248841c91cf0e1447146dd8e7a139c3e0857d0f4105ae0fc816a83ef07dc36e48e5805e2652260c5610981238603d89808f2715843c943cd8fca0f32453c1f711fd22661a991c68ed31f9c3b447678fce1d9a0d7c1f7035d1f2e3f187ca8f9b1f8c3e647c78fc61f1a3e4c7e30f911d963f3876481ef07ec07b40f383f603ca375c7e90dd5057e0fc815e82b707e40ad415d83f205723d6c7e50f591ebe3f287ae8dcf1fa43734857914e215a42ec8ed10b9003644c800c909722644254835913220d2424c8e1109120ce47088329037238440d48c9920e232246dc91d11b5224e49a8892871b23e41c6484791f2211a40cc90f1031204e49388128c5323bc31448e391d218a2451c8e70c5122864728628912f238c31443d991460f62401c8a107b10e3644b838c801b200c00647f38fe600320ecc1f503b1076e0fa81da81eb07ec07a41dd83ea077239ac7eb0e69154e3f685528ab3080c2ac414787fa051a406c1fb101916663f48598814b034c052489181a622420cac1ff0329064e0fe819293ef22748bc410d84060432083c203020d042e101810a8213080c08441c183fe0702230c3fd08c107c60fe81f083db07f40f646f18fe21bc2276c3ff09d910a61fd8428884b0fec212442787f6109a277c3ff09dd13c61ff84f088bb0ff422e446587fa119222fc3fd08bd118e1fe84628f7f1fb43df47df8fd61f7a3b7c7ef0edd07ae0fe81ea83df07f40f747dd8fd61f723edc7eb0fb51f663f587d88f7b1fb43de47b98fda1ee23dbc7ed0f6d21b648e886c914b0f643148acf114927ce32c90cc9137226c1ec49ef87b2229c45249eb83be036a055c07101f202aa215c3fb0cd610aa259c1df061d10ae255842a87ef01dc1fb40078a3e163c25980070012207e22484b9a35a139a259c51f0b1e12cc00591228967147c2c79136856f12e431784b285630ac41ef82b68ff301943fc47178c6e190423f8da31b52366c235881e8dbf131406987f10fde1a0c36f871693cf07145b049e3845e1a0a049c0310125277e380865293b300ac89b48bf8efa46ac45f47fb8ff600324e7c0e5018d272632a8e24938f034c8af49c58b2613924e1c59309cd27061868511027926ae8cc822c9043238441049958a4e10724c9c59321d51fde3fb800c930316cc232491191f22442495c8f9125525661f583e30e1e0dd24abc95912ae39824b9c7f10fda31fc34d8c8289870a5c261496b883a256e885887692b3124c24a8e5892af12447364955883a1adc47a88ac92a300c48bb90e691f723ec20e494f91b222b247ac90f11e925368a1844892831644731493f809224de349809e92671f0c3be49318cbe3852494c06d0b2a112248cc6551d011ffe00687ff10cd04f6018813c91f722b43e188d9921e23d435c48ab91b222aa479cd1b19021ab468a48df84f609c246cc51f0a4e36fa46bc32b02a92356037916a91a31484017882c91573a142908dca911b22c420e487f8efa24a4273487383be0552430c89d0fe21fac66e86ad19bd215643f877d113224ba427c22d106f0c34175482d883a201e00688ab124e1fca3ddc92714611b4e433886111c2249c468887709ce)) (q (ReplayFast.packedGroup 6 0x444291831714d12bf628f88ee947328e457e865721592bf64ff8ae98cae29fe32a90ae947302841498665159a01bc3978a4115c20a5c32b86551f1a42ec37a8ae901463bb457e8a39088a28442439001084e06041fb8077086e29fa57ec02300de22e446090f1100a185c1858275043a09c4120835f04562bde18682e48147199421c878301461bc457ac4cf084d2ba61fd847122323d02570c65720ed2b764ff8acf8cae195483c4acd84a208ea28ec51d0f992a7610f82e9145b09d45164a9b86020b9a53fc0e10c1e152a1b5c90706d60c1613083050439299e238846b1e6a44647bf4a658e060c0417487850e551e0e13184390d09158e21685110851028632c865714ca409c2b1848f0d2e0a6480a82930cce08ec12d823f061a02841ff8a670caa40c40378a7f088a22e488588cf0a121e0a53fc657091e1a5c14e8a9b1ed91e763ce88c08f071c0427784ed0f061444877873b004a1d743928edc94cb028432c8563159e19cc53286570caa1a5c6f88df3159a40c2532cacf0ce6028432c8563053a195c32a8df11be63db48188a7f095212745324a9b87fe11c488c8f2294cb37cc6f88a9b153a15a45324ad38a221cf2567c0a10cb2158c32b8655202a37c46f990310532199434b8acd890e29fe53f84269593005c767469780de1a5c34a86a30d6e09bc40288fc955319942134aa78a7a079421484cd15392a3e0128a8e95470a4c1394a9d8852286c21b8a1c953737c46f98a998e0213bc276852f14392a5e1178688952b0e6c3df4a9386a21dba548c49b0866109a52ed10904e1158e32c865701420d1e545902e852b00c4873822b052a1cf439d85630f9a0d1c52e4a8d8d161c0489d40a18cae19640504a1f806243c48738293143d2a2e345870107fe446a544c35f0f412a161fd918c94ff1c042198437143a286c277853514cb141432240a1814240aa531c50709dd28d62be8511143528762ce85a90c89286e38084f08143195c0504a0f81f6029a12cc259047525be1b483f88d4f283c27345298cce2a22050c6a714ca1964050806f12de298c7d7865520621bd42949027005e2a1a294ca111fba2a147b680770cce3ebc26e872f07f614a42438181084e15ac21984390a96183c07080db05422a7c08645298cce1954818811114223f7403784450a5209fc50e496f94ca1a9c50886591fba37cc6f880a100de40bc333868b14e229fc7d7811112de409c518802f1eda286c154857d047608fc1a68a350caa40c253fc0a10cb229943538a639422280c7ee496f8cb22a2c05046a788d619640378a650d4e409c4b7848f14263f742388f23151a3ebc088802f11ca448c456857d22121a8c531827092df196423586a7204e2994050806f205e199c345896f1fba164408988ed14362334017910914fe3eba4b7c65908d640bc34580a10cce1a9c8138df31be229945388a8d1f5e044401786550d46299c8188a1b0afa110c51a83e504b21db4144823b0d061b1c4b74a1b89ce448c46584911eda0aa450d8a1e951b280c0504a8984b20c8c11e46a794ca0284037867315122a342c888ed1196233446791091176112435186a704dd2a36235865907f611c47918a9f1fb92a26050867307f61964235902f15031a2c3894a658cb20284288851f0a462a345448a650ce6060424386571f5e2a0434b4a898a3e19645448a64951f007c7b74a898142199c32c83fb0cae2a22546c5230a3e144432c80a100de11c42358f23204e3ebc1fd86730302121c54f8fdd0b221124460880514ff1a8c53f8270951719cc1fd8a89a05e1a2c5334a87891e46448774a8589260a7434b4a83953e3c92540c293140d29fe1af8a0494fb0dcc4834a7b899e1bc2353c6b10526286c39e4529917222dc45e88c1119e14a48ab880509c609bc2798293047e0c3439d873d0eba1ab4353872494f346b42724a778caa3de2539c7c10e791a9e3d186a694e3199c1518a6f84aa08ea531c35f120d284e2c88a129497208443e48c98536138a050c0a1149619645358299119229bc50886571fba1a5c24384931eda286424790270cca060421384390ad63b4401190f514223f7426e806f0e5e09bc139827f06be3c8c531854b0c06241a34bc06f0d2d29be14c806f0a22147c32b90270cca060424386969193292c050865914d60a64037846b11921a8c34a826f10ee21f4878818922b21adc47684431fba139c0048a6d943208b2464c46b053201bc288851f204e199421484391da2008c351869504de232443b4a6b8cae40ba534c02d0285260e16682ae8eab0c5c016822c8d2f11143aa88c10d2e1e76402826e8f371e74326879a919343c40c4822d0e6e1ad2419c29d04dd105e2478416814301bc5258659106609fc05088c90a460c5c088802d045a219c4319159221223b427382730cae3f742be835f120e3c8a464c83304fe1964330868b1192195c32a86a31f5e3c8c8188a110dea3f744c18f6d06e6298e5088a579fba077c4c3c073036a066a4c1c06f1462409c1fd865291931964330868b0a3e29aa050c83304fe1964330868b09ba01bc3978293052e09a446480a1024e0c5c01686570caa1a8c34b8df11be63db47919031142229a40388fdd204e287c45c8373121e111c008898705f2295a489c85d07b1028634586610cb220cc13f88c904d20a5c14986570d46) (ReplayFast.packedGroup 6 0x19041fa8a9f02112d1e2aa88a0966b44f443e48f3966a1fc43f787eb11e52d163558c8e968701bc2224a5d94ba233259ecc5d0fe21fac59e8c6494530174514481980ba206259fce850f863a2259ec6ab18c12cee249848f1b3d2cde14e82991b2d223e4478db890771fc43f5883a928b0e144a24b35913a1fc43f787eb191a1aac64a4b318d5631da41dcb3110763062598c89d0fe21fac62086ad18852c8e030826e963b1b543ef43d783f6238c451880b12a603d41eb815e95d3042408382d500ad2b360e0839902412a762f38393038129b62ed85be948b0e7414649ff859e1bc249acb9902e22c8a48ec2b105660b2c11e47b3878a07ba351c5710ad2108a34bc023005a3b02164c8070831028e12f80a10592028a28dc42d0d09028e12f86a90142195c28a851b15d241cc7c486f505321a5c247909307f6028c774802303a624d47fe451b84be195432b80a10a361a5c24786a320de426437a87b31dca008c48e8ff9126b0c04486c2e905ce0d7c18690f68f67098c56646a384be146c34b84870a2a195432b80a100de0fec3328181084e144421c87b30d4628444868f631d96400c01186f522323c6c13f826f10ee43c4116830d15352436050825f0a361a5c1fd8665090e0604288842708721ecc35184370a2a195432b806f0e5e2434874857d13fe2914431910904e624d41af854b0c1e0c3a533c0e101b62996166810c948b29140118a6c948b247477749ff923a3e3a486c3fb04be145432b806f11822014137827f03a62a7c78446a38caa195c03786a3088609bc43b887d21e2456447684e709c20024279822d0e060c3432983a114ca400a3d9c3fb04be145432b8f7f14ce28440e98fee8a37097c32a8657014201bc14c90790f6641bc28f848f0a351ece12f85150cae0a647bf829300de1cbc1fd86650f6627fc2438181084e144421b8a6714223fbc03b83f701c2078c2a547b384be0a6432b80a10a2a3dfc35486650caa41e437a8e13121a01bc45e9157143e3fbc2c8811311da28542728511086610dc2798181095219143d983010e5527fe7bf89ff143f01dc42949ff8cae29142244981891e111247cc48f0d2d0b26354866704a2131428c823d0436087414982c906960efc1cb869705660fe4146848703fa080c03880da8f0b1844257451589260a7434b448d8f5a1554426425f8142123412f870100de145433286570caa1e1484b90bb00622a741808877043a0b9c8788b1c8f0b195c28a8667091a41da28ac0a1091a097c38083ff00de194c32b86550a2a42ec3ca8785153a0c043938a1b10ee0b9c3ae8511119e26023dad16d04e1145659890ba891b2a2c12f4307861a439a17ac3ff153d0a561ff81d284bf028414a82f504be0c1c843806f0caa436c566824104c6145477f43079cfe39f433382510a3208f41df865521b60c1c10e821b04c30e5c16483f884bf0bd414a80a100de123432b8ae91c7e38f44ff909311f2219c431910d221209bc13982750d460d7c10d90e904c2097c3da48f9806208a41208acc8fab19ac213448d8d160bd405084410cc212345388519054e2cdc574436b8f421e642ef8a9485eb0a5417a836b014201bc32b865521762b3412082631dda1456011822910c6442428a436b8142195c83b82510cce391c10e836b0435145647c826e86d70e5c72290770a3208f4164834b0fa90bd614a82f50a2a028432a86570062147c345806f143e090412f822910ce218c458910d22b2442420e88ed04de121c13a827f0d4643e410f90e90afa0c048018e4906d63d0a50fc6610a3e1a2c037821b043a09d4137887710fa287c8ac830d11da0c041d090028a2b0bd428f8295014201bc32b8655166a094483c861704ea09bc43e915911da145259ac6550cae028428f806f043609d41378877221623a459a8acd20f20aa47c742f5852a028403782f51482195c32a8e351c624264566824104c6098412f8ee5004608a44338863221a442413782730d460d7c87487b58afa1ed2570c3fb0e252b768b6826e94731a7c64742f58d160284220866115ba28e45388251098a0a9c10e821b05ea0e5c381883107f2194c31c864303fe080c0078ae0966f13141288843001e087410d8307072e20c41fc8af78c72190c0ff820315c311fc0544add8142146451ccadd0cae41ba24bc47108d63cd214ac295092d25be16986f0892f028432b86551c7e38f485786f506020874174826104be0dbc4b7448d8cae41ca14ac0a1052628e40378771092e2cdc28f8ae1091a195c32a90bb20021c0c18088ed1422232c46686a32216442413888ef06be2bdc14a448d8142195c32a891d21750a56018910b21e2233c20e848d05292ce6488886495c314645704b378cae425a566c301043914663338acc892f0284149806f0d16198424b851f166a1c0c17f82e905ce087c1af830d04ea287c28c4b358caa195c0508661159a01bc83c86f5123a3fbc4768a11119a1a8c884827106be2cc618082e8964f15bc2a3451b9426145648e8fee892f195432b80a105261984566868b147201bc84c8e2f1c6641bc37a8297123a3fe42c88b31164e111c243846f08d21b843e0849711da232c467873d061a465224bc5150a36125a598c8c1100a2a761808a9c964f195c22485911ff12c76120830d04552c563d585cb11492c06016822a94d3))) (q (q (ReplayFast.packedGroup 6 0x35c13482750e2e38b414b8b6717a62d9238bc1d501a608ec10b82e884d31c4438b8269111f2ab45ab8175169d09a63f887ed04d22dfc34d8b828e2f1c4471d87f10fda2fa45b3869b16c9097e71d871108f2034c3f887eb0db243e414984870192458c45c8b910701065601987031509026e03880731c761c4401981950e2e026c12f4717832a1c3c01980d30c8218c425a81810a22049c71d87ef0fda1fac31e863709ba04442dd854b0f361bec3a9835f061a075c6ea8d970b222f220cac6410c6212d423c888f1c75026e039870f00e20fd41f182b30c8218c425a893f0e2238ec04d8275013a07540c78191012e1ab45f74191898a365a0c7c7110fe21fb444e86ab14722cc204dc3f507c60acc3208631096a1c4431b883b013611fc5d1409b87ea0f8c15986410c6212d438889730d4227da04cc995127e1c4401986410c6e18c41fa83eb07c62d644ac86cd031e06540c8809b013216ec26e8701150a12d41598b5b16aa20ec5d18b990e2d2e8e44e911716612d5671d871104be00ca0c7c6cd132a24fc71d871100661fb43f5863707ea0fac1f1879b031e070404d80990e06209c54282b316b616445aa84431662097e12f8bbc96631fc444e8b3096ab190431884b50e222e8c0e28b9916a92e8e3208631096a1c5c6d64b998fda071404b869b17452d6e1fa83e30566190431884b50e2238ec6c78de309260a744b9883a96b318dc1f58bf103822d6404c895896b318dc5f883eb038211e46f689950e221fb45ac8bb512b201c404d8db9038a2d6c34e8b98976b2d6431b8bf107d6070423c8ded132a1c4434c869b12b201c404d8db9038a2d4a5acc63717e20fac0e084791bda265438887f10fda2564038809b1b7207145da8b970d4a2d625f8c99512b22fae38884791c76190431b83f507d601cc03b828d090604244358d891b7226f613f8b53137a2e2e05a80b30f392cee07c8052938f195c72b4995824e18c41f181f103da01dc4ac41af927617ec0d7495990a600ca49fc93f0e211b963728957898a380a388c711098a11e474a8e1f132a1c3a200cbcd0801209e3f887ed104e30dc6248699188d209e13a87f10fda43ec413447992b211e44ab911492b311e418a86570caa392a4abc65708f311e438883151c7639ec2c786370ee218c42dc8e430c8211fc3f687eb0c7a3a3c28784f91a02348468f8a3d0eea130c67044799c86196c23c8e8e926339ec2358e3e898700cc1fd83eb07c62a7c1ba42bb8b2e442413886a50ef502961b18272806702945f88032814b24c41108e3b0fe21fac320863107ea0f8c25882ad0756130a019c3eb07ea0a2449882211c76034c3f887ef0c8218dc1f880b1014a1a0c59d8267006611fc0558a3d0792303c4de840118720aec35684c90bae20e407a40a592620a4c05289c71bee197c5c540a5926208841fa83e3055e034c3f887eb090e1b5c32780a517d6074c4ac40a592ae24c431b8631052a25642df80a497d7255c31b86310b7202961f583f5051224c41108e3b01a61fc43f787ed0fc2190431b83f10d062cec13380a508fe02ac51e83c9137a28dc61b8401184230ec61e8c3903f612fc1638567069217cc2e583a906fe22924abc9311c76034c3f887eb17e2255c87e868b0db20a4c24389c71cbe37dc13e8e3508d61e724abc95717e224c438780770442190431883f507c612bc15780dd1677034c3f887ef07ea0fc43418681009a099a4abc9311c76190431884b121fa130e4ab822107ea0f8c15687f10fda130c4e38c7f1906397c34d8bea92af38ec59d89571b592fc606987f10fde190431e868317e21a02498c0d30fe21fbc320863d0d061a0436f893117e3098c21f4931926237ba4e4c72713912fbe3f887ed19062fae3ce869918fd2cde262828889872cdc2614be98fd630643f68c1701a61fc436c83ab0d16121c3ce84fd222e3a525f3c6fb150927ae03b89ea97cb33a40b88b2e97c714f427848d58b2a0d8c46a4be197223a525eccbd91a0d2f7e0b98b52904f1fc43f68826947b0fd41f883eb07c62f7c2388a3d08d62f7e721846d1af92f76195814c97b7190431883f507c612d4159883a97b31fbc3f68d0b0d3630ea5ebc27d1d1d2f562c884e497a71a643ce40ad80e606d40564bd180ce031a5a2c0490fe21fb45a28c82979f06d409140e183860a4c0704bcd813e1a640244bc9838a009c032818723f2050a5e3c0d30fde1fac1978752978b1f0c43f4b6f80f616cc2314b3d94960322099cb7b16de04cc500486190c22cf25e1c69d0d3633625e0c6591c0d06661fa83eb051a06644b9827f053a35fa19fc3f507d60a34249833f137a02dc6074bbd9d32013c73f4bbb8f562292493c0d30fe21fb43f5868b0f36249c36c4a1580da2852542c0d315092ede38087ef0fda1fac392872709d20b743cd44c3898636b25d8c3f507e20fac1f18e9504fa38425cfc3f507d60b74008821f00e20a325c9c6fb0a950f261e4827d04fe35aa366c63707d601c403b81c081af190431886cd01ae12d25c8ce7708d6395a5c6c7c31d2d1ce63e1873897171b7c71a89c71c292e2603791748f3b01bc3ce8444970f034c3f887eb07ea0f8c15782ad094a1b5a5c2c1c501912dce06987f10fd6128436b485590aa09ca5b5c92b10f52d7e26282ae96a30a7c014822889fb01bc27e4b4b87f6) (ReplayFast.packedGroup 6 0x2d1204cc04f0f4a1dd46e48e25005a0a64116886322121a8413640958d520fd41f180cf03ae0abc3f780d30fd61d4c18687510a222f1c027803307fa194c04d83eb0512025441d827d1b7637bc0168299045a2d143d287750da60262067c04f00660ff4069865301361f0c06780d58cb2382a067c04f01361f0c18a912681371aa401987eb07ea0fac1f1809f0092100434d844d08a2344c625889d05122d7c645409980660ff4069865307d60fd414487ef0fda025404c809b10c20b743938bd71c11026e019868d2239026601983fd01a6194c34687ef0fda20ec73f8e970e4a1c9c27482dd18490256019844d08aa209a027c9c71d2900ce04d803307f638ec008809500e228f401983fb01a6004404a80770e06194c0ca83f507d601c414686cd0e221cb4200804f1c761fc404c81e521fe03543ca83c91ace378c13f80ce8133013c01983fb0022025403b8703112206541fa83eb00e20a34388872d080238ec3f886370c6216ec4139105019e09fc04c40cf83aa30e204ac1950129026671d87110146361204bc27f1645025601983fb00221cb4027871101a6190431883f507c612d415980970e1e025404c84010d5a1aac63a86991689025e1fa83e305661c440198e3b07d623fc5a5828d033211c488b88c5053a358204ac0d3009e0fd41f182b30e5a0fac38780950512025c04cca071c45025e03e83e30c620fd41598641096a1c44200818f012e064204ac6370066034c02786410c6212d40f285bb03021514388872d1c76209c5ad859104bd013e027872d0129013e02787111c7611ac6de4095809e25640ca8dc51c76190431883f507c602540388d8b096a0acc249829d18e9025638884010c620f8c4ac809503da1fc43f7863707ea0fac14681c101ae2f6204ac04f0e2200cc71d86410c6e18c41fa83eb07c601cc03b84831ac60a340f88b4b1b1611c44de404f92b2026406787ef0fda26545dc8033024e145c0278d2b07ea0fac38881b10fe234d434e8c51051a110c54283e300e2025419f82b313c236b40598c92819f1c440d880990066034c3f887ef07ea0fac34c86a5189a0a243c18127013206c43888e3b08d618f41f891c3019e35340fc803307f61fbc04c87f103621c4434c8e3b08de11c42348bcd08f21f840ac8995176618041da88eb0c52251c42b87cd114e004419f86cd16651c5e30083b5118d145e0d8847917c1033e3f887ef0fda033a027c1b108f2013c5f040cf95421a64552404f8362013c2918e3b019e24c2261c3b50f99033e38881b10066034c288818101321fbc3f686410c620fd41f58701150a12d406786990d3a3144146807112b1033e38881b1179a013c39b872f0132049c3f887ef0fda0fd41f883eb07c634d466186a5066e2cdc626404f8a2206c438884790066033c28b84c3009e21a2261ce8909863a12067c4790a221c5c01980d303021c440d88bcd0bf238ec237847108d202643f787ed0fc2190431888eb11c6251c40587c70f961aa41e883b5076612d405880f3019e1a6464980d113c1033e3f887ef1766033c4ee47179a86130c6a041b18c8218dc23f81b08987034c3f787eb15ad110e31e86310e022e4a19fc6a90132190431883f507c612d415988f283ab1aac356879c836302643f887ef1a0e1c443f686931a15026e3888479138d02664ac8099132a24fc093803300b6026c0ea80d700ee2d2c19f857d03621c04542886b033106c649f8e3b0362066487e8487088a23044028926867f00cc093893f132a026404d81d501ae01dc5a583f507d60a3432086370906016c71d8711104e16d40d88447117a455c0cc8be7150a097c37a811109ca139c291914c83330fd41f5828d0e22190431883e3096a0acc0cc8d611b5a09fc5ed41998c8218dc24187111c760cfc0cc41b187ea0fac14686410c6e120c38880331c7618c41f184711ac2028c6c28be7096a0acc0cc8ba31189035e1fa83eb051a190431b84830e2238ec3f687eb0c62035c3cd85bb036228f41e4c7f10fda09a41e48bc319ad0f263f887ed126a1a6c5cb8171164109a66108ae502e22d4a0d8c033009e0fd41f5828d0c8218dc24187111bd606c46b387310e66195413f8c3518362edc6f340d7832a01f438783f507d60a343208637090638ec388803307f6034c31e863107c60d7c38186530f2a209c13483c9055e035c0eb854b088637ac0d88d670e66028413f8b9f1835110e26e83f507d60a3432086370906110c435871688870fd41f5828d0c8218dc24187111c761fc43f68b5509861a9434e84431a2d130e3f887ed10122e5c0b98b2087930d7c26183f507d60a3438886410c6e120c41383f507d60a343208637090600cc1fd80d310d61c5c1e4883f173e08fa435ca3d1c751c5e5ef8ae48987190431b84830e2238ec6f181b11ace09fc59880ea84d30fd41f5828d0e22190431b8483104e00cc71d80d30fde1fac0c08a1b0ea2121c12f85910362359c13f80ea84bf38ec38880a31d0907565f584791b1238ec43586370c6216fc6f6864109061c441fa83eb07c60a341ba882704fe223c0be8c208137016c04c899508f21fc43f586370c620fd41f1807300e2026c0ca84c31bda16fc6dc8027038a097c13483ab055a075444784c51761075626281d484d3193423c81950c6e18c42df8ded0e2238ec3f887ed090e)) (q (ReplayFast.packedGroup 6 0x3394264867f0bae333c484856511d512c631c83e90ee21ef40fe81ff08e605641728b0d19d20e2c5be8601076a080c4e887e30c860fcc35486f119ca1ab416384c901aa080453a820313a207f45be81f307e60f8415782b3016212c4657822f17da00fc1a2867781ea202c40144b1825e0cf448981dc82b307f40ff87790eea0562172c1fd03fe1dcc06bc0d717050a0619686ff05ce1bfc196868b0fa20b9433687530742462c1ab828111321e5c1b786030ca60ff41ff85bb047e18e41518048850319b434587d1065a1bfc44c836f05ca1d4c38f828104720a8c024863915290a06336832d0dfe1f443a9868b11320dbc17287110cf609543298281009219dc1fe83fb0c8612c244cc32d07371bfc17542e586d222641cd82e4856b0f1c36882b50ce21f7a550c36705d128fe0338a3e9533192c0e94a85821e04fa51ec29d0d6d28e62f081c0943b1f6c1f187de9427093433a87d4941301ac0064a07806200324fbc06d142518c6249829f0c61278621484cd0301270e59e8272908b270c2c988448997118c2658464871301841c449dd803e124c4a648e187fa23842d9864d09e12726174834b05d518f61db821f0c7a0872228c4cb0e0207543808a1b08a213ba4e3c68d08c923de4e388f700b62bda4e3c3fd00b600424e2c523178926f632f8e0493771f4414049a58cb636ba4cac6f90ca525ce32d86571d19256632a8dc092af080c0fe80da926f24dc72d493f840607f425180da926f16cc6ed49358cbe195c70049318cbe37d2493cdd70cae377a48cc65f1bf11c9e3b5872691ef01bc0308d7691e7195c73c48c792a6227a0edc601076a076a462c38b0f5922ae32f8dce914f1be4173489d890e036a3c7c78f0fb9226638183690f31034626880d091230d4c1a5823c90d70d9c024428f8872109a145c28b07ce0a3a434c02b092220b2430c34b0439215e02b80510ad6136404a4823858e13242eb45518692159c0ae882301e915362a8862d0a9920fe05983b103b91d961a4876483df1c1442b82eb23760eec0f78539107d215e38283c1029607bc41fc60909e120ee08989c4906b19343238827847e08f417382eb07720b2c1a982fd0091207e2b8856908512026141828500911d3e1e1860d0e9e1f7a2a9c39b0aa51fc603c84a308c11fbe0c086db07561a2c19f47ed8cda28223f5c331047d1f8629084e28f9f08f41df834b00651f1e23781810ad6152a3cec5df0f79034616680d102111b7e1e386de8e6f1e6c3d086f50f7d1cc630883c30fb51cb621381810ceb180c33a47258c1e1eca38dcb470f591c562b4854e8e2319b4154823e872f086c1cb821c8e1f163c27346e7899612d2372c6110fb91b7e3088b1c8da70d640a646cd8ce608fa352c58f103d1a8628f8a128d3b16c450d469584b608ea33ac56b022d191624984488c83244447b463d869a189a0a5c3c10296183c0f84637892618c622491b70191189e16883910091187e20f84b0849f080c100824e8c2b07f41008bdc849f093c028451783fe080489444c580ce0032246c1ff0402047a23cc70509d911be339842688d7183c0f544698286107422ac835116511462b484438c160252200c6690fa21d421fcc79105d50fd62d8846287e31c0c17443eb80f21a3c23142c18d360b021f1c68b0cc2210a1eac61d0c4a189c3ba83a909190f2629f86fd09d90d0e1a1870d0ec90b0616086e6867f18341e1874f0fb50ce619c8085011a26ea19ccae3010e2692086c2d902190c5635f86f085bf1bc43de86750d16098642187be8327183c0c9425f8e360e6c329868b0f79075e37d919283ab17742f184ee836318d40de85070246047c1aa91c28333009c8b191f70192285c0a14033806609820cac033154d06460198a98831f00cc50e41178066187a069c0331131027e01987ce812b00cc322404987f200ce01980490d1e0ff40698712809300cc04a864d0fe21fac06980490db22e1c5b986de809f00ac20c4049812a1be40c88049013e013c3498e8e809f013c0c8804907ea0f8c3d2818f032a064408b418f8322012402787a5012a1bfc748818f09ba034c3f5863d0c620a4c19c823f05be0cac2a58dc30a461c546544191812a1bfc0c841958cba255c1574191809e02540ca8e8b0df219540c84195809e02543e181950df23a820cac04f0f8645420c8cb8d1d41063e04a8705032a025473d8191031d0656024809f032a1a4c73d41958e0a02520c8c6f31231063e59f8e7e82b32f945d740d782e62c4a04ac03307fa034c04a80cf8d1a194a04ac0cf012a3a2c1fa83e30dca0abc47980d70e12185474740ed87fa241206acc6318ca1dcc62f40cf80660ff4069865308b245040194095812a00cc1fe80d30ca61a345e0809500660ff406986530d1a0c54896409b87aa0a2204cc9450bad025601983fd01a6194c027809501321dcc49b40998d5200cc3f887ed07ea0f8c04c809b055e035c647844d0d2a31e204dc1d7009e01243e184c501a9026602780490f860254076857d0066034c3f887ed0c7a18c414982990d5a0a744fb8ced0132075c6da84a31cca08fc195854f1a4e13c4455409981a61fbc3f687eb1c521d4c16e89c8812b1aa401983fd01a61fc43f787ed0fd60fd41f186530136033c3a981d7178e0c341578095062a026406b845519121ab469740d793ee) (q (ReplayFast.packedGroup 6 0xb0a1ebc98503fa2df40ff83b5075a11cc3868cae879f07fc04d8b0d03fa2df41f4863907060e2c64e874317c90b0e1008a75040627440f983d9057a19fc66742bd9236159418d41718e0e1c745f285d90f5903c610189d105860b1c5f6867b19c9026e06a820303fa07cc0ff83d7013605c41be8969136603c430c86250c3a15842ad85650ace2e9c5d48b8f175a0af418a8473079e12c44f782c3058e2d2433e8baa896307f41a2867f16910f3e31f83ef03fa252449e87cb0e5e1dbc383871d0b050c5631f863307de0f843a082c5943a1dba15ec1fd12d207fc1d183a916e21c3423940f183fa026c0b88203136625a41be83d703e607fc0788b49007e0b0c1a2831508e60f3c5d587e909920af41d18b710e1a2eb44208345058600fc0fe81ff07d20fcc03f8083111e057c148883d040a21bc16242bd868a0af21e7c20303fa26cc0f9864307e61bc4361852d173a037c5b184bf10a20e9469e8676862b0f5c1a2820303fa05c44d9837d03e61f8c1d482bc81e307f404d8171040626cc4b483d701aa07cc0ff83e90c7203c418a83cf067a0d241a08b71175a2db433d8bab09921c34239852b0e5e1d145d485f90f96251c47584b10e871c7c3df452b83fa07fc0b889690e1a11cc10189b309920df431f81f30a562a4c2588baf0f361c1c75287ad127224ec1c288eb0f8a208a386c63f0c660f843a18a1d15250c5604d817103fa25a406a81ff062a0e941d183a916c62dc4239822f0a5a2eac2fe8baf0e161b2c38687738c660f843ed87030f3d1c363e886938d263a4a385c3f307c20aba2fec3e90c721ef42c6c15d0f7d14b632183f30d8a1bc218ac09b02e203c410181fd136603540f981ff07d2190c31c83f30a5a0ae41638b6317560c54378867d0d521b1c3628b8f173a11cc39b84c70bfa1ef43e684b113f114b604d817101e2080c0fe89b306fa0f5c0f9889f12a60c6c5c7852d0cfe2eb22c1c7ad175d14b604d817103fa0f5c10189b303e603c41be889f12a60c6c5c7867d175627bc49e892307d218e429687bf0e0e1da2296c09b06fa05c406a81fd03fe0fa41f984b1175e0f343d6870d0d362db48eb888e863701040af40f183fa1fa43f38bab0cf62eb204dc1ff07d218e410080f1165e1efc04d82bf8e3e1c7409242bd807e0b0c463815e813707fc0788b2f07ae2cb41a4856703fe2cb43f3863907d21ef43df86f50e0e07f456083a7040626a44b281f30c860fcc1f187690de2248c59582c713de0dec1bc8ae715f205743d086470135057631983e10efe1d2450e40f183fa07fc56083a7040626a41eb86430f460dfc0788b2d0692159c0ae879b057a0afc15c82c715ce2bcc59586c512dd0af63d1879b0ace0d243f281ff0c7e18cc0f9863907c227bc49187670ed21cbc383870b0fbe2ca4345879f0e02143a0aec1ff03fa035431983e11d2605743ed847303fa07fc56086010fca080c4d481f3057a2cac16384c913de229449187a90ed10af60fe81ff158218043f28203135207cc32183f30de21aa43e68943128e252446189ef0ed20ae43d48af311d61b1c25f8b2482bb1f940ff8203135203540fe81f30c861cbc3b38917124648044f782bf05720b1c5738af3165625bc36286a90f9211ca078c7a307ae03c43cd80d503fe080c4d481591aba010401f8b1b0cfe2b620acc2030402056433f805082b3080c10080528267016401f8d5c81e31e8c31f863307de0f8407887df0fb61dbc34586f50f3d03c61bf87e503fa07fc56083a7040626a41eb80d503e6190c1f982010e5e1d0c3a08aff02a604bc19e8dcd0fa21bc459582c711360af418d40d58c660f843b880d50fb605643a1874101e20d8c0fe820102a618e41f487710f7a2df46748ce3195e04ec6e087a50ed6371a078c7710c660f843ed872f0fba18e41f487bd03fa07cc10085830b2616343b9877501ae1f9407881730ffa04cc5bd855b1146236c29640f18fca07f41008153040607cc0ff8ab513462bec585812f067a0eb42ad852d1b82237447887a70842226c44b80f102b91dce0fe81ff0eed056606a863907d21dc43de81fd03fe05643b9877782fa05d43bb8ac68ee71dc431983e10fb61cbc3ee820303fe200c3b987fd02e6268c26484bf161e1b0c58347738ee61dd2441c20303fa26bc1638b7e900707f40ff8b8102e62c4206bc1fd03fe035a3fec20303fa26bc26484bf16fe1b0c5bc477583fa07fc10089ed02e628023b9c58d0b061c260f982e482b31dc431983e101aa1f6c39787dd0c720fa43de836302b112c60b885d9175d0f5e0fe81ff040228340b889f485cb1f9c1a485670ff90566354820303fa07cc0ff820116fa27446748b0d14ea339c3f285d90692159c3b3891f12420e144118ce50d86336c2ff84bf11d5035631c83e90ee21ef410181fd03fe190c10084730fc605641728b7d13a233a45868a750c0217642588709057e0b1c16182b9110633945f680d512de19ec33e86c719ce333c66d85670082131c05a83d68e1307fc586863907d21dc43de8ce90bb20e2c0fe8b7d0c020ed41008a75040627443f181f30ee627bc491877519ca1c246738679199e131c2b288a48e1318e41f487710f7a33a41008a750ace1c243b4477583e627bc4858203104627423b9c1fd16fa18041008a75040627443f181f3068a0d245f68ce70cf6) (ReplayFast.packedGroup 6 0xae405b812f01e505c60fe80350d5204ec04d8775006e200c2b381ff156a17340f980e911d624240b8417b8d5204ec04d8775006e200c2b381fd03fe00d455a85cd03e603a4475890901e205c65bf88830bad056e210815e82b31d1c32941338fbe1f743a5874702661a3c32941338c66190c257853b1cd103a601a81fd013617cc5bc80f10be22dec3ba80371006159c1a48203135e259c31983e90c8618e41f080e90fbe1f7439787470ece248415e8b75083e1e1434787490f7e1e7a074c03503fa2dfc04d81ff156a173410189af12ce0354354815d1046035c48489010bf615541e6869901d22dda078c64307e61b0c3784037827607f401a8967013607fc0788133006e17c42fa8b7b062a11ca09dc1fd006a259c06a81ff07d218e43f187e51a8a11cc2c68b82826707f401a81ff12ce026c3ba855b0aca2dec5ba831508e604bc33c888303fa2dfc0788203135e0fcc1f0867f168200fc1a280f7104a204443689090492175c11086a90d5a0abc5ae412f83fa080c4d781ff156a190c31c807f010a12145bb40f183fa080c4d784c9098e2dfc33c8b74806f026c0fe81ff006a2ad42e68203135e1dd40f988eb114218a449d9185084200dc5bf867b0cf22d045ba8345063500de04d81fd03fe00d455a85cd0eea03541f486430c7200dc38387bf01ae0f3434c8b77040e01fc24240e983fa07fc55a838b01e201fc07440f18c8618e4242403783fa07fc55a83e90c7208044628b83057e1efa01ac09b03fe0fa431c8201006a1efc01b82bf100500de0ff809b02e603c42fb81fd006e11cc3f1863907d200d43df87070f7a1cdc34787750692159c10181ff13462c3c26481f30c8618e43b4892111d6172423f8b04806b080c0ff809b02e6268c0788b0f09920b1c0fe803708e61f8c01a85f70eea03540f980d70f36172c749812f10060d242b388a511d61eac4908768825f080c0ff89a302b23574020803f160619fc568409981321f32078c1fd03fe00dc23987e3006a080c04d81731346258c2fb877501aa190c1f982010de21aa40ae87cd01ae1e6c4a189471292172c74988c301e2200c33d867902662b42078c20303fe268c0f983490ace1da447587ab097e27bc58382b90d8e2baa01bc035040607fc04d81731346258c2fb80d50c7e0fbc0fe81f30c860fcc01b8b0f0de214b436086c30d7605745758b0701be056c06b82b9016612fc6d38db70fca1f441f18db30ede36bc401875f0ec22eea01bc1ff013605cc4b1877501aa18fc31983ef03fa0f8410080f1006e200c386831515f6054c0978dcd0fa20b1201bc6a9040607fc0b989a309920b1c3f485f70eea07cc2b3803703fe258c2e5815d162503c604d817303fe03c457580350406268c2fb87750c660fa431c83e10fbe1f740b8872f1006159c0bd85cb16261efc3bf870702b61d943a5874d122e2c2c57d8859027620fa078c035013617dc0b987750c6607fc1f4863907e60f8407887df0fba1cbc0b888030ace05ec2e58b130f7e1dfc383815b0eca1d2c15a874d122e2c2c0588afb10b204ec0ee417b81361dd410181ff02e6268c26485f70e1105c631983e10fbe080c0ff81731346132416387e912c617dc3ba81fd03e60fa431c82010e1a0c5457d8153161604bc19e8dc10ab61dac3df8dc7162a035a078c20303fe05cc4d184c90fd2258c2fb877503e61aa436586d10daa2c1c05a815b01e2200c386831515f62c2c097855b048d03c62b380f082b707fc4b183e90c72172c2e38b1316121c643df40f1840607fc4d184c9058e1fa40f9803791d624242eb4035840607fc04d81731346258c0bc817b0eea03540fe83d1076a072c0e383b1075a11cc5758afb0a5a1c3458788030992154401a803f006e200456888670bfa08bc112870b1c561b2c3e88772813707f40ff809b16fa056c67280f1076a0ec4239852d18bd03c60ff809b161a07f45be89850c860fcc0ad8ce50de205745f2838b0bb21aa41008a7501e2339c2b3834902e2080c4e880d503e6069c23986010f9a251c4a488eb13de12fc15c8cdb0d8e317a0d3c64307e61bc410189d103fa2df40f9852d0d86317c66d82b90bfe12fc452416b8c02130a0aec3e90c721ef41f187be82b7080404d8a7501e2339c2b3834902e207fc586820313a207f45be81f307d218e41f982c7099205ac5f287bd0f7e05740ad8383070e069c64e8c25108200fc8eb8bec82bb26140fe8b7d03fe0ed40ae847282b7072426482c7114a0f640d48811123620340e2815a83930b1c0e4416b858e159c1a4838b02d607260e781c907b2246c0ad416b8716176426482c70ace0d2445281c702d503c60b8809b130a080453a81ff161a080c4e881fd16fa035431f83ef03e60fa431c83cf01e20d1419e834117da32bc64e867b0e1a339423984c90c02092c3df876f0cfe2f943978ccf0bb2159438b424b840229d40ff8b0d03fa2df40f987070e421c7c6708be50ba6158438d4171813626140fe8b7d01aa07fc1f486430c720fcc3f487e30fca3514672847317ca1dfc37886c104c103c604d83d7079e03c41008a7503fe2c3410189d103fa2df406a81f307d218e41f983d9109a227c408891b057a15544368ccf05862fb401f879319c205c43df8be50cf217641e6824b19ca0814264869b01ee309403f82908587026c1eb83cf01e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec62be8290875b10e421443a98b2201b48a243a5821e1eea1c3c47d01290e0e351850e86ff470c8e283498ade108a1a2c4a103e50d0e14d84e486830a6448640f78fd203da097c1fb025d0cf61db886a863701a4434431580ce270a189c02f08d10656332819485cb01b435042df8cd61fba162c11310890b0e0348a3083ef0e2c0fb42bf869a218215ec06f06250ae60098a2883af1a2c0eb42b58bb22312148c70509e10a3e34589ba84c31a3c1fa425f8df6462a125c6fb080109260188228848f19943c142258cd62a4209dc3bd0275085e03c893e840f19cc0c041f38cca0a3a0eec6730851043626d810c839f1c1417541c98e0a0ba20e3c57d0a2213c20d4c4d10211069e2f287bc83270fec8e6417b892a0a7c09e41758b8618ac2e041718cda0a8c11f415f82c2222c0c9814c82bb19c419a823e82b71bfc19782e682771e44099c6070fb904be16384c9090103de26488e70b3103ce013894c81e319a42b940e98dfa14ec27840d7870a1baa06ac7c30e79026e321863907fa11fa04cc3e907e6145c1444093a31e0d92020c263043500d601a81fd03fe067c493403f8972111a01bc29301b100d610181fd03fe035404d803502fa05d44cf803715860b1c2648041007e1aa4049847307520262049c03f0d5201040ff809b006a05f410181fd02ea267c01b8ac309921fa44ae81f307d218e407886611046242447585cb0b8e2b1c55e87bd0f7e1dfc38c403f83fa07fc04d803502fa05d44ae863307c2035c323803f01261d243ef4093807e1c1c06b8647008207fc04d803502fa080c0fe8175133e00dc56184c9058e1fa410089e501aa07cc1f4863908e61cdc1d487bd158e172c1bf87ad127624f4333866511d627bc7158e670ab615941a2833d012500fe06b804103fe026c01a817d040607f40ba899f006e2b0c26482c70fd208044f280d50c7e0fbc1f486390f7e00fc56384730b960dfc1d480e90ace198c3b78ac481af01040ff809b006a05f410181fd02ea267c01b8ac309920b1c3f4895d0402279406a863f07de0fa4321863901ae1efc56385cb06fe00fc239879b07523a4c74d86990d562ae455d80e90ab6159c55f8ac50ede1cfc23f844d0ca503a60fe820103fe279431f81f3112e2294900833d06921f2c5598ac50e5e2a4a01fc1ff013600d40be81fd02ea03a4558863907d21efc563837f0b960104101899f006e2b0c26482c70fd208044f280d50c6607cc32183f307c21f7c3ee80f10df61e7c45088e30d1e155440587af0d321a6c55c888f09060a2403f821701ee00fc55540e9806a07f404d817d02ea07fc31c83e90f7e2b1c1bf85cb0082080c4cf80371586132416387e912ba08044f2863303e60f841a080e90fbe1cbc07888a3114a230c1d1834315661c3456240f183fe07f44ae820113ca156c2b38abf062a2b12074c09b006a05f40fe81ff02ea18e41f487bf158e00dc56180d50f361a4a06bc04103fe026c01a817d040607f40ba899f006e2b0c26482c70fd2257410089e501aa07cc38380d7158e172c1bf87ad127623ac2b0855b0ace2af455f8ac50e420c54558847306820f5206bc707008207fc04d803502fa080c0fe8175133e00dc56184c90fd208044f281f301ae1c7c3918ac5157a0d242b385c71055035e31c83e90f7a01040ff809b006a05f410181fd02ea267c01b8ac3058e1fa410089e501aa07cc32183f307c22ac41bc834101ae11cc39b83a90d1e0f644f7881112921f343568aaf056602c4406807f09060a3455c8087111d035e0ff81fd0c720fa43de86f512ba1dfc3294041813600d40be81ff03fa05d44ae863307c217c42fa858b0b1217cc55f8473157604cc0ff809b006a05d40be81fd0be62aec2fa847312ba0fa431c86cf00820dfc1bc8ac71562097c3df4041806a026c0be817503fa07fc2fa84730be62aec36a8aaf074a1aa410089e512ba17c455f8315158a0d24101899f006e2b0c26482c703e6460a01bc09b006a05d40be81fd03fe190c1f986f1006e17d42f984730d862aea01bc09b006a05f40ba80d7006e07f40ff895d0c860fcc378815d158e0dfc2e587e50406267c10089e501aa18fc1f781f311d618a449d84210f5a1c1c0748ab7008203c4562867b0ede01646ae87d10f3503c60fe820103fe27941a4815e81d3035c0fe81ff0406267c10089e50cf219f45628aab069200fc0af40d783fa08040ff89e50aca159c55b8679158900de01a81fd013605f40ba81ff12ba190c1f986f102ba2b1c1bf87e50d52080c4cf820113ca03540f9861b097e131c55d8ab701e21b1c33c8473155e2b141d482b90692147201ac09b01aa080c0fe81f303fe0fa4321863907e61dd401a8967156a26bc09d803710060d24074861b099212fc2638b7f16f22dd437880f10d8e0b7c354847316ba035c1d982b907161472074c09b0eea00dc4018567069204ec0fe81ff006a2ad42e68203135e07cc07484730bea18a421080f30636056c5ba803f0cfa2d02079c09b0eea00dc401856703e607f40ff8035156a173409d80e908e617d4475890912420d2410189af16fe1da432a859881d3026c3ba8037100607f40ff8035156a173431981f307c203a407987df0e5e0b92079c13b01361dd401b88030ace07f40ff8035156a17340f980e90c5217bc10189af02f62de40b8852d16ba) (ReplayFast.packedGroup 6 0x27e32882e705d20d3404f4913866a08f2486c50911421bdc27687230c061ca42a7490b8df20ba2484c3d90656192411e41058ade240a02cc10504ca10ec02c477780ca043c3bb4901920224242c88593215124268588595213d24068038ffd0b1e3fea46ec8dd1fda3f8c2c78fe091bb47042ca85932089230e510852120811d2e3a590891fe6165483f474b8e96164c2c78ff08e971d2c7fb44438e0a13ba1e8c3d108850f2626786c713fd054e1e4853f065e056c08c815286470c7419188dd118523c637f832d0ce21d6a475c8b911cf062422748e398ae050a3d2cfe50f4a3fa246ec31f06aa053246dc54d0a9615ac21348c7833607b61e082ea81bb03640f680dc918b1c1417345ed8bda0702461c64905cd2296195823685b30b6408448a38c7a0ba2450c6f709dd227e1df82cf0091118e324864708c613bc27885e3088715a42214729945e1ca244dc06308da111a44cc1b50339225e2198af50d01223e2c985549053465c4e742e184c60b823f4c07500f63c5a3f2c11110511f8e32b90ca8ee7199435646ab82261dca33cc0690d5517ce089867883f700ac2f940f783f603da097c7e9025d18c6034863081a319cc068470987fa1c22389c3fd0e250ece34783b283ef1f940fb46cb8dfa100235ac07b0d9517e603d85f887af19941eb43ad8cca0eb22bcc7e90fc61ad21a4c5790691045e21b8116910703242be835f0386068a437c3fb223121b603a83f490d7195c76c48698cae40ea126c4a10499218633381f3075a10e412d860b0d0e15b42a548598cce096c11e424b8ed6092a428c0171dc11ab603c86ac81a307cc21c825b01a11ea625181808a371ea428d484d891e0b9228dc031221643c420c851b04911b2e34786ca8bf31a3c2fc4829880e00bc29088291191211618b8a5a853700bc14d48418cc64752183c299060d20fe12091548dd3087410f824104ea1ba411446f189aa1bc241ec58f091e1392415c6870de30b5c3784407881a101c2104829880a1a4a412c657211d0a6e036829b0d3103c634680f09023147c5e247278de61c9a312c01b0c49203632b908c8e37199c38d425186160942179c06b05e5202e32d8fe89007164488342c5838a0b12068c23b01a20152085c2d502151ff630687d88fe3148c46447ef8b260d8c14e87e08fcf164c1b187e18f8621523e7c2930149146e120851a8f9b195c82f47c9802e3b7a3e2c65720391ef632f86570cb641723dbc65b20d11ebe32f90228f570a7405247a98dc61ada3d3c7ff229d06660e281988f47195c840479388da3cda3bac6570ee91e1632d906a84a3094410e478380da01947ca477f802e282a3bbc1c5030d1dd632f90508ee7164453c84688a8319bc2a04769853a09ca358c6b10ef91d9e32d90d88ecb196c7cf47618cb6435a3afc06f08911d4640286ce8e9b01a44ee474b8b22420a3a4c7df0f2d1d1e14c827d00d609ba052c06b01491d161b1916e8e8718343ee473f80ca009c0e287378e6e1fea2fac0670be919d63d1877a8aab019401381c50aaa1fea30ec6750ea113de00d861c89eb13dc27a88a48e6f45ec0a1472d8f461caa391c6f30ed61ca238fc76b0ea11c4e34787128e3b12ac0f9471b8a32094410e87cf04351c6618b822a8e2f2244019470d877a1f7a385c4ab05520b7c38844658d1e11921fac68d07e91c2634789de8dd7124c36846e580d643b4016916c8beb00a42fa46d580363ca2369c27d04dd1a6e13a869a8da30a743fc44a98952127404a46cf8b22234c46088ed0a22060424391068a83150425381808d9716dc23145f5900217d2051c4dd01451b0e13e86c08ac303e4054446588ca16ac2d085608d83009c14e8adc8ba7009c2e94555908e061a232c4650aaa118a35dc3bf05591ab63f884a3042e1ab2225c46508961182092c1bf0249131601384c48ceb1d5c1e186e48897112c2378675040d1ab6396846488d301b423446ab89222762350c51111d11a6e23380aa8d3314844764415882a23b2349c02f100e162a33fd133088919e627c8bd48cef007400d8f268bff07142ff41ed8c2607b2077c48701dd18a63e887a080bb01747b0462580be0032210c58b18b210820d4c2d50351187602f88008c3700ac8d484188c3300bc7d645ff8a4e050a2fed163018517ee0178495053a071418a45f98b6e11922fac87d147d17ce14e849512a9170e24385c28be300ac03288008bdf45f453445d781f201422e9c0650019173629091a30b15172e28f841a8b93009421784188687164403683428b8f0b34024458d805a16322e1c293225d1706290802f0839163614c8adc8b17148451345838a3e10722b3c60514d9159628882068ac301d41c38095093211822adc46508c2180c2ee85bc8aab127c1c3455186aa15bc8e1452d83fe080c053452b834a061228ec38f039d1396290802f224508e6196823889971e943bd447b865e0e821c3c47b070d130e1db83b90d99110e23284cb08850c8e19186d3047912e61dc823e896318240f541bd8a0e06f409144af840207fc08e44838a5e10dc0ee44818dda134c344447d8bbe1eda239c591105111a62c88446884304443f04401865a0b9a1fac4a108ca284c23043d986560b9a1ebc4370a6610a21eac50f0aea04721e8c5db0bc6118a1e7c157008d0f3629884ec876716c4130845108c9)) (q (ReplayFast.packedGroup 6 0x200443e8271050f145c13d8d9081cf01fc07380b6849f01fc2578111021e039c28b80b7050e22aa022c3fd07de006c2578487008a1a342508453052e1ec4127810f0673145c2e288aa849f0cec1f7807f00c2006c257868d0942114c01380e7006e0ff42628801116621f4138827b04fe397424384af11ca380431f8643049e10fc19c842f091a1bfc6ac47b1895e1a341fe8e17102a131445988e50f62389a40ac4af0222043c70e88f71ba5114e01b83fd136626544d2428791ee3692073c3e907e6116a022c487052600dc1f7833b0c66190c1f087dd096e011414e82991b6e3654366832d1b661f0c28c807f040607fc1f483f3050e3644073827b187d0116149801b1b560a5c71086730d9a08ec1968241008a355412789bc808b12bc013807f08a618fc319820307d20fcc1f080e5102a011421681dd0a2e152c1438e0511ee09ec1ba89b8902b12bc0138061040607fc10088151026465c88487f3018a09c450e81290cf702344cb403787de0cec10181fd00f200dc10b801b00c212bc139887d11e619ec400877f139e353c12789308cf7085c2578111021e24dc33d48f380c2006c257802f0b7e04440878517115623dc479467b87d20f8401a861506e916fe400910e8a0301dc30a80db01b215f4243829317110fbe1f7820303fe0fa41f983e1013202bc28b8500867718cc31c835f006a269c0e489d1067619ec4f685bf1ad20c044ac45bf86be00d44d381c90b7e23dc4d0857d0cf627b404c801b141a11b444d88c11452364418089a4945312bc0fe81ff098a26be50e89af143a12bc0ff820102522e2c513c08313e12876257820303fa08044d88129133528361af89a7039237e4180865b1cdd27b628b8df08cf70d7c4d381c9060619ea2dfc35f006a27443198639067616fc4f6807906be269c0e7830d039212bc506810f06c6361c6db801b0e7e144423c85090cb63a8a506c65f1b9e0c0432d8de493a30d7c4d381c903fa07fc0cd83030a2e19ec4e849ed9bae0d8c72949d19c1e0d8c6e749cf895e00b40178e16934f00d431981fd03fe18e42de89a70b71256632d8d80905320a43fb404b809635c2257c45312b2371c18184ae813701d404d49bf86061caa4d7cab901062d4a4acc45312b123de0fe81ff11ed26860fe81ff00ee066a47bc5b300f6067233dc65f139d07a6873803103d118560fe81ff141914b63308a8088a7114c01a81fd040214b40a6448d9366194a229c20303fa0fcc1f08615091a26bc4df81fd04022744229452d85ba12ba229c1fd040214b433d845290e30ff434687b18cd22492229c48d07fa18841f983e908a6116e28b828688a70fcc1f08615055a12341fe84531b2a35b422d84570021116e1fe87b1016d114e47b82010c7e18cc0fe83f307c21854156848d07fa15f40a789230022151c229845b08ae21c46d28d8d21d6232c87888cf0e7a1f044d082991b5619ac37049a1840608041168227004609040288d4890e302dc6bd8d6514b646bc87540b7840607f40ff89a110e202dc607808315dd02de05980b7172923de30a848d1d06389c6d98a5b10ce45642be892321d637a2246c61511ee15f431981fd03fe18e41008099137e16ec2dc826b074201dc039830d029e14444f6848d09e6289c50e4a0191ee15f45004a2789e615f45138d7b1abe13848d78a5a944f15f45148a2709c128a66d289ef04f6145c6ff4a279196233487888bb14b643a42368d98943b0fcc1f082ad1c3a36546b684e1119a22ec500d0e90892121c4d049ed9cd238646d08a5b10ce456427084f309192796186835f039d27564f6916e8a5b0c340a6409b840607fc296809b01512746288814e935f01e406d89af01b10ce610181ff06722c5c4ea8083185526fe0fe81ff040227424dbc099015d19fe247867e8f2b1e5442149a780f6066a33dc1fd040228021d5c67b0755268610181fd134e26fc4d0808d135a03044db49a1840607f40ff89a10182267a4dfc1fd03fe021c05a80851559269e4d3808513c9269e10181ff137e02344d34a0d80ee0672505c493053a113a500c32f029927fe23382bc93f30dcc2da803493df28fc4f6d0f314b527960fe81ff15e202cc55d49dd8c660fa431c83e113b9277e03b80d893bb0dd42df803493b32cd413749d1829e13a408f49cf8cba39224e1c4950839155608785549377190c31c847e936718cc32186650cc212da447c111111d26be25282ae93530a5c124409da2da0bca04dc09d013600424d1c003000229624c2c6ff05cd25be1de837492d31be454d49678c16152a119c64904660b9a452c42d0d0d11de17583df0772188c452816108ed07b638283bb03d9257610e8627043d1476196851d0d9525563038290847319c411c454f8522110c2b4860b0a9d254e338832d129308f4165823e9287094c150823a927f0a8c11d82d705bd24f63ef87350c1a0a422bac56f0aea13b249dc43500a9100637f8400924f15a42f2809487e31a2c53d433b80e601d42df42f186760bc21b4c36907e1248e1fe85c492430b3415945c7877e171a26dc3b7066d0b6626d82d891471be418088a2923f0b44522491b8a46138a0a5c2dd0522110c08d819f034201dc0a548a18a0a2282082c34f0209240e1a78902922f044c40048278df2192c4134229853208a2190c32105ee0b9a3f5c2a70fd5) (ReplayFast.packedGroup 6 0x7bc0a948a386561b32019c2e9139200ca44fc2d7069a0122436c7d10d161b6242ec35904cd20e61b787a107860baa079c49300d203ca411c3c70fb5063e1db818e87ab0ffc1ea812281eb208c41c80f4806b00d44b448578c961a1434082cb06b6012242acb4300de450a41ac6f70a1213b231cc6391e2e09fc7f243bb877607c2413c5e30af7134c04a435d8af60d743b740f5899203d240ac815207609fc792481584fa09ec7a445378dfa14dc278480f871e0ee402444b98cce0cac37c819507f2194a119c21f043a0b8c11984b9031d2026336825887eb0efc1fa48078c8e29523eec48f05322e223d8c06f14b11d6618b852702811d2e08982ee80bb017c02e471b802e006c75545778aee133404a47178e96091446e41db928e21740ed46ad8f6e40ca33dc1df0299190e274872a8937126c04a463f84f600648b68b22830b21f442481848c7b292480e463984f609f478e46338cbe4282314d02d08da411a07ac2c701e916d62da83a10296243a2e9c10f0ba5157e302855e840f19cc10389e10c0a0252313c0290eaa07148cc46158302192427644af83be053a0cbc1530a7e02640cb829083cb19940f28be30a7a04b41eb8605095e27842cf80948b8f182430782908acf00b4116917d0285146624988eb0891145e3e1836305322152280c161029d13961b1885484af094c12b804889c71bec3458628895f13b42b384f08953197c32c8ffe80830fec0208263101e129621c8054891b3a1c17544658ad2151a231c6591fb9116e32b905088a700a414b831488a3195c806444b8d1e1ab2210c42f0841111e8b38248887f133426b828e806b00d445143f9806a209a1fac0350e2d0fce01a85c687d700d449343e9806a227a1e8c03507a10ece01a8462873700d44ae4117806a045a1c3c0350e350cf601a844a867700d42544339806a1192143c035076509ae01a838684c300d4436424f806a0fd210bc0351425080e01a8808840300d419e41ff806a215a0fec0350c79065601a8834832300d4228418f806a189a019c035006504b601a819481d700d40c840e7806a063a069c03501a5025601a8094809300d402440e18b1e00fa05bc1110eaa46bc27140b394d203843aa409b87421c0c1b9830d14e61e8204cc32f0735023603b81e314cd021e0158807009d021628f82c28097163c2234035809600d4321863901361212041c7050a1226fa025c9bb006900de1fe8620806b080c0ff833b006a012c01b83e907e601fc22d4037867600dc01a86b51bae039c25780b3038a366403c8217016e0fac1308e31090e15f42728e3c806b0cec257820303fe080404c80af016635c401a812d0106021c042808d133100d607580350afa0cec10181ff013202bc6b88339095e375c71b810f141223041fc90e8806b0cec10181ff03fa366404c80af1ae20ce40598e3701d6375c03684af021e00d41af826b02e6021c096824e810f080c0ff8201010627a4043899684d700d41af84af040607fc1008287025a020c4fa8085133907f619d80eb1bae12bc0e2809901670cec10181ff015e02cc6b840eb806e0cec71b84af03fa07fc13589f906e6016c03980771c7a026401a8d711b32044419c8027098a2004460887d14020a4c075826e87f311c472043ef821e00b437282990fe60d7c3ac43e18df623c419683f881670f84059408383fe08044f88203040228dc041899a87c3080c0fe81ff07c22ae404189b087c3080c0fe81ff011a021c4cf433b813225cc30b89348567148417740b780f2255a022c6630eb500de10181ff006e01144db8d70808b00dc19d820303fa02dc4ee8e37008a14046cc4287840607f400685bf11820a4c224848701bd04a629182ee808b026401b83390676011407580b3840607f40ff8b53155a02144d64045895e009c0308203040204a402280b301d609c44cc82b310f904a6257802700c2080c0ff8201018202d42df8a1d025219ec4cc40b7806e0cec05b8d9901ce0a1c19cc01913d90a1e257802700c2093e3fb910904e203ae13f8e40816f018405b40e7895e04440878e3d11ee375a05bc4af042e38c401780790c66080c0fe83f307c2036c06c8487094a0a4c3ee82af04e621dc88588e5083a393428888f0806f0cec1f78037016e093c4ee8099003601842368339050e2d0c07588c101ce2014551428780c2080c0fe8487050e185406f857d052645cc44d4339895e07f41008271146e2d4c43e812d056704a440040eb840607fc4eb8c3301062c7a073c9dd040607f424380eb04fe277c6d340b7806e02641f7801b00c20cec257802705660a4c14b80b7090e0ce423680e722862d0a19cce190cbe14646fc42b3895e009c04c801b00c216fc073824f8a2e2462073c1fd03fe11b44d74045895e009c03081ff040209cc2df831510ee04a48b18bd1008a021c513404583fe08044f48085146d00de1f7801b067612bc1fe8037008a039c243824f0ff20ce2127c33b07de00dc02280e7049e1a34229424f87e60f84159807f07d20fcc21f40e7803601fc1f483f307c2039c127868d056610fe1468da704fe11d4607424f895e118403d8d8d021e10fa073c061003612bc1f983e1004e039c2df82b3021e1a3428b846100f622aa022c293006e0fbc00d833b008a093c073843f895e10fc01780211b3a07cc6a4443f80c2))) (q (q (ReplayFast.packedGroup 6 0x329402689cc8acf071414b85669523147c47443df87be2a4255ac0270fe12ace55582569563009c2ac47f189f204443f8412585f6141c09243e18a3a13a447883e112dd156603488008a0b14d4282809486d30be41b440cb80ae014406582cd0ab12abe38182eb0f3e1e6c345874e8e6345bc41b8a5a867f0cfc3988180955b04443524aab85f62a820a5c1cf02960722553c02b092a25ac3b449ff8922001a355c5110d5527ee2938312938b070c253480f938a0b9a3ffc3fb13f50d4e1a9880e89f70d3427d43df869a0d4c462439187720e440c780d316310b561ef82d48183095c11d40bd80ce0a5c89287f2814f029c054827513fd02ee249829d171102e601380b90ace050c189917b017a1fea05cc0b91166107406080bb0ffe439a05cd169140e02e48734aa5892a23921b4c36915962a8e18e8048953726bc02482f7063e2b2a54ac02500623b3a548c265009129ee32b8fb694f3265453ac65b20a929ce22d902a8f9b1f348194a6ba06219548164a6986c6239a16ac2d501b9292e3698a4b14cf01940138b848c27184c0168a668c27184c7ad80231d69184e014802714d107ae23581eb0c260602534c01f1d7d299e01380211d71296624989f694ab009c7b447518ea20292524c0151d8129163a882f28dbb233c8ab86dc905744243b446f18d0e1bc4340475790561a02223c757088e3dfa3abc297053a41da17ec2fd02450f0e2cd809482671dac38f8757078604ca200c66f08020cb44e2c89105d5187e305861e927f00b40a0917d0459207e19a8154840f176c40f82068c7f018431f47bf8bbe1efa23bc32708ed17fe01785fe8e53142c39446c180ce1b020c2c06b0309189e03286268c6f01a431b44e580d6139228cc0690a311d6601687588a2f01ac28b408d8c5e0232461c11113891cfe09388c28d27043c39f45cd82221a4a1d4c1110b990e2e08983a88687044c1a141af871606ba41cc703107124d6033893481e30ff407848c786da231a38cc66d127d18c601486308c0300b438c43b58c020ed238fc6f30e3d23ae38088ea9067019c419471b803a1c6a51bc06f04dd063e1a6818e904f12ac3ea45718ae2209a34ac6670d291fae33687ea946301bc4a6404d89b201340854a2f86560542514c2e7023205323a4c70310721d22513c0ed07fa0044029807515d127667c586591ed9010e8858025008623ba444c6591f15010e87891f70282010c580460d88e2018c2c791448aef0ee415641db8aee09ec13e8f0a820f041c029416b83b605aa2ecc60b0c1a1b5a223c2991f190e8e14c8f8086f3197c7c642f180de2762084c031088d041e04a856f0212041c16a81fe856b29ac82d409386f20e8c1788093111106be15a85d9035d27a64f48fac943b15f489c4a138cba4352507c0e71435283632e90ba8e1b183438642b984fe0ae209dc66f0a76108a022c32f013214fc09d804493631b2c19686711361011638280448d931f444b7448d87f60cbc37f80990cde1b243294323885e23ba06cc32b00ee077c19188f3091a0db4024823705420b5406c48f3836e0d9c0cd474d822616443a642fd91e613b217cc2f905fa0122500c3030a120482313c29f0c4d27e634785b108b915de783827f1ee904a60888128833301940cc449f8a76127c3378577085127d603c824e91cf1da414e88e710ed06161798363030927c6012842f091e0b224f6d10905e527a632f8fc08017002c0048299222608a24efc07101f203724eec03113a1220614b8a3f005222021dfc2cb077e08bc15749d78ce608ea2f3c5b300f62dbc22f864d093e126427784f1034215a42f3809493a308a487989308da7019c36949cf82c2014a4dfc51f22450dc600a8370937b1174230807b0b791b9608786e493773db41228eba9373197c7e447cb9e9609f479343b5876a1f2a4dbc705065626c4173483d822220f24d9c8c5136322440e74743820a04721dec7570ea60ef43a14891929208fc448880e935f0bec1b449ad836a047216bc3ed14a6191c40382d70d0d1e1e03c82868c871bdc3c38642816f148c05b49678852259c21344a782c20532119d19b06560bfc119449b894e126a0fcc30302b507d608881f903ea00bc29087f323ee04fa35dc303114d0b3e345828f0dc20b3c35d499985fe1bfc4cc82ff1109269617389a505d1269e181890b05ce26961af89a1861a27524cfc545049926760dd8e7493370bfc174899983fa0b9a355c57d0cf110360e290dc8817102c20686aa90d7196c76e4251803a094400b886a84a3196c1284997876e0f040cd425184a2005c32b8f0092e701c450749699f163e447c380a31f111ece24a86d08c8b01a432246098c121eca4aec1c30a2205524a9c6ff06421004338832d12a60bac407823e92b319bc29d878f89e21d6e276818113c218142ed881f01291b26326866f03021d6c30883bd0d921e3a449c89306c90ce603a833892af04443f9494780ea0a1a38fc6630e3d08de1508236926f028477548e187b60f9c156486d8cd221b23b4c0670ed10f3628183cc8c1f183c30988e0926b20cc24a895b009d24c614c8b2287eb124c2368380846b08d41fa49278ce608f241fc5eb023d0eee186883e834306741dd81a09233167c53148f7959a047a479c551023d23ae2d884ee87a30a441e8844291a3044446848ab832e) (ReplayFast.packedGroup 6 0x117638281da887f19bc37e849f0c39108e16889fc83ab10cc03c83c3012a075422f43b38386037a1d3c4a30bcd0e7613e888086ef0d5c5294345a1e608a219ec52b02450ab614c837e84ff0c5c4ea4261862e159a127c363014a20743bb423185261a52117c701012a039c29c84f0840f058450041d9805201a414b87b114b627544d5837b10ce0e9c886875f0bee0764449885a83b719cc276820709e106fe33289e1046210a20d9c67101d214ec10384ec835f148433c4159a2d22014398405b80f616cc1d9404d93ea1a3433584a1009a056402d8427049e267c0c0826100f608bc288867d0dde06bc0df81b3072e195c32f906083671a3433584a100b60984213899f045e19f402681af049e01ec31c81f313ea056416c86ef037e0a2c0d981db049b195c7f241db83b63c1478c8ea9048a22020edc6571ece3b347fa80e5048a26d20dfc11703e60b4c33581810a22044c0df87eb072e3d1c7c990b906ee41f20dfc66b0302150c21f81b38656249a08bc4631ffd016e130805a81e3044c03585be80b70564346866b0942013402d8117138e01ec12685110366044422e842709a6119c26e89f5090a18ac46d80f1037e0e5c80186551ffd06fe7a38f93217209fc40c81f31de506ce7e783971f51045e25081f3009a045c0ac84dd049a180c2de85db0bc2128433581be822f056426e84a10cd61a344fa807b0b5a168c19e8461022e1214211863b09aa152c36d81b30fae1d0415682cb090106fe09181bf023d02fe00d80171d4d016e02d807b049d016e0ed804d0d1a12840ac84dd049a156c02d80bf0cd614444fa83fd073a196c23a82ef068a117430188db0ae629547d54475822226547d5439d89421a342be845d068b02fc250866b0d1a056426e824d084e134c1fe84850c56236c2b983e683b702fc00d8017068a3aa205fc4a10cd601343468159049a144405f81db072f164c1ce41db802e006c0f98eb2817f056402680bf0b26196c13484a10cd61a340ac84dd049a109c2be845d09a615ac1fe85730a9618ac1a440bf817e1284335804d0d1a0564126851113ea0e740ed865b006a3e920edc15909ba0134250866b0d1a0ff40ed845d084e0934269865b090a18ac46d857304d3195c87041db82b2137402681db0b7a180c12641db82b2137402684a10cd61a341fe862b049a236c32d85731fb21a4c18682ff130902fe0ac84dd009a1284335868d13ea0e5c22e84b1049a180c2de868d08ba15f4288839d0bc2044c875828b11a6282405f835f097e3e8c78781db08ea09a225fc0270cbe3efa05fc8d314122334884876300d6061c035911104e202fc0ed439d82260d8c4c9887f119a1f0488487cf0dc10e5e0ac84dd094219ac1cb862b049a21c446d4397894219ac1cb84270ad609321cbc4a10cd61a34213824d09a60d2210dc363111d05661ce824f094219ac21380750d1a056433e81af84360e5c0d74159849a1284335868d07fa06cc0ac822e897b0bac1c782e688cb007436a43c78cae1d9a1cec3c7073a1dd2228d0f10c0108be02684a10cd61a3436d81b3045e208a21fc7db055a1b821f3c65b08a10f1e1e3839d873a12841f387d50c5e0134250866b0d1a135c36d81b30c2a14ec41143e787ce110c21b83c38b4e0f0a1f3c4a10fa90f1e250868d078e11740268461049a180c4de85db0bc215f403d807500b642ac8588f3d1ffa09fc1b1827110f624ac26590af0606048a1e3c467009a12844fa824f04c2016c03d90ab1f1242c479e8ffd04fe0d8c138887d10360ae40f98ee8873b1284335868d084e093429a84e90ae211721bfc31706fe1d521c2c3170c020dfe59c873c86ef09fc2fa435d8cae195432c903086930254242860308b90136250866b0d1a0ff4026845d0b561684213824d0ad6025426b84bd03650b4e169801900263b42169cf23002a3ab2026c03700990b06033806b1ec9085e033806b1ec1070600e80171dad06fe1aa837e809b06fc1a2804d094217e412682c10aa220fc47b41bf894219ac34681810a660d7410b85e910f219ac0c08aaf0f161492090cf2f09f23c8a026c4a10cd607041ed83e707ca0b4c090812306920e4c1cf81bf009a109c10b84d30f361f4c04a435d884e06042a1857a809b19ac25083490d1a27d422e85ab084e093404a84d7086a10fc36d81b3238604141568789009a249a169c4a10cd60b4a0e0c66b03821284169c6a306721a341fe82c113f211742ed91e4858319ac21384d30bc612120e0c4a10bf21a34090812306920ce40e08a390bd61172118c437012908be34685d9049906be418828d05a61b6a0c6c299220624c20aac6f9032a29c418e832500920be417483950e5501361e3873505521e34303822f0462194c0c983ff02aa18240c685a5009a1c1c1ea40938ede0d742b68150809b0f1c39a82a9045e181c3c681930462194c1ff81550c1206340b687910f021dc40268963035e2622026c2cb078e01243c0822f0c0e1e340c982310ca60ffc39a82a90d8a0ff435487710dbe013404982c082ab053459381548583048c0df81b70b75024e1ff83fd0bb611942dd815502da0634049897f035e2582026c3ff07fa25dc026897b12fa0b042ed84650b7605540b6818d035e257a160c97d06ee25e42e887ad12720e14160896d073a048a25ec7890ca5013625e84bb097e)) (q (ReplayFast.packedGroup 6 0x149427b403b81da00ea2ecc8670ae70a642ec85be8a6f01ac7928fb100360fba289c303068113de4209040807700dc01d44c78cb640fa218c5110386140201dc4f7006202f41fe806b00763dcc7948703052e14b429b90531162208424a836f083a031c0648fb50a2203940e185011dad00ee2b984f700d602f47b687030ee20ff401d852d017a40ba01dc297022600c424a81cb116220842f8849f083a106406380c90a2600ec2638431116a48041da86b902b223f22b9c4f7017a0ff42b9845a8a6f02f429b45738ae6175632b8f748ae71c0c2ab801b0ae614b4796457380620d0432d8e9e8aaf01ac38180310aad159e0148557922e137a27bc0bd0ace13dc2ab90268acf02f4347811320721c0c29244f7817a13dc011802d00523d647b78eb702c207cc21c8499144d13de05e84f70aaf1994389453790fa025c82844f79ede3c9438184f709bf219c43e8730887b197c1c64169887a05a459d438d8cb242aa1b7c297039612544108a66867b01ac1f742618cbe090e32c8fc6841b044c27984df067907fe00e8a48839b1c0c194836f05d502f601b80bc82e7197c0b9412f8cbe04ba0e5c87d10ce0a64876883721cd02f607680bc82e71974857416f8cba4302097c659216d02f632f88890eb602f432f812f1e7a16c40d58766825f04bc77485b10356082a097c245090903de018849512d624c205ec75b00d605cc32f80bd021e098413d810f000a0a5c381803107fa19642428b2313de14b4121820d10ee21f443d830d03fe442c8b1818910360bac24a8935083a032406386b706be155c0e681cb02de03dc09780910baa0e32130c7030d1e3cf42b98f1283ff1c0c7e490ad02c216c434e86230c2502f605e80190e061a3c79e85b10d3a23ac4d78a63107214441ef80591e2609842b38f45061a14dc565811903fd1d6e32f81730eb61e243c5c0190cb23c2a3c4c03100d6245c43e875b07fa3c2413d89310cb214b47ce475b8eb61e06107821111011d6e08980bd806202f2077c66901dd184e53180588ae716c434e8a6310720162225c51f0e9510de32c8eea87af008c0148eba867300b40148f5c82e71cd43ad8173002a007434783fd0cca210c21b820b8cba3bba0b9c06b0e6a1d6c19c804d02e6088433283d7089610dc309891710ce197c223820b137608a47c6420b80d6245c43e86d3216601ac1054437867210dc332863b009a15cc1d647678cba3d0a3adc7350eb6112c34783fd0ece00a4421877b8cbe1dbe32e8f8e8ecf05cc39a875b0896044c02682210d1e0ff4421865f088e197431f8f428eb7199439a4757852e1b4a2fad09504fa17d47c24747805a04a23a1c0231dc9082e48b886710fa08a410591528e170d04181870a8e8300a405ec5f5041602f239ac65f0cb242520b9c7130cca05ca396c6591f3505ce0b983d18cb243221d1c65f212d05ce38986650e2605cc33087e3212d05ce2d884430d1e0f444a388390f0e05b40f7864904421aa415886650746198c49e87a1153a05ca395c05914520b743a147258cbe1c2e32e909882e70a2c0b94345868a1d1a0b9c81515be304c0b98b4c8e0f10e45234261821e098236fc0630032253236dd10d0ebd191e324864722ae297a1cac083035613fc1ca879c8dab0a7c227461d8356187441a46c5848a16b2337c4790c3a110a241c01d090518e63b78a9306ae0b9a30ec51114391856195880e87e3148c3874021804204a216bc2d707e118461508a6e8c13007c0348607929a0b6417744c5822213121e4c25b0d2a10e40f983c90d0917de413870b0cfa1fb22f6c2fb05c517ae0138128894320b451a894c837b1c0c19584a083770bec0dd81bd0a6639d2282c59d14c5120e00a8eca82ab08942f5848308ba14140aa45eb8dee14922f4c8bf0ebd0ace04a84330675097e01782b281df43c488587d10d1600c48aa8249061a0a4c12f80ef0dc1179e21488e8877b1bfc1de82ea8bc7188c1ba45d986be213a2e8c299091e146a0a9c53f02a5146e0c4851a8b7b044448d45bb8dc61a022d6c27b13a116ae24780068b4f091424782990a3e04222d1c65920150ab63e182ac8b4313cc396877a8acb0a4c42b842d03d110a62be845e86770cec2144545849a3f7208bc1170cbe0932246c42d1475117e2888290879f0a442888a8686a700a42ac4151829a1c940a8425582a209041e7415d8ce2244c0ae815b013209541a94369a3da0da216cc4870ac9098e17c890a848f004c00641018a8a1232066c10104ca0142020c26303e6010412384a5019a0b620fec2ff03f9054e1488479008a0cbc0a9825f08bd0f8619683e1039d160e1928aa28af71bbc02440598a6208bc54d816100b1152e2a58ffa8ae715b43ab456b840e0c0c486455b80521e9a19dc33b084d1546382853d0eb62f8a2a5c657201107f646281fd03910d3e46281c9076e0cdc1a6834f00ad06ce37e81b28a8743bc247894e8a67025424d84350fa914ae5188a1705dd13b6576804883c7078c06d433b8a5e0cea0c6c27b0319135e30887d889ab1ebc83d44cb8cb23bda25fc29d0b7d0b0616085be89430f6444891ea893f00ac2c1448584f62202240c06f04e511d616683b987720aba231c435012911861fb898313d5117e2e38a6c873f0e7c2f641a7872a069a1d1c079053a0e8a1d3c07b0b662dbc22f90ff074d) (q (ReplayFast.packedGroup 6 0xc34381877106d612440348029052e137c0ec813d135604d41a9436b80160dac32c8a410cbe42521b5c1170b6a0dcc1b5865909fe16da1b5c3a1061a0dcc3b884ff06d60ed632c865d21bd0dae03484930ab604440ec40b98016045c2da803b01720daa0bdc6630bf102e6296803b0016045c1d0830d0172296c43191090eae433205cc03b0016045c1d0830d01720dcc0bd8a5b10ce218c43288b1221224443ab8537076a02647e84537864e3f421dac68b0a6e198418682210a3e127c57e873d0e76121c21687c10eba1b5c370868711c2227a05cc1110a4202e20bdc771061a05ec27f84a482f700c424a829f229e05ec43388630a3e208488488f500ce1d5c51e8bd113561ae42cc8945076914b601d836b0076168c1fd852c8b47002c08b803b07420c344f7827b153e1f2a2b3c5ef0c0110ee24788028703469c533424b801a2304401422f89260e02104c48f0941002e005854483cb06ac41a84ff0606190a02cc1ab0d5620d2005c00b00b2007400a84368017079421d803b0496016410481e5001608ba1d1c65d0cbe4292005c16d03de2a2c122841104420adc158800b0cbe428a005c297092a002c0bb8b60868b45742e4422f887608ba0f2c20900b2092c01d810f0ace09141a285a315161c041d181e51371168e0328029053e124c2fa8b50868b1c0408783451516431c0f28fd2868b091408780290e0214b40f283451fa1159e08787010ace2a2c2d14567821e159a2fac8671042443406481790c89168e77c81e51d89159e380856702fb124c0be45679dea0794761422f8cbe3b9a104c24b0e020194014879a82ff19747e5405980b2092c380820902fe082400e824b00761c040b6822f1f8a0dbc54590a28413082421dc49102f90826125803b04110e7e288850084130194014870102da08bc32f839f1f8905fe10484df0afa22c435084f082fb0194014817c80b3016401d824b0e0208840f28439075a1994297853b0a6a0b3c1a7809506060ddc44b405982fe0074125803b02da07bc11080591f860a5c0e28a8b21220adc158909709262d821e6c53d0a0105fe01d824b0e0205b411083cd03ca10e40f983ad0a5e14ec29a82cf10a6126c04a807d0b461b9c081826500a626bc1a78289022a02ba0bec29702fe1e9c2df817d12990f360b6822f0cbe3f0c08785f4845f0b3c38083ff00220f3403e822f0876040c4e745058926189a02cc2cf0e02058431180590a010b3e38085048497159c39685670496005400e8ebb0ace092c00c801d0006000401d82cf0c250f8e8d786008583123c16081ca859f3c247c38591019a3d7429091390ede3e34345870307c60c0c4b487290fa21c7c167860b0ffd184e2b3824b003a184c1bc8f848c27159c125801d00763e1a2fcc76b0e3e27043a9420989220a5c104457794ce469c2e045678f02092a2abd1091065146e381819084130bc43af8209117243c44d444e38db6137a1cec7d10df61a2c27187bf0f310de621c866514290b0688688028497092c39682c104960e7401d878313e600c4248817f852e05fc8b180c902ee05e45c4417f90ee22e40bf916e85830e7401d824b13e600c4248816d052e28c43d3817d0581092e1ce851b0076044c1b5806d140e230446985571006123c32e865911da3e7c7ce851104950b3e33186fb04420de43e8828f059e1b84377857705d5155e1b5806d0062164422586591f4114de32f90a68a37155c1ce44a58cba434a1e8c495053e146a1cec39d0a6e1cb21cec03b0a6e0f444f985670f2212941ce85b78cba4362252c2970052090412284a51dfa195c77444a583e6129424380e317a2458c43b88b9222205fe0bf875e8b4707cc1d684a50c16040c25a45678e0600a42ac84de819b1c0c0b08623019a2a6a29bc5370a8b197c44445378e0601942b3452d8cbe42421b5c6591f2d0d1e1b582e88647197485a42dd8cb2428205ec65d214900ee01d894700761e1c05e40f780f61fa400d8fdc817b03dc01d80bd050e01ec7ee803b050e01ec05e824c832300a43ea40f7807616c438080bd05ba13c4288873101ee0c8c01d85b10e0202f416e84f10a221cc407b801b03222a2c79642dd81ee00ec38085b1017a13c428882dd1eda0c8e0c8834685bb00ec545803b0b621c0434780bd01ee13c4288805f10720b747bb81cb07de22c47ac83230c263ada16ec03b0b621c0405e80f709e21444018805f03220b747dc839f821e1e6a16ec5b10d1e20e40b681ef0e0213bc27888ab0a7224f43a487a10bca0e7c39541918062125444681ca81ef00ec05e8709204e2a2c01d85b10d1e02f441c8443052205b40f78f6f00521c0481e8537068222ac29c87df14520b743d0403b817a151401d89231fc502f62a280bd0b6e1ad42fc8191087902f607b8787017a15142d140f781ee251c2a2843c81ef248c2a280bd0cbe3ff47b18f1b0e0216c413d87af09e2144407b83fd0a5a40023d7cff90e13199438447918e06269a2a2c9230f5e1e442a247e38cb6418a3edc52106251f5e1fe81d28fab125444684de8fa7099452347af924619643c8865f1ffd1eb608c89a48f4f019c01482970fe91e6e40084de897f019c25f479189ba00ea3c6ca7b1f5d1e2643490268eb729dc7ba4453892a2a9c4ae84528e633db400d8f068be340cc00d8f3080bf017c0328f0689ef) (ReplayFast.packedGroup 6 0x10d4081834f0232014a02ac6650b5226bc16780c109da0bd40f783cd091a1c14220878f0a5e039c21a8103069e109c0298055022a1b9c8e580ae81831c14339845d101e47b42978535063a030412b809507e624ea258d02f002e3b6a235c46b0962286a31bc2f5022d18ce80a80191e6918c6050902c8c5b195c79546279492289230fd035002a3bca309c5ef00263c6a2ecca430bb102fe05f8f0900263aea300c78b0e6117fe2ff8eb7003a3aea2ffc015002e3db22fcc655218517d62fa8ef300363aca2fac013002e3d1a2f7cecb00363aa22f2cf430caa3cfa2efc7c92065176656490148b9f165412745b7832e0b4a2d7c5af1f1619547c745af8cae1d922acc867108904960fe812489bf0a7c01486450c6222e40e190f10b9e45820bec123025b087448f821e824b04942d7800b02fa04b409285af001605f42da81170b6e3ddc380833c825b04b47ac417d8b6e04942d784df0ab216bc2da812502fa045a2acc00b025a3ee226fc1250b5e16d408b8029021e156438084de8b6f13b42d7c3950645169609787cc8b471c140d5808315561e722cfc6910ca516762ce865f02fd16767dd85998cb63eba1aec77b0eb506fe31a862d0a5e06fa191c35d0b320c8c81645998cb6197c82e42d185a208ea151c049054603022b9c74f0f41159e32b8ff48acb0a7431b43e9857e0cda0eec1dd08de14bc24d43b187d240d2092c1fd02490cfe19f829d0a220ec428c404187f601040084125824a159409685670b3a15cc2b3859d0cca195c2cc8f6c8b3b04b43328f750b323eda2b3c5670cb2199432f8f8b0b3316d408b857b88ba26cc288830d0d2515ce32b8fae8acf04b41304565824a04b42b28567021e27a22b3c5b5022d1596092812d13d218f409285b5022e15942b386571efe14b483b4567a1161bac7c14565824a13b63328a8c887f013421f41338cc604ca23bc6f9134d0d361a684ec85ab0b2c16a425f8222097a119c23308ed157e08785fe82ab18ac0aa43c98c06157a0cbc6670791054e0cb815285a71c6c1694537899a187a190c6711225081637f8320801708140054199821e0662296c0670d85149600b89f089971bdc265878f02d314bc0b4441f901a41e21f5c78520690fa632e90c285bf196485c4125824a0b7c31e433f892614b44f288e685bf04940d9c6590cbe41d20aac5df07d6110a092c1b30ce626cc19f845d0a5e1c1409281550c720b7c20f83e90d8e2a5a1f4c41f0ce60fa435e819287d3201c36c42df8ce6109c16f867d03261afc11d42df8ce6278c16f41258ce6117429a844107fe049425a83e90ce6117429781b30e0a1492092c441036619cc4d9845d0a6a14bc1ff842703e610cc4818095024a0fa63488994824b1c1431c89b3064a0c744db812507d114b606a86411415149631c889687d313b411d83e90d05134e5308f748997167c450448d8dfa256204bc0971f6d0e76050905a849701b4089824a870b26bc265890f06e60c0c1ce43478e060d1a0b5c523070a05ac2b3447f8a4618048d788ec8537044414d42d78afa164408b837309650ace0ab893e82d3199429a82b28213091414c848f021103ae38e81f3087203aa005c65f0016243c18182d6827b123c14c813c81a70a643d840a9921e1c0c03b8a7d036a05a407c85a50b5e231c56d80a9012a034c2698a3a8777195477543458cba3d3a18cc8010bb1002e32f800b03ca0b5e32c8322838f01b4018848f039622c488690ef038e112205cc031130219fc54388b9085a144487880b8851f00c4247834504510996120848c8017002c21e40eb893a1994380833b0a7603ac2ce88a10bca099416b880684cb1e5c386879e817b196432f90b28163196431940a38dea1492005c28f0776005400c801d0e0600ec08b800b017a0b0418c80b105a6099403889af0e063bac0518ef10642073402480fb05130a9406e42659dd6028c77881cd153603d615286ef10d902c601d81170e060b042c88411135e137405883ef04ca446407c84cb0a9a14b4290898d129603d44c786ef0dda0a2405585dd08fd14b67e380a31f99132e4d787030a590b6e28f85211f9909964d7870305163cfc0518f4506420734024826501fa0a9437782da863326bc7a08eed07de3f242908319141902f64d78015003200747738f3b07de3f14290831901790eee00c801d0076045c00583bb099621bc1bc82d2899726bc00a8019003a1c0c79c8ee507de132c84a80a3213614b619081cd13be0a9402444cb803a00043859096877742444378f3a851f00ec08b800b0cbe0b741dd828f0062008c0168a410a590a3e3818591135e01ac089894d0cb2121c5209095089642dc19081cd0af60a3a1ddc7030a6e00c401183bb07de132c0808eeb01463bc229bc70300d6044c48b865910ce15cc859452d9dca3f0c1f7c70302c2188c54d826501fa01421ddc06b04860fbc1b5c65921650c6603880110c9603e435d84ff061a0edc4ef82930aca07a418c889f1149076620886a9092a0ac415b8974835307cc21c89cf0352291a05cca470776222a005c0b90016045c1b58015003200741b983a11e12076475d436b8076002c08b80b906d60e841868297000208443d8436b87420c3400e8297214209f44d141d994fa03344c385af145502e605c81d90ef6002c1a9ca23022d076600581170742))))) (q (q (q (ReplayFast.packedGroup 6 0x10408b41d58b1e181a0dfc58f0a31041e2b78635020d06c618684a682d301c42ee85e10ac10556014815500521dd20aac38d2055053e204838a826340ac22d8029829e00a2075c65b0cbe412a073c01d00363c82068c0170bdd020e24b87928053123401487050cca1e3c0b480e700521c14332878f02d2298c2be8131123207f408b886f010607cc068871d090e1354075865f0be23ef419e906481d73f348198f45214e00b408786de810707f40418705005219943c780e702d103a632f902081cf1c142838a630bc20bf2069c10f0efd020e382802910de06c433281310e3a0eb40f980e70a2203ac243849d02aa034c0df80831f663c447df8fb908da1f0c14c83cb1685020e0ea801b01d2196c041906281d3199438282ad067a196c08b80e920d5075679982ad1e5906fe8179035055a3eba069c3ad0e0a1994073802903e612740aa848701d6144438e886f0cbe04c433281bf04f619740698fc51f923f3c2ce829901d2235408b40d3805a0c5c06982ad010642ea069d0a901a642fa0dfcf131e8e0ab47a041b1805221bc098871d075a07cc21c851101d6121c06881b1037e075432f901883ab1994031846d088a22e40c488cf0cbe409480f87390f861d742dd86b2837f405432e839520f10346014886f01a106ee4ca832283633c8432f8f348343196c32f8f2e82cf3c8c0319028826300a40df866509461dcc3d48aa90c9a14d40ea411b8ffa135c0c0411580de01ac2a540e9899600a2073c78f0a6a14bc0148463067500a60fe8028816b196c32b90ce812b428432a90a480a71e8c83840298052134c2a2802980a6046c02980e7012a059c05a80e900520684098811500a504c67de81dd1fd500a6014804d02623f9c03281b082631c1408a833d1fd503a605a816700a6025401d80e7009a1c14833906d115603a47df85b3067a3fb205ac053023606ec0b3809501ce014c0d0804d026202d47dc814f8cca154205ac053009a0684073809502ce06ec098803b0e5e076c110870507f60a7c3e1878d0a7a2f8c0a782b1002215d45b484570786321421280b509b2272a098c03b0e5e076c01481311fce019408788010ab106ee04a80530076039c0d08705037616cc03d8be303463efc1af827e8377039c029809500760134833816703421c147f681bb1f7e14f40a787ad08f106ee03281ba82cf014c07381a102ce045401b85f083431c140f781ed0c1e16cc5f181f082cf014c026809500761cbc0ed80e702ce06840988257006e0f34169425788ee16720d0c04d056904c618b82210e0a0a7c3e1914f06fe218c2888597052211e42be877d06be0ba408c82b114a204c45b44167806e04ea04ac0e70c7a014c22e852f0a6a0b3c19180950786228209dd03500363cca082c1052029039e32f80530e12045409d80e7009a0884158811b03de076c33285510e0a111c1308167200a0cf485e416780520c5c3aa886710ca24440338801021e401c80080d50f8604d45b440e7803a0884073413b8cbe04ea08dc1150cca154402687050b660e9c03d816708860a442978535034215c4378811b029618e43b682e706da0cda09dc05304ae045433285510e1204ec14b82608277014c02681db0e0a16cc1d3816705220ac4223907720fa41ec29785350f8609ac83a828b04fa306208ac7090cca14ec07484790b3610fc09d86a302290b3e24c843308dd0a5e013804d052e111c83e8fef00ca030214bc57b0951095e00e8015003200dc31980d11d5907768b083631341076e3fe89550fb106ee08783170ab506c614b80c083270134058417f853a03020b3c3a70b66076c0c984ef0a6a11342b8846e828b197c16f412586c61b9208ac4330785041600d80371e41039e01b87810c65030608783630b7d014e02980af00a602c2057d02900fb195c82340558cee3cec00c902880a707f402a8705024a1104169885300a619ac3c7852f0a6a14cc48c807c80a7049402a82d3091a1c1400280030002110405780e7155604141d6843903e606a40df85110a6a121c25a84cf09a20e542ce86390d12014c1ef815701820db422182eb0afa0c3422491b50281041609280550b6d039e02a8853088201f2057c05510a611042da807c80ab07f4062812500aa02bc00e801710d502be0928055015e039c2ff866b0aa229042ec86270c3e0a5c2e7863681cf0154335855103621c14220845d101e07742978535064a0c7429b81bb0e320122057c1fd015e015409285ff0bb21c14220848d05ea045c073853d17c611e42be83c914da137c00584b081cf176406280e7003a00540bf8ef10a0a3bb2073ca25096214142ef40c583ca0e52057c0550e0a049400280010ce61174407899b04a2185417a8511061a04142ff81170c4e28040e28143105e465c057820b1da102be0018001002a00e42588493018901560fe82f500aa0e540f783cd0e0a045c057866b0f1e14bc29a853314c6141c2f0857d023e055c073859c82073f3400e8fbc81cf04941ae87050cd61e3c288800300020714542882f117605140f940af8cca02ba060c70502ce046417384db039102be382844100aa0fec2cf405585ea07bc1e6848d135e0b3c06080af0a5e14d404a8435069e0bfc17a81ef079a12344d782cf018202bc29a852f012a10d41a7810300a6046402a8442815f123423c8503141e) (ReplayFast.packedGroup 6 0xa7e1999019209a147c14f83351ee10a7e0c8829f0e06413a19ac1df07de129c827830d084a2ce41e542e7809e0ff4173832f01320044076815e85cf013c19a82e702260ccc4918feb1fb6147c01d8fed01da0a7c7b042e7809e00dc1fe833305ce006c07685f101ce0044783851f069d0b9e0278923006e0c1c19983fd05ce241422b42e7851e196c173435585f2229a1a1c06700c23c1a19ac333202a00c401d80ed07a10cce1958858864300ac24a882c860f01ac1ef42c1892a0a7418a8431154d0a3e00688b30a3e172c20288c8809f013c15a414f829e0d0a0f3c15b06060c8a0e5c32b0d761f8a027c04f091e01bc0f383c3051e0b0408b81cb04a2092c76b8fb5021e1492160c06f0786123c1608ed71d7a127c12888d0858301bc2478525085e172433f88ad08ce11b488488bb0ebe15f416082fd846e3ca2160c57d0222196c2c783211f7d0a3e1e1806f091e40ac7d7852111a2170489c8a8705a622b42be859108ce44247ee8237815a28b448341e7809e08dc17e811703ce072e08b81cb1dae3b3c26886ff0581072e220811700de123c29285c9022622b4458901b1176072c147875f0e061c5a0f3c2510666123c012824b03cd0bf611b804f05fa0c1c19a853684ab123c12a433585fa0c1c226806f091e10bc2e4867f115a11b48cb910911760cd479484991ee50cd624785c9115a22ec3af857d00de1134217867f08da196c2c78321204a41ac23b8f7c8643243c53e8e9e860f11044a98a03060e3b5c2198ee0860f123c2e488ad117623d43af830720b23dcc5059056860f196c2c784b920d50bf624780d9152a0b5c456886321de17242888ecf060e21ca16bd10911761d7c2be84b306be0dcc24082992036163c812425580de0b242018854846f013c247902b1da2009411b811708760b9412588b92066442c8788419007a08a40ae9014847b405429785050a3508de02782371eda0a7447c902c846f3b4401280d9023f4054815811f08f6026481a835f0383163c3ee411fa05601bc247852f0a0a0b5c89c404f823e013c11b81c1208a3b5408a8fb3002e08f20e0c3c304aa3b5c0e08fb51fc610bc035810f0f76149c82b8953203600ec092905884ab03b412a8017144a17fc2468ec884ab085c12a8113010e1734246842f1d6d09567648fa7047b10bc2e64237a05240ac0768356809f047c0279029208a3b5408b8115004a005c21781130f761fcc288851f1026413432d8255209640643798318809f03b42268217046e08f476b8f7303823f8c2178495053a013c30d82fd115a05dc415423d846e113411e8eb7066614d4767423d847a044c7b083351fb611dc405423d885e005c10b832105921eec24a851f1ed63dec37f8318846f11347b683d1007640540ae8a050a0a13c20f3c32b0d7629d2023c5110656235c51781e702ae011c1208909046e08f41aa8649097a012219ac32b0d76202a199c65b09723b72173d02305ce41a2190c15d0642147c32d84b920d10c8621780250cb61eec03584b91fd1095619a82550641047e4919029208a3b540128017085e11847b8807706663ecc08885210842162c2e684f3115e01848bd8f27036a047c0ab813f038614fa230c495009e22b488487690a7a03aa199c92320523b542178025208a0ccc20d865b2096036418186bb03f2243c186853a8667077c288851f08c621cc8269019061a0ccc14c8951090e118229fc41b0f7622bc03091571e4e139c2be889888c7144428f881f2099021e5128ebd1eb210bc04343579da23db47d7849500ce118a136c6630dfe23bc0f488ad061a44244c283bd05d612f41ab835f06da09b402481b504ea25ca283c3030b390f4681a8f6d092a0a74283815d013240541af86630ed20f4443b453d86be13fa29dc8af116624448b483cb2036409421290228a6f3b3c75b853588ee21aa297d015206a0a64283c50511f640ca282d02b0a3e40ca281c7f321e216fc4f290e689fb16440d744f186be2a9a276c48f0ebe22e487887dd13ca0f2a26fc9a509fa154c64144db8cce26da26bc1c30a22235a26ac35f138a061a268c48f05ca164481182c10fba1c0c19e44cba21222ec0ee4497865e026423d835f092e1f74229858f1ef904f62938317027912d61b185e88953199c0de449f9d7a3b3c41e8521027a2864770449d83223df224bcf6b092e409224cc07303b9125e2c780ba88c7118c468448d892a0a742bb4463804a125414e80390b82469c063445d892a0a7447d445b805600bc7ac4457805600c47b5444d8056009475b4447852a045a21fc013105110d60308f2688673b542d58ede884f3c9c2d58f30884b147c06a43df80c23c5a1e6c7c111b10f2e14c90e6879304442c6429f8062125414f88fa810f12540338086878700940178ebc874f125453443958e0a056447e84950da90dfe018861886df125424f434f80ea00ec3f48f330e8a08644c9433da0da0d8c7f5433ba0d222ac7dd430b86161ddc2cc430b9fd21ddc7dd42fd892a019416442f5861a1aea174ca6513d50b9e37c831885b31c147ee8faf06de3db2156cf7d0f863dea022c7050a7e011427842978b1e14aa13fc069003e14aa0f8c29d003e18fa0f6c58f0f862f1416c85e883bb01bc3228493053a220c3b4417d861605f2083c029075a10e40f981a90c16259c31d81068083)) (q (ReplayFast.packedGroup 6 0x1bc099812b0183123c7df8f111f7a11b44c088b903120302099c06f091e20b42148a30824b006c30e81a081ef01bc1ff80f701a616d408b83c30412043c062859c81ef0f0c03780f7024a04cc00b861d10d504ce1e180f7024a1c14037848f026618742ce810f022e196c8108edd027a0a64217867f12a211b409b826d1e5d04f6810813d20d104ce037852506323b3a092d035202a0a6427680a90afa40cc33182910ba2144443b85430ef2120207bc3c307fe26c406980f704aa0494095c10f088d04962478ebd1f7e3ef42e487c3115a22bc45d89110cce1d7c4d9857d061a2b4c14840f7936203c62479035206603ae05b844681d3195c2368f2a81a744641694085809e1c14042803b01a616d408b81c709b6196c06280e881a711040a98705091e136c14a8117038e409405b9022818308c422740858076013c3828295010902de3e185950969021608b81c7010902a6247829909da10a447d403b815200ec03e4087805e149c47d403b807602a402780870002000c00d80ed016e251c34e828701ee18047888511038a125414e91a9083902de382841101da02dc00083ff01820a740f480d301d603c428882910afa093c2b583e681e32a9c1b1814681d7188409d40d38e0a3efc7d380d306c61eac288887d052220d4424857d06150306208856b06b9021e054804f01e21c14043868f0b621a74288817f0ba9021e078804f015200ec22d80870296085c38280eb0182125414e81250da2051c2888527052211e47f583e105623f6c09989a506321e9423e81190256293a0a3c29d092a064447d8fdb12a63faa092c29d092a03ac382845b1f4e034c1b187ab0a2212fc18a887d08f205e442485090615030610b845b1eb23d8409280c104623daa069c45b1f7e3d6424a829d032223ec7d689531f79021e01d80f108b602a402787050296085c0a380d30d1e16c434e8511010e081c0bfcaa706be15cc0e74087842e3af47d38f59010e10bc24a829d154e05dc30d40d388b6052c10b80eb02fe08cc28882910afa034c24a829d0da23b243f4842f087e04d430d4233842e1c141038495053a2a9c0c886d111f60cf44d88fda840f3adc7b0842f0749051e0a58287028e03aa069c2171d6e3d8421780d306c6043c06082c9125a1ac20bfcebd1f4e3d6424a87ab12b617220a3c21708b629ec126817f0ba903ae7f68f7d0f663efa02dc4430e2a0a42022c509064500ee054804f07fe016c000801700763b5402a8a9f2232045c7b882c106c60334827403b8036005c02783ff120a01140f481ef01d6004401b803b0fd2180479883a71e6503ae16985ff1d923b7c4a383a71dc1016e0a3805b0152013c10380ea828f016c09380a9009e00dc078834303d201140f7803b03b608cc26d82b108ae051c14c850304d6081c159403b808a00ec19584a6846707bc3828f7d04660e7c17342338656235c0e7851109e107a61ff85c481e303c4027405b8152016c02780c501d5076626d804e80b7049c054804f008a03c422681d9056200ec0ed823300b6085c12b81e9028e09ac7bd8477056509ae14c81ef0f860e545b48f6102f2145a0a3cfdb1ed60e9c811405b808a00ec382841100b616cc14885110a7214c4173826b028e121c25b84cd099e10743408685115e22cc3ae8241122245a439c8229204500ee382803b0d1e16c434e88391ed6144449e8a89154d08ce02780f103b2052c183812704ae1f14119829904e621dc87883cb061a1aec159839506b90ace32d833a84af40947be84770f09052e2d98291029614441af8aa70ba9076638289b706560f6402d81ef029a046447581d884670d7c1b184ff101507a654a8705063200347678fdb204622cc497842f06c61f0c20d84290ef90766382832b07b2073c25e82f704660dd2078c3ff120902a6027902901523ebc38280ed1eda0a74078901505b206442d9845e81e303b47b6849512a6248c8198fdd07022a9205bc03705a502a6027804520660ffc26d9015007640d41ca89051ed9021626d9014809f0ad45398085009e076407881d905ae095c198806700c20cd403080670222148432d901920963c9c08a8f71053202dc826876b01522a6413683bd085a0c341598b3a816f0a642908317016e10140f4433587fa175488c862c86631f9412b42e7893a409212bc2d71f663eb407682571eb10b5e53d87e500c2019c32d82d720963dc408a86f910b21a5418e832505422aac02442d7806e18b20eccfaf005e14840ec902900de20f489c90ef206a16444598fdd22d20e8418683cb202a254c11ec631206507667d780ed12463db42468fdc823f070c44e40f180de02e632b87e51f6d021653980f1009e01bc1998085022e044c21d859109a222f41978099108e1352042c04f01e20ccc037848f0882104408f823d056e125c1588085053202e44ba846d153e109c7988f331e0e147c28d408588823dac811829d03b2021454f846d1e4108f60b0848f03a6077c03b82d7095e194447984a7115a1444311831f082e012421687d2823f123c80a8031023e3db424b823c80a3058442c825b0d2a0cc44908050853f18c481a40f1809e0b9c8148333203200c414c829f02b60cbc04c86ff06be0e3c2298f71066a045c0788055019a05842f14335865e077c253429f86664064018829f022e196c82586f90a25) (q (ReplayFast.packedGroup 6 0x1b3c425811306c6029414988a3030e02dc7988fbd00c604e431240b7822602dc7dc80d91e5901b601780470bee03b403640a5814a139440286cf02cd0456827906d1e6611b432d8a1120d6148c25c8fbe808f009401780ed12a6049438887ed0656197c02340b980e2277c16a804905f62672023c54d022e05d446e817b0172410451080468173045405c417ba09e410c7df840705350496012865f007621a2078cfb10cb60cac35d903e804b00bc4a9802510de19cc2fb80ed022e03c44808125031e1b3c402811306c605ec0f681791e81064636788050f9e228a0c7d0a721463cec1b181b6824b01ac33990a91e8e1b3c13d880504e214f41d840f1805e00940768175022e01ac4a986730bee046c0789033206a02dc81740f1804a03b42fb802f00db03c4824402592a600bc076817500da045c01282a90e221fb4404832b0a9a2404092818f21363f0c2918047931a4464023418f8656254c16d898d22320cac035818f032206543b34191864a0cac18184ff06ea0e4c12d8e74831f015412f8fc4824b427485490c51f9e0b9414d84870032187c8978f46808f0d8c2c98ce3031e2054622402582ea254c4808047004a425c84d81250e4a12e47e1402592a6064408a91190049064632586510c2a15340e48521131900964a980250d760cac0e4825f003206fa023d09d215242fc42690c4804b254c100819503223d4401280471d6106460ca8191068908061b18a130b26044c40884a480db00bc076895311ba40d408b811303de1c4419590292066409c7d7806d0a3e0d8c34c81f58d4e233415d902c83df00ec81341b782f22dac499419586c600640bc819510f905ce030916d02f1059e82687c3209100be50f802e81b3148c031403f85a640a47d78ed1206640d40b3817e805f00fc32f802f01b206dc0ec403f805e05cc815402f81b200fc32f802e80c711b403180e081b301dc008864b0ca2250c4078aab0b0500be3eb803f03d203644a982d3005e3ce4772909b213a3f0c848806102ff163c010402f83d20b4c06c802f02fd06fe79d8177907a3d02017c65d037e00bc0bb859c837f19740bb81be805f00bc290811104be07d446885cd1192163c2c085870976157471c83ae83933f147e485ab1f9905fe8548fcf1caa39440bf806f0222148412f88d10b9a23242bf85850912157432e83ae807f07a406c895300ee03b40e4803f00221c443f68651064a2aca0f4c077153e06d43258651118e203c555831d00920a841688972839303b44a980d9007e06de38883250fda19b406c8953069a0bec0db81c883cb163c12f403f8076410c8138fb11e4a40dc09b858f02221cfc236803e83b70bd406a41d9807640e20e4c2a904b239d20e3c1230bb60f520dfc06f214906ae302808c816f16541b187c3016e1f8424386af052611bc698867d13ad0656036910d22b2245c20a89288323123c05b4047891e08c446a40258b22044c012801504961fcc14d82ef091e104c40980471fad05ce0b9817782b2054e0bb815307f105fe012802f1d8d05ee7a290c504f60bca0bcc06111bd05de3338995032a054e192831d02a50566333861082a70804131414b822200bc29088e2828f070c2be830e827b1d3476f413780de10d2099c593024904ae14e81be824b0d8c46140f7842e3efc7ac8fa70fde3ef2078c95301da413c826811711ba0d8c3e184e511860a4c4518fb281d7199429540e78c0a16e2066c58f04fd030617483f68153214481a409787ba0fb418f835480bf13fc2ce405d80be017478b4087a1ce05ec1e68862810b056427188b30bcd013e45985c880770ad40278411007611042478085056e025c04387010b6a045c0f781c701820a7405482b113ce3eb2054c04f0076021404b808701820a7424784410b6a045c38081c7015207bc22d806f0cde104415b8a7b0dd617ec0e2825106be186c5b081cf039210b41df811900ad03060f2835c81533ebc80a8f6d053a17ec533835f232e073c456832d154a40ca043c085012e116c01d806f009e19bc04380a90182405432d85092041030638284ed08520642054c45b00de19bc284835c810f116c03780a912a6021c03780c1067e18743db40c1853a123c7df906d154a149c45682c3232e442445d846d14ce3ccc24c8116810f0a742478faf206a021c4d890328153116c3378f5901521b2c1968671077a1c841ae40a98cde104422082b7091e076c1568f7b0a4e344427481ab06b9025e208803b0882021415b848f009e025c38085b5022e07bc0e384a90562115c7b59015053a2d8405481330bb2033407340a982f205dc05d4097882200ec2208085056e01bc247804f03b20ac422b870502a619bc0ed80a9012e0a7419f8c8509be408a054c705204a0b9c21484ec812f115c7bd80a91ed5021601d806f091e013c1ff808501ee44640608701012e0dfc2da8117038e405407380f10941025e07b80c107fe44644d880eb012e006c0f281a0812f16d408b8097021e07942ce40eb80de11047d78f23206600bc2938a8708e218a204bc06f041200bc788846d1302230440286950526025a060c3ff223201bc060837f01d603c4092813281e304ac1bf806f1f5a3c44276846d0afa0f3a075c705018240540e3844681830ffc88c848f136203c4060802f026e04ec07585f0818301bc06041379362) (ReplayFast.packedGroup 6 0x74413c807b06ca08d43bc9139214d01ee26482c701ae225203ac05b00da000c08b80750a22149c148857d217a07140158495053a159452590d080eb01b402d811700ea01ec05240b989220d8c20640a5a14642fc2ca867880f701b408b8075217a01b402d811700ea000c851849111d2115405c4075892a0a741c080d880b7197c093806d000600a403a807b0b660a4402d85110b8e068c1af8aa706d501d60368003014a149c80290bd053a1444148857d0d3a149c3d9824f0032032c03a8f56814b02941b58495053a036445691972212299c369900f046a4042052c1270149036601589c281970ffc00840b980520adc293812707fe16d48f6846b022e24f40e2855f174a2e6c1868733118a073c5d083770e42199c3ca8442814b00a42d888eb128e1a3c34e805b0a9e15a4315862f069101b632f80030cb200a484a406b8e0a05ea001c65f00050156291811112ae1b743fd4003887a01ac052800300aa254c7c840559f0e147c0368f8d0cda015400286010bfe08640b38f93022e1c3c466821113d901560368f8d00aa3e4c2c780b91eba0cac3f5817106aa0d7205cc06f04bd01b62d58f9300ab02847c5400392a60294015806b01b2006400a80b901960154248800300da05bc7a281671de105be4ff81f080db00144808117137e27dc77882131f99000e24880030a4213f455681170c3e059c0924055800601b485380552152059c08b814103b9059e3368073036a2a7c328880f1556231c10b414186c6061a065c0b901b20054002800300d6029420882b70282124406589ff0d4a3bc402882da8283428c853823b2151032e0cd861e8173036400a8005014a00ac03580b90cda1a2c0de82db019612440a08a91137e22bc2be85911222026c08b41418cda08647784103892219b400281af0fb615f40e1819f03460e6403982a305a5032e336821900d902e606c806b014a092c05c80cb065606f45028a030c96045c008817302be01b2065c103032a3f1205cc0a50496104403582b701b20064002802b024e15340b3811707420dcc48791ed061a0c740b78491035e23a43ed857d115e070c0cf917b03460e640a080730092055c1698f4504a6032c05c416fa146015424a898b153d059e093848d02cd0366052806b032603640b782091f9a0cac3f581710cba0d54860420984120cac3f5817106aa0ec44ff83a284133f3c4ff8fc482df0444290831b05b90366052806b0326019c06c81c902de082485189ff217d0826195849506de22b425c83d311ea0a4c22783b081b3148408880d8839307247e74193832619b40de82db04123f147e680a11f8d082608882090636429a104c02b00ce255c8858a9105b9064e033824b01b2044411e890f1406141a06cc31b0642428a035c43d1112254c052802b04660064104851f01b219b4346824d124600dc0928f1b00d60e5a06cc2330032082405280d9002a147c12a803700a2248c0c942559dda08d47794233837608ca103c32b0fd614a410341bb8d1a19b41fe81ba849b19b41fe8a808467029412a8923046505be25c816e846708cc0899007200a08ec800423380ce00ac3fb91090466431485e87ab200908ce033802b0a3e08cc12682ee84ab248c1258067047a0c841b5423d82260444800823d1f51093685f85932001092e28f82db217a08f614e8495005628141af831509ae2a9a11dc51f0469081e5388207009108d6015845c8467019c19040a5814a1cd2109c51102c228ba0c3c52305890296052801507f619cc109804d030e065c2ff82d31dd23bc40368a9f1d961644367884b126e187c1b187510eee0a4c451862684331c0c8f689af101e085e18e82a284270fec0528015032e17fc1698ee91dda0a7401b8a9f00da045c249859104220bc2104c0371e89064e00c81251e263c6c0998f4082ff04441f840a59112029439a415980ca164c3a540bd80d205fa052c43d017a02940a2819303aa0562103c3670bd9075603480270222075205ec0bd0e6907c61d884b91f9d07767e284b9074502f60528187017a10f20c3c6ff080102f605e815984c2035625c8322817b044405e8207217902f626289150222009c0338523028a02f4191829d0b7e035437c8836814b03640ac828114820294848415981b2199c0de81592122425c8498fc300d2124c01381110496255c558800d022e458c43e88c1053a077431f80731e710566333819700ce0e340de8243004e04440ac87f70cb242cc77586eb03e2045c79f8073030d081e29690b68403148c34941eda2e2147c243839683b3019c14741bf847a40a20dbc0a11f6d066e1098211041e096c42c8bbf0d2a08d45e54195952222b410885570179063e2488940830f465c265417b87fa19b40674173892227da0b3d0a3215a13f47e440cda0ce3ddc0668eda82b3019c77390a321420dc414e827d1465055600e80191e2504e600c8172824b007400c8f46822b077c0cd40b78cda2a32012c025016e0c8a06cc6670e2502e6323823a816f05641b440a5a12a028484d406d803a0054773406b890e45c2023c487000d00be41d821905e500960128155004a10f4017802501da045c82c81d9208a2374154866d0e221fb412c836306560c9405c8f2907124142012c0250cbe011c2fb80ed005e237408b81750ce621bc012806b12a6046c08a806d0ce6)))) (q (q (ReplayFast.packedGroup 6 0x1eec349842f061a216476b401f80ce000c00e800d20ae149c00f904511d219e416188ad0afa119c236910905f9007e001800d007619b41fe868d14f1007600e800d000626c437f840120710076001801f136200ec208801c803f000c01d832d0dfe0bac1b684bd02e20814024400d92a6003200ec32d0dfe12f4175828102ba19c44b783750ea623c4153856d0472152430583aa801b000c269800309ba003400e80212066019c00f87e51f790086336904107f601348268021022e00e47de8a810b221b3c425833d0eed00e633687eb065625241aa86ac80434104026904d07f640cc00f8fbd00420754836868b0e0613da010c3fb153e17c200fc66d0fd60cac4a483550f6d007626e800d000601b400e802b003e045c010818f2051008626e806d001a000c00e80210cda007c08b851f007206f40b98fb28073007c08b80650056104426e88dd00a2112c195885904a1007e015866d003e1a2c1b9870323da06f41d0890f13920c3401c80671f5e40a408180548073008400f866d037a06dc7d9401f803e008481a89ff20510086088802b080e076200fc41100b5007626e806d001a000c035801d003e049c010902707f600440398861007d008600f802104a200e481b8ed3017a410a01cc251004e019c3f8807d03aa29c40a9906a8043007c2918111004240dc821806302ce3c92010c12709ba218200fc07b003e081c7d88ebd1f663efc1fd858f153e3c44236889b116e205c15c8fb6803f137401c401d89ba01ac036800d0cda000c08b8021003e0074128833308163eca00fd0351f5e40a40c89026803b000c26e806d00d6003408b811300422374040801f003a3ec200fc66d022e019408980030fd60cac11f8949052605441aa816300920bec171835f222216fc43e801f22b23b742f98ed48103000c26e80210073216419588611f610086001806d022e044c032806b02ea2374006866d024e009c29181c50bd643ac46588cd22c647dc3b18143027e1ddc0c1830d06220df401081eb0d9a0a4c53380c3090e020401c87c7098218ac5d386bb070501ae006866d000601ac10c866d037a02945208fb0814b0294128802707420c341b9868b0e06019c02a40a59482409a035c00d0cda01b40018219022e044c33681bd00d63ecc7d88ebd144a1644304406b822e1a2c3368ae10a460194035902680f7081c7d7406d83760032035c251156a1a4c17a903e80b7081c028cfb11f7e27fc7d940219fbe0504821401d9f66182475e400d801a000c269400d800600ec00680212072410481e902700b63f7c4919037056e124c00e80511f6100768209039024e1cfc00e854d0036262c541405b8006016c81b84930cb627dc81f84b91441016e032800307fa00dc0088f2500360a743f39043003a3ec4195815f14090076013801c8043065c006c0030076003481c9041204e3b4c1288a8f000600ec81e80f1003b019c08887f1097e14f481f400d80060fec00e8021001a414c8158ed7208a2a7c00f806909263ca41fa80e51172458c14e80c6801b0084001800d20ca40bc82484b1073a419c0ea81cb1f710036010801d07f6000c54f800d2066413476f8f3109260a7400f83f501ca22e48b18bd0801b000c00e802107f62a7c02d80d50019017635d8322801b019c169803f001a3ecc0958fbe801b009c08885230fe2255c00688c9119e2304204822f209e076c825405b86e613fc1914021924600763398003003a045c01090532056415c82282510dd63ed445181bd0526237428c90588043000c00e81170ce6044c010832b114606f435d829300b6412425880cc80b7019402e806c8043000c00e811700ca016c76d8fb920ca412425885910041016e08b867300da01ac186880f0e06237402d82510c4e04cc054405b80ca17ac02d406da09a177c09e406b80d6094431390290a462962035c20100b73ecc3a68ebc803b19cc001801d065600dc45181bd124e1aec0338293123a0544167811b0216130c1e282e311ae0464288805b20a63f8c82b8f291dae416407287c306c6274a02dc2d30d5a01ac7f38edb00b6419a035c05d1fba3b2478b8fed1fd203943e184f913b501763f383ea80b7007c0ac401d800600747f38fb920ca414c81784b100ca148c55a869305ea418a00ec003006e0174169829d003a3f8c7da8f291dae043c0e2802701ca17f43f9401d800600dc169805d0ce6007438980f6803b0a7401b8027098a04444ab88d311fa16fc360835f09fe1c4c19e85eb0b7a15e4090827700b600747ee405b898a234c2de81110d820dec14e86d1043606641b08589091640d4706831109e9007655a8fe880071514001805b003a0cb40e7806b06da05c41aa832280d7000c00e832d039e016c28e866d0e0a1b243a9876b06450076001801d0b6a168c191401d8006016c00e866d136e098200ec00300b601b40358117016e02942888527052215f403d801d0171029633680a48173431405c90a6814b071408789b3061a0c4c24880b080f7155432c836321c501d6192831d15560a8a02dc00300b6136c130405b800626c432f805b00da000c03a85110a4e0a442be90bd0a4e00ac24a829d214e15941788135042203ca03ac05b000601d40b6806d00f6428c02c83b480f7019c0158495053a03640fd8aa7115a465c88488f50192031c41986d30d72) (ReplayFast.packedGroup 6 0x4c191407b891e0a64037807b10ee22e451b869b088901fe03980f9095a078a03dd0f1221600c420c8265049101b685f831900621d0a034c40f0ac61382031caa10091016e85c82972141009e7c982971f0d004e0fe8012802f01bc0308f3a8027004c1fe8905006a0bfc02d85ae802700d40098017078e02d432d802700ea0bfc3dc821f0506087403f805b04d2163c32b8f9f00e2004404f81c7132207dc4b2401d80620072013c309050a087a00bc081012a009c00982ff00b60bfc10f82751332163c03a85af00e221bc00b8069216a400c1b18063002101a632a807b216e3ffc28f8a4d05e5018e10f8275050a005c15e87b902ea1a7c4c8402780ea42e403a85f8802f2f3c4d681b500e20c14443820303c239d40b2850f0bb60672009c013078e004c17f821d0482266403a808500d2005c036865b1ea6011478a401780d20214037801305fe087c13a80750442018c036865b1d5e008c00b805b013a3c340138f1e80db196c7aa4069810a01bc00982ff043e09d410e824100ea088400d846d015e02dc2c780690cb60af445c88b711820d7c1b190f1102e2014171808f012228fc18684fb057e2b5407181a516020f042758fab1ebe0c3c2ed806c816f006c03782ff043e09d410e8241133201d432d805b21ca3f64088847f0b1a05aa057c085002611b417f821f04ea0874120822100c602bc2c780690cb60af445c835f21e20b8c32b830d0456008c78040af88da006c17f80750cb63c0c011805b07163e940139012810b004c042801305fe087412089990036018405b865b21aa3f5401680ae816f004c1108063016e018400d82ff043e09d403a805b0cb63bec7cc8023004e02742a540b780ea1d82009c08100261792022c3e302fd004e04a80b70026011403782ff043a087c13a899900b60b8403a82410172163c05d8697017a195430681111f9502f605f8a1f213604a47e140bb9f223d741eb812881733f3c1e480b8808b025405b801300de0884031807505fe087c13a805b008a430c84c8f8f1dde287c011809d2005011603a82ff043e09d405d80bd0caa009c05f80231dca011476540bf9ffe0276089809c817b01d484e8ef3143e008c4809007022603aa05dc2ff00b619547c540458cca2912009c2ff043e09d410e82410002004c4e882ff043e09d403a822100c63b942fa8eed0cd6016c52280bf143e011205bc09500de01d44cc82ff0062016c05b80bb218643047c7858f000e112c12f848720063f2c1fb80a905260d7c37440bb80ea025405b82ff00b6087c13a821d048227740378999017602e42c7865504be3f1a05dc075012a02dc17f805b043e09d4018806f133202ec2c78655017a112c7c580271ffd02f632a8999216d02ee8628f930a3e02ec0899007004f009c05440bb8f6a0bbc1af80a9120102de1108013016e018c77740b785c202da05ccfcf218a11fc0b540b780260eea031c2ff043a266403140af88a2255a054c4b300ee077c08a81b90b72180c28081aa814b16441c440a388e60834476406780ce018478440a18046091a04dc299091e0bc2042c65b1e99020653f90aa80f7196c32a909480eb1c0c4cd406b80d64694114406d861e039c06f406b8b1e3742034c58f21d1009e17f836d004d01960e9811680c7097417f821f025a108c146811d05c60f6c0b083e880b7087c10e82750482220202cc665020d0156038856080a3049409d404581a2184a013c305073500960128002803f1a3488d401d8816053a006c4d3003a0034539401d804e007c0018021202e0c8c00e90190d1e028a00ed01707f6407400e81d70a2a407a013c0210006409400f90170646011480c80510042000c00f9017009a407c14e806709fe04141af85bf004e01547d640518042000c00f9017064601140289018808b40942c784ff06be02ec80f901d07123c8447f804480ab013480f81011246408c3f38fda80a3044c4918fda809f10240d640458cd613fc35d8303076e0dd41f2839302460474285850d0936011419b8149030101160808e750a8214ca01fc58f071100e61b98346803f00340018323003e11dc80d401f864600ec001802100721a2c00f803f2046147c5488679115e15f42c8891101363f6a01fc4ff0d760dcc197811709fa3eb201cc0210646000c812801f092201a44ff858f2046112445e892b09fe0c0c1af86750e4d007e01083230076000c00f9018805719844ca401f8cc20ff400f402188ee0c8a00fc68d1329007681180a1203900360148003001a00ec80b9027007600a423b84c6801b000c01487890e0a0ffc330800d019e02ba006c63d09221c1404240038006134c001800d14e600740018029204e00a406284c6803b00740068003003e40ac819803b0cda26dc7d785270e0a05ec81486790afa0114277401f800600ec006801f00423ed43f5832b02e20d5453a4021807619b44db8a7a803f000c00e801f00561c14010402b807200ec3368491022e043c0e2802b04a226cc18689fb043241b419e840c805712442e987f9046200aa01cc705007619b401c8075136500e638280210922019c01588050b4a149c33c82c30afa119c2368059046e0682015c8b3009e239476f4021807605ec03e401f8006007400690570a4e00ec3368067003e3f8c010825108ca00dc10c904511ba19e2010c10f0056)) (q (ReplayFast.packedGroup 6 0x1409780070896121c00f807703be27ac1fb82930cba00e413d81b10f6100e67a184a711e6025c1f9401f8026045a002c06f000a00647a2851f09ce0154466835f221208441384015802200cc21e800b003e00e400a90c5217e169c779401580de00c4110858f0086091400a8045217a0ed4003844b090e40044f583f709fe03ec1dc4045806201aa021cef10b563bb201cc06f001600c4009822105a600e428f803d217e0424779403d8b1e001c2d5844b090e40044f583f708ea02a201ccef11e8a1b1485e401f802210f4005803300720b7c009800b0062007c01e8651223100f62c7806f025e001c2258487022e27ac1fb80fb05560c8c04b82f900c500e600582df0072147c09740398b1e004c0058031003e01bc11082ef022604bc00384870cc2045c0ef89eb07ee030408682cd09b21a04342826710ba0d440a6401f80de001400a861f01a63bc42c7864b0c9e147c00381ed09ce121c24188cd07ee4424149821104dd0046037843d001600cc009854d0022072400f8045009201ec85e831700bd007e0058013007200f2008c2db00de002c02180112232007c4c6858f218a3f3c18b805f0089007e0ba816900fe16e2008c2db00de002c0188013003e01147898fcf04f602747d4807700220a2c4b84045806223444ab825f090e47dc87889010b1e01dc05990c4803f002c00980510032055400f8f44808701bc0058043048600f612f803d0b1e0c5c86240438016004c00a81ff0c3e3bc41078044806702c421e80430066015c04c835f0016004c02e87dd0b1e07e41d8405d83f20ed202bc07100de1bfc018805d05d60c3402b80f900f63f2402f808880af1bfc00980571f92167414c848f010d0176005807100de0d7c02e81110a42015c07c807b217e163c07086a50752029c2338487085a06d4055912f072228ea02bc00b002600e4037811104be163c0364039802a07fc30f883d1dd900ce37f800b0066056c1978099071e00e40b0803103f20242019c6ff00660d7c175830d00ae3c4c0c68fc880af1bfc009803100de00cc1af82eb061a015a019c01300160124018803300bb3f240e08fce8093014400c817702a9010e21e80130086079c038806f0dfe00c402e888505d60c34194804901f2196402f8fc70113044429088d1023e1cda02fc0310016084410787b122aa0a4c433912f1162443424385c10ebe163c7e7404985d60c341a5800b0026012401e805e809307fc30f82fb0a42163c55680490296121c07d82a507650176037803106be196402e911f01123f1c08888d10b8616fa044c0f906be01c40058013000a02247e7858f014e08440d281b5030a045a044c0f90cd2002c0098521011602241d8408b86be01c4037858f155a029c24380db072e062c08b405d8cb2022c7e3806f03ca0172045c0151dd5022600583030e46069c393405d80160b7a021c04303f20202021c06f0dfe00c4009804306be0bac186824300af044429080550536097c39b8147022d015600c84ff0ecd010e01886591f8e196408881391e7d00f601881110a42255c12f80430b1e3bca019c06f0222097c09c858f1e8d003e042801303de003c02a8057002640ac813903303de40a414f8013205201bc28f8031000e121c01e8faf0066446488f80f90c9627ac0f681168067163c037808900661d2c52b403380de0014069805d01c21944175836308ce0c9c7ee80ad00660fda044c58f00de01c41af805d0e963f740ef89eb06da0d9c07d9119036a01240ce82f7012e071a02ec58f00de00140fa870e807b163c00980450e8e0ea4120842d007a28ec76840558026003c04281ef00aa015e1fe868d005629aa02ac0132056409c02b8055002606fa02ac01320523c8c030902b204e40cc28f8031206a163c003848700ba022402a874b01523f7202ac01300aa02a404a40898b1e01841af80550e963f740ef89eb07ee0d9c253831f07e5015603080050e1e0154070405da056409c8199029206a001c243858f0a3e0b4c3a58fdd00ee077c04680a906da27ac06088f301fe18ec024854702c612ba02bc01320523c8c03090331f5e007c14f40558116297200fc1110026163c022817f0e8e0ea412088cb05a610b48fb875902ae015a007c013010a07bc0078871002607bc8139029011e19a437f801320563ebc290801f223e01541c2903480ab03e4088806f00e22ab4070848708ce44bc1cb80db00aa02ac1558fdd031600ca00fc01300ba40d40e6801e80bb004c768852102221c3c4658043061a017200fc9af040a03d4024400f802607bc37f9027010a40ac00f9029013e0224007815b065e02641c783ef02c200e6311867b06e9003e00780131f5e028481a81cd135e081402480af01fa0a9401c80dc815f288c4d7804901fa0a22050c52102223c8c03080e108e240b2044c013205640a479181ef011202641af80a10b1e0e248164089802640ac8148f23204e07bc7d780890143075c81a40898a420444030858f01c2097c044808b030a074c7ee401f87fa007a04fc0131da20b4c79181ef204e40a404f8faf011f07e4047409f80c21bfc0188013022214844ab80a10086234c186870f05d640d41af80ef044616fa01cc68b0fa200e2048c3b501221b14105401f8026007c0f7409586c6045a048c0131e861974791408f802629aa042c0c50103) (q (ReplayFast.packedGroup 5 0x400283fb001a00240038a9f0016004401b801f02261d040074011800e0fec54f87811ec600dc007c3791f0d002e002886f0011001e437800b0026001c08988ff022d002e00987810bfd001e3a0800680130034000800b000a0fec007800900ce197400880190cca07cc42980590352249419c8459002a04443a08026802b3f2c23b8f5c80130014000800d001e002c1fd801303e6128c0048015215100260028001001a003c0f984a30e3a0fec00490a306f2074c0204009800a0004006800f0cb23cfc1d6851103e6128c24384390cca09ec00c8061053224c443b887521e2062442f86b70dc61a14340824106b616b410a8227001200b4176830d0d4a3f1445389850125003e007865d0cb2004400b8245090a3e2a00bcebb08ee3bba008cf0908ee3d0a007c659086e008c122800f1e7e16b41da86bb09fe0c341af822b21e605e2007c65900260b4c005804d0956005c112800f0222044c00f80c11f8d003e335804d00b500360028001005210f2000c0050002004c006807910a50006009800d000a003c008886f002604dc01086bb09fe0c341af800120920a64139887721e208b41138023005a090476a87071f6500060108013003a13fc1af86bb061a000414c848110ee21f4878910d045a089c011802d0482006c236889b08d20d4c006802907f6074c46e401b9d561c1c7884001803a008437c80130606000427f835f026e3cb400d846d0b1e012c45b88bd0cca22a48ab892b0b4201a2010c0130f7a007200dc4ff06be004c79690671446416c05281168003004c00683fb0002006c0e98f2d0682045a00ec013001a0fec88c8013001a0fec09b808109fe0c0c817902906be0a64240887d109245640e980a31fb900561bc80648023003c009800d000a0044437801300fa004c006842b0a2203a45088a1f022d0046002800f0026003443780132052004c0408a4109fe3c8c81a902d06be00fa007c0050052004c0984005800a197c009800510d2001432f8013001e0ff4002803b0d1a00ac3de400f800a197c00980050022031403e8013001a01bc32b9051003a045c35d84ff14460c341af9061001e0a4c3f28fb703f20fdc023905e8023004c3de8004801f440c2404005800a001c0098020800f004c4ec4005810a003c39a80ed05ba10f400580330442004400a8039000a01c403d80f9217a42fc0038487225e036c0b083c5055e0b2c2eb40058062002c00290c5217e3d1c28f827b1262256c877400580de002c01882210b1e001401e8f45217a09ec04d40398072002c0a240398062004c01c9119223e03e4325812f000e07b424389eb022d00e62c7806f0062) (ReplayFast.packedGroup 3 0x200140d98003070e0032001c003001a004c004907480070034009865b083e195c00a80530022004c30b827500060d7c0074003800e42142c7806f04e20af4005811300063fd200ac00d002a00dc00380130cae421432d841f0026185c0be892304ea13cc0178566802b0034009801180ea2092007c301121500360038001004a18f2005c06f10fa44348ac804f0095002601a8ace800b0014003c0c503fa0c8a001c003010500161c380248007000c0008005036618f2001c00503d2000a002c073036a0bfc10e89ad043e0d64101836d132e0b8a000c0010cbe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34924 : (runProg 6 (evenMask 217) (s34924,get4 s34924 0) p34924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h74 h85 h89 h98 h116 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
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
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s34924 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3326,(R Z7449 u98 98),(R u1 Z3 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4926,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1723,Z5397,Z1723,Z1723⟩,⟨(R u48 Z2411 48),(R Z6382 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z258,Z3528,(R Z7607 u118 118),Z258⟩,⟨Z1121,Z5017,Z1121,Z1121⟩,⟨(R Z1972 u98 98),Z5563,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z6644,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z391,Z3827,Z391,Z391⟩,⟨(R u89 Z1342 89),Z5137,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2162 u10 10),Z5797,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u113 Z2936 113),(R Z6875 u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z639,Z4512,Z639,Z639⟩,⟨(R u32 Z1530 32),Z5265,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2301,Z6090,Z2301,Z2301⟩,⟨Z3134,Z7098,Z3134,Z3134⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3388,Z7498,(R u1 Z90 1)⟩,⟨Z936,Z4943,Z936,Z936⟩,⟨Z1797,Z5455,Z1797,Z1797⟩,⟨(R u48 Z2463 48),Z6434,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z288,Z3617,(R (R Z7743 u98 98) u118 118),Z288⟩,⟨Z1180,Z5051,Z1180,Z1180⟩,⟨Z2015,Z5611,Z2015,Z2015⟩,⟨(R u50 Z2752 50),Z6704,(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3863,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u89 Z1390 89),Z5161,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2204,Z5846,Z2204,Z2204⟩,⟨Z2988,Z6946,Z2988,Z2988⟩⟩,⟨⟨(R Z669 u73 73),Z4754,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1572,Z5289,Z1572,Z1572⟩,⟨Z2329,Z6138,Z2329,Z2329⟩,⟨Z3157,(R Z7165 u118 118),Z3157,Z3157⟩⟩⟩,⟨⟨⟨Z159,Z3439,Z7537,Z159⟩,⟨Z989,Z4969,Z989,Z989⟩,⟨Z1871,Z5484,Z1871,Z1871⟩,⟨(R u112 Z2484 112),(R (R Z6550 u98 98) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z320,Z3670,(R Z7766 u98 98),Z320⟩,⟨(R u32 Z1216 32),Z5068,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),Z5697,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2818,(R Z6769 u98 98),Z2818,Z2818⟩⟩,⟨⟨Z536,Z3881,Z536,Z536⟩,⟨(R u32 Z1425 32),Z5197,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2232,Z5946,Z2232,Z2232⟩,⟨Z3031,(R Z6997 u98 98),Z3031,Z3031⟩⟩,⟨⟨Z721,Z4812,Z721,Z721⟩,⟨(R u96 Z1604 96),Z5327,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2346,(R Z6274 u118 118),Z2346,Z2346⟩,⟨Z3211,(R Z7322 u98 98),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3500,(R Z7560 u118 118),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u116 Z1030 116),Z4994,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1920,Z5538,Z1920,Z1920⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6588,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨(R Z352 u67 67),Z3756,(R Z7847 u118 118),(R Z352 u67 67)⟩,⟨(R u89 Z1287 89),Z5091,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5733,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2839,Z6805,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z593 74),Z4144,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u21 Z1480 21),Z5227,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2255 48),Z6032,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3056,Z7068,Z3056,Z3056⟩⟩,⟨⟨Z764,Z4901,Z764,Z764⟩,⟨(R u96 Z1646 96),Z5360,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),(R Z6332 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3264,Z7403,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3333,(R Z7463 u118 118),(R u1 Z9 1)⟩,⟨Z895,Z4930,Z895,Z895⟩,⟨(R u50 Z1729 50),Z5416,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u112 Z2431 112),Z6392,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z265,Z3563,Z7617,Z265⟩,⟨(R (R Z1143 u85 85) u118 118),Z5021,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1978,Z5579,Z1978,Z1978⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6652,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z403,Z3831,Z403,Z403⟩,⟨(R u74 Z1350 74),Z5141,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2172 74),Z5813,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u50 Z2957 50),(R Z6891 u98 98),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z646,Z4548,Z646,Z646⟩,⟨(R u32 Z1534 32),Z5269,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2308,Z6100,Z2308,Z2308⟩,⟨Z3143,(R Z7130 u98 98),Z3143,Z3143⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3397,(R Z7523 u98 98),(R u1 Z100 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z4947,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R Z1815 u67 67),Z5463,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u48 Z2471 48),Z6444,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z295 u66 66),Z3632,(R Z7747 u98 98),(R Z295 u66 66)⟩,⟨Z1193,Z5056,Z1193,Z1193⟩,⟨Z2021,Z5642,Z2021,Z2021⟩,⟨Z2787,Z6716,Z2787,Z2787⟩⟩,⟨⟨Z513,Z3869,Z513,Z513⟩,⟨(R u89 Z1399 89),Z5173,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2210,Z5859,Z2210,Z2210⟩,⟨(R Z2996 u114 114),Z6952,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z680,Z4763,Z680,Z680⟩,⟨(R u32 Z1576 32),Z5298,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2333,(R Z6152 u118 118),Z2333,Z2333⟩,⟨Z3175,(R Z7297 u98 98),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z184,Z3447,Z7542,Z184⟩,⟨(R Z1014 u52 52),Z4973,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5501,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2512 113),(R Z6558 u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z326,Z3684,(R Z7777 u118 118),Z326⟩,⟨(R u96 Z1229 96),Z5072,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),Z5707,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2827,Z6779,Z2827,Z2827⟩⟩,⟨⟨Z548,Z3886,Z548,Z548⟩,⟨(R u32 Z1432 32),Z5203,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2237,Z5958,Z2237,Z2237⟩,⟨Z3041,(R Z7004 u118 118),Z3041,Z3041⟩⟩,⟨⟨Z737,Z4822,Z737,Z737⟩,⟨(R u96 Z1608 96),Z5342,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2350 48),Z6284,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3233,(R Z7358 u98 98),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3506,Z7564,(R u1 Z207 1)⟩,⟨(R u21 Z1044 21),Z4999,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1927,Z5543,Z1927,Z1927⟩,⟨(R u113 Z2612 113),Z6602,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z357,Z3761,Z357,Z357⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5101,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨Z2110,Z5745,Z2110,Z2110⟩,⟨(R Z2865 u52 52),(R Z6841 u98 98),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R u74 Z606 74),Z4236,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u89 Z1499 89),Z5234,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2269 112),Z6046,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3078 u52 52),Z7079,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z771,Z4906,Z771,Z771⟩,⟨(R u96 Z1650 96),Z5366,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),Z6342,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7408,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3341,(R Z7482 u118 118),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u50 Z902 50),Z4934,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1765,Z5423,Z1765,Z1765⟩,⟨(R u112 Z2435 112),Z6400,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z272,Z3589,(R Z7733 u98 98),Z272⟩,⟨(R Z1147 u118 118),Z5033,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1990,Z5583,Z1990,Z1990⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z6684 u118 118),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨(R u1 Z421 1),Z3855,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1370,Z5145,Z1370,Z1370⟩,⟨Z2189,Z5827,Z2189,Z2189⟩,⟨Z2962,Z6918,Z2962,Z2962⟩⟩,⟨⟨Z653,Z4704,Z653,Z653⟩,⟨(R u96 Z1547 96),Z5274,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2313,Z6114,Z2313,Z2313⟩,⟨Z3147,(R Z7135 u98 98),Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3427,(R Z7528 u98 98),(R u1 Z104 1)⟩,⟨Z969,Z4951,Z969,Z969⟩,⟨(R Z1844 u52 52),Z5470,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2475 112),(R Z6534 u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z300,Z3649,(R Z7753 u98 98),Z300⟩,⟨(R Z1197 u85 85),Z5060,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2025,Z5665,Z2025,Z2025⟩,⟨Z2807,Z6729,Z2807,Z2807⟩⟩,⟨⟨Z519,Z3873,Z519,Z519⟩,⟨Z1403,Z5186,Z1403,Z1403⟩,⟨Z2219,Z5865,Z2219,Z2219⟩,⟨Z3005,Z6957,Z3005,Z3005⟩⟩,⟨⟨Z695,Z4775,Z695,Z695⟩,⟨(R u32 Z1580 32),Z5306,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2338,Z6160,Z2338,Z2338⟩,⟨Z3184,Z7311,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3454,(R Z7547 u118 118),(R (R Z188 u66 66) u67 67)⟩,⟨(R u116 Z1019 116),Z4978,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1905,Z5506,Z1905,Z1905⟩,⟨(R u113 Z2518 113),(R Z6565 u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z336,Z3704,(R Z7810 u118 118),Z336⟩,⟨(R u96 Z1238 96),Z5077,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),Z5714,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2831,(R Z6796 u98 98),Z2831,Z2831⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4068,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1446 96),Z5212,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2241,Z6004,Z2241,Z2241⟩,⟨Z3046,Z7032,Z3046,Z3046⟩⟩,⟨⟨Z741,Z4854,Z741,Z741⟩,⟨(R u32 Z1629 32),Z5347,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2360 48),Z6296,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3248,(R Z7372 u118 118),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3514,(R Z7589 u98 98),(R u65 Z221 65)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5004,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1934,Z5548,Z1934,Z1934⟩,⟨(R u113 Z2616 113),Z6620,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z372,Z3810,Z372,Z372⟩,⟨(R (R Z1330 u10 10) u25 25),Z5107,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R Z2135 u73 73),Z5752,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R Z2890 u118 118),(R Z6846 u98 98),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z621,Z4348,Z621,Z621⟩,⟨Z1508,Z5253,Z1508,Z1508⟩,⟨(R u112 Z2279 112),(R Z6062 u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3105,Z7087,Z3105,Z3105⟩⟩,⟨⟨Z775,Z4912,Z775,Z775⟩,⟨(R u96 Z1654 96),Z5374,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2402 48),(R Z6362 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7415,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3375,Z7493,(R u1 Z41 1)⟩,⟨(R (R Z930 u66 66) u81 81),Z4939,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5430,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2457 48),Z6418,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z281,Z3613,(R Z7738 u98 98),Z281⟩,⟨(R u21 Z1161 21),Z5042,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2004,Z5588,Z2004,Z2004⟩,⟨Z2748,Z6696,Z2748,Z2748⟩⟩,⟨⟨(R u74 Z501 74),Z3859,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1381 u25 25),Z5151,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2198,Z5834,Z2198,Z2198⟩,⟨Z2978,Z6933,Z2978,Z2978⟩⟩,⟨⟨Z664,Z4736,Z664,Z664⟩,⟨(R u96 Z1557 96),Z5283,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2318,(R Z6130 u98 98),Z2318,Z2318⟩,⟨Z3153,Z7149,Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z153,Z3433,Z7532,Z153⟩,⟨(R Z984 u81 81),Z4958,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u116 Z1854 116),Z5477,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2480 112),(R Z6539 u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z314,Z3663,(R (R Z7762 u98 98) u118 118),Z314⟩,⟨(R u32 Z1209 32),Z5064,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2029,Z5671,Z2029,Z2029⟩,⟨(R (R Z2813 u51 51) u53 53),Z6735,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z530,Z3877,Z530,Z530⟩,⟨Z1413,Z5193,Z1413,Z1413⟩,⟨Z2228,Z5871,Z2228,Z2228⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6992 u98 98),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4802,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1600 96),Z5310,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2342,Z6168,Z2342,Z2342⟩,⟨(R Z3206 u118 118),Z7316,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3460,Z7551,(R Z193 u66 66)⟩,⟨(R u116 Z1024 116),Z4985,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1913,Z5531,Z1913,Z1913⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6572,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨(R Z347 u67 67),Z3716,(R Z7824 u118 118),(R Z347 u67 67)⟩,⟨(R u96 Z1247 96),Z5083,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),Z5723,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2835,(R Z6801 u118 118),Z2835,Z2835⟩⟩,⟨⟨Z574,Z4092,Z574,Z574⟩,⟨(R u96 Z1456 96),Z5218,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2248 48),Z6022,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3050,Z7054,Z3050,Z3050⟩⟩,⟨⟨Z747,Z4879,Z747,Z747⟩,⟨(R u32 Z1642 32),Z5355,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),(R Z6312 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3258,Z7396,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3521,(R Z7594 u98 98),(R u65 Z233 65)⟩,⟨(R u21 Z1100 21),Z5013,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1950,Z5557,Z1950,Z1950⟩,⟨(R u116 Z2671 116),(R Z6634 u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z380,Z3823,Z380,Z380⟩,⟨(R u89 Z1337 89),Z5122,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2144,Z5787,Z2144,Z2144⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6852,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z631,Z4444,Z631,Z631⟩,⟨(R u32 Z1520 32),Z5260,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z6072,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3121,Z7092,Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4922,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1658 96),Z5379,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2407 48),Z6370,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3322,(R Z7444 u98 98),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3327,(R Z7450 u98 98),(R u1 Z4 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4927,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u50 Z1724 50),Z5403,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u112 Z2428 112),(R Z6384 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z261,Z3530,Z7611,Z261⟩,⟨Z1133,Z5018,Z1133,Z1133⟩,⟨(R Z1974 u118 118),Z5564,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z6646,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z392,Z3828,Z392,Z392⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5138,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u74 Z2166 74),Z5807,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6882,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z640,Z4520,Z640,Z640⟩,⟨(R u32 Z1531 32),Z5266,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2305,Z6092,Z2305,Z2305⟩,⟨Z3139,(R Z7102 u118 118),Z3139,Z3139⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3393,Z7499,(R u1 Z91 1)⟩,⟨Z941,Z4944,Z941,Z941⟩,⟨Z1812,Z5456,Z1812,Z1812⟩,⟨(R u48 Z2465 48),Z6436,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z289,Z3618,(R Z7744 u98 98),Z289⟩,⟨Z1181,Z5053,Z1181,Z1181⟩,⟨Z2016,Z5612,Z2016,Z2016⟩,⟨(R u50 Z2753 50),Z6706,(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3864,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1394,Z5163,Z1394,Z1394⟩,⟨Z2205,Z5849,Z2205,Z2205⟩,⟨Z2991,(R Z6949 u98 98),Z2991,Z2991⟩⟩,⟨⟨(R Z670 u73 73),Z4757,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1573 32),Z5290,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2330,Z6140,Z2330,Z2330⟩,⟨Z3158,(R Z7166 u118 118),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z161,Z3443,Z7538,Z161⟩,⟨Z991,Z4970,Z991,Z991⟩,⟨Z1873,Z5487,Z1873,Z1873⟩,⟨(R u112 Z2485 112),(R (R Z6552 u98 98) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z321,Z3672,(R Z7767 u98 98),Z321⟩,⟨(R u32 Z1218 32),Z5069,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),Z5702,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2821,Z6771,Z2821,Z2821⟩⟩,⟨⟨Z538,Z3883,Z538,Z538⟩,⟨(R u32 Z1426 32),Z5198,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2233,Z5950,Z2233,Z2233⟩,⟨Z3032,(R Z6998 u98 98),Z3032,Z3032⟩⟩,⟨⟨Z724,Z4815,Z724,Z724⟩,⟨(R u96 Z1605 96),Z5330,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2347,(R Z6276 u118 118),Z2347,Z2347⟩,⟨Z3222,(R Z7353 u98 98),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3501,Z7561,(R u1 Z201 1)⟩,⟨(R u116 Z1031 116),Z4995,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1922,Z5540,Z1922,Z1922⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6592,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z353,Z3758,(R Z7848 u118 118),Z353⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5092,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R (R Z2107 u33 33) u57 57),Z5738,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z2840,(R Z6808 u98 98),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z594 74),Z4148,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u21 Z1486 21),Z5230,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2259 48),Z6040,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3073 u52 52),(R Z7072 u98 98),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z765,Z4903,Z765,Z765⟩,⟨(R u96 Z1647 96),Z5362,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z6336,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7404,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3335,(R Z7469 u118 118),(R u1 Z12 1)⟩,⟨(R u50 Z896 50),Z4931,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u50 Z1731 50),Z5417,(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R u112 Z2432 112),Z6396,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z266,Z3564,(R Z7623 u118 118),Z266⟩,⟨(R (R Z1144 u85 85) u118 118),Z5029,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1987,Z5580,Z1987,Z1987⟩,⟨(R u113 Z2718 113),(R Z6676 u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z404,Z3832,Z404,Z404⟩,⟨(R u74 Z1353 74),Z5142,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2178 74),Z5814,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2958,(R Z6896 u118 118),Z2958,Z2958⟩⟩,⟨⟨Z647,Z4628,Z647,Z647⟩,⟨(R u32 Z1535 32),Z5270,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2310,Z6108,Z2310,Z2310⟩,⟨Z3144,(R (R Z7132 u98 98) u118 118),Z3144,Z3144⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3399,(R Z7524 u98 98),(R u1 Z101 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z4948,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R Z1817 u67 67),Z5464,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u112 Z2472 112),Z6446,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3644,(R (R Z7749 u98 98) u118 118),(R Z296 u66 66)⟩,⟨Z1194,Z5057,Z1194,Z1194⟩,⟨Z2022,Z5649,Z2022,Z2022⟩,⟨Z2795,Z6717,Z2795,Z2795⟩⟩,⟨⟨Z516,Z3870,Z516,Z516⟩,⟨(R u89 Z1400 89),Z5183,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2211,Z5860,Z2211,Z2211⟩,⟨(R Z2997 u114 114),(R Z6954 u118 118),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z692 u10 10),Z4767,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1577 32),Z5303,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2335,Z6154,Z2335,Z2335⟩,⟨Z3176,Z7304,Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z185,Z3449,Z7543,Z185⟩,⟨(R Z1015 u52 52),Z4974,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1899,Z5502,Z1899,Z1899⟩,⟨(R u113 Z2513 113),(R Z6560 u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z329,Z3699,(R Z7787 u118 118),Z329⟩,⟨(R u96 Z1232 96),Z5074,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),Z5710,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2828,(R Z6783 u98 98),Z2828,Z2828⟩⟩,⟨⟨Z557,Z4028,Z557,Z557⟩,⟨(R u96 Z1440 96),Z5205,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2238,Z5968,Z2238,Z2238⟩,⟨Z3042,(R Z7011 u118 118),Z3042,Z3042⟩⟩,⟨⟨Z738,Z4825,Z738,Z738⟩,⟨Z1624,Z5344,Z1624,Z1624⟩,⟨(R u48 Z2351 48),Z6288,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3234,(R Z7359 u98 98),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3509,Z7565,(R u21 (R u1 Z211 1) 21)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5000,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1930,Z5544,Z1930,Z1930⟩,⟨(R u113 Z2613 113),(R Z6612 u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z359,Z3762,Z359,Z359⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5104,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R Z2131 u73 73),Z5746,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R Z2866 u52 52),(R (R Z6843 u98 98) u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z616,Z4276,Z616,Z616⟩,⟨Z1502,Z5237,Z1502,Z1502⟩,⟨(R u112 Z2273 112),Z6048,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u116 Z3080 116),Z7082,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z772,Z4907,Z772,Z772⟩,⟨(R u96 Z1651 96),Z5367,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),Z6344,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7409,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3352,Z7487,(R u1 Z36 1)⟩,⟨(R u50 Z903 50),Z4935,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1770,Z5426,Z1770,Z1770⟩,⟨(R u112 Z2436 112),(R Z6410 u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z275,Z3591,(R Z7734 u98 98),Z275⟩,⟨Z1148,Z5034,Z1148,Z1148⟩,⟨Z1993,Z5584,Z1993,Z1993⟩,⟨(R u50 Z2745 50),(R Z6686 u118 118),(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨(R u1 Z424 1),Z3856,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1377,Z5146,Z1377,Z1377⟩,⟨Z2191,Z5831,Z2191,Z2191⟩,⟨(R u50 Z2963 50),(R Z6922 u98 98),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z654,Z4720,Z654,Z654⟩,⟨(R u96 Z1548 96),Z5275,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2314,Z6116,Z2314,Z2314⟩,⟨Z3150,(R Z7136 u98 98),Z3150,Z3150⟩⟩⟩,⟨⟨⟨Z141,Z3428,(R Z7529 u98 98),Z141⟩,⟨Z971,Z4952,Z971,Z971⟩,⟨(R u116 Z1850 116),Z5473,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2476 112),(R Z6535 u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z308,Z3651,(R (R Z7759 u98 98) u118 118),Z308⟩,⟨(R Z1198 u85 85),Z5061,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2026,Z5666,Z2026,Z2026⟩,⟨(R (R Z2808 u51 51) u53 53),Z6730,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z522,Z3874,Z522,Z522⟩,⟨Z1405,Z5187,Z1405,Z1405⟩,⟨Z2224,Z5868,Z2224,Z2224⟩,⟨Z3006,Z6958,Z3006,Z3006⟩⟩,⟨⟨(R Z697 u10 10),Z4779,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1581 32),Z5307,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2339,Z6162,Z2339,Z2339⟩,⟨Z3190,Z7312,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3455,Z7548,(R (R Z189 u66 66) u67 67)⟩,⟨Z1021,Z4979,Z1021,Z1021⟩,⟨Z1906,Z5508,Z1906,Z1906⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R Z6566 u98 98),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩⟩,⟨⟨Z340,Z3706,Z7812,Z340⟩,⟨(R u96 Z1242 96),Z5078,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2067 112),Z5715,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2832,Z6797,Z2832,Z2832⟩⟩,⟨⟨(R Z563 u67 67),Z4072,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1450 96),Z5213,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2242,(R Z6012 u118 118),Z2242,Z2242⟩,⟨Z3047,Z7034,Z3047,Z3047⟩⟩,⟨⟨Z742,Z4858,Z742,Z742⟩,⟨(R u32 Z1632 32),Z5349,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2361 48),Z6298,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3251,Z7373,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3515,(R Z7590 u98 98),(R u65 Z225 65)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5006,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1937,Z5549,Z1937,Z1937⟩,⟨(R u113 Z2617 113),Z6624,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z377,Z3820,Z377,Z377⟩,⟨(R Z1333 u10 10),Z5110,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2136,Z5771,Z2136,Z2136⟩,⟨(R u113 Z2921 113),(R Z6847 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z622,Z4384,Z622,Z622⟩,⟨(R u89 Z1511 89),Z5257,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2280 112),(R Z6064 u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3108,Z7088,Z3108,Z3108⟩⟩,⟨⟨Z777,Z4913,Z777,Z777⟩,⟨(R u96 Z1655 96),Z5375,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),(R Z6364 u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3319,Z7416,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3378,Z7494,(R u1 Z42 1)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4940,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5445,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2458 48),Z6420,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z282,Z3614,(R Z7739 u98 98),Z282⟩,⟨(R u21 Z1162 21),Z5044,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2009,Z5597,Z2009,Z2009⟩,⟨Z2749,Z6698,Z2749,Z2749⟩⟩,⟨⟨(R u74 Z504 74),Z3860,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1383 u25 25),Z5152,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2201,Z5836,Z2201,Z2201⟩,⟨Z2979,(R Z6936 u98 98),Z2979,Z2979⟩⟩,⟨⟨(R Z665 u73 73),Z4742,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1558 96),Z5286,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2326,(R Z6132 u98 98),Z2326,Z2326⟩,⟨Z3154,(R Z7153 u118 118),Z3154,Z3154⟩⟩⟩,⟨⟨⟨Z154,Z3434,(R Z7534 u118 118),Z154⟩,⟨(R (R Z985 u67 67) u81 81),Z4966,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u116 Z1863 116),Z5478,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2481 112),(R Z6540 u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z315,Z3665,(R Z7763 u98 98),Z315⟩,⟨(R u32 Z1210 32),Z5065,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2035 48),Z5679,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2815,(R Z6738 u98 98),Z2815,Z2815⟩⟩,⟨⟨Z531,Z3878,Z531,Z531⟩,⟨(R u32 Z1414 32),Z5194,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2229,Z5872,Z2229,Z2229⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6993 u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4803,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1601 96),Z5312,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2343,Z6240,Z2343,Z2343⟩,⟨Z3207,Z7317,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z194,Z3462,(R Z7557 u118 118),Z194⟩,⟨(R u116 Z1025 116),Z4991,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1917,Z5533,Z1917,Z1917⟩,⟨(R u50 (R u49 Z2530 49) 50),Z6574,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩⟩,⟨⟨(R Z348 u67 67),Z3719,Z7827,(R Z348 u67 67)⟩,⟨Z1250,Z5085,Z1250,Z1250⟩,⟨(R u112 Z2076 112),Z5727,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2836,Z6802,Z2836,Z2836⟩⟩,⟨⟨(R Z588 u10 10),Z4100,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1457 96),Z5220,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),Z6024,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3051,Z7055,Z3051,Z3051⟩⟩,⟨⟨Z748,Z4888,Z748,Z748⟩,⟨(R u96 Z1643 96),Z5356,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),Z6314,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3260,Z7398,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3522,(R Z7595 u98 98),(R u65 Z238 65)⟩,⟨(R u21 Z1101 21),Z5014,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1954,Z5558,Z1954,Z1954⟩,⟨(R u116 Z2672 116),(R Z6636 u118 118),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z382,Z3824,Z382,Z382⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5127,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R Z2158 u10 10),Z5791,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u113 Z2930 113),Z6860,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z633,Z4456,Z633,Z633⟩,⟨(R u32 Z1521 32),Z5262,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),Z6074,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7093,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4923,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5380,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2408 48),Z6371,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3323,(R Z7445 u98 98),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,(R Z7451 u98 98),(R u1 Z5 1)⟩,⟨Z883,Z4928,Z883,Z883⟩,⟨(R u50 Z1726 50),Z5405,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u112 Z2429 112),Z6386,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z262,Z3531,(R Z7613 u118 118),Z262⟩,⟨Z1138,Z5019,Z1138,Z1138⟩,⟨(R (R Z1976 u98 98) u118 118),Z5565,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z6648,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z398,Z3829,Z398,Z398⟩,⟨(R u74 Z1347 74),Z5139,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2168,Z5809,Z2168,Z2168⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6886,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z643,Z4536,Z643,Z643⟩,⟨(R u32 Z1532 32),Z5267,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2306,Z6096,Z2306,Z2306⟩,⟨Z3140,(R Z7128 u98 98),Z3140,Z3140⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3394,Z7500,(R u1 Z92 1)⟩,⟨(R Z957 u17 17),Z4945,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1813 u67 67),Z5459,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u48 Z2466 48),Z6440,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z293,Z3619,(R Z7745 u98 98),Z293⟩,⟨Z1184,Z5054,Z1184,Z1184⟩,⟨Z2019,Z5613,Z2019,Z2019⟩,⟨Z2754,Z6710,Z2754,Z2754⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3866,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u89 Z1397 89),Z5167,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2208,Z5852,Z2208,Z2208⟩,⟨(R Z2993 u114 114),Z6950,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z671,Z4758,Z671,Z671⟩,⟨(R u32 Z1574 32),Z5291,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2331,Z6142,Z2331,Z2331⟩,⟨Z3163,Z7171,Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z164,Z3445,Z7539,Z164⟩,⟨Z992,Z4971,Z992,Z992⟩,⟨(R (R Z1894 u33 33) u53 53),Z5494,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2487 112),(R Z6554 u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z322,Z3675,(R Z7768 u98 98),Z322⟩,⟨(R u32 Z1219 32),Z5070,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),Z5704,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2822,Z6775,Z2822,Z2822⟩⟩,⟨⟨Z544,Z3884,Z544,Z544⟩,⟨(R u32 Z1430 32),Z5199,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2235,Z5951,Z2235,Z2235⟩,⟨Z3035,(R Z6999 u98 98),Z3035,Z3035⟩⟩,⟨⟨Z735,Z4817,Z735,Z735⟩,⟨(R u96 Z1606 96),Z5337,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2348,Z6280,Z2348,Z2348⟩,⟨Z3228,(R Z7354 u98 98),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3503,Z7562,(R u1 Z205 1)⟩,⟨(R u116 Z1034 116),Z4996,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1923,Z5541,Z1923,Z1923⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6596,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z354,Z3759,Z7852,Z354⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5093,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R (R Z2108 u33 33) u57 57),Z5743,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R Z2862 u52 52),(R Z6839 u98 98),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨(R u74 Z595 74),Z4172,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R Z1489 u25 25),Z5231,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2260 48),Z6042,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3075,Z7075,Z3075,Z3075⟩⟩,⟨⟨Z766,Z4904,Z766,Z766⟩,⟨(R u96 Z1648 96),Z5363,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),Z6338,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7406 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3337,(R Z7480 u118 118),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u50 Z898 50),Z4932,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u50 Z1732 50),Z5420,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u112 Z2433 112),Z6397,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z267,Z3566,(R Z7624 u118 118),Z267⟩,⟨(R (R Z1145 u85 85) u118 118),Z5030,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1988,Z5581,Z1988,Z1988⟩,⟨(R u113 Z2719 113),(R Z6678 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z405,Z3852,Z405,Z405⟩,⟨Z1360,Z5143,Z1360,Z1360⟩,⟨(R u74 Z2181 74),Z5815,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2959,Z6898,Z2959,Z2959⟩⟩,⟨⟨Z648,Z4676,Z648,Z648⟩,⟨Z1544,Z5271,Z1544,Z1544⟩,⟨Z2311,Z6110,Z2311,Z2311⟩,⟨Z3145,(R Z7133 u98 98),Z3145,Z3145⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3424,(R (R Z7526 u98 98) u118 118),(R u1 Z102 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z4949,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1818,Z5466,Z1818,Z1818⟩,⟨(R u112 Z2473 112),Z6448,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3645,(R Z7750 u98 98),(R Z298 u66 66)⟩,⟨(R Z1195 u85 85),Z5058,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2023,Z5653,Z2023,Z2023⟩,⟨Z2796,(R Z6721 u98 98),Z2796,Z2796⟩⟩,⟨⟨Z517,Z3871,Z517,Z517⟩,⟨(R u89 Z1401 89),Z5184,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2212,Z5862,Z2212,Z2212⟩,⟨(R Z2998 u114 114),Z6955,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z693 u10 10),Z4769,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1578 32),Z5304,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2336,Z6156,Z2336,Z2336⟩,⟨Z3181,Z7307,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z186,Z3451,Z7544,Z186⟩,⟨Z1017,Z4976,Z1017,Z1017⟩,⟨Z1900,Z5503,Z1900,Z1900⟩,⟨(R u113 Z2515 113),(R Z6562 u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z330,Z3701,(R Z7798 u118 118),Z330⟩,⟨(R u96 Z1235 96),Z5075,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),Z5711,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2829,(R Z6788 u118 118),Z2829,Z2829⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4056,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1444 96),Z5208,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2239,(R Z5992 u98 98),Z2239,Z2239⟩,⟨Z3043,Z7013,Z3043,Z3043⟩⟩,⟨⟨Z739,Z4834,Z739,Z739⟩,⟨(R u32 Z1627 32),Z5345,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2352 48),Z6290,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3235,(R Z7360 u98 98),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3510,Z7566,(R u1 Z212 1)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5001,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1931,Z5545,Z1931,Z1931⟩,⟨(R u113 Z2614 113),Z6616,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,Z3763,Z360,Z360⟩,⟨Z1307,Z5105,Z1307,Z1307⟩,⟨(R Z2133 u73 73),Z5748,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u116 Z2872 116),(R Z6844 u98 98),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z618,Z4320,Z618,Z618⟩,⟨(R u89 Z1504 89),Z5242,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2274 112),Z6050,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u116 Z3093 116),(R Z7085 u98 98),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z773,Z4910,Z773,Z773⟩,⟨(R u96 Z1652 96),Z5368,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),Z6348,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7410,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3353,(R Z7491 u98 98),(R u1 Z38 1)⟩,⟨(R Z904 u17 17),Z4936,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1783,Z5427,Z1783,Z1783⟩,⟨(R u112 Z2437 112),(R Z6412 u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z276,Z3594,(R (R Z7736 u98 98) u118 118),Z276⟩,⟨(R u21 Z1159 21),Z5035,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1996,Z5585,Z1996,Z1996⟩,⟨(R u50 Z2746 50),(R Z6688 u118 118),(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨(R u74 Z497 74),Z3857,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1379,Z5147,Z1379,Z1379⟩,⟨Z2192,Z5832,Z2192,Z2192⟩,⟨(R u50 Z2964 50),Z6929,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z658,Z4732,Z658,Z658⟩,⟨(R u96 Z1549 96),Z5277,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2315,Z6118,Z2315,Z2315⟩,⟨Z3151,Z7145,Z3151,Z3151⟩⟩⟩,⟨⟨⟨Z146,Z3430,(R Z7530 u98 98),Z146⟩,⟨Z980,Z4956,Z980,Z980⟩,⟨Z1851,Z5475,Z1851,Z1851⟩,⟨(R u112 Z2477 112),(R Z6536 u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z309,Z3652,(R (R Z7760 u98 98) u118 118),Z309⟩,⟨Z1199,Z5062,Z1199,Z1199⟩,⟨Z2027,Z5667,Z2027,Z2027⟩,⟨(R (R Z2809 u51 51) u53 53),Z6732,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z525,Z3875,Z525,Z525⟩,⟨Z1406,Z5189,Z1406,Z1406⟩,⟨Z2226,Z5869,Z2226,Z2226⟩,⟨Z3009,(R Z6961 u98 98),Z3009,Z3009⟩⟩,⟨⟨(R u74 Z702 74),Z4784,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1582 32),Z5308,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2340,Z6164,Z2340,Z2340⟩,⟨Z3191,Z7313,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3456,Z7549,(R (R Z190 u66 66) u67 67)⟩,⟨(R u116 Z1022 116),Z4981,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1911,Z5511,Z1911,Z1911⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6567 u98 98),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨Z341,Z3708,Z7815,Z341⟩,⟨(R u96 Z1244 96),Z5080,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2070 112),Z5720,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2833,Z6798,Z2833,Z2833⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4076,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1451 96),Z5214,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2243 48),Z6014,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3048,Z7035,Z3048,Z3048⟩⟩,⟨⟨Z743,Z4859,Z743,Z743⟩,⟨(R u32 Z1635 32),Z5351,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2362 48),Z6300,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3252,Z7374,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3517,(R (R Z7592 u98 98) u118 118),(R u65 Z227 65)⟩,⟨Z1095,Z5007,Z1095,Z1095⟩,⟨Z1943,Z5551,Z1943,Z1943⟩,⟨(R u116 Z2660 116),Z6626,(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z378,Z3821,Z378,Z378⟩,⟨(R u89 Z1335 89),Z5111,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2138,Z5776,Z2138,Z2138⟩,⟨(R u113 Z2924 113),Z6848,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z628,Z4392,Z628,Z628⟩,⟨(R Z1516 u85 85),Z5258,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2281 112),Z6068,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3109,(R Z7090 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4916,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1656 96),Z5376,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2404 48),Z6366,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3320,(R Z7418 u118 118),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3384,(R Z7496 u118 118),(R u1 Z45 1)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4941,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5453,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2461 48),Z6422,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z283,Z3615,(R Z7740 u98 98),Z283⟩,⟨(R u21 Z1164 21),Z5046,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2010,Z5603,Z2010,Z2010⟩,⟨Z2750,Z6700,Z2750,Z2750⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3861,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u89 Z1388 89),Z5154,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2202,Z5837,Z2202,Z2202⟩,⟨Z2984,(R Z6941 u118 118),Z2984,Z2984⟩⟩,⟨⟨(R Z666 u73 73),Z4746,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1559 96),Z5287,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2327,Z6134,Z2327,Z2327⟩,⟨Z3155,(R Z7163 u118 118),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z157,Z3436,Z7535,Z157⟩,⟨(R (R Z986 u67 67) u81 81),Z4967,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u116 Z1864 116),Z5479,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2482 112),(R Z6542 u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z316,Z3666,(R Z7764 u98 98),Z316⟩,⟨(R u32 Z1212 32),Z5066,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2038 48),Z5686,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2816,Z6765,Z2816,Z2816⟩⟩,⟨⟨Z533,Z3879,Z533,Z533⟩,⟨(R u32 Z1419 32),Z5195,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2230,Z5883,Z2230,Z2230⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6994 u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z715 74),Z4804,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1602 96),Z5317,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2344,(R Z6256 u98 98),Z2344,Z2344⟩,⟨(R Z3208 u118 118),Z7318,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3465,(R Z7558 u118 118),(R u1 Z195 1)⟩,⟨Z1027,Z4992,Z1027,Z1027⟩,⟨Z1918,Z5534,Z1918,Z1918⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6582 u118 118),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨(R Z349 u67 67),Z3724,Z7831,(R Z349 u67 67)⟩,⟨(R u89 Z1281 89),Z5087,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2083,Z5728,Z2083,Z2083⟩,⟨Z2837,Z6803,Z2837,Z2837⟩⟩,⟨⟨Z590,Z4124,Z590,Z590⟩,⟨(R u96 Z1458 96),Z5224,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2253 48),Z6026,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3052,(R Z7058 u98 98),Z3052,Z3052⟩⟩,⟨⟨Z749,Z4898,Z749,Z749⟩,⟨(R u96 Z1644 96),Z5357,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),Z6320,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3261,(R Z7401 u98 98),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3524,(R Z7596 u98 98),(R Z244 u85 85)⟩,⟨(R u21 Z1102 21),Z5015,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1959,Z5561,Z1959,Z1959⟩,⟨(R u116 Z2673 116),Z6638,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z385,Z3825,Z385,Z385⟩,⟨(R u89 Z1340 89),Z5128,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2159 u10 10),Z5792,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u113 Z2933 113),(R Z6864 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z634,Z4464,Z634,Z634⟩,⟨(R u32 Z1522 32),Z5263,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R Z6084 u118 118),Z2295,Z2295⟩,⟨(R (R Z3131 u53 53) u57 57),Z7094,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4924,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5390,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2409 48),Z6372,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3324,(R Z7446 u98 98),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3331,(R Z7452 u98 98),(R u1 Z8 1)⟩,⟨Z894,Z4929,Z894,Z894⟩,⟨(R u50 Z1728 50),Z5414,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u112 Z2430 112),Z6388,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z263,Z3533,Z7614,Z263⟩,⟨(R Z1142 u85 85),Z5020,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1977,Z5577,Z1977,Z1977⟩,⟨(R u116 (R Z2678 u114 114) 116),Z6650,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z401,Z3830,Z401,Z401⟩,⟨Z1348,Z5140,Z1348,Z1348⟩,⟨(R u74 Z2169 74),Z5811,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2946,Z6887,Z2946,Z2946⟩⟩,⟨⟨Z644,Z4540,Z644,Z644⟩,⟨(R u32 Z1533 32),Z5268,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2307,Z6098,Z2307,Z2307⟩,⟨Z3141,(R Z7129 u98 98),Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3395,(R Z7522 u98 98),(R u1 Z99 1)⟩,⟨(R (R Z958 u17 17) u51 51),Z4946,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1814 u67 67),Z5462,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u48 Z2467 48),Z6442,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z294 u66 66),Z3620,(R Z7746 u98 98),(R Z294 u66 66)⟩,⟨Z1192,Z5055,Z1192,Z1192⟩,⟨Z2020,Z5624,Z2020,Z2020⟩,⟨(R Z2758 u53 53),Z6713,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z512,Z3868,Z512,Z512⟩,⟨(R u89 Z1398 89),Z5168,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2209,Z5858,Z2209,Z2209⟩,⟨(R Z2994 u114 114),Z6951,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z679,Z4760,Z679,Z679⟩,⟨(R u32 Z1575 32),Z5293,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2332,(R Z6150 u118 118),Z2332,Z2332⟩,⟨Z3167,Z7293,Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z165,Z3446,(R Z7541 u118 118),Z165⟩,⟨Z1010,Z4972,Z1010,Z1010⟩,⟨(R (R Z1896 u33 33) u53 53),Z5499,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2511 113),(R Z6556 u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z323,Z3677,Z7772,Z323⟩,⟨(R u32 Z1221 32),Z5071,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),Z5706,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2823,Z6778,Z2823,Z2823⟩⟩,⟨⟨Z545,Z3885,Z545,Z545⟩,⟨(R u32 Z1431 32),Z5201,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2236,Z5956,Z2236,Z2236⟩,⟨Z3037,(R Z7000 u98 98),Z3037,Z3037⟩⟩,⟨⟨Z736,Z4818,Z736,Z736⟩,⟨(R u96 Z1607 96),Z5340,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2349 48),Z6282,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3232,(R (R Z7357 u98 98) u118 118),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3505,Z7563,(R u21 (R u1 Z206 1) 21)⟩,⟨Z1036,Z4997,Z1036,Z1036⟩,⟨Z1924,Z5542,Z1924,Z1924⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6598,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z356,Z3760,Z356,Z356⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5097,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R (R Z2109 u33 33) u57 57),Z5744,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z2864,(R Z6840 u98 98),Z2864,Z2864⟩⟩,⟨⟨(R u74 Z605 74),Z4212,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u89 Z1498 89),Z5233,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2261 48),Z6044,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3077 u52 52),(R Z7077 u118 118),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z767,Z4905,Z767,Z767⟩,⟨(R u96 Z1649 96),Z5365,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),Z6340,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7407,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3339,(R Z7481 u118 118),(R u65 Z30 65)⟩,⟨(R u50 Z899 50),Z4933,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R Z1734 u33 33),Z5422,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2434 112),Z6398,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z270,Z3572,(R Z7626 u118 118),Z270⟩,⟨(R (R Z1146 u85 85) u118 118),Z5031,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1989,Z5582,Z1989,Z1989⟩,⟨(R u113 Z2724 113),(R Z6680 u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u1 Z417 1),Z3854,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1368,Z5144,Z1368,Z1368⟩,⟨(R Z2183 u98 98),Z5816,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u50 Z2960 50),Z6900,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z652,Z4680,Z652,Z652⟩,⟨(R u96 Z1546 96),Z5272,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2312,Z6112,Z2312,Z2312⟩,⟨Z3146,(R Z7134 u98 98),Z3146,Z3146⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3425,(R Z7527 u98 98),(R u1 Z103 1)⟩,⟨Z967,Z4950,Z967,Z967⟩,⟨Z1822,Z5467,Z1822,Z1822⟩,⟨(R u112 Z2474 112),(R Z6533 u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3647,(R Z7751 u98 98),(R Z299 u66 66)⟩,⟨(R Z1196 u85 85),Z5059,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2024,Z5658,Z2024,Z2024⟩,⟨Z2797,Z6728,Z2797,Z2797⟩⟩,⟨⟨Z518,Z3872,Z518,Z518⟩,⟨(R u89 Z1402 89),Z5185,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2217,Z5864,Z2217,Z2217⟩,⟨Z2999,Z6956,Z2999,Z2999⟩⟩,⟨⟨(R Z694 u10 10),Z4773,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1579 32),Z5305,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2337,Z6158,Z2337,Z2337⟩,⟨Z3182,(R Z7310 u98 98),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z187,Z3452,Z7545,Z187⟩,⟨Z1018,Z4977,Z1018,Z1018⟩,⟨Z1901,Z5505,Z1901,Z1901⟩,⟨(R u113 Z2516 113),(R Z6564 u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z335,Z3703,(R Z7809 u118 118),Z335⟩,⟨(R u96 Z1236 96),Z5076,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),Z5712,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2830,Z6793,Z2830,Z2830⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4060,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1445 96),Z5211,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2240,Z5994,Z2240,Z2240⟩,⟨Z3044,Z7031,Z3044,Z3044⟩⟩,⟨⟨Z740,Z4848,Z740,Z740⟩,⟨(R u32 Z1628 32),Z5346,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2359 48),Z6294,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3236,(R Z7361 u98 98),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3512,(R Z7588 u98 98),(R u21 (R u1 Z213 1) 21)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5002,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1932,Z5546,Z1932,Z1932⟩,⟨(R u113 Z2615 113),Z6618,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z366,Z3764,Z366,Z366⟩,⟨(R (R Z1328 u10 10) u25 25),Z5106,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R Z2134 u73 73),Z5749,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u116 Z2873 116),(R Z6845 u98 98),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z619,Z4340,Z619,Z619⟩,⟨(R u89 Z1505 89),Z5247,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2275 112),Z6052,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3101,Z7086,Z3101,Z3101⟩⟩,⟨⟨Z774,Z4911,Z774,Z774⟩,⟨(R u96 Z1653 96),Z5373,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2401,Z6352,Z2401,Z2401⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7413 u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3372,Z7492,(R u1 Z39 1)⟩,⟨Z920,Z4938,Z920,Z920⟩,⟨(R (R Z1786 u33 33) u51 51),Z5429,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2456 48),Z6414,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z277,Z3602,(R Z7737 u98 98),Z277⟩,⟨(R u21 Z1160 21),Z5036,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2002,Z5586,Z2002,Z2002⟩,⟨(R u50 Z2747 50),Z6692,(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨(R u74 Z498 74),Z3858,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1380,Z5148,Z1380,Z1380⟩,⟨Z2193,Z5833,Z2193,Z2193⟩,⟨Z2965,Z6932,Z2965,Z2965⟩⟩,⟨⟨Z660,Z4733,Z660,Z660⟩,⟨(R u96 Z1556 96),Z5281,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2316,Z6120,Z2316,Z2316⟩,⟨Z3152,(R Z7147 u118 118),Z3152,Z3152⟩⟩⟩,⟨⟨⟨Z152,Z3432,Z7531,Z152⟩,⟨(R (R Z983 u67 67) u81 81),Z4957,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u116 Z1852 116),Z5476,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2479 112),(R Z6538 u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z310,Z3661,(R (R Z7761 u98 98) u118 118),Z310⟩,⟨(R Z1200 u85 85),Z5063,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2028,Z5669,Z2028,Z2028⟩,⟨(R (R Z2810 u51 51) u53 53),Z6734,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z528,Z3876,Z528,Z528⟩,⟨Z1411,Z5192,Z1411,Z1411⟩,⟨Z2227,Z5870,Z2227,Z2227⟩,⟨Z3018,(R Z6966 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z703 74),Z4799,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1599 96),Z5309,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2341,Z6166,Z2341,Z2341⟩,⟨(R Z3205 u118 118),(R Z7315 u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3458,Z7550,(R (R Z191 u66 66) u67 67)⟩,⟨Z1023,Z4983,Z1023,Z1023⟩,⟨Z1912,Z5528,Z1912,Z1912⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z6568 u98 98),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩⟩,⟨⟨Z342,Z3710,Z7816,Z342⟩,⟨(R u96 Z1245 96),Z5082,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),Z5721,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2834,Z6799,Z2834,Z2834⟩⟩,⟨⟨Z565,Z4084,Z565,Z565⟩,⟨(R u96 Z1452 96),Z5217,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2247 48),Z6020,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3049,Z7036,Z3049,Z3049⟩⟩,⟨⟨Z744,Z4868,Z744,Z744⟩,⟨(R u32 Z1636 32),Z5353,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2363 48),(R Z6310 u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3255,Z7393,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3519,(R Z7593 u98 98),(R u65 Z231 65)⟩,⟨(R u21 Z1098 21),Z5012,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1946,Z5555,Z1946,Z1946⟩,⟨(R u116 Z2664 116),Z6628,(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z379,Z3822,Z379,Z379⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5114,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2141,Z5785,Z2141,Z2141⟩,⟨(R u113 Z2927 113),(R Z6851 u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z630,Z4440,Z630,Z630⟩,⟨Z1519,Z5259,Z1519,Z1519⟩,⟨(R u112 Z2285 112),Z6070,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3115,Z7091,Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4921,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1657 96),Z5377,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2405 48),Z6368,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3321,Z7422,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3385,Z7497,(R u1 Z89 1)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4942,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1796,Z5454,Z1796,Z1796⟩,⟨(R u48 Z2462 48),(R Z6432 u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z287,Z3616,(R Z7741 u98 98),Z287⟩,⟨Z1167,Z5049,Z1167,Z1167⟩,⟨Z2014,Z5610,Z2014,Z2014⟩,⟨(R u50 Z2751 50),Z6703,(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3862,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u89 Z1389 89),Z5157,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2203,Z5845,Z2203,Z2203⟩,⟨Z2985,Z6943,Z2985,Z2985⟩⟩,⟨⟨(R Z667 u73 73),Z4751,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1561 96),Z5288,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2328,Z6136,Z2328,Z2328⟩,⟨Z3156,(R Z7164 u118 118),Z3156,Z3156⟩⟩⟩,⟨⟨⟨Z158,Z3437,Z7536,Z158⟩,⟨(R (R Z988 u67 67) u81 81),Z4968,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R Z1866 u98 98),Z5480,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2483 112),(R Z6544 u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z317,Z3668,(R Z7765 u98 98),Z317⟩,⟨(R u32 Z1215 32),Z5067,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),Z5692,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2817,Z6766,Z2817,Z2817⟩⟩,⟨⟨Z534,Z3880,Z534,Z534⟩,⟨(R u32 Z1420 32),Z5196,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2231,(R Z5934 u118 118),Z2231,Z2231⟩,⟨Z3028,(R (R Z6996 u98 98) u118 118),Z3028,Z3028⟩⟩,⟨⟨(R u74 Z716 74),Z4805,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1603 96),Z5319,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2345,Z6268,Z2345,Z2345⟩,⟨(R Z3210 u118 118),Z7319,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3488,(R Z7559 u118 118),(R u1 Z199 1)⟩,⟨(R u116 Z1028 116),Z4993,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1919,Z5537,Z1919,Z1919⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z6584 u118 118),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩⟩,⟨⟨(R Z351 u67 67),Z3733,(R Z7843 u118 118),(R Z351 u67 67)⟩,⟨(R u89 Z1284 89),Z5088,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2084,Z5731,Z2084,Z2084⟩,⟨Z2838,Z6804,Z2838,Z2838⟩⟩,⟨⟨(R Z591 u10 10),Z4140,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1466,Z5225,Z1466,Z1466⟩,⟨(R u48 Z2254 48),Z6030,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3055,Z7065,Z3055,Z3055⟩⟩,⟨⟨Z761,Z4900,Z761,Z761⟩,⟨(R u96 Z1645 96),Z5358,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),(R Z6330 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3262,Z7402,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z247,Z3525,Z7605,Z247⟩,⟨(R u21 Z1105 21),Z5016,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z1971 u98 98) u118 118),Z5562,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u116 Z2674 116),Z6640,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z389,Z3826,Z389,Z389⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5133,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R Z2161 u10 10),Z5794,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6865,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z637,Z4508,Z637,Z637⟩,⟨(R u32 Z1523 32),Z5264,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2300,Z6088,Z2300,Z2300⟩,⟨Z3133,(R Z7097 u98 98),Z3133,Z3133⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4925,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5394,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2410 48),Z6374,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3325,(R (R Z7448 u98 98) u118 118),Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34924 ok34924)
