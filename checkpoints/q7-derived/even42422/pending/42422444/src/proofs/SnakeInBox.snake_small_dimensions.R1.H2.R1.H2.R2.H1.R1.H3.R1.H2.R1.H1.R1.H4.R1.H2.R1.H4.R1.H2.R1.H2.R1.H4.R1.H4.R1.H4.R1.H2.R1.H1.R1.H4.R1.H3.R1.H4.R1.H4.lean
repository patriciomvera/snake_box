import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s25513 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 8043699237328807100446) (lf 1106053) (lf 1106053)) (node (lf 8191210140627843104918) (lf 6567734519353361776648) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 118210990497927) (lf 84670583226394) (lf 118210990497927) (lf 118210990497927)) (lf 16913465524)) (node (node (lf 5167751181) (lf 8043708259921224646714) (lf 5167751181) (lf 5167751181)) (node (lf 1433773) (lf 8560027917512914272268) (lf 1433773) (lf 1433773)) (node (lf 114363102445710) (lf 97863783235634) (lf 114363102445710) (lf 114363102445710)) (lf 3547567)) (node (node (lf 7674638256168252833928) (lf 1157507577001721868) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 99517816152213) (lf 747675611656667150) (lf 99517816152213) (lf 99517816152213)) (lf 8120901719) (lf 3522881)) (node (node (lf 31337759301653) (lf 801732003941990438) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980091053) (lf 693636813369327638) (lf 16980091053) (lf 16980091053)) (lf 1056863) (lf 3473789))) (node (node (node (lf 10134560903) (lf 9371864816135868874792) (lf 10134560903) (lf 10134560903)) (node (lf 160532187676709) (lf 7231925392399170682888) (lf 160532187676709) (lf 160532187676709)) (node (lf 114912455614661) (lf 801730901007810596) (lf 114912455614661) (lf 114912455614661)) (lf 1693423836756508728)) (node (node (lf 918828892453707908) (lf 9372026963314640552008) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915460010125) (lf 801717706868277260) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948559) (lf 108858899513414) (lf 16174948559) (lf 16174948559)) (lf 3162391)) (node (node (lf 1243022086335823893) (lf 1157522970298957838) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12819292339) (lf 78073513459726) (lf 12819292339) (lf 12819292339)) (lf 14564270233) (lf 3195211)) (node (node (lf 6107144219) (lf 141299190431794) (lf 6107144219) (lf 6107144219)) (node (lf 17114325175) (lf 8560172038198548529174) (lf 17114325175) (lf 17114325175)) (lf 1712289) (lf 6198817661073102192664))) (node (node (node (lf 1188989886728896521) (lf 8855247897879028072492) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 95668787273862) (lf 74774978871304) (lf 95668787273862) (lf 95668787273862)) (node (lf 8560226109437932765320) (lf 90168141643812) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8523833403)) (node (node (lf 113810124972175) (lf 9372026969911710318676) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288719377) (lf 6124985643284297842702) (lf 3288719377) (lf 3288719377)) (lf 1744981) (lf 3408159)) (node (node (lf 7822230220957885309074) (lf 1157509776696098838) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622839) (lf 7231925398996240449556) (lf 16711622839) (lf 16711622839)) (lf 14832853205) (lf 3490145)) (node (node (lf 1286173) (lf 141302814310504) (lf 1286173) (lf 1286173)) (node (lf 1548465) (lf 738675008532152346) (lf 1548465) (lf 1548465)) (lf 131957033337000) (lf 9371657643955939688476))) (node (node (node (lf 110512261177481) (lf 9371864822732938641460) (lf 110512261177481) (lf 110512261177481)) (node (lf 128105521160359) (lf 675616917167456268) (lf 128105521160359) (lf 128105521160359)) (node (lf 120960239378628) (lf 91266847686694) (lf 120960239378628) (lf 120960239378628)) (lf 1056893)) (node (node (lf 44531361898505) (lf 1157503178686709768) (lf 44531361898505) (lf 44531361898505)) (node (lf 16174686353) (lf 693632416128122894) (lf 16174686353) (lf 16174686353)) (lf 12617996333166656798742) (lf 3326247)) (node (node (lf 87421443301511) (lf 882790198017556506) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548349) (lf 891794097462362132) (lf 1548349) (lf 1548349)) (lf 8523604047) (lf 3441009)) (node (node (lf 52228882915351) (lf 6051171642093026263048) (lf 52228882915351) (lf 52228882915351)) (node (lf 112713432342661) (lf 801725403449671706) (lf 112713432342661) (lf 112713432342661)) (lf 1648379043718479918) (lf 8043735265026314502172)))) (node (node (node (node (lf 9463472261) (lf 9372026940224896368670) (lf 9463472261) (lf 9463472261)) (node (lf 270367) (lf 8559982879317617229832) (lf 270367) (lf 270367)) (node (lf 117661167575174) (lf 84670583504922) (lf 117661167575174) (lf 117661167575174)) (lf 138555109834932)) (node (node (lf 86321394720901) (lf 9371873833230728282170) (lf 86321394720901) (lf 86321394720901)) (node (lf 1417261) (lf 6567788564747913576460) (lf 1417261) (lf 1417261)) (node (lf 5436465229) (lf 1044932978272960562) (lf 5436465229) (lf 5436465229)) (lf 3260681)) (node (node (lf 1220755) (lf 882794047046451212) (lf 1220755) (lf 1220755)) (node (lf 103915996881045) (lf 8560090969007209201678) (lf 103915996881045) (lf 103915996881045)) (lf 5973385241) (lf 3227973)) (node (node (lf 84628054252200188107194376) (lf 91270270238758) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341807) (lf 738672810448420886) (lf 4228341807) (lf 4228341807)) (lf 1827037) (lf 3408255))) (node (node (node (lf 11208351879) (lf 9372026945722454507560) (lf 11208351879) (lf 11208351879)) (node (lf 99517413499013) (lf 801715507845021704) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668906183) (lf 882795694166409252) (lf 128107668906183) (lf 128107668906183)) (lf 2040041)) (node (node (lf 5301739535) (lf 9371900864724097204300) (lf 5301739535) (lf 5301739535)) (node (lf 61027123585063) (lf 882782500966400012) (lf 61027123585063) (lf 61027123585063)) (node (lf 14027432081) (lf 108859839316038) (lf 14027432081) (lf 14027432081)) (lf 3408153)) (node (node (lf 99516071190675) (lf 141296774234126) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282290327) (lf 78073513754638) (lf 12282290327) (lf 12282290327)) (lf 104576584825608357357895706) (lf 3490125)) (node (node (lf 6107389979) (lf 141300398407748) (lf 6107389979) (lf 6107389979)) (node (lf 516153) (lf 891795196839772182) (lf 516153) (lf 516153)) (lf 66528037642281) (lf 7527028270378879615000))) (node (node (node (lf 110510650499207) (lf 8043618180232095678508) (lf 110510650499207) (lf 110510650499207)) (node (lf 26940786663461) (lf 6567680478356856487948) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081294923) (lf 801731998103519270) (lf 50033081294923) (lf 50033081294923)) (lf 14020102025499227422780)) (node (node (lf 113811198697607) (lf 9298239996915272777818) (lf 113811198697607) (lf 113811198697607)) (node (lf 3288670225) (lf 6124994650483552600078) (lf 3288670225) (lf 3288670225)) (lf 12544200349672429617172) (lf 3522847)) (node (node (lf 1237015) (lf 1157532866440626198) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 801722104780570644) (lf 12416524441) (lf 12416524441)) (lf 14832804045) (lf 3211625)) (node (node (lf 85837127663781805736280084) (lf 17247879276) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515681) (lf 7231871359099246788634) (lf 1515681) (lf 1515681)) (lf 68727060930605) (lf 8043555121041219354652))) (node (node (node (lf 7379454313395251101828) (lf 9371846809433940754486) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168319113) (lf 6567734521552385032204) (lf 101716168319113) (lf 101716168319113)) (node (lf 120960037978252) (lf 91267653287974) (lf 120960037978252) (lf 120960037978252)) (lf 2105597)) (node (node (lf 82209907356971112272592904) (lf 725164211529007112) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 100617462112403) (lf 738668409180684302) (lf 100617462112403) (lf 100617462112403)) (lf 119311441649815) (lf 3457325)) (node (node (lf 118207768879239) (lf 1157552657918656538) (lf 118207768879239) (lf 118207768879239)) (node (lf 4094074909) (lf 81372048343060) (lf 4094074909) (lf 4094074909)) (lf 14967070927) (lf 3252619)) (node (node (lf 52228882882575) (lf 8559928836122088685576) (lf 52228882882575) (lf 52228882882575)) (node (lf 954875284611965060) (lf 8560172040397571784730) (lf 954875284611965060) (lf 954875284611965060)) (lf 111225898279995991998988336) (lf 9371927859933582409756)))) (node (node (node (node (lf 10000375941) (lf 7379535391378320605224) (lf 10000375941) (lf 10000375941)) (node (lf 1319071) (lf 7231862342004387381256) (lf 1319071) (lf 1319071)) (node (lf 48933166964805) (lf 7305658340891777351716) (lf 48933166964805) (lf 48933166964805)) (lf 17114521783)) (node (node (lf 112710479126669) (lf 9298140900131284402234) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068532865973856010252) (lf 747674511205515276) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5436448841) (lf 1044942872669405252) (lf 5436448841) (lf 5436448841)) (lf 3440913)) (node (node (lf 12013756563) (lf 141296640294924) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 882783597256802318) (lf 1499191) (lf 1499191)) (lf 14564384981) (lf 3211591)) (node (node (lf 7969822190145161576596) (lf 141298385141798) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228243487) (lf 7305712376390724501526) (lf 4228243487) (lf 4228243487)) (lf 1826977) (lf 7527028265980833103888))) (node (node (node (lf 13356032135) (lf 6715425585324827770924) (lf 13356032135) (lf 13356032135)) (node (lf 98967590576260) (lf 882780301943144456) (lf 98967590576260) (lf 98967590576260)) (node (lf 114912455598217) (lf 891802893555384356) (lf 114912455598217) (lf 114912455598217)) (lf 16712016089)) (node (node (lf 3154370575) (lf 9372081008709192351820) (lf 3154370575) (lf 3154370575)) (node (lf 97318524477583) (lf 1044912086343827468) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698602709) (lf 127551536955466) (lf 14698602709) (lf 14698602709)) (lf 3522841)) (node (node (lf 117110136283283) (lf 88520216494094) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825639449) (lf 7231817312605183361044) (lf 3825639449) (lf 3825639449)) (lf 1810525) (lf 3424599)) (node (node (lf 120407060603027) (lf 141300532609094) (lf 120407060603027) (lf 120407060603027)) (node (lf 1056817) (lf 1044917585110171670) (lf 1056817) (lf 1056817)) (lf 1621357445551554600) (lf 8043618169236979400728))) (node (node (node (lf 84122371432581) (lf 9371765740242601426990) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112241161) (lf 6051198665889813790732) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 7305793449980110340134) (lf 42336231399437) (lf 42336231399437)) (lf 2089087)) (node (node (lf 927837190414786694) (lf 9372063014101892137072) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879702697) (lf 6125012664882062114830) (lf 11879702697) (lf 11879702697)) (lf 1810645) (lf 3260709)) (node (node (lf 47832447049751) (lf 1157552657650221078) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107379) (lf 882786895791685652) (lf 12685107379) (lf 12685107379)) (lf 14832738461) (lf 3178861)) (node (node (lf 121506572230797) (lf 5534653800828964536328) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105505) (lf 747682207786909722) (lf 2105505) (lf 2105505)) (lf 1639371844329504812) (lf 8043600157037493141532))) (node (node (node (lf 122893) (lf 9371909859828724056118) (lf 122893) (lf 122893)) (node (lf 128105521160329) (lf 8559982881516640485388) (lf 128105521160329) (lf 128105521160329)) (node (lf 43435743043599) (lf 882803390747803698) (lf 43435743043599) (lf 43435743043599)) (lf 3219847)) (node (node (lf 79724190736521) (lf 1157533965012746248) (lf 79724190736521) (lf 79724190736521)) (node (lf 102266662445202) (lf 738668412401909774) (lf 102266662445202) (lf 102266662445202)) (lf 1761479) (lf 3359031)) (node (node (lf 6715326495144419672198) (lf 88521021800474) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685107381) (lf 81371243315220) (lf 12685107381) (lf 12685107381)) (lf 17114587351) (lf 3449251)) (node (node (lf 86441664369572614550798358) (lf 7305577260705321746440) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1630279) (lf 891797393581326362) (lf 1630279) (lf 1630279)) (lf 140753663295664) (lf 6862963501421172195358)))) (node (node (node (node (lf 13221666949) (lf 9150422822457658785832) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 6567788562548890320904) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 7305712384087305895972) (lf 57729259986953) (lf 57729259986953)) (lf 16644751542)) (node (node (lf 774704907479523460) (lf 9371864833728054919240) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12684992677) (lf 7305712370893166362636) (lf 12684992677) (lf 12684992677)) (node (lf 5436416017) (lf 1044942873877610564) (lf 5436416017) (lf 5436416017)) (lf 3178773)) (node (node (lf 29139004497941) (lf 1157506477624295438) (lf 29139004497941) (lf 29139004497941)) (node (lf 93694038668630720082395158) (lf 891790796511559694) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14564368585) (lf 3342663)) (node (node (lf 2080612379) (lf 1157533967831318578) (lf 2080612379) (lf 2080612379)) (node (lf 12819325087) (lf 801723204426416150) (lf 12819325087) (lf 12819325087)) (lf 1810593) (lf 9371864802941729341456))) (node (node (node (lf 40133852274697) (lf 7600869300864496861228) (lf 40133852274697) (lf 40133852274697)) (node (lf 161631833538599) (lf 1044909887320571912) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107132035209) (lf 90167336058916) (lf 128107132035209) (lf 128107132035209)) (lf 69827377979451)) (node (node (lf 87420906365063) (lf 9150666037728258162766) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015105872015) (lf 1044912086746726412) (lf 105015105872015) (lf 105015105872015)) (node (lf 119861130461330) (lf 127551537004648) (lf 119861130461330) (lf 119861130461330)) (lf 3473693)) (node (node (lf 99516339626117) (lf 1157552657516003348) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120639513) (lf 738671707715567636) (lf 8120639513) (lf 8120639513)) (lf 6241820701) (lf 3375457)) (node (node (lf 981871590655615122) (lf 17247862858) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564849) (lf 7231862351899992031258) (lf 1564849) (lf 1564849)) (lf 132506789159081) (lf 6346391615862070296604))) (node (node (node (lf 110511187370117) (lf 9372026949020989390894) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716168335525) (lf 8559955859918876213260) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114947084) (lf 891803990651093030) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 14093889002892771967038)) (node (node (lf 9346855575561) (lf 141302814277665) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879686289) (lf 693632412906897422) (lf 11879686289) (lf 11879686289)) (lf 14564368581) (lf 3211559)) (node (node (lf 1252047979033116695) (lf 738678859909857306) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 105015911276699) (lf 882786899012911124) (lf 105015911276699) (lf 105015911276699)) (lf 8523604059) (lf 3244399)) (node (node (lf 8117414157133615890572) (lf 7231754255613330292744) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 178125984563269) (lf 7305712378589747757082) (lf 178125984563269) (lf 178125984563269)) (lf 62129856700463) (lf 9371783744745506291740))) (node (node (node (lf 614415) (lf 8855337977568157040698) (lf 614415) (lf 614415)) (node (lf 8560118005452542083208) (lf 6567779557548658819084) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912858267791) (lf 891810590002561074) (lf 114912858267791) (lf 114912858267791)) (lf 3416479)) (node (node (lf 97316510998665) (lf 141296371875848) (lf 97316510998665) (lf 97316510998665)) (node (lf 11363464596172608667668) (lf 747675608435441678) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14430036119) (lf 3408193)) (node (node (lf 7896026205551489900678) (lf 1157552658589745188) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685058221) (lf 6567734527049943171094) (lf 12685058221) (lf 12685058221)) (lf 17114587295) (lf 3187075)) (node (node (lf 105014032031887) (lf 6567716504954852261896) (lf 105014032031887) (lf 105014032031887)) (node (lf 179226167279687) (lf 891797396802551834) (lf 179226167279687) (lf 179226167279687)) (lf 16980582581) (lf 9371765731446508404766))))) (node (node (node (node (node (lf 1204357) (lf 9371864810638310735902) (lf 1204357) (lf 1204357)) (node (lf 8191210140627843104910) (lf 7231817306008113594376) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 118211393151111) (lf 1044919783193903130) (lf 118211393151111) (lf 118211393151111)) (lf 138555109834932)) (node (node (lf 24740957921293) (lf 8855364999165921312826) (lf 24740957921293) (lf 24740957921293)) (node (lf 1532077) (lf 738667311950757900) (lf 1532077) (lf 1532077)) (node (lf 999913480378695822) (lf 97863917453362) (lf 999913480378695822) (lf 999913480378695822)) (lf 3383707)) (node (node (lf 10134659219) (lf 725164211797442572) (lf 10134659219) (lf 10134659219)) (node (lf 12148170917) (lf 7231925395697705566222) (lf 12148170917) (lf 12148170917)) (lf 5973401625) (lf 3547567)) (node (node (lf 84628054144109948558278664) (lf 1157532867514368038) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16980091037) (lf 693636814174634006) (lf 16980091037) (lf 16980091037)) (lf 761945) (lf 3506557))) (node (node (node (lf 11208302727) (lf 8855364989270316662824) (lf 11208302727) (lf 11208302727)) (node (lf 99517413531813) (lf 7305712368694143107080) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502125765) (lf 801730901813116964) (lf 119310502125765) (lf 119310502125765)) (lf 1693423836756377656)) (node (node (lf 7527046286980976582788) (lf 9372062992111659581512) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 846773498580074636) (lf 7305793435686459179020) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448465) (lf 108859033731142) (lf 14027448465) (lf 14027448465)) (lf 3211543)) (node (node (lf 1243039678521868309) (lf 882794047180668942) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12282388647) (lf 1044913186258354190) (lf 12282388647) (lf 12282388647)) (lf 16711884953) (lf 3293515)) (node (node (lf 50031738724379) (lf 1157533969039278148) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819226783) (lf 882787998524538902) (lf 12819226783) (lf 12819226783)) (lf 9445732885817342951584) (lf 8043492068447412797464))) (node (node (node (lf 1188989886728962057) (lf 9150395803058917769260) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 100066833784966) (lf 5682236762817187397644) (lf 100066833784966) (lf 100066833784966)) (node (lf 8560262138234951729288) (lf 90168141660196) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 69827243499579)) (node (node (lf 113811198713999) (lf 9372081013107238862932) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703087) (lf 6567707501054132387854) (lf 7583703087) (lf 7583703087)) (lf 51132995510293) (lf 3440927)) (node (node (lf 7822230218758660702340) (lf 1157515274254319638) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622761) (lf 7305712375291212873748) (lf 12416622761) (lf 12416622761)) (lf 14832853197) (lf 3514795)) (node (node (lf 15944730714125) (lf 141302814326888) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548449) (lf 738675008666370074) (lf 1548449) (lf 1548449)) (lf 136355079848104) (lf 8043537106642709839900))) (node (node (node (lf 110512261243017) (lf 9372026952319524274228) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402121) (lf 675616918106980364) (lf 128104447402121) (lf 128104447402121)) (node (lf 990906280989720716) (lf 91267652993062) (lf 990906280989720716) (lf 990906280989720716)) (lf 1056889)) (node (node (lf 26939175837705) (lf 666607520298729480) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 6567779558648170446862) (lf 1466419) (lf 1466419)) (lf 1777879) (lf 3457321)) (node (node (lf 100615985504407) (lf 891797397272313882) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124061) (lf 891794098267668500) (lf 4094124061) (lf 4094124061)) (lf 6375989279) (lf 3457393)) (node (node (lf 34636696870927) (lf 6124958618387998687240) (lf 34636696870927) (lf 34636696870927)) (node (lf 117111478853765) (lf 801725404254978074) (lf 117111478853765) (lf 117111478853765)) (lf 1648386740299874350) (lf 8855419025868775440412)))) (node (node (node (node (lf 10000343173) (lf 9372080983420424912926) (lf 10000343173) (lf 10000343173)) (node (lf 270365) (lf 693629116653715464) (lf 270365) (lf 270365)) (node (lf 117661570228358) (lf 84670583521306) (lf 117661570228358) (lf 117661570228358)) (lf 17114800343)) (node (node (lf 95117487743109) (lf 8043735281518988918842) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403915789) (lf 7231871351402665394188) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465225) (lf 97863917731890) (lf 5436465225) (lf 5436465225)) (lf 3293449)) (node (node (lf 10403111059) (lf 882782501436162060) (lf 10403111059) (lf 10403111059)) (node (lf 12685058213) (lf 801718806245687310) (lf 12685058213) (lf 12685058213)) (lf 8120901705) (lf 3293509)) (node (node (lf 84122774184073) (lf 141298384846886) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341791) (lf 747680006481952790) (lf 4228341791) (lf 4228341791)) (lf 1827033) (lf 3506559))) (node (node (node (lf 13355835527) (lf 9372062974519473537064) (lf 13355835527) (lf 13355835527)) (node (lf 98967590600869) (lf 801715508650328072) (lf 98967590600869) (lf 98967590600869)) (node (lf 119310502125705) (lf 882795694300626980) (lf 119310502125705) (lf 119310502125705)) (lf 2040025)) (node (node (lf 25840603766799) (lf 9298140910026889052236) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049777679) (lf 891789696999931916) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948553) (lf 108859839332422) (lf 16174948553) (lf 16174948553)) (lf 3424537)) (node (node (lf 117108257235091) (lf 1157552657113350158) (lf 117108257235091) (lf 117108257235091)) (node (lf 7010591510958326464662) (lf 675621316153491476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832853147) (lf 3391829)) (node (node (lf 87421711769747) (lf 108862456283206) (lf 87421711769747) (lf 87421711769747)) (node (lf 516145) (lf 891795197779296278) (lf 516145) (lf 516145)) (lf 62129453998121) (lf 6641602569237720039448))) (node (node (node (lf 92919001325703) (lf 9371864818334892130348) (lf 92919001325703) (lf 92919001325703)) (node (lf 22542605918217) (lf 639588117866725388) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486237360290627659) (lf 8560090982201348735014) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 14020102025498287898684)) (node (node (lf 113811198828687) (lf 9372026973210245202010) (lf 113811198828687) (lf 113811198828687)) (node (lf 7583703081) (lf 6567716508253387145230) (lf 7583703081) (lf 7583703081)) (lf 14564368581) (lf 3178789)) (node (node (lf 30238650343447) (lf 1157533965952270358) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 801722104914788372) (lf 16711622809) (lf 16711622809)) (lf 16980353237) (lf 3228009)) (node (node (lf 85837127663781805736280076) (lf 10805526636) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 7305658335394219212826) (lf 2105529) (lf 2105529)) (lf 62129722466349) (lf 7600842270470639566876))) (node (node (node (lf 7379454317793297612932) (lf 9371864823832450269238) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521160357) (lf 7231817308207136849932) (lf 128105521160357) (lf 128105521160357)) (node (lf 990906280989720716) (lf 7305793456577180106802) (lf 990906280989720716) (lf 990906280989720716)) (lf 2105593)) (node (node (lf 82209907429036952849072140) (lf 801729253485199368) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 102816485367955) (lf 8560027918612425900046) (lf 102816485367955) (lf 102816485367955)) (lf 14967038151) (lf 3506477)) (node (node (lf 118209782161559) (lf 88521021685786) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107765) (lf 1044916484659019796) (lf 8389107765) (lf 8389107765)) (lf 17114587355) (lf 3375481)) (node (node (lf 52231030431767) (lf 639585922064695304) (lf 52231030431767) (lf 52231030431767)) (node (lf 112163609419908) (lf 882790196608270362) (lf 112163609419908) (lf 112163609419908)) (lf 111225898279995991730552880) (lf 9372026939125384740892)))) (node (node (node (node (lf 11074117765) (lf 7600896320263237877800) (lf 11074117765) (lf 11074117765)) (node (lf 1319069) (lf 738665110645800968) (lf 1319069) (lf 1319069)) (node (lf 57729259987013) (lf 747687703063347236) (lf 57729259987013) (lf 57729259987013)) (lf 17047683286)) (node (node (lf 112711552868493) (lf 9371927876426256826426) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238059478307602444) (lf 747674511339733004) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7583965261) (lf 107759387885636) (lf 7583965261) (lf 7583965261)) (lf 3457297)) (node (node (lf 1269907) (lf 141296640311308) (lf 1269907) (lf 1269907)) (node (lf 31339772796967) (lf 8560172033800502018062) (lf 31339772796967) (lf 31339772796967)) (lf 14564384969) (lf 3227975)) (node (node (lf 7969822190145161576584) (lf 91270270631974) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341855) (lf 801723202010497046) (lf 8523341855) (lf 8523341855)) (lf 1810649) (lf 6641602564839673528336))) (node (node (node (lf 7305658333200028598407) (lf 6862999537914772619308) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368103) (lf 891787497976676360) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 891802894360690724) (lf 128107668906181) (lf 128107668906181)) (lf 16712016057)) (node (node (lf 5301854223) (lf 8855419053356566134862) (lf 5301854223) (lf 5301854223)) (node (lf 12819226791) (lf 76973062307852) (lf 12819226791) (lf 12819226791)) (node (lf 14430150803) (lf 8188166218) (lf 14430150803) (lf 14430150803)) (lf 3375389)) (node (node (lf 99516071190661) (lf 141296774627342) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120639541) (lf 7305604288900155785236) (lf 8120639541) (lf 8120639541)) (lf 6241869901) (lf 3359067)) (node (node (lf 120409073885339) (lf 141300532625478) (lf 120409073885339) (lf 120409073885339)) (node (lf 96718788214909369626001440) (lf 82471560249366) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1621361843598065704) (lf 9371864807339775852568))) (node (node (node (lf 92918464454789) (lf 9371864819434403758126) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112224777) (lf 6567707499954620760076) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710733) (lf 882796791396335654) (lf 59928551710733) (lf 59928551710733)) (lf 14093889002893577404478)) (node (node (lf 927837191354318991) (lf 9372081028500401651824) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879702673) (lf 6567734522651896659982) (lf 11879702673) (lf 11879702673)) (lf 1745093) (lf 3309861)) (node (node (lf 1252030385236410391) (lf 141297311383574) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 103916399648923) (lf 8560172037099036901396) (lf 103916399648923) (lf 103916399648923)) (lf 16980353181) (lf 3195245)) (node (node (lf 6936696433977169445004) (lf 5682227753418909384712) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445588753034933305504) (lf 747682207921127450) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1639378441399271468) (lf 9371765730346996776988))) (node (node (node (lf 221197) (lf 9372026953419035902006) (lf 221197) (lf 221197)) (node (lf 6789194545579406164104) (lf 693631315676971020) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 61029271330891) (lf 882803390882021426) (lf 61029271330891) (lf 61029271330891)) (lf 3252619)) (node (node (lf 97316511015053) (lf 88519813447688) (lf 97316511015053) (lf 97316511015053)) (node (lf 102266796662930) (lf 6567788565847425204238) (lf 102266796662930) (lf 102266796662930)) (lf 14430036119) (lf 3359035)) (node (node (lf 7895918115861830975622) (lf 801730904430362660) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685107373) (lf 81372048621588) (lf 12685107373) (lf 12685107373)) (lf 14967038111) (lf 3473785)) (node (node (lf 86441664369572614550798350) (lf 666607516607741960) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 47834058006599) (lf 8560181047596826542106) (lf 47834058006599) (lf 47834058006599)) (lf 1153054011328954544) (lf 8043555122140730982430)))) (node (node (node (node (lf 13221798021) (lf 7527172394363048755240) (lf 13221798021) (lf 13221798021)) (node (lf 1315079681447624741) (lf 7231871349203642138632) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729259970569) (lf 801730898591891492) (lf 57729259970569) (lf 57729259970569)) (lf 17047404726)) (node (node (lf 918820095555379332) (lf 8855365006862502707272) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11611185293) (lf 801717704452358156) (lf 11611185293) (lf 11611185293)) (node (lf 7583965201) (lf 107760327688260) (lf 7583965201) (lf 7583965201)) (lf 3195157)) (node (node (lf 46731190542357) (lf 1157507577135939598) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639155) (lf 8560181040999756775438) (lf 12416639155) (lf 12416639155)) (lf 16711885013) (lf 3408201)) (node (node (lf 32437673631771) (lf 97867340005426) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325179) (lf 801723205231722518) (lf 17114325179) (lf 17114325179)) (lf 1777873) (lf 9372026932528314974224))) (node (node (node (lf 40134926016521) (lf 7822230229749414133804) (lf 40134926016521) (lf 40134926016521)) (node (lf 100617059377319) (lf 74774978576392) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906121) (lf 90168141365284) (lf 128107668906121) (lf 128107668906121)) (lf 8389615707)) (node (node (lf 96216999387271) (lf 9298239990318203011150) (lf 96216999387271) (lf 96216999387271)) (node (lf 855780697969049742) (lf 1044912087552032780) (lf 855780697969049742) (lf 855780697969049742)) (lf 14363033746) (lf 3490077)) (node (node (lf 117108525670533) (lf 141297177165844) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639157) (lf 738671710131486740) (lf 12416639157) (lf 12416639157)) (lf 8389369933) (lf 3408225)) (node (node (lf 981886983952629915) (lf 17247879242) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564833) (lf 7305649328194964455450) (lf 1564833) (lf 1564833)) (lf 136904835670185) (lf 6641539521041959993372))) (node (node (node (lf 110512261111941) (lf 9372080992216517935150) (lf 110512261111941) (lf 110512261111941)) (node (lf 92919941079177) (lf 666609718852222988) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114897932) (lf 891803993872318502) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140754602934462)) (node (node (lf 26939175854093) (lf 17247862817) (lf 26939175854093) (lf 26939175854093)) (node (lf 16174686381) (lf 8559982882616152113166) (lf 16174686381) (lf 16174686381)) (lf 14832804037) (lf 3227943)) (node (node (lf 87421443301523) (lf 747686059164614682) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819325083) (lf 891794095046443028) (lf 12819325083) (lf 12819325083)) (lf 6376054863) (lf 3285391)) (node (node (lf 1302559) (lf 630578719588712456) (lf 1302559) (lf 1302559)) (node (lf 178126521434181) (lf 801725401033752602) (lf 178126521434181) (lf 178126521434181)) (lf 69826438094895) (lf 8043681221830785957916))) (node (node (node (lf 614427) (lf 8043699252721969889338) (lf 614427) (lf 614427)) (node (lf 8560118009301034123400) (lf 7231862344203410636812) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 122609439662223) (lf 891810590136778802) (lf 122609439662223) (lf 122609439662223)) (lf 3449251)) (node (node (lf 114910844559497) (lf 88519813840904) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416622771) (lf 8560036925811680657422) (lf 12416622771) (lf 12416622771)) (lf 1777753) (lf 3440961)) (node (node (lf 7896026205551422750854) (lf 141298250907684) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058205) (lf 7231817313704694988822) (lf 12685058205) (lf 12685058205)) (lf 778333) (lf 3219847)) (node (node (lf 122606218076303) (lf 675614719083724808) (lf 122606218076303) (lf 122606218076303)) (node (lf 179226167328839) (lf 1044919782925221914) (lf 179226167328839) (lf 179226167328839)) (lf 16711852213) (lf 8043618172535514284062))))) (node (node (node (node (node (lf 1204359) (lf 9298140884738121613342) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843072142) (lf 7305604282303086018568) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117661570236615) (lf 1044919784133427226) (lf 117661570236615) (lf 117661570236615)) (lf 16644735156)) (node (node (lf 42333143965709) (lf 9150512904345811009594) (lf 42333143965709) (lf 42333143965709)) (node (lf 1532079) (lf 738667312084975628) (lf 1532079) (lf 1532079)) (node (lf 122059683840142) (lf 97864722759730) (lf 122059683840142) (lf 122059683840142)) (lf 3178761)) (node (node (lf 10403094675) (lf 747686058225090572) (lf 10403094675) (lf 10403094675)) (node (lf 12148170901) (lf 7305712371992677990414) (lf 12148170901) (lf 12148170901)) (lf 5973385289) (lf 3178821)) (node (node (lf 84628054252200188107210772) (lf 891803996489564198) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564735) (lf 738672807227195414) (lf 1564735) (lf 1564735)) (lf 1056861) (lf 3359103))) (node (node (node (lf 13355786375) (lf 9150512894450206359592) (lf 13355786375) (lf 13355786375)) (node (lf 95119098552453) (lf 801715505429102600) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595147973) (lf 882795691884707876) (lf 128106595147973) (lf 128106595147973)) (lf 13872528070709319761976)) (node (node (lf 1171471) (lf 9372081006510169096264) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 882782497745174540) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 108859839037510) (lf 14027432137) (lf 14027432137)) (lf 3277079)) (node (node (lf 1243039680132481045) (lf 1157533965415399438) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12282388631) (lf 1044913187063660558) (lf 12282388631) (lf 12282388631)) (lf 1794139) (lf 3391821)) (node (node (lf 6107160603) (lf 1157552660737228868) (lf 6107160603) (lf 6107160603)) (node (lf 17114325167) (lf 891795194558070806) (lf 17114325167) (lf 17114325167)) (lf 1908841) (lf 6641584554839210524696))) (node (node (node (lf 84122371432583) (lf 9371756731943835041836) (lf 84122371432583) (lf 84122371432583)) (node (lf 100067236438150) (lf 6051171644292049518604) (lf 100067236438150) (lf 100067236438150)) (node (lf 8560262142083443769480) (lf 7231925408891845099558) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8255135803)) (node (node (lf 96217938911367) (lf 9372026971011221946454) (lf 96217938911367) (lf 96217938911367)) (node (lf 3288702993) (lf 7305577264003856629774) (lf 3288702993) (lf 3288702993)) (lf 12544200349672429617172) (lf 3473695)) (node (node (lf 7822230220957683957892) (lf 1157516373765963798) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622745) (lf 801722102498869268) (lf 12416622745) (lf 12416622745)) (lf 16980353243) (lf 3539297)) (node (node (lf 51129237020685) (lf 127554154348648) (lf 51129237020685) (lf 51129237020685)) (node (lf 2105533) (lf 738675009471676442) (lf 2105533) (lf 2105533)) (lf 1117024664621220008) (lf 6641602571436743295004))) (node (node (node (lf 6198790635083801870468) (lf 9372080995515052818484) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121808009) (lf 6051225687487578062860) (lf 97318121808009) (lf 97318121808009)) (node (lf 114362968211596) (lf 1044926381203193894) (lf 114362968211596) (lf 114362968211596)) (lf 1056881)) (node (node (lf 44531361882121) (lf 1157506477221642248) (lf 44531361882121) (lf 44531361882121)) (node (lf 3691421747) (lf 7231862345302922264590) (lf 3691421747) (lf 3691421747)) (lf 14564384919) (lf 3375405)) (node (node (lf 118208171548823) (lf 1157533966220705818) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107771) (lf 1044916484390338580) (lf 8389107771) (lf 8389107771)) (lf 8523603999) (lf 3482023)) (node (node (lf 52228882915343) (lf 6567680476157833232392) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747289221) (lf 7305793443383040573466) (lf 117111747289221) (lf 117111747289221)) (lf 1974385) (lf 9150566931048665137180)))) (node (node (node (node (lf 11074084997) (lf 6641602578033813061672) (lf 11074084997) (lf 11074084997)) (node (lf 270361) (lf 693629117593239560) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 6567788577942053109796) (lf 1646665) (lf 1646665)) (lf 17114800311)) (node (node (lf 112709673787525) (lf 8855419042361449857082) (lf 112709673787525) (lf 112709673787525)) (node (lf 11068316686594672459788) (lf 7305658327697637818380) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7583965263) (lf 97864723054642) (lf 7583965263) (lf 7583965263)) (lf 3326217)) (node (node (lf 12013723795) (lf 88520081883148) (lf 12013723795) (lf 12013723795)) (node (lf 12148056213) (lf 801718806379905038) (lf 12148056213) (lf 12148056213)) (lf 5973286937) (lf 3342661)) (node (node (lf 6789122479188201341064) (lf 1157552658723962918) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8523341883) (lf 747680009703178262) (lf 8523341883) (lf 8523341883)) (lf 1827025) (lf 3539327))) (node (node (node (lf 11208417415) (lf 9372080988917983051816) (lf 11208417415) (lf 11208417415)) (node (lf 94569275629700) (lf 882780298721918984) (lf 94569275629700) (lf 94569275629700)) (node (lf 128106595147913) (lf 882795695105933348) (lf 128106595147913) (lf 128106595147913)) (lf 16712016089)) (node (node (lf 43432789811215) (lf 9372026965513663807564) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702695) (lf 8560181039900245147660) (lf 11879702695) (lf 11879702695)) (node (lf 14027399313) (lf 127550597431370) (lf 14027399313) (lf 14027399313)) (lf 3473689)) (node (node (lf 99516339626131) (lf 141296774512654) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655833) (lf 6051225691885624573972) (lf 3825655833) (lf 3825655833)) (lf 14967070875) (lf 3424597)) (node (node (lf 102815008792731) (lf 141300532330566) (lf 102815008792731) (lf 102815008792731)) (node (lf 499761) (lf 82470620446742) (lf 499761) (lf 499761)) (lf 66527500509225) (lf 7822194189957278826520))) (node (node (node (lf 110511187370119) (lf 9372026947921477763116) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112241189) (lf 8559928838321111941132) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 801732000385220646) (lf 1679437) (lf 1679437)) (lf 16980353213)) (node (node (lf 783713206245908614) (lf 9372081016405773746266) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7583703057) (lf 675618017618608142) (lf 7583703057) (lf 7583703057)) (lf 1777877) (lf 3195173)) (node (node (lf 47830836387863) (lf 88520752971798) (lf 47830836387863) (lf 47830836387863)) (node (lf 67623924949019) (lf 801722105720094740) (lf 67623924949019) (lf 67623924949019)) (lf 14832803997) (lf 3309929)) (node (node (lf 85837127663781805736230924) (lf 17247977580) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1450145) (lf 747682205505208346) (lf 1450145) (lf 1450145)) (lf 68726792233005) (lf 6862999529118679597084))) (node (node (node (lf 7379454317793767399558) (lf 9371873831031705026614) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447385737) (lf 7305604284502109274124) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695823) (lf 882803388466102322) (lf 1695823) (lf 1695823)) (lf 2105585)) (node (node (lf 82209907429036952849072136) (lf 1157532865501102088) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 102266796671155) (lf 738668411462385678) (lf 102266796671155) (lf 102266796671155)) (lf 1827031) (lf 3391797)) (node (node (lf 100615985488007) (lf 141297579819034) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107757) (lf 1044916484793237524) (lf 8389107757) (lf 8389107757)) (lf 14967070879) (lf 3408249)) (node (node (lf 86440483642843358226989070) (lf 6567707497755597504520) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 116561655931012) (lf 882790196742488090) (lf 116561655931012) (lf 116561655931012)) (lf 111225898279994892218925104) (lf 9372080982320913285148)))) (node (node (node (node (lf 13221601413) (lf 8043618178033072422952) (lf 13221601413) (lf 13221601413)) (node (lf 1319065) (lf 738665113061720072) (lf 1319065) (lf 1319065)) (node (lf 40136939708425) (lf 747687705479266340) (lf 40136939708425) (lf 40136939708425)) (lf 17047683254)) (node (node (lf 95118293049477) (lf 9150666026733141884986) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686309) (lf 747674512145039372) (lf 11879686309) (lf 11879686309)) (node (lf 5436448785) (lf 107759522103364) (lf 5436448785) (lf 5436448785)) (lf 3490065)) (node (node (lf 1466515) (lf 88520082276364) (lf 1466515) (lf 1466515)) (node (lf 34638307680295) (lf 882783599672721422) (lf 34638307680295) (lf 34638307680295)) (lf 16711885015) (lf 3260743)) (node (node (lf 7969822190145161560200) (lf 141298385240102) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325111) (lf 8560090973405255712790) (lf 12819325111) (lf 12819325111)) (lf 1810641) (lf 9371765723749927010320))) (node (node (node (lf 1122313) (lf 7379508371979579588652) (lf 1122313) (lf 1122313)) (node (lf 161631296618535) (lf 8560181037701221892104) (lf 161631296618535) (lf 161631296618535)) (node (lf 119310502109321) (lf 1044925280483360804) (lf 119310502109321) (lf 119310502109321)) (lf 8523849851)) (node (node (lf 5301985295) (lf 9298140911126400680014) (lf 5301985295) (lf 5301985295)) (node (lf 11745419407) (lf 76974001831948) (lf 11745419407) (lf 11745419407)) (node (lf 14698586259) (lf 8188182602) (lf 14698586259) (lf 14698586259)) (lf 3391773)) (node (node (lf 117108257235077) (lf 1157507577538592788) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825541145) (lf 693635711441780756) (lf 3825541145) (lf 3825541145)) (lf 6241869853) (lf 3391835)) (node (node (lf 120409073901723) (lf 141300532723782) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564861) (lf 82471560265750) (lf 1564861) (lf 1564861)) (lf 136905372803273) (lf 9372026936926361485336))) (node (node (node (lf 110510650499205) (lf 9298086850338686091310) (lf 110510650499205) (lf 110510650499205)) (node (lf 89464347826477860678565896) (lf 7231790286609372577804) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 59928551661581) (lf 8560172046994641551398) (lf 59928551661581) (lf 59928551661581)) (lf 14093889002893577273406)) (node (node (lf 927837191354310790) (lf 9372081032898448162936) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16174686383) (lf 7231817309306648477710) (lf 16174686383) (lf 16174686383)) (lf 14295802005) (lf 3326245)) (node (node (lf 1252047977422454807) (lf 141297311399958) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685107355) (lf 882786898073387028) (lf 12685107355) (lf 12685107355)) (lf 1826911) (lf 3244397)) (node (node (lf 8117414157133615939732) (lf 6051162634893771505672) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613893) (lf 747682208726433818) (lf 1613893) (lf 1613893)) (lf 69826572574799) (lf 8043618171436002656284))) (node (node (node (lf 614413) (lf 9372062982216054931510) (lf 614413) (lf 614413)) (node (lf 8560118009301034123428) (lf 693631315811188748) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 61028197556239) (lf 891810587720859698) (lf 61028197556239) (lf 61028197556239)) (lf 3318163)) (node (node (lf 97316511015049) (lf 1157552656710696968) (lf 97316511015049) (lf 97316511015049)) (node (lf 1482805) (lf 7231871352502177021966) (lf 1482805) (lf 1482805)) (lf 1761431) (lf 3350935)) (node (node (lf 7896026205551489900690) (lf 891802896977936420) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12685107357) (lf 81372048637972) (lf 12685107357) (lf 12685107357)) (lf 17114587343) (lf 3506553)) (node (node (lf 86441664369572614550765582) (lf 8559955857719852957704) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1468220762757857351) (lf 891797395863027738) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1007667) (lf 6862999530218191224862)))) (node (node (node (node (lf 7231862348606289805445) (lf 7600959370658021179432) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 160531650773029) (lf 747672309900558344) (lf 160531650773029) (lf 160531650773029)) (node (lf 99135754527527676485877768) (lf 8560090981101837107236) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 2039929)) (node (node (lf 918828891648401540) (lf 9150512912042392404040) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12684992653) (lf 8560090967907697573900) (lf 12684992653) (lf 12684992653)) (node (lf 14027448525) (lf 107760327704644) (lf 14027448525) (lf 14027448525)) (lf 3277077)) (node (node (lf 46732801155093) (lf 725164211931660302) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639143) (lf 891790799732785166) (lf 12416639143) (lf 12416639143)) (lf 14564368537) (lf 3457353)) (node (node (lf 50029859676187) (lf 141299190153266) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292335) (lf 7305793441184017317910) (lf 12819292335) (lf 12819292335)) (lf 2105561) (lf 9372080975723843518480))) (node (node (node (lf 40134926082057) (lf 7896017206044386557996) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196615) (lf 1044909888528777224) (lf 96218610196615) (lf 96218610196615)) (node (lf 8560262142083443769540) (lf 1044925280886259748) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8389615675)) (node (node (lf 113809185431687) (lf 9372026966613175435342) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288719405) (lf 76974002110476) (lf 3288719405) (lf 3288719405)) (lf 14631469202) (lf 3522845)) (node (node (lf 117110136348821) (lf 141297177182228) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639145) (lf 747678906970325012) (lf 12416639145) (lf 12416639145)) (lf 6241755165) (lf 3440993)) (node (node (lf 981886983818403986) (lf 10805526602) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2105535) (lf 738675006250450970) (lf 2105535) (lf 2105535)) (lf 136355549880520) (lf 6862900449926877265948))) (node (node (node (lf 92919001391241) (lf 9371765743541136310324) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447402149) (lf 6051207673089068548108) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724033677) (lf 1044926379994988582) (lf 114912724033677) (lf 114912724033677)) (lf 2105473)) (node (node (lf 44531361898509) (lf 10805583994) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879653521) (lf 693632415188598798) (lf 11879653521) (lf 11879653521)) (lf 14295802005) (lf 3260711)) (node (node (lf 100615582834835) (lf 801729254693158938) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824091) (lf 8560181044298291658772) (lf 12550824091) (lf 12550824091)) (lf 8523604055) (lf 3375473)) (node (node (lf 17044242358287) (lf 8559919828922833928200) (lf 17044242358287) (lf 17044242358287)) (node (lf 178126521466949) (lf 8560090975604278968346) (lf 178126521466949) (lf 178126521466949)) (lf 1648386740367253582) (lf 8043699236229295472668))) (node (node (node (lf 1155085) (lf 9298077849736501100602) (lf 1155085) (lf 1155085)) (node (lf 8560118009301034107016) (lf 7305649320498383061004) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 122059751022790) (lf 891810590942085170) (lf 122059751022790) (lf 122059751022790)) (lf 3482023)) (node (node (lf 7674638256168252850316) (lf 1157506477490077708) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915996995749) (lf 747675610717143054) (lf 103915996995749) (lf 103915996995749)) (lf 5973401685) (lf 3473729)) (node (node (lf 1253401) (lf 141298250924068) (lf 1253401) (lf 1253401)) (node (lf 16980091061) (lf 7305604289999667413014) (lf 16980091061) (lf 16980091061)) (lf 778329) (lf 3391869)) (node (node (lf 122606218043535) (lf 6051225685288554807304) (lf 122606218043535) (lf 122606218043535)) (node (lf 118211393167559) (lf 84669643702298) (lf 118211393167559) (lf 118211393167559)) (lf 16980287669) (lf 9297996769550045495326))))) (node (node (node (node (node (lf 9798992004) (lf 9371927861033094037534) (lf 9798992004) (lf 9798992004)) (node (lf 1318945) (lf 693629114372014088) (lf 1318945) (lf 1318945)) (node (lf 113263121064070) (lf 84669778198554) (lf 113263121064070) (lf 113263121064070)) (lf 16913170612)) (node (node (lf 42334217805837) (lf 9298086856935755857978) (lf 42334217805837) (lf 42334217805837)) (node (lf 12483674284) (lf 738667312890281996) (lf 12483674284) (lf 12483674284)) (node (lf 1712209) (lf 1044932977467654194) (lf 1712209) (lf 1712209)) (lf 3211529)) (node (node (lf 12013707411) (lf 801729253753634828) (lf 12013707411) (lf 12013707411)) (node (lf 12416622757) (lf 801718803963985934) (lf 12416622757) (lf 12416622757)) (lf 8120901717) (lf 3195205)) (node (node (lf 84628054252200188107210760) (lf 1157533967026012198) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341815) (lf 738672809643114518) (lf 4228341815) (lf 4228341815)) (lf 106390194915959185433296928) (lf 3383707))) (node (node (node (lf 10134610055) (lf 9298239969427482083368) (lf 10134610055) (lf 10134610055)) (node (lf 99517145063557) (lf 8560090965708674318344) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107132035271) (lf 8560172045895129923620) (lf 128107132035271) (lf 128107132035271)) (lf 13872528070709319761976)) (node (node (lf 2080514063) (lf 9371873843126332932172) (lf 2080514063) (lf 2080514063)) (node (lf 61026184060967) (lf 8560172032700990390284) (lf 61026184060967) (lf 61026184060967)) (node (lf 16174948557) (lf 1044943973389238342) (lf 16174948557) (lf 16174948557)) (lf 3326231)) (node (node (lf 86321931657363) (lf 88520216100878) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819292327) (lf 78073513738254) (lf 12819292327) (lf 12819292327)) (lf 67626072629275) (lf 3457357)) (node (node (lf 50031738740763) (lf 141300398391364) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325151) (lf 8560181045397803286550) (lf 17114325151) (lf 17114325151)) (lf 66528037642313) (lf 7379454317788934766616))) (node (node (node (lf 92918464454791) (lf 9371765739143089799212) (lf 92918464454791) (lf 92918464454791)) (node (lf 1384489) (lf 6124958620587021942796) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443753096) (lf 7305712385186817523750) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2072701)) (node (node (lf 113810124955783) (lf 9372081014206750490710) (lf 113810124955783) (lf 113810124955783)) (node (lf 7583703085) (lf 666610818363850766) (lf 7583703085) (lf 7583703085)) (lf 1531274456747122708) (lf 3490079)) (node (node (lf 7822230220957885309060) (lf 801729254424723478) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622837) (lf 8560090972305744085012) (lf 16711622837) (lf 16711622837)) (lf 14832853149) (lf 3178857)) (node (node (lf 85835946946058649289785356) (lf 141302814425192) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1515697) (lf 6567788572444494970906) (lf 1515697) (lf 1515697)) (lf 68727060930637) (lf 6862963500321660567580))) (node (node (node (lf 7379382255801213173892) (lf 8043618185729653817398) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289445) (lf 6125012663782550487052) (lf 128104984289445) (lf 128104984289445)) (node (lf 120960239378572) (lf 91267653271590) (lf 120960239378572) (lf 120960239378572)) (lf 2105599)) (node (node (lf 82208726765350394861289480) (lf 1157507576733286408) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 102816619602099) (lf 7305649321597894688782) (lf 102816619602099) (lf 102816619602099)) (lf 14564384967) (lf 3391789)) (node (node (lf 100615582834823) (lf 88521021407258) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094074925) (lf 81371243036692) (lf 4094074925) (lf 4094074925)) (lf 14967070935) (lf 3506545)) (node (node (lf 34636696838159) (lf 639585918843469832) (lf 34636696838159) (lf 34636696838159)) (node (lf 116561924391109) (lf 882790194326568986) (lf 116561924391109) (lf 116561924391109)) (lf 62129856946281) (lf 9298140883638609985564)))) (node (node (node (node (lf 13221568645) (lf 9371765736944066543656) (lf 13221568645) (lf 13221568645)) (node (lf 270353) (lf 6567779555349635563528) (lf 270353) (lf 270353)) (node (lf 44535120453701) (lf 7231871364596804927524) (lf 44535120453701) (lf 44535120453701)) (lf 16711868599)) (node (node (lf 95118293082253) (lf 9150566947541339553850) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532865974057410572) (lf 747674508923813900) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5436465169) (lf 891820483325509700) (lf 5436465169) (lf 5436465169)) (lf 3408145)) (node (node (lf 1237139) (lf 1157552656979132428) (lf 1237139) (lf 1237139)) (node (lf 6936804533563976614036) (lf 801718807185211406) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8120901657) (lf 3162439)) (node (node (lf 7969714099905612644488) (lf 141298385125414) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228309023) (lf 7231925400095752077334) (lf 4228309023) (lf 4228309023)) (lf 2105567) (lf 8043483056850111528976))) (node (node (node (lf 13355901063) (lf 6641611587432091074604) (lf 13355901063) (lf 13355901063)) (node (lf 98967322140804) (lf 8560172030501967134728) (lf 98967322140804) (lf 98967322140804)) (node (lf 128107132035269) (lf 891802891139465252) (lf 128107132035269) (lf 128107132035269)) (lf 16712016057)) (node (node (lf 43433863553039) (lf 9372062994310682837068) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702671) (lf 891789700221157388) (lf 11879702671) (lf 11879702671)) (node (lf 16174948497) (lf 127550731649098) (lf 16174948497) (lf 16174948497)) (lf 3490073)) (node (node (lf 117108525670547) (lf 141296774529038) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639543) (lf 6567734525950431543316) (lf 8120639543) (lf 8120639543)) (lf 122060556427418) (lf 3359063)) (node (node (lf 102814874558611) (lf 1157552660871446598) (lf 102814874558611) (lf 102814874558611)) (node (lf 466993) (lf 82471559970838) (lf 466993) (lf 466993)) (lf 1621361844068098120) (lf 9371765728147973521432))) (node (node (node (lf 110512261111943) (lf 9372080991117006307372) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727649128487) (lf 639588121087950860) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551710789) (lf 801732000519438374) (lf 59928551710789) (lf 59928551710789)) (lf 140754468700348)) (node (node (lf 927828394321764486) (lf 9298276037806919712880) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879702701) (lf 6051225688587089690638) (lf 11879702701) (lf 11879702701)) (lf 14832804037) (lf 3227941)) (node (node (lf 47832447000599) (lf 141297311105046) (lf 47832447000599) (lf 47832447000599)) (node (lf 11584834534455804051482) (lf 7305793440084505690132) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 16980353229) (lf 3342697)) (node (node (lf 86322065875085) (lf 17247977582) (lf 86322065875085) (lf 86322065875085)) (node (lf 2105521) (lf 8560036932408750424090) (lf 2105521) (lf 2105521)) (lf 1639378441600868428) (lf 8043591149838238384156))) (node (node (node (lf 7379454317793767399556) (lf 9371900852629469298742) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104984289417) (lf 693631313395269644) (lf 128104984289417) (lf 128104984289417)) (node (lf 61028197556295) (lf 8560172053591711318066) (lf 61028197556295) (lf 61028197556295)) (lf 3187075)) (node (node (lf 82209907429036952849055752) (lf 891801246032773128) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 100067639189650) (lf 738668411596603406) (lf 100067639189650) (lf 100067639189650)) (lf 14967038103) (lf 3424565)) (node (node (lf 118209782210711) (lf 141297579835418) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107741) (lf 1044916485598543892) (lf 8389107741) (lf 8389107741)) (lf 14967038159) (lf 3424633)) (node (node (lf 86441664234464075638292494) (lf 7231790284410349322248) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 116561924366468) (lf 882790197547794458) (lf 116561924366468) (lf 116561924366468)) (lf 132506789224625) (lf 6641602572536254922782)))) (node (node (node (node (lf 11074183301) (lf 8855274917277769089064) (lf 11074183301) (lf 11074183301)) (node (lf 1319057) (lf 738665113867026440) (lf 1319057) (lf 1319057)) (node (lf 57729796874311) (lf 7231925407792333471780) (lf 57729796874311) (lf 57729796874311)) (lf 139654621479094)) (node (node (lf 112711552966797) (lf 9372026955618059157562) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686285) (lf 7231925394598193938444) (lf 11879686285) (lf 11879686285)) (node (lf 7583965257) (lf 107760327409732) (lf 7583965257) (lf 7583965257)) (lf 3522833)) (node (node (lf 1220629) (lf 141296640409612) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 882783600478027790) (lf 30239992635415) (lf 30239992635415)) (lf 14564384921) (lf 3293511)) (node (node (lf 1269787) (lf 891810593559330866) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 801723204292198422) (lf 12819325103) (lf 12819325103)) (lf 2105565) (lf 8043618164838932889616))) (node (node (node (lf 22541666230281) (lf 7527082324569524437036) (lf 22541666230281) (lf 22541666230281)) (node (lf 161631833489447) (lf 891787501197901832) (lf 161631833489447) (lf 161631833489447)) (node (lf 128106595131529) (lf 90167201841188) (lf 128106595131529) (lf 128106595131529)) (lf 69827377979483)) (node (node (lf 43433863667727) (lf 9371927887421373104206) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819226767) (lf 1044912086612508684) (lf 12819226767) (lf 12819226767)) (node (lf 14631485652) (lf 127551536988264) (lf 14631485652) (lf 14631485652)) (lf 3440925)) (node (node (lf 117110136316053) (lf 88520618754068) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639529) (lf 693635714663006228) (lf 8120639529) (lf 8120639529)) (lf 8389369941) (lf 3318163)) (node (node (lf 837756402579759250) (lf 141302814277706) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564857) (lf 6567779565245240213530) (lf 1564857) (lf 1564857)) (lf 136905372803241) (lf 9372080980121890029592))) (node (node (node (lf 92919001325701) (lf 8855419035764380090414) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121824421) (lf 7305577262904345001996) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344237589254090412032012) (lf 882796794617561126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 115457138711704186097745982)) (node (node (lf 1187857) (lf 141296371245064) (lf 1187857) (lf 1187857)) (node (lf 11879686313) (lf 7305604285601620901902) (lf 11879686313) (lf 11879686313)) (lf 1745045) (lf 3162407)) (node (node (lf 1252047979033067543) (lf 88520753365014) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819325107) (lf 882786898207604756) (lf 12819325107) (lf 12819325107)) (lf 6376087631) (lf 3342701)) (node (node (lf 8117414157133615939724) (lf 6567671468958578475016) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 46734412161093) (lf 7231925402294775332890) (lf 46734412161093) (lf 46734412161093)) (lf 69826572574767) (lf 9297996768450533867548))) (node (node (node (lf 221199) (lf 9372080996614564446262) (lf 221199) (lf 221199)) (node (lf 8560081976655523119240) (lf 693631316616495116) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 61028197523471) (lf 8560181060790966075442) (lf 61028197523471) (lf 61028197523471)) (lf 3350935)) (node (node (lf 114908697059465) (lf 141296371859464) (lf 114908697059465) (lf 114908697059465)) (node (lf 29140480991253) (lf 7305658328797149446158) (lf 29140480991253) (lf 29140480991253)) (lf 14967038151) (lf 3375425)) (node (node (lf 7896026202252887867526) (lf 90170758610980) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091067) (lf 6051225692985136201750) (lf 16980091067) (lf 16980091067)) (lf 14966972575) (lf 3539321)) (node (node (lf 87421577519247) (lf 666607519828967432) (lf 87421577519247) (lf 87421577519247)) (node (lf 179225630408775) (lf 891797395997245466) (lf 179225630408775) (lf 179225630408775)) (lf 16980582613) (lf 8043591150937750011934)))) (node (node (node (node (lf 9597689991) (lf 9371846801737359360040) (lf 9597689991) (lf 9597689991)) (node (lf 160532187643941) (lf 747672313121783816) (lf 160532187643941) (lf 160532187643941)) (node (lf 99135754527527676485861384) (lf 801730900873592868) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1693423836756508760)) (node (node (lf 918828892453732493) (lf 9298239987019668127816) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318390243469) (lf 801717706734059532) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448521) (lf 1044943972181033030) (lf 14027448521) (lf 14027448521)) (lf 3326229)) (node (node (lf 46732801187861) (lf 801729253887852558) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841255) (lf 1044913185855455246) (lf 105015642841255) (lf 105015642841255)) (lf 16711885001) (lf 3162443)) (node (node (lf 3959660571) (lf 1157552659529269298) (lf 3959660571) (lf 3959660571)) (node (lf 12819292319) (lf 882787995303313430) (lf 12819292319) (lf 12819292319)) (lf 2105553) (lf 8043483061248158040088))) (node (node (node (lf 1188972293469110281) (lf 8043591158634331406380) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 100067236446375) (lf 74774978854920) (lf 100067236446375) (lf 100067236446375)) (node (lf 7969930299079227113608) (lf 90167336337444) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 68727731871803)) (node (node (lf 96217938927759) (lf 9372081009808703979598) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288719401) (lf 76974002126860) (lf 3288719401) (lf 3288719401)) (lf 14631485586) (lf 3359007)) (node (node (lf 7822122132367603810436) (lf 725164212468531222) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639129) (lf 747678910191550484) (lf 12416639129) (lf 12416639129)) (lf 8389369885) (lf 3473761)) (node (node (lf 981886983952621714) (lf 17247977546) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1548473) (lf 8560027925209495666714) (lf 1548473) (lf 1548473)) (lf 136355549880488) (lf 8043492070646436053020))) (node (node (node (lf 110511187435657) (lf 8043618184630142189620) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289447) (lf 6567716507153875517452) (lf 128104984289447) (lf 128104984289447)) (node (lf 121509793800333) (lf 91266713468966) (lf 121509793800333) (lf 121509793800333)) (lf 1056895)) (node (node (lf 26939175854089) (lf 1157502079175065608) (lf 26939175854089) (lf 26939175854089)) (node (lf 16174686377) (lf 693632415322816526) (lf 16174686377) (lf 16174686377)) (lf 1761367) (lf 3309863)) (node (node (lf 118207768879251) (lf 882794047985975322) (lf 118207768879251) (lf 118207768879251)) (node (lf 855787295844221082) (lf 891794097328144404) (lf 855787295844221082) (lf 855787295844221082)) (lf 6376054815) (lf 3408241)) (node (node (lf 34636696870935) (lf 630578722809937928) (lf 34636696870935) (lf 34636696870935)) (node (lf 117111747322053) (lf 801725403315453978) (lf 117111747322053) (lf 117111747322053)) (lf 1648386740367253550) (lf 9371864809538799108124))) (node (node (node (lf 1946296333) (lf 9371864826031473524794) (lf 1946296333) (lf 1946296333)) (node (lf 12550791341) (lf 738667309669056524) (lf 12550791341) (lf 12550791341)) (node (lf 999913480378695822) (lf 1044932977064755250) (lf 999913480378695822) (lf 999913480378695822)) (lf 3514795)) (node (node (lf 7674638256168252850312) (lf 725162012774154252) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685058227) (lf 747675610851360782) (lf 12685058227) (lf 12685058227)) (lf 5973401673) (lf 3506497)) (node (node (lf 13745439023113) (lf 90170759004196) (lf 13745439023113) (lf 13745439023113)) (node (lf 12684992669) (lf 693636810953408534) (lf 12684992669) (lf 12684992669)) (lf 778321) (lf 3416479)) (node (node (lf 7010483411371519295630) (lf 6125012661583527231496) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 113812943986823) (lf 84669777920026) (lf 113812943986823) (lf 113812943986823)) (lf 16913465556) (lf 9371783745845017919518))))))
set_option maxRecDepth 524288 in
private def p25513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf141de802b005e10041028d3312a621c43fc814d0f5d182608580068bd336342cf859707be1182239c6670cd621d433488770cba004422c8007026204bc42e87d3066635fa22cc133006a199c33588750b3a0f441e585010a1e21c43d78401032a04ac00341eb8cd2199c43b836f0a7e19b4439849b059a083c33588750cba0f44313876d0ede19e433d86b50d221cf40e580eb0b0e065c0f280a51ab21fe2099c6670cd621d433688730cd221dc2cf859d079e0f2c09985a50b52203c0f588f7088e09f42e485c7108e21ac11183df0c1107ae333866d10e619ac43a81330b52203c2d2866910ee19746c58063009e018402d87af0f2a0834287849b03d621ac29d85c70dfa01f4077868f0d261a5433c867d0cfe1c9439f876708b611642c385e907aa11cc4368cbb0c2d1bf6333866d10e619a443b85c7122202146c241eb8cce19b4439866b10ea04cc2d4880f00c21e5403187af00b6013c6c88d8b0b3e165c0f5846b07be1bf44378847010636163e98d819ada001a437c6670cda21cc33588750b52203c33483cf078a0a8c11186088dfb19a433388770cd619b443983cf078a24442e48609108e088c15141eb8cce19b4439849b0cd621d4287820d0cd221dc03e80ef0d1e1a4434986790cf619f435a86e70d561bf439f818703d61f4c04b88470b920db414741eb829219a433388770cba163c1e883bd0a7e0dbc2c381cb076607ac0cb82010ff104ce333866b10ea19b4439866910ee167c2ce859707a20f2c43785c90b8e211c43581331b1a361c235807d0126025c3ca87d3041e0b3429f836f1b021a3c33c86b50396073408b8d850a02143c43887af0966362440c81908267199c33688730cd221dc2e488470cd621d42ce83d107960cdc19c83331b22203c3d7885d1aba06546918133005a33ca6c6c66b0cd217fa6c0c07d01261e541078d8090df199c33588750cda21cc32e88f7138210b421b8d8b1b1a1d8433d876f1b22363c43785070c4d363e333866b10ea23dc6c889c1085a10dc4d389b1081a13046c785011b2f0fe46cac3db1b27335c3874d91866e0ce440780630f5d363e47b89c1085a10dc333866d10e6362c6c687610cf61dbc33588750cba189a6c6c6670cda21cc32e859f0b2e163c2f68493091a126c435886d0f2a11ac07884829b170b2c166880f00c21e526c4c59f0b3a0f441e581951a4610fc09a812b005e001a6c3c6670cda21cc334887707be21ac2e388f7086e27026c2c1970cce19ac43a866d10e619a443b865d0b3e165c1e883c5022e07543e986271afe070c3b785c90b8e19ec423886b0d2211ac04987951b070b346c0c49b01dd35fe1b7853f0c4e192c3b687418efe1df2263c4c70e821db26becd0507b935ee17a86009a0b1c3467c82208cef341411b421b92f2269433b821a9af31b4c36ac7370e1519de36a867707b91ac634086b09aef21b42b187f89aeb14fc0e64d739a2a1db26b8c3df0bfd35be2ce83d10796064401081949adb165c1e883c503b204140eb4d6b878a0ef41af4d69849a20a26b3c9b508de273a6b2c59f0b3a0054004844699ff1b5c342c7790d091b863708cff07f1358e279840a9ac3044c0034d5f8cce15d42d14d5d85ae088c1394d5b8766189469e86fa9a9f12946a74d3b9a7607326acc3bd0b1e080a6abc1af000d354e2c38d530ca935562c38d191aa71e1439c4d5184260dd41ca83d29a9f0f7c21f4d458ad235346a245f38cda17ca6a6c5410a860fba6a5c6f9076535262f385e09a8b127c6a285a29a8f088c13e4d45884611fa6a1c3ff000d350634087449a7f189469ec67b0edd34ee2c386b50efe1cea696cd2d038d34e61d9828d0df21dfc37347418efe1caa394c67f0e82161a375c53b0b9a0a4c22d86eb0e861ca23c2c7870f091a8e3bd86a29a6f1dfc3764d3584f600c42224d33842a348c2ce83d29a63073417c86b70ee21bba697c37905ae0f4a0c6c215031907fe10881fe9a5b1aec1d9867f0dfd34ae25284609a53134c25e4d2786060bba692c2150a42064a691c21503253486108839903fd345e1b78d169a3f135c25e4d1d8f0e1bca68dc44908ad196632f85610cb1346632f86589a2f198429f83b3039a1be468ac77f0d69344e3bf875e9a230a6c04c472f8f0e1cba3a8c7790ea11b7636e86a58eb61a92687c66d0cd2199c45f85d7117520662cf85970042001c0078817801211aa408c66d0cd6206440885a7102d343667e83f69a171cdc38b4d09846a341e10f8d0599ce1b5a33bc6770e19340e33b86e09a031b841fd8cff8cee1c6267ec7170e6e1b7a67dc00f000d33e633b86d48d331de434c4cf7848e08b267ac4250b7933ce081800699e30aac11c4cef86561852676c41307ed33ae00a80068db319ac33383cb077a184c30a84f5065519c633886d9046d33a626985fe99cf1de43654ce58cd619a41e583c50c0233841874ce3861e18024b7c96f00f626ea670c66b0cd2135c2ff4cdf81e2007c0684cdd8cd619a418186008e3f1c7c1ec47238e6e1c8a66dc02b000d336638887208e3f1c7c66bc7790e093356335866709e2184a669c4d307dd334625885fe999f0434666c027000d332e0048cc9803e001a663c44f07b9331633586690c011c463bd8710998713cc25f4cc18ef61b6265fc46f07f532f619186149977167c2ce83fd0879) (q (ReplayFast.packedGroup 6 0x4ec49c81d512d2254410087b3013605fc401886b11e90a4e0f7805b078a0f3c15186670cd622bc33688ad0b1e0f441e583bd04fa09d40118009000e0a4c44c85a7101e25a4428899f020e043409d89510402019c401886b81e207744954851901e19ac33388af0cda22b402d81ef079e0f2c13e827500460a4c44c85a711b2125c28583c505460024003807d0cd222c432e858f07a20ef41718851061e04a408b8131025a040c03388a90fbe254410080f10a720dbc69d880303d224aa428c1ef078a0f3c02d82a300fa0f2c13e866b0cce22bc33688ad04ea008c14988990b4e23644bc850b0012001c33488b10cba2184301836b06660bdc31389390eda04bc33c87df0d6a35d2407c1ef0cd6199c457866d115a016c1e783cb04fa09d401182931132169c4bc83c5054600240038105022224e4187899f0f030bdc4304293878a0f3c0f782a30cce01f401a866b115e19b4456865d00c2018c3cc87b3041e0b3424d80ef0a1e0ce4114c8510d21016e0f786670cd622bc33488b10cda22b41e783cb109617244e085a70b522264410885d04fa018402d879901461f7c04e8d8083df08a400981ef045a0a6c11441ef845201f410c86670cd622bc33488b10cda22b432e81ef1132125c2d382931096088c6624293858e17241b682930bda344c37341ef8cce07bc030886b0f311b9601380fe83df08a4009807d043219ac33388af0cd222c42ce83d1079621ac3cc81ef0fbe028429f836f0446218419986e5022e046440746e5841634c20f7c59f079e0f4407f80a50452004c03e82190cce19a4458866d115a19742ce859707960f14047884b058e17241b688db11ee0a4c37286e904621a0c33e830d0d7e1e040ca893b03aa192c3d9817f032e15ec4a981ef03ee200a435c0d70452004c437486987661bec428c67b0ede188a114c2190cd6199c4578669116219b4456859d0b2e0f441e583c50452169c2d4889910421fe43cc820f10a20894111886106d621a40ec87df10d606543d98119127a179c49d486b866600d403187b30a1e04640c482f91a6e1aa2434c66b0cce22bc199866911620dac33688ad0b5220842d38899022e0be437686790d5221a401a80630f66143c0c448698b4a167c2ce844709ba0fba42ec59f0b3a0f3c1e5804f1a692146333866b115e19b445682290b4e22642d488210ff21e6433488b10b2e0f441e2884b0b92244404187df03b2211e186801704611fe62cf83d1079e018408042298452199c3d788610cd619b42cb83d1078a0c340ec87df0ff216fa407c1950f651fe633387af10c208a433488b10cda22b42cf83d1079e088c113826d1096040405187988fa719b4335825d0b7d1ebe33586691af508a61e286670cda22b433488b113821724425890f0cd622bc32e859707a233744cf86010452088c186882103b224e419b87df038614fc1b789690226001c6b787b30a1e189c3b686790bea1df432447958a02189a3b1c3d91af208723afc6b50efe1aa2393c853015e229a38ec67d0ec51bf601480fe8bd30f3c1e28007045214ee00482a28147070414485c90106028c488447391e223b420988f488b7189c20f877308b31d9438e43ad8026001a10dc3cf079609d413d81eb801a3322099c66d0cd6088c2e24097812e19ac33681330b7904ee2ce83d1079606446b7810d000d025e6c684c10cce19b4439866b10ea04cc43485a70a1619a443b859f0b2e27042e485c7108e21ac09d846b00fa024c04b87950fa607ac19b8333101e2174111821a8277199c33688730cd221dc3358875026621a42d389c10b8e21ac2e488471b1a142c2ce83d107960f1426e813b00fa024c04b87950fa607ac30083370672203c3d78223032a0644187810d103104ee333866d10e619ac43a813310d2169c49c866910ee27042e3886b0b92211c2ce859707a20f3c1e583c50546243c0ec87d3038625a409d87af032a0644085881882770864333866d10e619ac43a813310d2169c285865d06720464313885d0ee6088c33e880f0dc60b2c01e8254826719ac33485ff0cce19b443985e910d6124c33488770b8e14ec09980350cba167c2ce859707a20f1409d83d508b211142d283ad08e61e5416685ed0ebe19e4392845b00fa02143e984dd03b111ce333866d10e619a443b85e910d6171c09980350b3e0f441e780ff017602f4428886d0bb227221d6c59f026600d42ce8459088a169409d83e307aa199c33688730bd221ac249866910ee171c29d865d08e601f422d87250e4e19e433e875f0f0217b41d6864a88b304ec1f183d50cce19b4439866910ee17a443585c711b6124c29d8133006a19ac43a865d079e0f2c21287f9138216a4407827d04f60914239807d08b6116439286790e76161c37e886f8536027237ec6670b3e0f441e780ff018602fc6bb44738cce17a44358133006a167c1e883cf02021bf43ca413b8cce19b4439866910ee17a443585c7026600d42cf859d07a20f3c21f87f910de11cc08089110f2a021437e813b0fa511ce239886f826600d42ce859f087e1fe4333866d10e619a443b85e910d6171c1e883cb127606543d7817f12a6043c279817688e704cc01a859d0b3e10fc3fc84470b4a199c33688730cd221dc2f4886b0b8e11ca3fcc6670cda21cc33488770bd221ac2e38133006a163c1e883cf0796) (ReplayFast.packedGroup 6 0x19b4333875d1141214e1e783cb1a8d21462d4886a8d27208439c412d825a001a33ec67d0d2505862ce858f07a20f2c1de81611a46007c102484b8d7e07ca410c7870d7d207e08480068d9706243af81cc8cdf19bc365821c901f0c8c177480389f2188633586670c2913e6335866707960ef419584f90c2507be239841b03dd016e33686690cce016c31088d28fbf04d400347b38b5a20a23aec5a9103d1bf633486670cd6235433688d30b3e167422388a50b4e00e447a44118cd2199c2c783bd07a20814405866b11aa19742cf859d087a24ac4d289af12a222940f484110d2f161c3138d3d0e7918862e5884e8b9b216c2ec88be80b719b4333805a83df10544d7412f8cda19ac2e2866711a21ed441488a10b5a00f447a405b8b8e1734426403b8cda19ac0f7803b00b6025434b812f000e1bf42df412f8d2e045c3ae809500fa00ec2d2866b0cce22bc33488b10cba163c1e883bd020a040c1008803041204b43ef853f06de073435a86790eda1882096c66b0cd204bc09686028dfb1bf404d87998cd619a46c6813d0c011c9e336866b0b3e167421f85bc8d2f1d7404a807d007616940f7866b0cce22bc33688ad0cba167c2c783cf0796203c6b787b3041a143c313876f0cf61a4434b86fd0f320b3424d80ef01d600d40528273006208f42418726901f016c003811503de19a41e2866b0796338a3aec1ef0cce016c33588af07960f1419b833906660cbc41087b310c2025c3ae800702520ba418746fd8b3e0f441e783cb008e1bf413947818c4e1bb43bf876c8ebb19ac33388af0b3a0f2c19c832f0f66025c02581671a451a5e01d834d8cda19ac2df431582da0f62149c3cb078a137418741d787ba05b66bc821e8277045400340a385ce12c40df409580b600ec2d281ef0cce19a4458866d115a19742cb858f07a20f3c1e283bd0546212c16385c906da236c04a87990146126c3ef85ed03ae35b43ae8767032e001c341867f0de61a540b680350042007c09d80ed12a60814171835d100621fc0f3834e82db016c0f7866d0cce22b433488b1078a0f3c151884b0b9202543cc80a30fbe35b4003891112f60f2c47b80d9125a00a4139898f0496208209dc9a107960ef40118021131e0cac4a98317012d02560f7866d0cce22b433488b1078a0f3c151884b0b92016c2cf858f07a20ef408080fd003e001c6b687df012a0414081810712da0804401819b1ad621fa093c2b5048102563338d6d0fbe19b4456866911620f141e781ef0546212c2e4891112f60f2c49d81c312da04443c089a080b700ec0f786670cd222c433688ad0cd6165c1e883cf078a016c04a82a31096172448888f7001607643ef80830f32014c02a85c4812b016c01d85a50cd6199c4578669116219b4456865d0b3a0f441e5807d0012004447b88d7032a17243d9884b0a1e0ce404586270f321ddc166849b01de023e340869680b700ec2d2866b0cce22bc33488b10cda22b432e859d07a20f2c01a805b002206543d9850f0672023c3cc808b0112212c3ef85c91afd023e3358667115e0f441e580350b3a016c00881950f660ce4287820d0076169433488b10cda22b4166849b011e212c04a87df06de00ec2d286670cd622bc32e86270ede0a04141867b10a621fc37d83890765023e32e85c90bda34fc3b0405b806a0f2c1e781ef0cce016c4108273000219a4458866d115a167c2cb83d1078a0a8c080884b0f321724488808301b21f7c49681d7056a0a1c0d680cc80b719ac123803b0cda16fa01dc1ef0cd6199c457866d115a0f3c1e2805b05460a4c41085a9011e3594004808b113223d401d8798811f05b4428866b0cce22bc33688ad052620842d48939011e07bc4bc800702761ecc18a8951024e05fc00f88f4862b008401688f504962632093c6670cd222c40b688510cd622bc33688ad052620842d4808f000e049c4b4835d10fe0d9409d87b30a1e0b8c19b865d0b1e0f441de820510060e2c313834f1a3a1daa093c1ef0cd6199c457866d115a0a4c41085a912f2163c1e883bd024d05b604781ef0cd6199c457866d115a0a4c41085a912f2016c1e283cf0546163c1e883bd0022001c0b68127832e203c4c6824b11ea008400f812682db0c5404781ef00b6199c1e283cf0546004400381170cd622bc33688ad052620842d488d905960cdc03e8669116219742c783d1077a25a40e7835d0fbe026c43f81b706de34b41c380b9012e05b41024315811e07bc02d8667078a0f3c1518011000e045c33588af0cda22b414988210b5223644bc82cb066e01f433488b10cba167c1e8834d032e073c3ef809b06de34b418a80230df90c564cf83cb077a2634125831511ea025c010832a869b19ac33388af0cda22b414988210b52267c4b48d6b138e0d3443f480f8cd6199c457866d115a0a4c41085a912d2163c1e883bd005a00a4093c951040224ac0ee8802811f19ac33388af0cda22b414988210b5223641658337078a0f3c0f7805b054601f433488b10b1e0f441de8003000a203c4288117020a040c4b489510402200c0ef8d170fbe023c093879900ca1ecc435c03711e921463358667115e19b44568293104216a44cf81ef12f20f2c1e289390f030c3c3c0480f800619ac33388af0cda22b414988210b5207bc02d83c5079e0a8c2cb858f07a20ef40838111021a))) (q (ReplayFast.packedGroup 6 0x34e2062c94f12a6167c2cb894908c2113c01d40918cce19ac33688d102c21ed419c850f041a19740628035030e1abc33f87750f32199c335866d11a205843da83390a1e08340628035030e1aac33d873d0d5219e437386b50b1e0ef41e880c9040a202448d894b128a0f3c1e58951012209d46b489428123199c335866d11a205843da850f041a01f433488d30cba086414d884d06da0a3414882c5049e016c3cd88290076018404888a10fd6105c29f81cb03ca161a062c3bd01920f3c15d80c4819325144a580c9054a059c0578013053608b44aa8247046a1b6c33987590bbd059e052804f0cce19ac33688d102c21ed419c850f041a01f401a800901e2061c3cd806500ce1aac123840d0cf608d434886df01d219d4247871707ed0326333866d10b20314063c0a50cce19ac33688d102c21ed419c850f041a01f401a80f1030e1e6c35582c10cf61a4407340c5809e199c33583cb077a02bc009829b000e08c414382eb19dd02be47389450cda199c1e783cb04e6250c1258828809f199c33681610f6a013c057802b004e02f445e80c512962554237894e818b199c336804f02c21ed405780b9101202f445e8563017621641c8802b003e00a443885a5004e0294201866b11a20ce4287820d00fa19a4469865d0b2e0f441e583c5077a052c04b862506561dac3b686830cf21afc35a81f3032e07543f5853f03361ecc44b811905ce218a057c6670cd619b446883390a1e19742cf858f07a20f3c1e583bd01fe00840118049008e08143ae85c510122544495814b03ce077404b89690c4a0cac3b586830de60b8c33486670cda234c1ae889706ca0d3a027c6670cda0f3c1de879b02ce02bc01a801f0046013c4508499018a169406382bb10b1031e333866d0cd623440b087b50672143c106807d0cba0b0430b80ee818b199c336879b02ce02bc02788a10932008c01a83cf079609d410c86670cda05843da820d00fa19a4469829b109a0db4162828d01de1b9c3bf868e815f059c333866d0f3605843da8401015e228401c80c511c223c433686670b3e163c24188f908ee22f2062c0050cda19ac01485bd043502be0b3836b0cce19b43cd84030cd623440b087b50672143c106865d0b2e0f441e583c510ba169405780a50052031c45e848f0afe216406288090ac603241d582c5109a357443181190c4e1fac3b581d50d06065c42540c98cce19b40b087b5041a01f4064457f8cce19b40b087b5041a01f416080c98f0203aa063c0af014a059c42e85a50cce19b40b087b50f360dac33588d10672143c106807d0cba031c064880910b20e44160878101d6039c2bf817f03ea1afc341876b0c4d1e06333866b0cda234419c850f0cba185e69f8690815f199c33681610f6a1e6c0b384010b3e163c23f81670cce19b43cd88bd047a2164057892f124a11bc494423d879e0ef411e82ba88030014000866d0cce19ac2c783d1079e0f2c1de802f005600c4102827b101210042de88c51a86053445e80ad1235059e333866d0f36001400081610f6a083403e8829006e0b240b3812f0f0219ec34880ef01ce123c05288bd1a86185a3c0c0370cce19ac33688d10672143c106865d0b3e1674355876f030e05243c0879908891e0600280010cda199c2c783d1077a350c01588bd11c20814056880882cf199c336879b10520b240b087b5006e19ac46883390a1e083403e865d003e00940b38229845203ba0b3c6670cda167c0b3436b8cce19b43cd8403000a00040b087b50b3e163c1b58781092a123c24c803b117a22846a18875105200dc472801f08fd21d600080051a8619a4335859d009e353c2ff436b8806199c335866d11a205843da83390a1e083432e83cf07960b0416482c510b220a4426823d06d60624357867f0eea0a6c13a87998b4a18923c0c6670cda1e6c201866b11a205843da83390a1e01f41e783cb10ea00d401c8037114220a442e85a50f3209cc1b5884d0cd2199c33688d306da086433588d102c21ed419c850f00fa1974313876d0cf21b9c146436b806a0f2c1e786670cda00dc414879904e6086401c88a110ba169433588d10672143c32e836b1aba218c3c082f88f3319b4333858f07a20ef4014802d047a24641028859015620221b5c6690cce19b4469859707a20f2c1e2836f06d60d943f58863112e07546ae81ad005208f4404891901562162201c6670cda19a446984030a7e1e643f54875841a062407786ab0ee21a42438c59f0b3a0f3c1e5827b088a04ba263c5271195100e333866d022e19ac46881610f6a0ce4287865d09ae188c26388c0880319b4333859f07a20f3c2018025080222f407f88a10f3600e405688e08c2f199c336859f079e0f4407f879b02cf163c247847f11790586333866b02c221c40b381690c2d21c60b0887110e7199c335815f02ba185a438c0070b3a0f441e58011001206520b0c3cf07960f141de8d33001201f433686670cd2234c33588d10b3a0f441e58191022e21c4003804b009a0584022801f105217143ae88090f360cdc46c895112560b240f381dd1a2e25a40e787ea90e30f441e5859d032219a4335812b0252180a437c3390c4606243ba886d8e861aba435c9af136e11bc4e148618052001a3d9c36f039911ce08484ba83df07bc23989a3083226923aec66d0cce1d742d387b28ebb) (q (ReplayFast.packedGroup 6 0x6543da811910c6037c04b844707be00ec042805b11be088c01b882881bf199c33683d10796167408b81950f6a0464431859f079e013c080879b114204bc06f82230106213206ec6670cda167c1e783d1009e04043cd866911a614fc10585970f66021404a846b07be228426e86670cda167c1e783d1009e04043cd859d0796065447280390f6902be333866d0b3e0f3c1e8804f02021e6c39586b50cd2234c29f820b0cd623442cb850701ba1ecc264808507aa02ba06ec66d0cce16741e883cb022e046c06e40df8cce19b42cf83cf07a2013c080879b0cd2234c1b7853f041616741e581cd11be045c01c80dd832a1ed204bc6670cda167c1e783d1009e04043cd80910cf21c9435a866911a60dbc29f820b0b2e163c04b83d507be00ec04284950396115c0cb89170a5e131a04bc7d30cce19b42cf83cf07a2013c080879b012219e435a866911a60dbc29f859d0b2e10fc04b8085015f11ac04a4097841616741e883cb120207340178117032a043c2798cdd09f205da048c6690cce19b4469836f0416013c33588d10cba167c2ce83d1079e1aa43b6809110c6025c3da850f0672061c0c2803502360404460879b006e00e441488a1015e0864111884d010603743cc844681bb0b141ea83df0076125437540af8cba0f3c1e5879904f9025e333866d0122218c3b6866b11a216741e883cf07960f141de8097032234cc094800b026e230428380af066e20a40258006815f199c335866d018a234204bc76d009e199c335866d11a219742cf83d1079e037c4628501012e1e6c08080af00ba20a419b8624812f199c335866d11a2037c46285010e761b0433488d30a7e082c027865d02c20ea419b832f1052025c0af8163031620242af858703ea038406e88de82c3199c33680df118a1db4333866b0cda234428080c482bf0f441e5859d032a35bc333866b0cda2344280873b0cd2234c29f820b0cba018c02b88a10932161c2af880902b6001a06fc6670cda0244431876d0df219a4469836f0416013c33588d10cba167c1e883cf02ca057c0b581691012025c197838f0766037c0c58137020223043cd850705920b143138829109a169442940df8cce19b4360820b009e19ac468859f0b3a0f441e783cb032a037c0b0879b00ba03f405785c5014a24e448781c303d905863368667059220a4096c057000d037e336866700be018c3cd82c91051024637c86c10d5219a4333866d11a60dbc105804f0cd6234432e859f07a20f3c19980910f6a04b42be85010a0e142c46288c11142093c146816502d6202404b838f076607d405280fd0f36058406f428d8b3a0f441e783cb078a0ef40c88d33026a0134003424f8b3a0f441e5815f025606420b0c66d0cce16741e583ab0592036c41481f500c620240b28d2281bf199c336866b11a204b428588a10a0223142be86a901221ed419986f90d8219a4469836f0416013c32e890102ca05ac4048097071e0ecc0fa82c901be20a403188de825b199c336866b11a20ccc3b680c58cba188a057c05d00be1d72048c3330416143c08c8184809f19a4333866d11a619ac468809110c602bc02781610f6a0ce4287807d0cba188c3b686790d6a04b43f58d61018904b6106853f02321eca062c0af009e165c1e883c5025a0752048c091018a079e335866719790316336866b018a16fc12781e7018a02bc149424f818a093c057859f0b3a0f2c1e28447006a0a341878293853608b2148c20d0d950a36333866b0cda23440b087b50a1e083432e811710dd093e057804f02c201ac09740c599c203120f3c66b0cd20a4c2ff40c58cce19b41e583c5061e088c42680c50c410796335866919d1031633486670cda234c1b680c51012024433588d102c21ed419c850f041a197411d885907220af443441ab8766061c37d81678ee21aaa057c3cb078a004c0088cc5061e199c335866d11a205843da80130672143c32e83cf00120f2c057827d0b4a189c3b7867b0df61dac34186f1198a0314404809104660b8c0b3809702960e3c18c41678122199c335866d11a205843da8339041a19a4469865d05ce08ec44b885906ca0e241d982c1057a1e6c045884c815f00240b0866d0cd602ba062c04f0cce19b42cf859d018a001c675800919aa10fc450872703dd0316333866d009e0ef42c783d10c420244194820101ce065c33588d102c21ed419c850f041a01f433488d30cba03143f5853f06de072c6b9862281cf00440828006818b165c1e883c503560752048c091018a013c063c10f000d0246062804f0cce19b40b087b50122001c06380c98cda19ac334866707960ef466e832b0bfe025c0a784b31189031e0b080910cce19b43da804f018a001c0638cc50cda199c2c783d107960f141de830f05d2044404b820102962022063c66d0cce163c1e883cb077a04140838201065620240a58096818b19b40b0866b079e0f2c009800904e602be09785bf1ac9024606383cf077a0aec02780910cce19ac33688d102c21ed419c850f041a01f41e783cb014a02bc01a800901e2061c3cd806500ce1aac216867b04ea1a4414d80e7058a2132057c091015e004c14d866d0cd60f3c1e5822d018a33d413d40c7928a199c335866d11a205843da8339041a01f433488d30cba21644aa82ab05520a9c48d80c7015e086414d884d06da) (ReplayFast.packedGroup 6 0x16c0ec81d501bb00246b040a3878a33842cb83d100b6075433486670cd62354027865d0b1e0f2c1de80051ade1edc106833901ba00d401280230042007c102880b025a229424b85a7026224e44a883d5029a052c6628411118e21dc261832b0146230a096c0dd004a057a06ec6670cd233846b787b70cd6235402783d10b3e16741e7812d114a2174222882d0056214407f879c80b7338433486670cd6235402783d10b3e0f3c02d8d6f0f6e058409680dd114a040442e879d10a220b20b0c6690cce19ac46a8ce100b635bc3db80050fda013c1e8858f077a0094010801f040a202c0af88a50b4e24e44a8892b023605340ee88c3118e25a425881b882bf167c2ce813383ca10f206ec6670cd2338402d8d6f0f6e00041e8859f0b3a0f3c06e812d114a1114099802b01fe026a096c6670cd233846b787b701ba0f5433588d50672013c32e83d10b3e0f3c2d38131127200e40bf879d0dca254206ec6690cce0f442cf859d079e111c37e88a50f3a07bc01580fe80b7199c33487af10ca338433588d5009e0f442cf859d079e0f2c0f2805b032a111c3db88a50b4e24e447a803d02fe20b44a8827d021e089c003405b83ca199c33487ed041619ac46a804f0cba167c2ce803500b60ce428780dd0b4e16a4452882d087a018401d879d00fa0b3424d822881bb19a4333866b11aa016c2878339006a1fb41058ce10cba0f442c783bd1272189c08d877511861d0c3578187029203740048007022612d41008969119a067440540dd825a19a4333866b11aa016c2878339006a1fb4105865d0c4e1dd43a186af030e052467081e5134a24e43d788650b3e16741e583c500760374487843d135e044c0e288a5081e104410d825b197a0c3a096c6690cce19ac46a805b0672143c32e86270ee61d94371876f0ee21d8467081e5134a00d43d78865009e167c2ce859707960f1441682cb04aa0864187811500c600ec487843d135e229420785ed08aa11ac45840638012001a02dc03503ca19a433387ed0416338433588d5009e19741e8859f0b3a0f2c3db819100b610f402f806300761e74416807d059a126c2d4833701de1a542798743118e1dd43ca405b87a20f2c670859d0cce19a43db81910f5e219433588d5009e197445284970b4e142c087812d105a0b2c19b86270ede1dc43b085ed0bd2016c40c88b0825b199c334812d0f6d04ce33586691ae104c624b85a70a16116a097c011103d02462798172807702440f2812f0076016c48889a708a226e2097c59f0b2e118a070c7430d75025604a87e90fb2069c3e04095812a1ffc0ce8892812319ac3348601078a0f3c14082a30446090404840dd921e25a40e1893881930f7c23540c5821e330a04bc6810d9102560d1819b100d024666e8802810f013c33385e70bb225b44e689b90a4e22da027c6670cda0f440278597078a021c3f58ce103b1021e02786670cda167c1e883cf07960f141de80910292021c0808d330f361ed404a803b010a237c0bf8ce111f902562cf804f0b2e119a043c04f0b3e165c04a820b0cd2199c33688d30a7e0dbc01a81311182025c06281cb01ba1ed433588d10a1e0ce406f811910c602440a4804f0b3e0f441e783c5010a021c3cd884d01fa007c151800d0446001c09380c8818b1ad433c876d0cce19b401a8131118203743da866b11a2143c19c80c481bf082c07040dd812e02440a486690cce19b4469836f0a7e082c027866b11a219742cf859d0b2e0f441e783cb078a064409b811710c6072435b86bb0cf619fc377878301ba192c10c82a301bd025e04881490cda199c2ce858f07a20f2c1de8197040220240ce88cb012e04ba098c0910292199c33685970b1e0f441de8131032e0804404819d0a5e232a098c6670cd619b4468866911a602440a4836f0a7e16741e883cb025204be3da8ce1032104a6283820b0672046c070c1890ebe0722057c2e706bd025e333866d077a163c048814907a20804404814d09622312048c04f0b2e167c2338091009e19b433383cf078a00ec151884d00b6021c4884091815e025c04886790e5619a4333866d11a614fc027866b11a2167c2ce859707a20f2c070846b07aa0f7c46085070992045c08d87b5032204bc40c40e1815e025c006803b02520384084810f022624d40e189408253025c006804f1202008406340e18cda199c042879b0092001a057c097001a024433c877d0e5619a4333866d11a60dbc29f804f0cd6234432e859f0b2e228428580af1182192c1f6846b00760f5c02d84c90c06088c09440af812e0034333866d015e045c09480e110c604643da8d6f000e04be1e883cb022e167443981908253025c006804f0cda199c33588d10eba17144a8890f0042070c304896881c3024433c877d0cd2199c33688d306de14fc027865d0b3e165c11180df0c9502be04b859f079e0f4402786670cda19a4469853f0416024433c86b50f6619ac468836f0dda086406e8863015e1e6c07e801f01c204cc11185e90eba04c449c40e18cd2199c33688d306de024433c877d0a7e1974325804f0b3e165c06fc05b012b119c04a40af8cda199c06b8083015e213206ec33305f102be006822300d201bc09b8d6e812f19b433380910cf202bc460859f079e0f4402781010f361df435a866911a60dbc29f865d0b3a0f2c32580dd022e)))) (q (q (ReplayFast.packedGroup 6 0x454037835d05e207b42cf847d0466021c1d4846f137224a40f285e7043610f414940878cd6199c30984df0c2a0c4404341ed8b3e163c23e82330b3a165c4d989c31376021c1d4892f0436095400f8ccb000e07b4233800d001e25f421e89a9049a104c40d4255938626cc2cf859d088a23e4154823d8832016a043c66d0cd60fec38b87370dbe08dc12a82470756220a037c59f0b1e11f433685970a5e25bc04389af12ca26b41ef852711660e44037828510ad021e2cb858f0a5e167c23e859d0cd6199c30a82330cd20f3c1e5860103ca3374173843d04ea021c4b489b710d6149c11e4087810e0af42ea8292810f165c2c7852f0cda0ffc68780870bae18dc459423d8cd2199c11e424f910618e445d403b8076093a1ffc66b0cce185430983e38622137c15343df9366179c4d842c18cda0b041ef85ad0b52226a1efc66d0cd622e42d5889c878b094411b42c18cda19ac16043ab902616a444243a987560ea44d943ab88ea11dc4d643a988e226ea045c08b05450e463368669009e232431c888c86db19b4334804f0c6e22ea1b5c34f0e250d8e6868238869f1da43ac434d99821c1a199c7690eb2178a149c2bd0cda19ac1498639102222542d68878852719b4335866905250af63358667009e1d7415e85ab11450c660bf87a685f3042c0fb81be85d701bc33686671106175c44442e9822a0bca165c5f513310b0641188250b4e207215ec66b0cce1d7441542a987a216741e5824d04a225f447c8301003e00340c8806a854f340411c4293919e209c2d6889e851b007c67d403b8c8618fc01d42558c8218f401d423d847a22dc31c88b4849f01bc3338d0f0c7222da11ec6690cce22044448637110d08a631a889083eb067442441ef88260f620f6c91308a62722037c5db0bb2013a036c06f000201b20f4c20b02360cd40c4419385b203f2025c04b03250766220859b088507161c1864e8363127423f418b894a150c2d1416b8cca17aa0b1c4ad01f9058610981d8828f045425f4141828e000c0a0415f8b12163423341318a2615bc24f85a281d7009c06640d98b0e1a4c0fa40c784160d8c0d181c88177140c0a68184816f083c042853d0399028e0848d1e8107145c0c8405b8dc208da02ac011000d011e08d8539052100ee33486670cd62354027865d19c2016c2d2803b1ade1edc10683390a1e189c3b787710d221d8402a807d0106011c3ce82cd093617ac0778039006e229441680a3117e08f406340a38b3e163c1ff8482808f19b433583d10b3e0f3c07f8049008e1712041c05500fa19a4333866b11aa338401d8d6f0f6e0ce402d85a50cba143c313876f0ee21d84348820d009e029402c879d017602f442d88bf058612342ec85ea80b30b3424d80ea80ab19a4333866b11aa338401d8d6f0f6e0ce402d85a50cba143c313876f0ee21a44106804f07a216742cb83cb078a07643f680550f3a0b3424d805901460294015802901d603b40418085007200dc42788b1114a20b46ae8d4f0c05028e02786670cd200ec02a879d059a197433588d519c235bc3db833900b6169428786270ede1dc43b0849b0bd6167c2c783cf077a028c05b802f005a120c15d85cc818f176442d40b7816e036448c817f123502de47e817f1201028e3338669007601543ce8059009e126c1e28ce10b2e0f440ec87ed0cd623546b787b70672016c2d2865d0a1e189c3ba87430d5e1dbc3b8873d041a163c1de88e111be23940c381c50292161c10281e91015016602782cd0cba19a4333866b11aa338401d8d6f0f6e0ce402d85a50a1e189c3b7877109361a4410683d10b3e163c1e783bd006a00940118021003e03b410284830576202c45f80b710b501561e8859f079e040400f80fc8077016c2d28ce10cd2199c33588d50cda19741e88597078a00ec02a8059026207643f680c70f6e0ce428786270ede1dc434880a30ff216fa051c20b006a013c3348667079e0f143ce8065059a126c13680a2818f33841e880550b3a0f2c063413180aa3384334866707a216741e581310f6e031e0638190826301f401d803500b6169433486670cd62354027865d041a0ce428786270ede1dc434881311b061e72098c66b0076016c02c866d00c216fa02cc3c519c20f2c02d803b0cda19ac2e2826d0cd21804187813b00ab00ec01a805b0b4a338433486670cd62354027866d0cba0f442cb83c50006002466281d90fda082c02a88a50b8a125c285805700a61edc3ce8339059a189c3b787710d2203bc04185e9109d01563348667078a33842cb83d1001207643f6820b001a00d402d85a50cd62354027865d079e016402a87b70f3a0ce428782cd0936189c3b787710d22028e07780830546213a01dc0a30b3e1674098803b087e0f8c6c6403b82620f2c670805b079e0f1401d834d0026331418781e704e504c6334866b025a17fc2598006825b19ac3338612814719ac02d866d0b79016e67086690cce19ac46a804f07a216742cb83cb078a016c0ea81d9014604b40ca87b7026222942d3893911ea00e40bf879d12a2022430441318cd2199c33588d507a20f2c670859d025a06543db850f0672028c1e2859700b6076403e81d5009e19742cf8447088a35941ea80070362233431185ff0c261db41ef83fd0efe22c445f8725092614cc68d412d81460f14670859707a2) (q (ReplayFast.packedGroup 6 0xf623bdc17f00851de63ac85b28d8f098c36347718a26062a1b9c33d06e51dbe1cf816f0ae608121b9c2d706e60f4a3afc0290ebd1d9610b8215004600343b247698422084c1ae81b68ecb096c0324761842e08443afc2b5019903ae075891f00f2266a140c40d00d903ae10b8213050203ac175890700ea266a075c289042e0844069846d12e60f2410b8211079a0334075802b003e00a44a3899711d609cc4c0814f8496053c366861e829f084410a871119820fec11b814f02a21e823aec4130b621d6e1fb87599a161d32304c15907f611fc38c42d980421822045c2d901150796078800903ca026c1bf81d48eab043c27a84ba8e930e0415e47478a460d2c0ca474584a216cc37982368e870bfc17641798a4606420bac175000a05e2348c261063a090a01dc03b0d21062e01d818a826300ec098473f80763512293c03b0a4d1cf601d8d508b4700ec2d143d380760f4a39dc72d10091ce60ce87d682db05b41ed46938b621a4c2e847378fba20040cd887a8e6b1ee43f981a30fe11cce07880668e63016433e86b88e5b22440cd87e68e57064403341e580120792393c7230da51c960e780a08207040c02a47178022073c08281448e2710042e8470b82220d740df4087810e0fea382c01f1ac11c0e125805a8e03008c00346ff8062102237ec29b002608b22f1c5e307791bd600686f48df707c404b83d08df3003c1f546f7849a08d237ac25b045900ee66a803a8de7340c3a746f186220bd417746ef9a0a0f62376c24d046d1bae15582348dd3002c00346e7804a001a044c1b701120332372c7851a311b8e1fb86e188b61c6236cc32904891b2e12d86c68d93104c3b146c78046090235fc413075f0f646c983f6841f083c1e783cb0cfa059c07683af03111af62a0852e8d77009c679430186020bc235ac01b07d51abe16a82ca8d570e8c10146a98a32144420246a7822612f234fc57508f91a762608cc68d2b130425d4693851233da348c379059e0f4a346c4a70be51a2e229844f152d1a1e229844f15151a0e28e819085b70b6c1654681960610544f2467f862208da33dc415141119e612e82408ceb106c1424673868609ea336c26b0cd70c1c11741938952064a334c61d0bfd199e21b86168cbb0454178465b897a12dc00184df07da195e20683f88cab0a9411c465389be12fa324c6490979193e269864b8976192600183ee8c8303cc04c463f89420b2a313c5e70b61189612f82408c470ce4154462180320fa230fc24b0439185e00783ec8c0712741f545f188320fe22f6c41b140917ae1838259045d17a625480fe86130c2411845e58aa60e0c0b045e38e82121222fc45f07dd177e17a86048bb710541fc45d784a608722e6c7090802174a2e2c6470bca173a2cfc01b07dd167608882f08b2f006c118410b821633322c7c2f50441161e1058d3a8aff082c69640478a12011a094c5390251157e1058d1683d314240f4404b8692012a05dc20d0175149e1a18d2e89f3198c31244dd8cc6187a0e5c20b0395072610581c8838f082c0e341cd84160732263c65f0ca9130e32f86568967197c32940e9841e03a224ac6630c4503be10780ee831308340c44183841a060a0c2c20d0309061e1068186890b198432444838e061af2240c7430d8d11fe37a86a688c71bd434f445b8dea1a3222bc7370d15110e3b286e888831dc439844178ee21cb2208c77f0e69103e3c3873288071d6c34e44018ed21d521ffc77b0e910f7e3bd868687bb1de43a343d18e8a161a1e7c73f0b0d0f2e39e8586877b1cec2c343b38e72161a1d5c6ff076507c610481f083e708240f940ed841e03b20d8c5690361071633481c48327085c0c94163842e058a041c21501050ea600d83ec80b3083c02c40c78a6a031a1c8c02f1ac50db628c8d4e85d7004c6884101842e040207fc21701fd075610981d481fb085c07e41d38426074a102c211040908061088200859719b42f84195842a06520c7c215031d064610a81908407084410142c18cce196a15ec6690c9d0aa61d985871a821c02149c6f70765079e1d987030e010796078809c825b12142c68480807700ec0f3812d135a19ac3338615062200ec33689870b7a16fc4d8840d048e08dc36f87370e1607944d18285889e0f62096c03b025a079e3e981e719c904b633586670c2a0c4401d812d09be19b433485bd0b7e1034123805b1322262c23783fb0e1e1de438281e50bfe260c26083da809f1c44366403b809e26d401d898703ce0b2a127c019000d013e01d866b0cce167c2c7861309ea11f402786d9049e0f442cf858f079e0f2c1de82b50052095412080d10402044c003805304fa004c080404f8cda165c2c781e7132226344ca898f1316179c237804f06da0d7429788b284ab0ad401480d4849f093c4998079137d093e2fa892100f2267210dc00f088907b66c983f882670ad40148244810f1c3c3bc870507b901be6ca83f6807708cc36c82330b3e16742c7811508fa00ec4df89b5139e271c6b383ff055624cc10d8133058100ee2ce858f0b3e11f408a823300de0d7401d89af07be013c1d48925043604cc149404f809e19b4334824e807719ac333861506220c9430984df0b1e0454037835d05e207b42cf847d0cd2021c43583ff05d6334401d40878cd6199c30a8311064a184c26f859d0b1e) (ReplayFast.packedGroup 6 0x16642d084610426119c00a821701320a2410881bb012a25ac17589590342070c2e9863d0c7618d40f1889283871d5c67c858f0cb906a612686c88343259c4b5821704261134405844f013e0bac409895e833f0ce42878d5a812b067c0d48094833f02541088213033e06843de41a58672143c27c419f834a02560cf85a1079a0254165888c812b08540cf87b1012a223c0f082130faa085c3cb82110ff6081c1e1859903860af4396409583c2067c10a87b10426085c3cb82110ff6077c16281dd066a0cb4198881510ce217c31b860d111a025424d8565042a1ec410987d504221fec10385fb0bf2222c39685390a12178a0f0c1df11b907760cf8365058a077410a87b104261f5410b879704221fec0ef82070756352c436874103c2205401b81e90452222a0f0c19f06ca0b140ee82170f2e077c31b81e1093622321b2c2110ff6084c1c9838f012a183443342c58426067c3ea82110ff60da41b7885f0bf21cb20f0c2150f62084c3ea82110ff6081c1d58d4b10da1d04114888b0a72142408d82a903c20612114c5f70e5a14fc24241dd842e1e5c16482cd102a18dc446419f833e07720f3c3d5099107762cc83c30426077415e87e683bb084410987bf07161a5c1b281dd0fca0ce428786610426085c3c782070b4208a42d284f90eee079c16282cd0f920b6c3f142298cc2084c10b878f040e16841e685f30e761f8a0f1c11505e618440a341dd86ca198410882130f7e0e2c10b878f0d2e077c10385a1079a078c04a89cb03ba17cc4e287e30bce0b3425987890f1a1d040f38485066214dc3e785fb0fc107760ef89cb0426085c3c782110f7e08a43f185c70b921cdc3e481dd11f600e401b87db0b761f0a0eec2170b42166410a81dd0a7616ec21b881700c914ee10b83c3079a0854036806704da14ea0eec01f004224c40ee89568453084c10b878f042a18dc2da87c300da00dc47d41e38422084c3df869703be0854306860b0fa205d40a5895683bf16441dd82c10451070e1b783390a1e0b3439c808f0d62079c0f181df00b2070c0c2473b859a21a239cc77709291a5e1088213042a1e8c0cd879e8c73198c19c850f0d2d18de2d083cd0b6f16dc2f942298422084c04a859907860af431c8637045118e610882130c8618e439d46378422084c31b87390ff9204e10b821307860f3415180150135202e4b3890308a625aa095c12b03212026084810f000a000c131824300d6170c19f817886a704441a982f08fbb1ea43ee4137868a04dc28e819482df05bc2b9820089b713fc2ad83d089b3136426d85a28f53102424f840a8f4b0de418743e9801e0fa23c8c54308cd0c061ff86cc856f0d7418042af856e0abc1e9445f802a117a3b4c5ff068e181a393c11105e20cec1794373872a08c41b9822e8e43108c1f642ed86360bec17643c98516087213ac40d048e170a0a7c1110ed103ae278840a81cf13c420240918122039c49380770f49039e03d8079123a044c49887690bea247a048c0910b22085c10882130b42039c23e80d3019e0004002809b01d62434039827512cd03ae108821300ea01ec48181b70ed2202a073c091042e084401580cd0ec2039c03a807b01d6240c08987690e4d03ae1e482170422084c1e6821505d6027c04d828904fe000c0048015036e23a4139895f12b625644b5824b089e1e443d480390ec5024610b8211029e033c23680cd054a11342c885a10a4a1d8423e80e71012024410b807b04221d84067846d089a14942258721198203ac4ad81130ed2264c2fa898081d7085c10880cd054a084c11c881300060454089809901d60c5c49f48138b4216646758460901301ec03a89051206024408988ff08961da4390890719820c5c11c40e781ce243403987a592ce044c13ac7691011039e04883c9042e084c1e6821505d6039c004806500ce10b413a40e7842e084c1758977129a26242c883c9078616641e6821511e609cc125852f0226039c3b48937061e266c0bf82f70f4902461088215021e02420a7c5910b32053c29748118c521802405c217042609fc04c8726829f00140a787690e4e01d4404c9bd0bea266a393c9150bea241a0a7c029005600141098211036e000400f821701320a24013844d0a4a1da417580eb04fe034c236814f135625d44c288ef0c3e1c9c225414f87920f34139814f0bea264a0a7c5f512ae25fc0a788fa900f0c0c3034805839207c441086b290070e241d5411d99ae339c1ed811d043d200631485c285a7128c16947ff86860cec12147f9836e151c0b047f386e20ba23f8c47719d905ae166849b02d51fb6010817a8fd704543f682f31a420e6410184ef0fd51fb608a839f0ede080c3f5c56d097d0a8628c851108110a7e14f82a107a51fa636a874c8077090c1ce833b00751f7622384088fb3153c15e47b78f6e1f5e3eb847508ee31d23ebcc8308e231ea3e9cbdf17c2179c5ee47c18a8a0af2113c001044e09023dcc2b307a51ede5868b0508de2c1a169c2d3018603f23dac1310ade0ea428885a28ee3159c3b847b38a9a05823d7c41b07b11e8614d80130dfa0d0c118479d895617ca3cac00d04b61e523cdcc77082a31ba3ccc5490b451e561168379045d11a6018840a88cb11a42ca84648f0f0a64175801306f608c23c1c57505811e061ba80988eff116c386477d882a))) (q (q (ReplayFast.packedGroup 6 0x174410e45cf8cd2173a442c6770fcd220e64184f1081610241fe840d0f7e31fa416c5bb105922062b882c08b7713c427b85ba90fb0454089811708020864002800309e2102c204840d07b60f64260844d08aa113c25b8a6f0ad214bc2a385450142181c3b487a48b7716ec204487b8212044c59b43fd90f218a41fe882b9056184a3f0c2f50fc121e631481e10b860b7c31f45df8c3a177a184c299061121de03a8a66859f1d94167487580f201d452346938bce1a4a2ddc133024e0ad419382c104021d7c16e80610c2616ec3dd48738c521812438c29b108d04960bf82f5024921be20d8251090a1dfe3bf877a90db0a6c118438f8c0a0e3c300486b87a60abc434c35b050d1b2e1aa829d050d0b3e3ca86cb04b61bd4121822f059e0e743ff83d290cf18a430946798bea2eba01dc67904ba08bc01d822c880321ac2008867022a043c089800510d22edc40b80750fee1bf412e84f110da1022434c40110ce17d4434886f021e0454089800509e2102403a8a770dfa0974436486f8bea044c6024867800a219c409486b880221ac03d8115000a1f4c63f486d8dfa1e842dd86190c260e84195486b80f60014433c5f5103732c43e9c62909e21e0e30c86130f06102a334c6470cd1100620087d3103a0454084811300f62cba3e9c4010e131c2408981090bea01ec59b47098bea04245b444018e12219c40d81150226113c2d2800500f613c4204840d0fa6100240dc70910ce044c08a881a90cf1c244338115000a13c4204840d1336169400280031906179c200844d08aa2a6c14d86fd0f420274050823105ba01841bd83d304f60c9c1e64867822a306a384c70910cd1006001840090cb01dc59047098bea21ac3848113089e001460584f100ea102453b840d0dfa0f6412388648e13044c384486b80f6065c2fa8709822e1694002800309e232d420485e7081a21ac200c3d90e0e1c241ff84010d2521ae002840900060f542268455156a0a6c37e80a104620274185806103aa164c3ee48678bea219c434c1131789219e2fa807b187521963f486268e870d443a14863849a1f9a42fc4df02b12176089811515a5216e0bf812490b3106c3bd474188361d0242bc2530fcd214e2fa8c6288f701ec57c447988f611e42d144f789ee214623d840a909f106c1298626909b01cc525484b80f231d2424c825069120b603b8b068f9f106c3df44e78f9e0342215c4e708561022415c6190f070e843c1482989ce1022413c41902fe094402148258b26166c23081e4904704540848b40903f094411a481d822a04245a2481b80f62eda40cc3990401205e0898bdc902b044c087811516f1204e089811517b5203e084811316691e063c0872c901701cc53f480580ee2ba23fec07517791fee2bb82008fab1f5412686d719ce1f9a3fbc113022a29a23fac45503dd1f9e17b821e8fcb092c3f1c677043d1f8632385d28fb718742d947d5862e1bb23e8c3110c111f3e16e87ba8f9b0c7412247c385ea087a3dfc24d0c4d0ebe20a83ae8a770ad429d47bd8bea30b23ddc241048a0cf413e47b9983a0944606475987ee1d6431346978bea2c722e8c6970ba11ec62fa8b248f4717d458b479f8bea2bc21a4c0f1000a000c1a44797882a0fda371c4190dc61d223c7c44f19ae1df21a4c27900d30d2403447338e660192389c7130e111e3620a806e8e7703c439d856d019d1dde19181328eaf094c0bf841b090a1dfc021473b800a1cea3a4c4190e83094c3bd473b81e2337c06787398746080239bc41319ce335c1ee821d03de172c2d84733831a064429080688e5b026404e855103a91c962b486bc8db3093412589e88d9f073c09f45e9813217a405046c9868a145c691460d88261832330c37b06f219841e0837b06f203fc04c46b184be0f4a11fc323047d174e11085d30d2f10043674645809e0fda0d9c1b30c890e961d286148cc30284254809883d30e541e9419d833a07a43dd81a30fed07a60d381e8833b1f3442f819d0fe919161ba81d48c77008c121463995b22b7c2378ad68c6f008c06e4623867e0642306c41513d117e608a880e8bc7098c03544e9822a0bba214c02f085213a420445c9889e112a2e3c41307f116fe22d874e8b7b1c3c1fc442d804a10b4204459d86ba16722dac34d07b5163e583844f1615159618886510c35154e20a824b02d9077610681dc835708340d5419f841a067a044c001011114fe106863889b7122c26d42b782220ada16cc00905b10f1e159824084f30024399412b8a3a04aa093c029024d09de13c83c704ed0856008872480970854025453b805a1b62196c10d065914de1cd820682df0e7c0b7434b822a12ea0bcc34b02f112ce2a78748838b154c0e2448588360f6a1e6c243048a096412b87b886930d240c84393889e1afa1c7c38106df152c15e436989a612ec1b2c00307d90a9e23b82ab054d0cc61dc83c706550cb619282ee858b142c114c5a709f106c601281b0840f15ac16041ab8a1e0ce40d541e983361f3a0f1c4f1097d077628786228297052c40241c386060bc20d0c26d045902561088213037602540d089710386077431e863b10f5078631485bc83bf18a42df41dd83ba02541088213037625c40e181a110fa191445541dd8786166415e41c38422084c0dd809512e2084c10881bb012a070c2fa895c8387) (ReplayFast.packedGroup 6 0x72c06d82a9066e203411d8894918712441de8d15039601f404287ad81fa1e4a08dc119023e20dc36088211a2a072c03e810100be0fa441a849107ae14144b083b2823304643d5811b1075046608f81190f590366104848f015a158c06c439987320812026c04d1a492306252833e893715241b684a509d60cfa106c20d0a1e1ca2234c49b08d1185e260840d0c2d22fe0a6818691531ffc179889b86e20e5c0ae44538516114c2e8c5e70ba1132e265833e8bc7134c2f148978946227244ac3c1076a0aec14347b98f72092c1298c4a8f371e6c20c841b18d5200e26b84ba8fbf29ec2278a7e8823155c24484108c07072c6b984f888f30b0c4014469859a03b2214c1090033006426a879887a700b419484f50eaa1f7c0bb417b88d21ea42b4833e82e715a42a084cb08f20cfc1e98602812b05cc0bd851d01290b9e42d817f05cd09fe09b84f504fe06d40a34391805e0e4406284f3085215a439287a90a560cfa448c56d0ae6051a36ec31702b308e436e8158874f15e41d382c0911b0d74179488b852e0ab4143487b893a10bc1f5472589761c9425f486b89a61e663cc84ba86e7340411a409181220dca3dac09111351e66048888c8ee302443cc44498122112239fc0911129178e04888968b47024445445a1812222420f4c09103d11666048887a8077024401d4591812221aa23cc09108f1136604884d8879b02441e6429f81220a7a157c091055d149e048877087cb02443da418b8122062a098c09102610f4e048873e878702446af435f8122149a19fc0910b45057604883d2825718ec2f1815d067e04aa13fc32505e5085e048854109e21ea4445840a812b0cfc0ca409187860d7c04a80911195084e00183e48423000c25a83ee834300340d040958b4202520a7c4d7060a181a04ac591042e08441098599029e234446081970a5e0254461809f117e09fc00080cd00ee01ec49348c380f62432460c8d1029e230c1088213012223040488095042e0844109890312ce027c45f807904fe0004066891c91a30f0c03a88d0829f230c0a788d3121201cc4af48d39186053c2c882170422084c2cc809f01360004297809511a609fc06648c386be0f0e108821301220eee08981b886bf0eec1e1835f118522fe10b8213117e026a469c95f00ee248a468c07312cd233e260834a919b13d425f48cb89a61fb21f2c3e50979232621283ec918f103402d48c589a61d52461c0910129230608881b8917f0f542d0c5a10b32118245ec595088922ee45781908fe70c8c3f985f891730c8c45a48b7860617e245ac24305a20912459c7c1058e0af2458c34509d122be28b851d0975227616e81008a672be457f846f15ed088e1118606889314442a585a28823112429983bd082214a23d9c2f106551dce120832a8d3712bc44e437f86fe0a1a2e5c29b050d099614a826504590dce18183728287135c0a142e785ce1a6a24ac4df09750b9e3518152827b0b9c08a87ed027a06f2221c37b02c10d9e1bd87b2858f134425e428f849a104c35f875d0b960fdc037870f0e32339c1ee8d03043e16cc11b8367065e141c040828f0ee61252147c2c708860a3a2e5c6bf0b961d720f4c33b03d122b6194802d048522ae1e2825119fe2162454c5410ad6168a453c24b1a11229607d826f087201b2451c4ed097d1fb608a84bc865b150c2974175860608aa09bc1150eaa13d4192832d0fda04dc0ba4227855a089a450c3230c350bf614c82fd0462000c178422784ae089a3fdc0cd0ff60342113c295044d227e1ae8286913b0b8407e489b800a000418182ef06e70dcc17848998d0a092c08e8042912f001425d8001111922561ce82d507a5224e26984ba9123150428885670b45223644683ec911f0cec1a08600911b0fbc3b884bc911715a42d1479987da0fac288879891130e741954703882a1c0a1e3c023078d1cae255872a90f7004c43d408980060222167c023059d178e01185e28613005c18444f7805613da13cc01f04f1221e1a182729107073c0db479580a61eea3b0c34d09091006126840085b712ac16d46b1824e00a43b082b904c21ac2113c22b044e08b231dc2630c7508be136800d045d1d9616a81de86d735241b583f6878f1e543b2825b0dea0a541e345cf9b2632fa2d7c5e70b9e16ba43ec413049a016a43dc22f0462096414f42b9864e0ae412243c7878e0f4a432c1e1105b170c16f82ca903718a42ff48178c5a170a395c0050006166c257872a8fa701e40388a9a8f87339c3e14783848e20023a5c59503c919de16e80fe8cd318a43c145dd82fe055a2ddc451152115962288a60880319dc10e43fd8b760ff408a8401000a19a464187d318fe09342f38c8309e2102c23688830e961d3c1a78d030bba159411b46698bea16ec1fe8109021e10040028baf10361f545b445bb87fa04542dd8c49022a0ff4409810f0226100410c8005105916ee33485f507fa043c08984010432001463185bb10c919a62fa83fd022630021fec07b110e19a408a8109022610040028b2f17c213c443e840b08121c1c1fe840d07fe1efc40b46698802221c334807b0bea044c00284f1081621ec3ea83fd1809221e200821900f2221c03d8115021e044c0028bc70b762172443c07b0bea01e40878113080208640028bd50b762b82334c5f5021e044c03d8b828ba3)) (q (ReplayFast.packedGroup 6 0x38c0728837009207240638197065a20fa024c6b701c234540b383ab077a02ec1c4855b0fde20bc0658838806f14843d58037101a05440e686b90cfa016442085b90f39011e1c1838106fa1f14105837710660d841e083b500be1eac023858b09f6147c2898151108620f43318339009200d408080ff00fa073435b80e10906059c05d87ef017e03044178839071211e42ad83ab10820f4415f8489101a20dc2dc868c80930ce433180df0522065c0cd807d02361fbc08080bf040201844178149101a0e2415f81aa808f0df41c0805f0f5619341c187c506ee0d841e0833f008e058c08080a5006a018440683350172012408c40b990661f1405080df0392140c359883d10420602050c19b03461fbc2b6883e80930e041be83c1008e0404030880d00be1eac1be83350c9a0cfc2aa838307021f1410583c10bee134c421846b0cc6143c41b80490b4a13e43ba872909260aa2024c5550be6210424985a90a7d011e326833f06fa0e0402f87ab00fa028401a804900c203c4406833501ba0e041be836107061f14023883b06ee20cc1da811b03961acc35b87851042103c0b380b90fde15cc0ff883d0292140c0c340b98aaa0e041bb837d10660e2c0f881f3029a20f42b781c710710286326833f0aaa0df41c0805f0f560e0c3e2837710660efc1b083c1076a03fc098819d0002009c01480b9005602843d987ef06da20c40cd838b0232052a0cec33f19d610fc275819c8263193419f80a500fa0df41c087ab07061f141bb83610006001405081311076046428481cd0d661adc41084170302079c0cec851087d06062aa88330ae6159c3f7819d02d70e2c0f94131893621441b6405f877e0f04290805f1a4a04040ca80ff0207009c08140c983960724042811702321e4c02f819480a302341c0837d01b2032441c837710660e2c1c187c50336082c1b086c1090234543c581cb03920a4c098883502a20cfc2a7854b106e20ec04280510f25054628c8521023104c6046838106fa0e0c3e2809701b2198c10583c10a1602f61e88497055102361c0837d01b2032441c837710660e2c1c187c503360f0429885830a7214f429a883b106e20fc2b485a1067e20f428e85190f5620d40a6833903e21b0c0b388bf006a00e43c9810101fe023405e84b5000d03661c0837706fa20cc1c583830f8a066c1da858d0b36036429e8535106e20fc0c584a9094e127441a8793108220e42d380ad03e61b1438e812982d6175406dc2c110890366243838106ee0df441983830f8a066c331820b077e0d8406c80db0d82208468a83b30392142c280850f022e20d441e87ab094a020c101883681b7121c2ca88330716066c331820b03e6036c68a83bd0a16140441a883d026212b441c80ad0f25036e419838b033607cc0f884870cc60d840e581c9022e02ac3d581dd0a1e060410680db0eea1e4c25784ad108208a441a40d99066066c331820b06c220ec28383bd07a2345404b81c9022e02ac08c40c987020ddc1be883307160e0c3e2819b0cc6082c1b083c1019220f40a880d90d6634543c28821081e07cc05280ad0f2603fc01a81c71076141c09483bd0f56122c02f8834838f0e041bb837d10660e2c1c187c503361684224883f0ae221140c6c643098611d4294415186fa0e04064883d07061f1429c81510a2220ea06cc37d0702032441e837710660e2c1c187c50336198c10583bf06c2072408b818d1076046428380830156052402880d90f2506361be8381019220f433183bf0b42112441f8571108a063428787ab09de020a0c6c38106ee0df4419864307160e0c3e2819b06c20f0419b82d3098503261c0837706fa20cc1c583830f8a066c331820b077e0d841e08501038e1b0441080971a2a11040e584db076601f441a848f091a12243c98841106e04040c6854f019111061e08361077e0df41c083830f8a0ddc419819b0716071c36184410a0214e441d81510a3a14643d58835029a10761f984e082a30e041be83830f8a14d441f853102a20cfa0e3c5010cc6082c0f981f1014a02b40a4814d0f261eac07e80ff00ba01f401a805f101a20d42d6848b07e6107438d84591a2a0f3c0e38539022e1a0c41d433784161e243c58d1509021ca40e581f3091e01f405287ac82a30e041bb837d10660e2c1c187c503360d841e085670ad620f442283370cb21e243c58d15090207cc0f880a5015a05240a8814d0f2620c43d580fd0c4601f408b81c6866f0e041be83c105a71754154c2cb10810a4e2aa8575047715a4422883f0413190c263420382920e041bb837d10660e2c0f886c11a2a208424383830f8a082c1b0853d039602143c984af095a210441a8665076605e6285811f8bee210a08dc19b03461fbc41f856d040501461b086c11a2a072c03e809710420e041be811f0982046408b83bf078205e40c8819500be014441a850504120f443328841095e1a6c085811b0a9e185c235420987020df41e084870922125c41b8841031b153c346866708d505e62cd85230a42145c0808843106a20f402e8663101a136c19b883905260b4c15f882e815720cc1c5819b077e0d841e081f103e605240528191031a05e4041859b09f61484421883d106a054441880ab0f26017407e880d00fa0cdc2d686028157198c05288330716066c10483610156126441783bd1a2a) (ReplayFast.packedGroup 6 0x20d441c80ad0766208439780ab0fde059420e883c815b156c2b1883d02ca1fba050c2cd107614e424380ef0d1e34540e5819b0fde025e0b2815b0975023e41d85390b3615f428285070a1213f441a88430f5620f4252849f095a12ac305883710721e4c4208845071a175404780c9016e066c08b80ad0fdd023e37286b2808f00dc1c0837d008e2104255883502f20e0c1c0837d0f8a00dc0238841094e20dc29e84a1107212bc3c984ab106a121c1058361012e045c05b8483011e0e041be8663023d025e1da836106fa0e041bb883307061f1401b8487008e21042578793094e20dc042853d077e166c255883500a202342508839041617dc4218663011f0f4426d8557107a12c441f408d8906023c0e580e900bf02940244051806a00e40ca87aa808f0e041be8047107e00dc028849d1072155c252883509521e4c1c187c50a6a19942c6848704160ed42fb88430a16169c3948767025101461c0837d106e0ed41be8381006e163406d838106fa011c41f811f0ab20e041bb837d1066190c1c683830f8a14d43328037090e082c1df836101b21fbc0288117098e1e2c394820d0a021eac056883c80a31564321838d098e14f4243820b0f121e2c68a8729016e142c3c984ad1069011e1c0837d006e023424e8839094a12a42fb88430cca166c2c6859506ee0e0c1df836107820ed429784d7096a134c2588465107a014404c80090ab606dc0ca87ab008e017c422408d87020df42fb83830f8a20dc29e84b100a30e041be8843006e16341da883d01b614043328037090e0e0c1c0837d0f8a082c1bb8833071a157405d8d550b4e175441a849f107100de1be838107061f1401b85391076047c1c0837706fa014442283830f8a00dc29a883f0a7220ec2d085850af614c41b083c1076a02343f7856d067e146428e87ab0552017e19c883510660e342d382c5033e1dac16682c30f0a1e4c4178d19017e175415d88390dfe04b2028c38106fa0e0c3e280370a6a20fc1da8206808f0ed41c0837d07061f1429a8207107d00de1c0837d006e211402380a0806f0e041be805f1082011c01b8835012e0cfc028851b1086169c05c4051808e025c19f838106fa00dc41a805f1082125c02883830f8a0ddc419836107820ed406088430b4e02f2060c4fb04161454291883d0f5604642ae83cb07a2161c0b3848300fa07240cb819b0fde08040a48183006a00e40808792812f011c028838106fa00dc41a83830f8a0ddc41983610782153c2a58545106e20ec41f8505012d02f61c0837d006e20d4285804700a20e0c3e2837710660d841e080bd067e153c2a28837012e20fa05ec38106fa02e41bb8833071a00dc41a850b00be210424b804700a20e0c3e2820b06c20f041da80bb107a145c3d58119017a158441c819f034a0b34161876d0f2620bc68a80c30092072205ec33904160f2c0ee858702ce0b3403e81890f2600d408040bb8aba1ca43ba84dc81730e041be8037106a017c4208497008e152c224833f107a14742ae853f0f55017e023838106fa017c0508844815b059404140a1876a0b0204bc4910416068c32184110ab2230c41c83d1014a120c04b816b03961fbc04280c10f25017e32880a1008e0df402f88730892184a050c3c10be6011c3268631067d01461be83810cca198c420884300a218b402fc3c10be50146326833e808f0df41c0837710660e0c3e280a10aaa00dc41a820b0782011c3c980510fde017c05680bd06fa0e041bb883307061f14050858b0b1220d432f8845078615ac2b88839037620f41f9840512c502b61c0837d0a0a142c08f883a80bf0d841e08483012e072c0b5807d014a03f2028c555041615b42bc85770ae620fc4228839107a190c32f838d091602ea023c37d07020ddc41983830f8a02842aa8037106a082c1df83610932011c02887ab0a1a017c3f7856d0af220fc42286430cbe0e346a9405f8b1615542c4838b00be02b441c83c30ade211441e865f029a1bea02fc1f30d8a208433e83b3076203b2028c36107060e041be87c506ee20cc0508037106a017c0e48117077e011c24c855504160f0406387ef015602e436280510cfa210c23480ed10820b242db880c818f15542b685790ae620fc422883d0c86197c1c680bb89fe354a05cc4990b1615542c4820b015a02ac41c8821078615bc422883d0cbe13fc1d9405f893220cc3e280a10b1615542c4820b0d66120c02f8785081e02e43f780ad10720f0c2b78845107a197c27f83d0808f20cc3e280a10b16155401a80390f56348c0ca8149022e0724359805f0f0a208420780b90fde0e2c0f8403786c20df41c0837710660e0c3e2864d008e1e4c01b833f014202ec0e58085106e01f40af40bb90661f1419f80a10aaa1acc3c2840f00be02e43f7838b015a20e41e1823a817315542b685790aee20fc4228839071a063202fc6b310421e1441987c5014215540b587ef0ada15e441f8845071a082201bc37d0702011c3c9864d07061f141bb883306c20f041da858b09f6147c289852102a2210c41e87ab0672017c05280370522062403e80850d5a20dc33e8469108217cc219846a80bf01240e486b702ce061405d8149040a1fba024c197023500de1be83810a421eac28f88430672198c289883d07061f140a884fb0b16082c1bb883306c20f040528037010a))))) (q (q (q (ReplayFast.packedGroup 6 0xabc00f80f50ff502d605a826e855b0ab41a8815c82f700c40bd41a383461bb2193c67f09d10a4e149804f809e17c2192c4df119d0c5612984190ef217c2180c4b105fb14dc45042df80620402169c4d1067d0b3e03d8a72859b331c22785cc8587081c25f41938056358209ec7ed02260ba432e81bd027a0d9a0acc29d1129024e0498192816b0cf41a184e881670ee416140b18162056405a8608816302c438c80b307f502c668180b1047109be137815c8593133427184b6858b1b341ef877a85870b743fd42bf88f62b4215dc42310510ae60018780828b07241e64097812e05120eac44f198e0f64260840d03a9081e31488670c320e8410342a18a86057c297417b8a820a840bd42a98c52077c2e184ab087d0a4e129821e817b041405e4129877204a2148c10f072105ee018817a84ff04141e9409980220262132c4d30c9108ee088888c84530034132421b86a20bf2109c00d059d083e1bb87c081d3150c074420d804a10aa105c6290bfe0df443942098c3215c430a408d8a321344278842710ce168c0468005097d080e25680610ced010e20c8251008617c2072c005000603920adc3eb02b60784314858d105900f6388803d07f107fe5f0831717a507ce319815c807b33043518157007a08da0f8c28b0c3d06c600f81b083db15a4089832c83d30e741d241e7949200a454441dd830e28bc1268a1a83ab206c2e281e08033041c00c41cd864a13d40e541678bf20c8c0b341cb89d20d2c2fd861883930c9c18e815c838f002c38241c585f60bfc0ae40eb805603aa0ddc2fb06360bba0d5c01f01e21fea0d2c70d19f21c1c660823703471bc410f419f8826189a0cec317115506460e286008133073c04c418d88ee1bac15586db069e1782072c42501c90626067873901a1061e5088c2704a2303a0c2c39f02b9060e28984a509da206c2a7833e8303006c01d417983de364c2e34135849a1f8a000c00300020ca430c8177026a1d1a0b9c62903c2170c16f827282cf059c174416b8c3218541cd888082cf22d412287ff11350596252846682c7108419f415b87da078425384d882a3104c05cc0b90b8d0396204840710f603920a6c4d307ce084c1f6414b822614b4451414182ee1d1c30c413f8a920cfa09bc01b008d04c634286a0812f025c401412d80520ae445a815c825700a415c412991360e8c0db411f88ee0daa08dc7870e59046608a804681ff03fc2ca81d4821b000c000810189e212fc07ec4bb01df102c3d485690a820a8419f40ed86e207a2074c569093a0cfa072c56f0ee1038e21284f1081210140008005119205cc25f40e18c5221cc2a5860081bf10343bd40dd886e003c333812b0e01036e45d851d0c4622c206cc3fd19b5032e22a877c8193106432285d680871b8402140c7818e104c33d40c78bda2fca032c06b00ca12b421e40c388aa0a2c2e940c1889e159205fc1b9073206f205ec011039e1c5c31b80968177106c129821f060216ca05cc4df0d2a0f6a05bc41504960c52057c46f072502b622a828b0ddd02ae126821e814313c427a8ba4812f1b2409f4091882607b43fa408f8836094c39b85bc811b102c3d483c2810b043413f87eb026d017e16f833d02b901761b88395015d01665998b7d17762fcc5ec87d5179501461f7821b07cd0126289833e808f0244693403989ae11ca01bc38106fa0ddc1c183bf06c220cc3e2820b006e121c2cd8047107614e404780390f2612bc25684a30952210441a8839106e19941eb8049022e04640c88195015a00d402e83cf101a11642d5841e80930e041be803700721e4c2568835008e20ec254883707ae12bc420866506c20efc1bb883307061f140478539090e082c02483cb082e1312024c38106fa00dc01c8793094620e42c683b500bd00e6023803706fa0e041c187c506ee20cc1df8361076a023401c858100a220d4252849f095620dc41c8841010a02dc2b0855b059a1ae4422883d0cfa182c02c861110860294418832f00920e1c2bf4051876a0d841df838306fa0e041bb8833006e011c04680390f8a023c41d853900a201240e486b71a7a105c0508841015620e424e809681570df41c085610ab6158c422883d0fde182c3b7884310620cbc16240a186c20e0c1c0837d0f8a011c41d853906ee00dc04683b51066014402481c90d6e105c1df808f094e025e41b83d7099101461da8361077e0e0c1be838106ee20cc01b8047011a00e42c687c5014a014441c805f8ac2036a028c49d094220dc42080850e6202da01cc7c5011e20ec29c858d090e082c01c814100a2210433283d1090607240cb819b0fde025c100405181ae1f1441d8539090e12ac2538835106e027c1eb80850b0e188448540398f8a023c41d85390b36017c0ca87ab00a219944718841007212ac41a40518b36121c105858707a202142418837039212940248835014a0144107405f8f8a20ec29c8487041600d405088410cca0f3c1e8867d090611a402f81c88143035c41d87c50956129c41a83e9106e027c1eb808514a9023606b83b506c20efc41987c5011e20ec29c859b090e082c08b81190322065401a80a1108212ac25084a7106a0fa441c8837013e0f5c0568085121602341e840a182320efc2cd8117032a00d40c8814906c220cc047883b0a72121c10586650142021441b84a5093a) (q (ReplayFast.packedGroup 6 0x1c1c17a8cc1064d00fe5fd824d082606941ed4017882a0f6a005c4f516fe00ec5f884e3009e002c0b884df0426281c01f8bfb0be21c5435285dd02ae2cd4407817d002e0c340a1403f8426097415485e30301002e027800b17ce178c0b380e4801700ec5f884f516fe138c01f8bfb177a05c402784df07aa104c2e381790e1e1c546738cd70d4a0f6c260806b140e008c0b38bdb02ae05f400580650e02091c08e880e8017002c0048b3514de0bdc040822080d70c542ef8292807f2ef40b8804f09be00fc27a8323063a2dfc5ed806b17ce03742148a07166a0bdc2ee86a10d32216c260816c80d700fc027831d0c1e13b4271806b04c61b1c0ef85c30e7e10e4169820a80d70f5401f803b17e2281c20a8a07009e13d45bf84e302e2137c01d82a9048e097c09881c9166a135c105403f809e18ec503806b17b605c426f80a917ce178c2698429048a090c59a824704c20bdc0968b7f02fe04c42ee840d0d420fb43428699002a00fc090807f14dd05c6188806b01c905b6105830f10e504b621485e3021e13bc272819502e204cc35540a9809e18ec1ea806b17b6137c01d8bf109c60aa4123826101520bd417b887309ae2cd2054c63b140e105410f816d0d9a130438883df04160fd4020812d01522b62035c1151a4e01aa13ac5e302cd01ae0358bbc845f13046cb406b89d20bd402784df00762fc40358bfb0526281c011816680d713b431482ba809f0394027806b17f62f3426f822f177a00ec13a8bf0845f137c5e6806b17f6013c1174307801e04ee2f1813a84eb0464006801b140e2f9c20d825100b508be08a803b17e2093443e805b17ce1064503816f801e21aa027cbcd062205bc5ed88131a4e013a021c17f0085013e01d8bf109be2f340358bfb062205bc5ed881309d208bc5f38bbd049a13a417a803b17e2134c3cc800f043e013c503422f85ea171c3878ce70156349c5de406b80d62f320b7c31709ea2dfa058c71119820fe413a823680d705bc5de806b17ce134c2cf8183075101ae26f816f177a08bc5ed84f516fe0c5c31484ed09c600ec1cd826d00d6170c041c4d1069901ae0b78bbd0076137c271822f17b613d45bf8317073609b40ef81a1001a2fc4439830d060e020c0588ad9003e0b6c035439b87aa2fc450382a9082a091c02d422f80762fc408a83030232349c117865d00360c445038be7082a016c123828302e905be0b780e4869b10e419f416f89ea2dfc31484ed09c6137c01d8bf1022a05ec26b84d101b60cfc15d831102de107c38180b1140e2b6421c88a5003e03dc0f0863f019d0aee174861507360b020bdc81b08461fb201dc03b17ce03a627880a78bc60e9432782bb01d2102a01dc03b07aa029c0bd803109e21bfc10987dd0a3210ac25d417b80762f34278817a85231d841e2417b97f603941a58147098203bc012802b140e2b6407182ab17fd029e05380e588062f6a053c0a71779038e242834d103d029e08a82df01c62dfc08a83d509e212ec25f80ef004a029a071c11509e600bc07e80c4807700ec0718be6807700ec40980e505be2f32072c03b17b603945de812589e2109a072c03b05222dfc11983d5102613c421684bb014f281c26b80a6807703945de8125179a00c4086803a824b08cc0728bbd05220b8c278812481cb13c40bd8be701ca224a0bdc42d140e0a445bf803907aa029c0bd842b87fa2ff2213c34b028e1ed407744038bea30021b0c5930b1614bc16441258c52219c0868619074219b419540a7966a05fc5e68be704960d8420186a5024a054c21386df0dae115c6738899007e1f9c20a80a717b62fc456c834b028e00ac077412586220c5c5ed834b09d213040924427849608da1b0cbcd0496086401a86d10d121f9c1b0877b10b22f6c40982f5081a2fec177831b02e510962698d291126181c2b384238a8a14ba20fc4d317cd10761fe86e68713106c1c4441784821abc0ef411f8556047a1bac079159d07765dc84e309da07743fe8a6481bf00e45968251062e06741e28bb90dbe0da422b80de847b094426f84f509e22ddc5dd831704790ae645c8323048a22a41774069846e104c2da406780d2019a09fc49d027d074e0138375000e1aec15c81d2806f00dc3ec44118832106c551440f8bea319a203c47708ea327a1f9c56b0c3501262b3804887df17d44fd43eb8bea27aa19ec33d06550fa662383d78bea316a1e9c5f517690f461878604879f340411b43cd87720b843fd436f8832343440f418f915e063a0fec37706dd025608784ef004e07f404a43cb8a32144c1a543c380060faa1dec10f004e02521d9c54909950ec62a1854909710eae00787048713179c1c4437d89660af41be8596874b134c25b43a3801e1c021ccc4a50879077600a838b03ba0fb21c8c01509a6334c1c588c107d90e3622e86b48717133c22f41318bba04c43bd4389903e0db6379836684a732b461a828b15610776218833e82cb09940b2814c82f712ec0bd84be830f07740c3836d04a631521c3ca8b13b20944553438388aa1c4c1ec41f5869a1eba0cdc735033607d21b6c24b030d0d9e12885b086c3092c10f42a3873a0e541dc83b505460a1a12bc25704b216641a7c30b02b90d0e43987e110350c1618282f08673117400a809c866f113c38f85c8866b224440c432f80f601e4521426f82ba) (ReplayFast.packedGroup 6 0x1ec021434180e62a920adc437001e056a193c07916090b4e03a8a48842f0054435401789be1a5400b420d804a078c278820d042e12ea166c4f100710ac6314886707c618520d1c24d0da61b7c0d142ad81f21cb2149c31105ea1f8a13ac28b08aa1d8a130c07b00ee213212fc10f119909761d78a0e847f10641b341218622048211ec5db1b26005a0ffc0771499077618883c4831b115414585d082cf007c37440fd81fa2fba0a7ccbf09be224a063c115029e028c1078304804300840314049882a1e5c44c870e8087010c063804900a6059c00580790479059e02180c7009209d4029825d0015014e01f80290256049c15a80b30ff61eec029806101e203dc43083c302be0d92024c049018d057e0af83b2828700a4675412d80520ac431240c78086031c5dc8bef025a03f45f483230bf209840b381cb05ea2f9401184df0526280a096c0c717de010c07e80df822a0772063c00b01be031c0a1812d063a113c0f782d282870b340ff831c818f010c00583230bf20454130816703960ba417a80230052137c0638143023a18741a382ad047e091c1ba821f0d9a1c441ff83f90b662fca0a1c3b707720e5c13e823e81bf010c005818d000a045418e82d3089e037c166846f075e050c13188090872105a0c6c04300160b7c0ee831d059a113c12f83270bea05c414582d300f211bc1d7818c864f05f43888be1197e0c0626f82c284bf0c045e2425d80f22b4a0eec3230fe60ba408e83570c5e0574156825f047d00fe27a803e81bf0ff416f40598ebe0ad409382dd0f2a001a021c04301be01245ea80e906e6016206fc04301be2f2400581dd17962f4422786bf08de2f4a0eec5a517aa098402c40df80862f3c5e4800b17a2037c5e58bd1089e18a40be871117a6019423783af13fe32fc1fb84df081a0b0c01c81e10b862194138872a81bf002c27883fd0e4a03ac03c8ad080b317d45e3404f89e209e4002866880870c9c1f3825d009e002c2f184d308521d5402c8043029a10341b080df001e10c4669800700f204b412681dd074a0a840f6873b10ba08f62fa8ae083bb137c27683f9067e1c3c2a783dd0fb617fa06fc361029a037c2228003094a334a06fc14d1a520d0c449404389a61d542f183d5177e2edc5bb804300060d946698079159e037c4fe81dd086a0e940f6818b0ad615b430d861301aa0d0444440df847a037a1f3c25d009e0c9c1b943a988320e6e237875886e7045409d8d291126003c0a6834389da138c222832d8b2a14ba193c0e9009d010e1ea84d3112610a40ee8495165a010c4fe425d809e0126269814d0416206c219842f0fb20204324854500910636570832d141905ee342877a823b05ac17940e786a209ba027c04f17de03f40278bb901ce04745f28be9001604545f58bed049a179c2378453031a29ac56a8ccb140610643ad87be823b2fa4017826101de2dec5eb81090faa2cc2073cbef01fa002c0e680e717ca18a45f6825d09be13b42718cbf05761c6418883211a0608dc11c8cf100ea091c1528ad514d606ac15440fd8bea2f5a027c04f001605ec19381ff01fa0474084810f0686016208ec11d068704b414782d2825b30142fa8bdc81fb002c1a18115089e0dcc096824d01f90dce12581a50ef90d0e08a811d97e62fdc12685e708a601e408e841b0cea1fa41b34327863a300c005826117ea0a3c603417b978a05ec18041ff87fa03ba0bdc00b1782113c5df8261177607bc5e1408d81c20af2027c00b064e023402782cd063a18a40be806502f6137c43382070c320e8425b832b09a20efc15e888e82f71c4465f80b103fe2e020a1ca0d0bea2802027c00b009e05ec0a1432d999629da0bdc62902fa097426f84ed01620c4415d4143822a18a40b8817d051633045fb825d09da0aec1888cf1046e092c08e404f839a002c5fa862904ba301c26f84ed09c611bc0bd82bb0982135c188804f00de01d431182a7141610340a1408d81ce0c7427883fd0e4a023425d40e789e204541a58725011b02340734327978a2f0418083271776002c5e1825d09be13b42e7869d02f50c9e00584f107fa01e439280eb159d0c7660485f517bd0c062fa8bb6851f0934209846f07ee0a3c337870e81df13c40f1872501de12ea130c4f104c10b4e60585f517c10b365fc85f517b10a4626b875484f313c410381e284c304540a3834b0e4a03be35e80ef01ce1aa42c68025088d09761038146848701d4535412d941201e403a812c83df11bc35f41d588de0eba0cac4df197d05f6383875303a905c6227834309820b346be864705ea20420abc3110161019627a8064829b134c0a6836907ce159c196414395ba09e4539412d94e2332c56d412185ea04d208ecad7140a332c53640fd834a07ba062ca0115a6332c534402f805e13cc062810f01f903960e282f0815311dc155837280cb043c161400b8806002a01fc10f0eaa0ca425f861b0ad61af2005c03f17b6002c01dc00d0231002e0058bdb069613040a3803b17e2281c0e681cb00ca2dfc1888bcd01522fec14883c517ce1b7c26a8457104e2cd2054cbdb001600fc409814706060bc41078810807f100c01f4081874a0da432788670ad6062a03fc69102d900fe5ed881300160d2c0a38065179a13045de803b17e2224c5f382c3007d0196191830105d1013e12580170aa6))) (q (ReplayFast.packedGroup 6 0x6408a8c290642038c66583251422061c1d48c268273333c08a835d0b3a07dc39382f9036e04e4295844306f60abc044402f80ae0b8c1f8831f005e05ec18e8ae918260aac03b804304760c4411c417b87e2015c171831f005e006408a8c25072e2e141af825d1996284c20a831909be138c2ed80c705521c3c59c824702f50d7e02b835d047616743938321064b0bfc157889f06be0b6a18fc05703c62ba4173c07700860c8c11d4161856a08ec2ce889f063e0d7c093401980ae00640b083670485058602b8ae900e2058200cc057022a0a341db846f00ea01ec1cb804306ba08ec2ce801906220d9c52882f5022a297409e89d50a56110c0db81db05ce0c9430443b783c6015c1f882e3005e0ec608a83a389a634a410587c110350e5e0e6805683c71ddc02bc05703c6044c1cb425d9016010a0f1c1e308d2109c23481e300f21e7a10acaed071227820f1c21508d2078c2378c1f089e0974665842a83c711a410a83a3199617d40f143a388de17d46208389142d0b4e0878ccc842b0b4c10a8397868611a210ac5e3022633ac234807504290ac60898ccb09ea1d540fb81030779037606e8052848701e4202423984720ac412186da8713113c1d7437f80f230e21b7c07915c90db601480590266076c3e84333856a1ac41aa837f03790c76237847715d1015e62185f51841000627a8329115a015c0004215842a29e2169c7bd182d08be26f820682ef12fc11784bc80af015c0bb41398cba04e40db422f89be08ba01fc03f05a6000627a80010ea90c6e26f83198c5206ec433811d02e60e84160858d0b1610fa169c0291ac10ae603d8bc28283109c60d402d805a0ca427a81408047008c15c42cd82260e8a127c63110c9090e3288332832718a40b5402f982600bc0898c2f183630d461c819315d2090c612841306ba08ec61b83110bce093c5098ccb14fe1fd41c187070512330432a8286849f0db41e2424382260a34509841904a208ec61b83110c4e1bcc1e2419388ee0aac1b78a13060e3094209843306c500be6098c1b00162014617800b186a064c612824304ee076401781cd170900be50982510826031c0a48a13005e2ce2121c1151996202a0c9c00b00e605861b38a7e805f00bc18c410d86360bec274410186aa05840dc40eb86aa0a1a074c07905a5013e2fa8cb080571a1c2dd4025804a00ac0808115009e03a41cb85f519660ff464b404f804a00ac278840901d620ac28f8101022a04340c9804f01d21f7403d80fd083a0c72106c5f514c507d603d824283c701d4543419d83ea0f1208dc00d053603c408d412580e6002a077c01310d9038e53d80751849029e084824e806317d45ea402f822a063a012c389004a029c224402581d2013c05383f1004a028401783b1175e078c07784bb0a5a0edc21040258062049407180a7033a31b463f8c8319020aac012419d814e038c23582cd0bea32c45b48cb3033a0ff41068a3a87130494018402587fa0e24012810081c700c4053844718c604940714447888e00c6074803088e7214c624445780e22ad2071c5f5189100c6018845701c5116631b8ab481c700c408a804f01dd00960128a248063043405380310226116402140318062029c2398c6d1892320c58382ab014e31242788101097600942608a2501c6013c63f4473814e10c4053803108d613c408084bb004a13042fa80a718c632d451d82ab01c6013c658446b8bea325a234cc1b0bea30ea018c0311ac2010c053845980ee112658384318bea2c82210c5f517250ec65cf83fd17590e3603b804285bf10841c642798d46217a10ac5f5150d029e053802f042a01e4565802f042a01e42184215842a029e09280a68277006c09d421580f2029c16f827900ea01ec5248ad310ba0a6c07484f116060ec410a8469009e2c2213cc0e905be01e408684f10bea2c9c58b804f007210745928ac7033a27aa053c0a7022a13c40f1834b04f211240774279814e045413c40a785be13c40178039014e1164027807915962c0c584846900f62172234cac309e212ec10684c110de279222cc0790f3e01e402782df0f6213c401c802f0bea2b343ea8ac6880b01d452243b187621184252849d08090ade1ae82b70e16086c3fc42df85be0454027845901df03a4077445985be115e08a84f103c60d2c224c52d076f167411d85fb06420b0430942df876e013c16f81130686111e16f8113006213c43d486ff042603a41b08446888300546b044358bea2bca1dbc0790869011e0098046838317d462b40bf8b1202fa0cdc1c1033502ce16880b282530edc0944437820a1b3a1bec54f06f9036e08a80da865f01d41974305820a220a083c107060906ce2a381b2812f042404b443595e617d45804433862208ea05fc1150a5602fc3f644318bea2b32163c113058d02fe2a680be885f17d463442c78a560b1a216c1130b12074429580be86d7104c1b5442b80ea29e2213c07915c5107e084816687330e643a5843c8837332c4f84417952e332c510440b8622231a1f3ca59199627d20d1c3e7154d02e620981a31a161b5405c440380f620521fcca991996288a1f3cccb145d0f8e54e8ccb144d0f0e5588ccb14710ece0398042872f32041fe8c6c86eb091c16dc80105b6077a1b9c24705510d9e00a813a868f113c5a442ef838a057444782ee8687) (q (ReplayFast.packedGroup 6 0x50619182e905fa051a06ac411154d02f658f831513cd02be2b68204805b005c0a0802d002e1e7a016c017005900fe386871902a100b603c8468802f00fc06a80af002e00b45818b07017a18dc5248b0d1616114414581ef02e22c2205ec0bd160d035600b803f01aa18dc2fa8b2100ea293a06ac03f028503261458382807f032400b8077007e1f4a064c5f5002e01dc03c807108b2010a01fc637008500b600b803f005a2c1c16680bd80f62b4a01fc017007e01fe0b18342807f10c4016c017059a0e3200bc03f015e00b400b83f10f6e01fc3408b0307ee1c3c66b8285161501fe0648113007e00b410b80e8807f00b4583801780f201fc01680af01920fc40898a2518da1f5c20a801700de1d3426080a7007d01fe03c80af005a0324089889309a6178c21484df144a01ac03f8c7e805b02f401680af01aa0fac3d185f5164e113c1d7846f1651035601680c90226224c26984df0192044c05785f513d6029c0358b24817b10c4016c079019202bc2fa802c814f18a42ff820b1165005e20a8d0b0daa005c1fa402d805a11dc65a402d82ce01c464b80d5156a01bc26081130976137c51d8c9707e200b42718cb3175e02f404780a706e632c20b3c113042e17d422b402d84fe00b2064c043019201dc03d8b068287010c03d8430826301ec58840dd8bea293a06aca3b082a325a064c5f501922b84066c07b1641032603c8077001503160898216815f0094057884b160902be012869700f2022204bc4d7012d0226012827480b3138c15440558bea2d8a029c54908c100fe63f8c83190231b44278a248033006459d40078bea2eaa000c00102260d0c01f8001000e2a6c0878113025600a415a8133024e1f340d580b304fa08bc0ae400780ea00bc03e8001021e044c01f812b000e049c0b080af1901001e03e812b024e03740b04001800200fc044800700a601545cb8861153e322c237807b00b22f7a02ac03f0052031402a8167152e2a8434581d513ad03160938247000200fc064844f019a035466580c5169628a420a877f0ef90316227803f10c2029423783af00f6016406240d590c20ad401f8aa1003a07bc01a86c707c503362278b9914be11bc66583af13f1032601f8861000231cc5c78a9708de01641a1405380ea001e01f8029000e014c02a8a9a80a7001c01f8089005e014c5a28133024e2a6c6368311048e332c51284150262137c17c84bb18fe13043ab4007807e3204044802f0516001c0b3812718da28941238455082a1d8a003c07d007e32040448029000e00bc00e80af856a049c3638c8318da091c0c68c7e811300bc000803f0256050c044807514be2a8415a812708de10a41468a5313ae058437180cd153a0e9c06a83328113050c01f8c81153600bc000828b051a00bc01f84d3025a0ad40dc8a2518fe11b4064405380022e4a01fc5f5007e044c087812b00520ad409981270f9a02cc0ae805303560a74057827c80a700fc089810f00a6010c093812b02c201ec0444053807e044c087812b056a04cc09380530d8e1ac40b0822f853a02be143837700ba2042053ca3b192e2da420a82c4807f17d401f400180520004169403f807e332c0b78089056a1b1c03a8abf15522af40578aba811300bc65a8ab5192e0ad409386c71966091c0c68cb0807f17d40538243007e0224236846f1482327415a841505f206e2044c243007e029c117802900f601d4003804300b22aa44ef83891579016615a802901121b2c358805906da06d4329422f976a27ec5d1846f07122eca053c243028608bc23780a6845f01d455f40a7848600fc0a18029014e09e4017807b00ea010c4ef8a5b056a04cc37180cd06222aec0ed8609045e0cca13cc07514c5090e2fa82f1005e00a451d81271966091c13c8c97082a090c02a8b69058b0b143f34279824e091c0998311056a050c55a83c9019a224c36681db04f10be609684c103c6194c6cb42f18a7619e215cc019186109d62fa8ca484bb1f64669425581e61cb2122c0191885090e55a82751965058615a80290ff6225c44e816104a9090603d834081ab04b42588866819b00a406a80cd112e0902096c12b005204b4348820b02b9085607880090e65081e2fa8caa83c712c410341c58b3610e407b862300d906e609580290f9a09142738772830f0c2c303403d837e1cf40dc40198032009401e8ae700f200640c3403d804a006401e8bbb00f6061e0128c2e807b009400c803d185e01d453e817b86ba0444178823b0e4e0c8417f81c5055e0a5c44f4163822605ba0b0c58d0401040603c8c2e805b043c016403d805e009401e4089856a1b2c0148089111607e43e6815c81c7117c40d820b057902fe08081be80af0fb4390845f09ee058a01ecc330bea3062017c019005e0dfc577402f80ae031c00c8c39057200640f18c15167630e40178c2b00ae04541f8823b02720c445c38c3f00ea2a146658a15082a0a144558707187a0c6c01e402f8032015c017807506ce2a12017cc39003300bc1a18057005e038c1cb846f00320d7411d80bf0e4e0dbc191832100f2090c10a8aed02b20024227815d0d7e03e414b8aeb113e027405a873f08c212942e040e3805e0d0c237801901c601d402b823b06420d74393859d064a0bfc0e282af113e0a5c54187df0d7e2a02071c05702c2167411d835d0e4e) (ReplayFast.packedGroup 6 0x5442698b0707da103408f41019002091c1e7405d802619b414f813b0462099c1a740418082040402e85f500f22c720a8c01300ce046a080c041001a01740808151053606842fa807902c72c5c5948b2713d611bc1c44151801a010402e81010dfa091c2fa8079162e2c94594822f164d0406127801301970a6c37e80ef061621ac269811307da080c396405d801a1bf4077830b0f42093c11980cb055e172c02e80d304f6035e076819281a70abc2e5829b00260ee416e864104aa02740e881ad01ad017600687a101de0c2c15785cb01a6058c02e819281a7093c077830b01961e8415785cb0dfa004c14d8069046619cc1dc82dd0c8209540e88101035a0ce419880d307ca1a7c30d406781e2004c134870500ce09b400d8cd309a60df40c382230e59046e4358cd309a60e2c089845d056e0fb2020c00d00d2093c020811b01de0c2c065832682370104034800d064e03bc185811b0f42058c03d8bd8823701a4077830b0dfa1e8414d8013049e08cc13d82d105ba08b4175809d0e5a06b42a88d6100f2178c58280d788c212740694041801a01a412780ef0616010406587b7049e03bc18580cb05360684009806901ae01e458483931615035e03481ae819708a43d0829b0b22046a020c00d01de0c2c034824f0466032c0b380410f6e035c3cb80790e1e1e3c58540d780f22792020c6fd048e03bc18587a10536004c034824f02c61cb406b8151082a01041ef807b0e0e0a145ef416787aa1bf4077829b002619cc16882dd045a0bac04e872d036606b42a8811308c205dc24e807901a61832065c01300d2093c11980cb02ce06be03c807b16062174435416781de0c2c3d0806902c601ec05e8bd682a301ec50040cb8dfa091c077830b0536004c33982dd045a0bac39681af10d631c46398a2118de1e6c1cd4067804e054200dc013004e1c14078801f104a0e64033400d803602fc0068274817f006c00682c4803701a4141800d8196003415c8233049e01a400d800d0196059c0dc85f5156a02fc0388b2083730ae42fa8cb3156a32d4658811300e2179c3fa8b210e0e07ac1ff823f147502fe08981eb058e18a4053826103c6133405f82a903f20e9c1358cee82cf003400d8c970bea032e034801b001a31b454d81b900e6002c0348c811906044c0f58a2501961c1c38883ff0bb6137c16181dd18fd0036006816700ea17d455e416780ea00340b381f30bea01ec53b41f3822601e42fa844f157e293c23781eb0409059e006801b0bea2aa2006c01b00ea01a454f8a970d1601a403d8a6903e600340b341f381d21c140b3c9d7075e11bc550401b8036059c1698ab28037059c00d807510d6044c167416783e6059c55582d3803621ac089812482cf059c0f982c580ea0942134c2690cd507ce0b3801b10d6334c269811307da12943c884670cb6164c2a7870f07ba1d4440d844503e60ae600585f500e62ad20f9c07900ea134c1f6840d19a61134435811300f60ae42d781f282cf006c0348cd309a60fb425284670a9e206c0b3828398ea07fe03a8a9882cf006c66984d307da12943c8840d089a21ac034865b0e1e0f743a8816700ea07fa128c5f5155d08161d789de83ff01ec3fb4027821e009c1d641f595c20b64566413b8026081201ec39f007904461ae811104361c9c09d41f383e6002a09dc13b055e227a0cec141043606161ae823b0e4e06120bac35d022206f209dc2950506057419082f280d301a406ac3030b3901a609d802500d203540ba803b140905d6034800b01aa00940348be5023229b408a845102ea2fcc162819c82eb045469383030cba086c1ab817502ba22cc4474175852a099c0ba40d5807603520eec251033d035601280d500d2046408a800b0f6a349c181865d04360d5c4598807111e1804260815d039a183c0ee878d052a0cd4392822b08e218e416e80ce83e701d453a41dd80ea274a06ac069023207d4005406980d201cc08c802500f62aaa034c03b03e6035408c81150f6a349c18183110cba086c1ab88b3100e223c260815d039a0a540ba8247016601cc03481fe81ab01cc08c8115004a08cc4ec8387154e035418181dd0dae086c45983dd0fb618020f9c03b05a601ec0398119022a276c0f986df1a160c042ed41f3822a349c18183110cba086c11b8357048e05d414a81f3071d0b4e08c824081ab03544ec42c58622349a0eec119022a2a9c0ee8d268233004c08c42bb822a0c8415d425580260a7c12a815c85770d6417942b9949a1c1453842b7888a0a362c585130a5e0e9213fc01b10d509e62fa8025146d098627a82c2849f0c2408488b309ae0c3430340cb944a32040658a9a845b0a5411682d1050d090e130832f001508be209839a842b0f8c584420987862c7a102c29f045907563f88cfd0dd5074e23783f719b2112a0dcc7d3160d063613a8c7482cf31fc3498c8282c71bf414d82670b21054600f82148287166c1274057802a015a015c3d50055050608882b6827f00bc15c410b802210da00bc219002d000600080228203042c0e940e384120aea016c02d004a00bc573409f827e027a06fc35502b102f626980e2805b00bc0128100804700b40118025057100b60178023805a0c8c11d802d06460ba40b581410286187426f804300f6045401180251632037c05e414788b61d020a1c2e70059)))) (q (q (ReplayFast.packedGroup 6 0x14b40fd81be8017214c62481150016304c0238130801704dc6298473004a31641ea80c7022a073459e8b8b0016287420a806f18ba01c4123877b05861a1426f85bc80e3009402c406f828e00fa005c02518b20454630800b19962a3c0378c5d0826317c2f380c880df002c08a8ccb151e049402bc11506ba04f40f180a6801700ec0388a8f004a31640e680c7022a332c01d812f021a22ec08e8c5d082601bc03b84c10016015c1a5411d822a332c16186290012029c27684e3023a19740ac84d10bfa0cfc19088a505dd04de2398115026e11cc6098115004a3164269889302de137c50e806b014e3172098ca8f00e6002c0898c630bea31241ae81c2815f06f405781b6825f11dc2388c60825b01e401d4123805e3042083c5e7164d038612c87ff0455036e40880e106a60af205bc24b089e10541ec80b70e0e0b943384085889200ce012811500660214048803b001a00b4314811d014e0074161832109a2133426980db09da12c43b7833f0e16010c098807b00e62c6452580b913ce002445280e48013002408a835106ae0d7445982ef052e0ab207cc1151126137c04e82f50fc6087c18886cd04761c4432b814c813b04542ce84248067024401d800d005a027408a803302de1b62019c09d022a05bc048803b004a021404e8115006604b46758242813b0274048803a813b009404e80f915ae01ec58c40f9801a00b40128b1b049a04b204ec00d005a0274589824d025a04ba04ec12f022a003401680950376021405c89e9058e0d7409682bb020e091c09180e500ea22ec5268009052e03e404e8d2b00d904be006804300f6048a096c00d005a04ae11d82930b39048e006802d163e025458840b5822a224c269805786ba015a048c8b70045023e006821300772c0401d8115086900ee01d8025016a00cc0478af519d6291c03a8af8811f2bf401d89e3004a2bdc05a8ac9160204ac57d803f0bea118c23f8af3011e137c25d803903961304560831102fe216c0a9812305ea06642ce8ad0811f02440478a47008e00b2095c02515ee00ec4f180a7098214cc3c640b59602021421a403b816a00b4580803b086902d6095816f15ea2bf415f812d15f2103443a80df002e0aec05a8800825b009457b8af9089e0f6438387110a660fda095c16f15ea2bf40128af715f6104c0bb852515f214cc19b4121802617ac12b813a823f0094557409381261cca07bc24d0eb903ce03c845681af09341258a3c813f1674090823a81132b1c2148b1680c328c421489f680bb09341258a34804328cc0108ba4803b042426b80a6802f086408f8001004a003c63a809f03fd003e00b81270266086409582b50a760074214809f001e058408980290f9a0094269805d11261eec30783c107a1003e01482b5059a003c3fd806101ee1be40af83ec803b005c10c80250002027c00e80d7011217d465440d7804a081a00ec219024e04cc014812b056a14ec0b08d61003a00a426b8039014604b430787bb0bfe0f043e04089804a049c1238263011217d46538453155d027e10c80170a760ad40958151005204bc3e68133013e07243dd829d02da0a1c0fe80d71021027e0938029056a14ec07980b305ae222c3af80d1022606d40fd81ad097a0b2404f41518c6e06aa08fc025023e31240a7815b002a21ac0898150829f047c6278c47189211bc622814f02cf28641d7844f1899053e08f814f1889056e03a8a8882a301ec5e3414f823e313c6248c47189a113c0f78c4b08de01940be81710e220a2c03c83f715122bcc2068ccb083e02fa08fc025023e214a078c01f01e2332c42488250312163421e411f823e10ba0a1c0751529047e08f814307ae086423785f5171a01e42148b01167e017463286e3143e0eac1a1405d89a6056c053800300b9050e08f81c107ae11bc2fa8c67089e07bc632862902fa1c4465f83f709be1034433861910020e8419e411f885e103c46285f518b6315c227806503de3192081cd0b029d0366006824481a7106c56240cb839e00440e38103012d02fe0a1834880b3016416140b9822a092c20a81a507b613041a584df0e06176c188870f0f8613a204ac115017101a603c8c9680cf137c205405d8bc6134c66983ed1ac212941b084450306020202bc2e90cba183c17f88b30bfd01063aa84f504be02541de81f70d79009e0878020803718ac26685fe801b01a4127800d00362d142fa8b688037006c02080268037009400d800d00ae093c2fa8b7280af093c0068057004e006c37e82470bea2d645b18b6f045e2dd202bc025004e010408f8027804a02fa00dc00d00d2093c5a480271682015c009801b01b2019a00dc041049e00340348b431682113c03c8ac3003627b41d7846f1695009e02b8069049e003402e82df004e019e03c8ac280bb015c12780410195015e006824f00d201d4529402789ee136402b400d804a009c006804180ba18a40f483b901de035c2e54027808201a40c6804102a2009c006824f046603bc37e830b048e034c03385f5192e32c465a81d51641034e37e87a10536004c13d82dd045a034c175872d1aae06cc12f803282a3003408fc24f0197004c0a880ca804f01040068069190231fc64185e702ce31b4209811f160e01040348c7f001a093c013801b1726289441381878b7e08fa0b3c069190601a463f8013049e) (q (ReplayFast.packedGroup 6 0x405340b580020392059c00110c102be00083f8814300041f3409d80020f0a04dc001034502660008416812f00041614093800222ea047c0011165023600088a2810b00040f540818002332a03fc0011991018e00084ba80c3000425f4053800206fa010c5f5001f005462b80530016008454a800f0259014e0128c5a801f0004665800f143d014600083ac80970a54025400f882a31a423787970e1e335c1428c66800b01e40bd803a800706140a0400180020034012813f00060014007807e800b04540008003004a0034089804300a204240a483d500f631d440e8c83190201dc04280731536001463f85e701ee011423680f114490016000800d0212044c0288149022a001403080b300fa02fc13880630872014c0b6407d801a08cc1398887077e0234408406383ca09c4268816c8007000400680890006014400085f50212045403e807b00c501f602880010e120c5c442824700c300041198051029204540ef862910020b6c25586af05960a1c198816a80070004006811300850006030807d000202040014089804a04fa040c113006301c4018400380c201f40898115000201c45e34001822a000c000407f802a208a03ec07d004a04541f4407d804a000c09f4061822a005a001c0050006089c02582310616089c0a2400f80c200540128219022a01f40078001029d003e0078c5080fb01443ea831702262214123824b00a2052408a800501fa17d403b8c99162e28c440081df08720b2c35783cc80c3044c08a801517ae01ec6364051821e018402885f502262e0a030c07b0cf20142007c115001d014608a84031725013614c80ea80970a640a24045830e1d2201ec00b00f605ec5e5403786560cc401e401589a600540228113014e0094214827f027e05bc16380c50eaa00dc02687690c0e0c3c3d28443076a0f041b8827d015e0a1c09382a5009501362698015008a044c0538025085209fc09f86a7018a1d5401b85e51166083c1da8381015e0a1c15282b50097005c2fa8025002a00dc0b7827f027e012c02686f7046a1ee4513404d82de00dc36f804d1452040c512404d8dae339c36f802504fe04fc01b84d30976137c30f806b04a6040c643404b80ba08d436b85f519ce288c63c81f1153101162698361008a020440d84ed017a0182022c42909a61d5401b8361029a009402584ed072201843b485ff0c0e183c028852702ca1544026813300fa04fc021830f0f4a005c1da837104020a1c02282a500fe01ec0128c7516b602843ea8c9e80ff134c32d87191a0601ec37b825280fb00340378136809b00940a68361009613b402884a5088a0f84269839100c2181c3b48755006e178c214804d00fa0c3c006813700f2023a03ec37906e22252028c4d3004a0994196805080c30534030842304c90186293854f02c9012e1b0814d09a61d5401b85e30852009444983a50c96000c0f68d4d0096062c08d873b0ad6013403082bd041e0562030c7690c0e186c198832b073a03b41da85cb061d00de05a83b109a61fb41a58567060e00940a6852f06c222f200ac015006e085c13f8023004a1ddc0008ca500ea047a01bc015006e134c2f18025000604541b28cd300c201f40008017186501f6252818104261112030c4d306ca044c2c9828c802b00dc005803700c200540a14061806e21ac089807b17a9013601186f504b617ac049404583361cd43e381a70f9100de0068025006e30cc0228c7d022a0c1c04e8217146e0bd408f824b00c20c44026406184760eca026c00d0fc630ca022c025006e10a45b184d3008a01346534045804a003461987d50eaa2eaa01bc045009a00da022c0d9008a134c21480611476199c183806399622da43ea8c8480c3134c3aa8bae806f134c3aa8045001a018401b807f13f5018606c830701ae03e201bc4d3008a018401b840d06ca05bc10b807513bd01862378061191900de00685e307ee1c6403d80370882010a030c46f1972036421487d516e9011606c804d0089012e08982a1042101161258035001a134c025806109be03e4022406189a600941b48893074a192c0898543094a0ada025c24b006a134c21483d50eaa012c17b8885062e2ec403084190e321d3c1fb823f114e17645da404b96de2cac20c83170e8a177c3f24045945632240358c22806f00dc026804b00890136269881b0746082c001825c808b10a42698755006e33e4022845b07aa018c030804d1699018e55d807519610186006806300c2285c3ea89fa80c7340c67c800d078a0c5c5958857171101362698755009628ac5cd88271911012e00680b500850116006816f02260c1c2698667085200dc59b8bc517c6218c602403780e601ec55a402180ea002a008c4d710e2032c01180111ac2031c43880cb039e042c01c8169012e028c022809b0362113408288af00961c5c1a2804d004a200403182f5051200dc14b80350a4a137c01680df02ba0e141ad8129060a076c04c80210f6e088436686d30e221c8c1fd844b18e9008601c84df085201f408b8021019201e40448b1503522c8a044c5f508de0224592810701ed032608e80c9162206a458f411d995e06a464a40c985560a9c23b80a90f96215418982490abd0086012869700f2008465182ab0db90266096800a80e301ec0054063820a0264022806280df01ec43b40478226) (ReplayFast.packedGroup 6 0xc014800904660054636802d18fe029c0328629012e130426881e3099a137c276823d067e289421c85c303c221e41238271095e02a4583801f0312033c00083a70c2900b612684130e6e067c387874d0b8e1b5426f803707b500a60048003001a00ba00dc0090006003401780c70016031c00a8003001200340e6810d012600a4021835d0b3a08ec16382bb029602d417a82ff0622023c09a87e30fca006c123833f005a17bc0ef402d804a32bc6488cad147203ec036840d015a0314155840706c500a60e680150012000c0cb802900e601dc019802d006200ec04e80b9192100ee04a8c95173e28b464985e7008900c603b803300e600d404080c5012a0902016c10d000600341198629012e038c26f83110642016c3f1840d05ea05cc073865c805300940018015048e0934125807300ee00cc06280591002077c04b801f08720b2c16a82e109da11f40684009807600940188b5b000600b400a81cd191e2e9401484e90cba0c441a88009011e28cc40888ab193d00a6012802d000600346178031007600f400a8c8f021a0bd417f802905d2038c0c980090c3a327c05d8a328053000c0068043004a00b40e68c2f05c60c4419087e500ee28cc1378028807b000c0068c2f06ba167411d82bb016a0bd41888297026a1f8c44f8c9f048e1d9201dc0251942000c0068c2f194a00b45558015191e119422a807300860d742ce82bb02960bd416080c30c6a18f443f4031818e00b6012818c8057004454c4029804a00cc58240238022010a010c0810042008c0148ac68047000c00680110086020403b80cc80430204001800d005a00840118b1680270204006802d004a32940098b628053008c03c8b6880470204001800d005a01a4010c013004a32940108013004e2eba010c023002632d41558477196a32cc1b58cb1196a08e401083171909008e00980811641004e040821900f200cc587807b0026010c0fa82d9085a0c5c44282471002052c21d834c803302045504017953a2e540138a26802702040fa87d51649003e1448311054a064c143400b8016009400a800f16de2dd45b18b5916d2025c2378b7309be0fec388817c801f005400180250016003c5b68b6116ae2d9c04b86290bea2dc426f8b4b02fa055c071400f801e00940058003001a0064009801716ba2d6c5af81710516295c03c80ca802f002c00b80230bea2d1a011c013002e008c2378097014e137c26085f5068e021a011c5f51689005e007800b002e2d944f9809700ca18a408680a709da138c071809309a20cfc19088a502ba0d4405a40178006004c007800b08de01d400b80218c52029c04b81e301c6137c0648311081a040200bcb6b00f200cc050817d012e1c440ca4013801e00540058003001a2d4c4f78b51014e025c31484cd09a2078c276807b067e010c2fa8439168220040f080db01c605d415d837b00bd003e00a80250016003c5b78b6316b2105400980c8801f000c0068035002a009400582330bea003c5ae8b43021a01641398b5b05a20b5c03d889f1665003e2fa8003001a00641258035002a002c119800f16a62d040868629012e05cc03380e2801f17d4001800d0032002c20a80c9001e2d1c009c1e3014d003e05c80028017000c0068019049a002c3f182f5046e340c00b80130b3a00940078b3300f62d6a007c2f5002e004c2ce803f002a2cc403d8b508017000c0068019049a003c10f8cf90016009400a8b61007e2d5a005c003001a0064007800b0556093410f8cf9002e004c18882e906ae1d0c11d84e90d9a0ffc01280330042005417d81cd169e09bc5af87cf13e10086001800d00320c44126800f043e33e436680170026002c155803305d20d5c3a1823b09d20ffc01f80f905f62d540e685e704de08fc4f740178bea00540128b59007e2d8a009c025002a2d0c01f8b40801f0c44001800d00320bd417284e91696009400a8b4316820a3c5a2400b849a341c37b4005811a13b41f94003800a000c01180250eee005c09f400380060014113800f078e008414d801301de02cc2f48661108e002a010c005001e0f1c0018243056a02cc0938225050e04cc1ca832902c1003e001800504b21e840938242801703fc3964003800a000c0058121056621a2005c021000a000c0078227005200ac2fa819d001500a603a8079149e02442fa81e68043001400180e1000a000c007822700a20084159815d0436002c01485f5005500a603a807901b90086026886902b9003e1138029056a013407085908007001400180290095000e002829b044e0a64010802b0006003a015c0f31641008603a80790122293c007c5f500171f4c0748b06800b002c0968021004a001400b803d000a0094007800a80430094002800b18220084623807b02222f2a007c075151900160078021000a313a007c00f0bea018c0058079007611bc01880250056048c06a808502cd00ae031800b00f200ec2378031002e0d742ce82ed05ea0bfc157889f0512088436686d30e221c8c65f84df00c21494225817b0055018e0058079007601d40188015188a05ec54540318016018c0388031178e0464037406380e2010a01bc4c100c50016005807b17a601d40028a928003000401b40cb8002034a02cc00100b103260008176818b000410440bf8002085201fc001007d02f6000818e814f))) (q (q (ReplayFast.packedGroup 5 0xae001800100ea003c00d8023012a00a6001801b001e0034000807b0086167417a823b06221f8c12387e500f200cc00a802502f601644ee4023801e0054001801b00020034011802900f604ac02140298006006c012824700b20172011c00f0006006c000800d004a01d403d804300f20d742ce823b00660bb417a82ff0622020415787e3026a2ab41ba889e803b01ec0004019818e003a009c09f0085003e00c801d0046003c0018001003201d401780150026029c04b84c109a213340f184df09da0cfc064840d100207842f7807d01022a8454f868b08de021a011c00f0006000400c800b00ea00bc009801b001a009463c80af0c52029c0be809700f6113c125817f0982078c35184df0086075c0aa82f503b606441dd4019801e004c01780150006052400d8001001a08cc01280230052093400c8b4300ea02bc01a803a8033006c001824d00020a3c01f845b19f2322c00587410792006451440298046003c009802f014a00540018149003600040068233004a31dc5a38075017e00d4125841502fe00da011c0130002000c006802900ea01ec0118a9c805300e426f800f00260004001800d004a01d4014844f02f201ec01540298002000c0068029153d003e0098025002a31ac017801b001e31bc01e803909ae107c26f806b144100f600d8003002a004c0078c6f049a00bc0008075168205240068233004a2a5c04c8081007705fc3cd803783b209dc05e87a6801f004c012801518d6000c00d802f000231cc04b846f09be01d465f80990e1e1c641258ce71a06087411a800f079d004e00a8003003600042fa83170026326c01b8c99003a2d6417b80750fca00865548021146100de18b800d0faa10045ac828b00f6008c55440138bea00540008075002600dc01280a7012e32a455e84c109be008411e8a3e806f17d401b801b003e32da01bc0251951004e001800100ea17d400a801b001a009403d8043002600c46538aaf0faa00445b140318006006c000801f016e2aec0108a3c8027000c0008075062e17d40128629003a05f404b800b0d46137c05885dd04f2004c557402f802a000401780790bea00040128b1d00ea293c0108162805f0054012802d160a2c0c2c7802f1612029c26080970f6e137c043402f804a2c14001801b00020a3c586402d80f20002015c02b008500a600883428037000c00680888013000c000800d0685000600d8001000600a4004802d0bea029c032801d012e138c26084d1175e2da426f84ed047a0cfc18b8a3b08721e0c442402d801200a4000801b009e007e001803f19f2340c05582e50dd9006e000801508d5000600d8c831902) (ReplayFast.packedGroup 4 0x1c00b80751541005e003800f1732004e001800d003a0ac40214007802a000c002800f003600042378007171e012403a89f90102297a003c001000e01d4001800d003a010c00a82b1152d001e0018001000a11bc007801b051e012403a8065002d00160038005004a0154002800300020034012807500f6010c0088250800f00140078025000e045c0028001004a004c03c80410d2d004e0138005000200941624005801e0004012800500262e4400c802703fd00660028013004a00640078b91000201041934019800a004c012800f05222e42009c003001a004c00e80428027167411d82f50622073400d800f0006009409a8ba6800b003c0128013062200140118b910eaa097c00c86bc8047064c1744013801e009400980651721004e0078003000200940e68ba9002a004c5ce82470ce205f200cc629014e064c30a81e3074e014a009c015004a008a007c01b0002003c00c8003001a01ec009402380b2025c053880109da138c0414019801e000400c80150006003403c807b00ea00a40198043006a020402b809a8033000c007801b0046025400c81490002003403a802b00f201ec019804301020d742ce823b05da011c09e82f506220a8c04985250a561f8c1238037156e2ae422781d3081a02d407a806c806f071419f83cb102d)) (q (ReplayFast.packedGroup 3 0x227c060828901160a043774005800e00240018005003602e40078001005a00cc09c801100ea2742008c00702f60022005c007018e002a003c02f0022004c00b80010022006c03a8007000a007c00c8065156d0066000807507aa00142fa80650061005e0088007052200042fa8015008201d401a80208023001c008800f0bea00545d14011800e003c0008011010201d41064011800e003c1e980070036000c002800f000211bc008800b00920fba008c003001e0004006807500f6010c2fa801114c5001e002800f0002001c0058429083e005c5cc8b8f13f2028c23784150a4a0cdc5cb4017800e0a4400540078002) (ReplayFast.packedGroup 2 0x1c0e6801b000e000400a802d00660014001800f001a01ec021859d04760bd419d82ff06220abc09a889f17420dd43f14005800e000400280790065001600280030036001c004859d05ea08ec18887e3048e0bfc17d800b022e003c000800d02720abc040807f0126))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25513 : (runProg 6 (evenMask 217) (s25513,get4 s25513 0) p25513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h85 h105 h117 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s25513 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5280,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z773,Z6782,Z773,Z773⟩,⟨Z1800,(R (R Z7467 u101 101) u125 125),Z1800,Z1800⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩,⟨⟨(R u5 Z257 5),Z5727,(R u5 Z257 5),(R u5 Z257 5)⟩,⟨(R u117 (R u85 Z1072 85) 117),Z6953,(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,⟨(R (R Z2026 u101 101) u119 119),(R (R Z7707 u101 101) u118 118),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,Z3339⟩,⟨⟨Z405,Z6040,Z405,Z405⟩,⟨Z1341,(R Z7106 u125 125),Z1341,Z1341⟩,(R u48 Z2248 48),Z3619⟩,⟨⟨Z568,Z6406,Z568,Z568⟩,⟨(R u96 Z1560 96),(R Z7303 u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2459 48),Z3877⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5389,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6829,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1845,(R Z7518 u119 119),Z1845,Z1845⟩,(R (R Z3074 u58 58) u59 59)⟩,⟨⟨(R Z298 u69 69),Z5785,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1138,(R Z6988 u119 119),Z1138,Z1138⟩,⟨(R u112 Z2064 112),(R (R Z7771 u101 101) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3422⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z6128,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u123 Z1399 123),(R (R Z7151 u101 101) u125 125),(R u123 Z1399 123),(R u123 Z1399 123)⟩,(R u112 Z2286 112),Z3663⟩,⟨⟨(R u5 Z627 5),(R Z6516 u118 118),(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u96 Z1605 96),Z7356,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2485 112),Z4921⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5439,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z985 u81 81) u115 115),(R (R Z6880 u119 119) u125 125),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1867,(R (R Z7560 u118 118) u125 125),Z1867,Z1867⟩,(R u57 Z3118 57)⟩,⟨⟨Z335,Z5849,Z335,Z335⟩,⟨(R u32 Z1209 32),Z7040,(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2136,Z3462⟩,⟨⟨Z508,Z6236,Z508,Z508⟩,⟨(R u96 Z1446 96),Z7238,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2375 112),Z3762⟩,⟨⟨Z671,(R Z6656 u118 118),Z671,Z671⟩,⟨(R u96 Z1649 96),(R Z7406 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2677 u114 114) u115 115),Z5072⟩⟩,⟨⟨⟨Z186,Z5624,Z186,Z186⟩,⟨Z1024,(R Z6927 u118 118),Z1024,Z1024⟩,⟨(R (R Z1971 u101 101) u118 118),(R (R Z7608 u101 101) u119 119),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z360,Z5960,Z360,Z360⟩,⟨(R u96 Z1247 96),(R Z7081 u125 125),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R Z2214 u59 59),Z3506⟩,⟨⟨Z543,Z6311,Z543,Z543⟩,⟨Z1519,(R Z7261 u119 119),Z1519,Z1519⟩,(R u48 Z2409 48),Z3828⟩,⟨⟨Z737,Z6734,Z737,Z737⟩,⟨Z1751,(R Z7440 u119 119),Z1751,Z1751⟩,(R (R Z2810 u51 51) u53 53),Z5173⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5309,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z6787,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z7482 u118 118) u125 125),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨Z284,Z5731,Z284,Z284⟩,⟨Z1095,Z6960,Z1095,Z1095⟩,⟨(R u48 Z2032 48),(R Z7722 u125 125),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3355⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z6062,(R u105 (R u65 Z441 65) 105),(R u105 (R u65 Z441 65) 105)⟩,⟨Z1350,Z7122,Z1350,Z1350⟩,(R u48 Z2255 48),Z3635⟩,⟨⟨Z591,(R Z6418 u101 101),Z591,Z591⟩,⟨(R u32 Z1574 32),(R Z7319 u125 125),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2472 112),Z3882⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5414,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z926,(R Z6835 u119 119),Z926,Z926⟩,⟨Z1852,(R Z7526 u118 118),Z1852,Z1852⟩,(R u123 (R u122 Z3080 122) 123)⟩,⟨⟨(R u5 Z304 5),Z5801,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨Z1166,(R Z7000 u125 125),Z1166,Z1166⟩,⟨(R u112 Z2071 112),(R (R Z7790 u118 118) u125 125),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3433⟩,⟨⟨Z488,(R Z6140 u101 101),Z488,Z488⟩,⟨(R u123 Z1406 123),(R (R Z7169 u119 119) u125 125),(R u123 Z1406 123),(R u123 Z1406 123)⟩,Z2319,Z3677⟩,⟨⟨(R u5 Z638 5),(R Z6556 u119 119),(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u32 Z1628 32),(R Z7365 u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2646,Z4943⟩⟩,⟨⟨⟨Z174,Z5459,Z174,Z174⟩,⟨Z990,Z6890,Z990,Z990⟩,⟨Z1873,(R Z7580 u101 101),Z1873,Z1873⟩,(R Z3181 u58 58)⟩,⟨⟨Z345,Z5864,Z345,Z345⟩,⟨(R u32 Z1218 32),Z7055,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R Z2162 u58 58),Z3467⟩,⟨⟨Z512,Z6256,Z512,Z512⟩,⟨(R u96 Z1456 96),(R Z7243 u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2385 112),Z3794⟩,⟨⟨Z694,(R (R Z6676 u118 118) u119 119),Z694,Z694⟩,⟨(R u96 Z1653 96),Z7413,(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2749,Z5097⟩⟩,⟨⟨⟨Z190,Z5671,Z190,Z190⟩,⟨Z1029,Z6935,Z1029,Z1029⟩,⟨(R (R Z1975 u101 101) u118 118),(R (R Z7629 u119 119) u125 125),(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z375,Z5970,Z375,Z375⟩,⟨Z1283,(R Z7087 u101 101),Z1283,Z1283⟩,Z2224,Z3531⟩,⟨⟨Z547,Z6328,Z547,Z547⟩,⟨(R u32 Z1531 32),(R (R Z7271 u101 101) u125 125),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2429 112),Z3854⟩,⟨⟨Z742,Z6742,Z742,Z742⟩,⟨(R Z1760 u97 97),Z7447,(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2864,Z5186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5363,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z6796,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1820,Z7492,Z1820,Z1820⟩,(R u123 Z3044 123)⟩,⟨⟨Z288,Z5745,Z288,Z288⟩,⟨(R Z1120 u21 21),(R Z6966 u118 118),(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R u48 Z2041 48),(R Z7742 u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3394⟩,⟨⟨(R u65 Z449 65),(R Z6084 u118 118),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1360,(R Z7129 u101 101),Z1360,Z1360⟩,(R u112 Z2269 112),Z3644⟩,⟨⟨Z614,(R Z6436 u119 119),Z614,Z614⟩,⟨(R u32 Z1580 32),Z7344,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2476 112),Z4790⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5431,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z934 u81 81) u114 114),(R Z6847 u125 125),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1857,(R Z7535 u119 119),Z1857,Z1857⟩,(R u122 Z3092 122)⟩,⟨⟨(R u5 Z314 5),Z5816,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨Z1180,(R Z7010 u101 101),Z1180,Z1180⟩,⟨(R u105 Z2110 105),(R (R Z7807 u101 101) u125 125),(R u105 Z2110 105),(R u105 Z2110 105)⟩,Z3439⟩,⟨⟨Z495,(R Z6166 u125 125),Z495,Z495⟩,⟨(R u32 Z1425 32),Z7192,(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2348,Z3719⟩,⟨⟨Z651,(R Z6584 u118 118),Z651,Z651⟩,⟨(R u32 Z1640 32),(R Z7387 u125 125),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R (R Z2651 u50 50) u51 51),Z5007⟩⟩,⟨⟨⟨Z178,Z5531,Z178,Z178⟩,⟨Z999,Z6903,Z999,Z999⟩,⟨Z1931,Z7588,Z1931,Z1931⟩,Z3211⟩,⟨⟨(R Z349 u69 69),Z5870,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1232 96),Z7069,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u122 (R u105 Z2168 105) 122),Z3493⟩,⟨⟨Z531,Z6272,Z531,Z531⟩,⟨(R u85 Z1497 85),(R Z7249 u101 101),(R u85 Z1497 85),(R u85 Z1497 85)⟩,(R u112 Z2389 112),Z3810⟩,⟨⟨Z706,Z6715,Z706,Z706⟩,⟨(R u96 Z1657 96),(R Z7418 u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z2757 u50 50) u53 53),Z5133⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5697,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1035,Z6940,Z1035,Z1035⟩,⟨Z1990,(R Z7692 u118 118),Z1990,Z1990⟩,Z3320⟩,⟨⟨Z380,Z5996,Z380,Z380⟩,⟨(R (R Z1305 u81 81) u121 121),(R Z7094 u125 125),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,(R u123 (R u105 Z2229 105) 123),Z3572⟩,⟨⟨Z559,(R Z6346 u125 125),Z559,Z559⟩,⟨(R u96 Z1546 96),(R (R Z7283 u118 118) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2433 112),Z3861⟩,⟨⟨Z747,Z6755,Z747,Z747⟩,⟨Z1765,(R Z7453 u101 101),Z1765,Z1765⟩,(R (R Z2890 u118 118) u119 119),Z5211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5370,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z883,Z6807,Z883,Z883⟩,⟨Z1828,Z7513,Z1828,Z1828⟩,(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩,⟨⟨(R Z294 u69 69),Z5760,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1126 85),Z6983,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2048 48),(R Z7758 u125 125),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3412⟩,⟨⟨Z471,Z6104,Z471,Z471⟩,⟨Z1381,(R Z7137 u101 101),Z1381,Z1381⟩,(R u112 Z2279 112),Z3651⟩,⟨⟨(R u5 Z620 5),Z6500,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1601 96),(R Z7349 u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2480 112),Z4875⟩⟩,⟨⟨⟨Z159,Z5435,Z159,Z159⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6857 u101 101),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1863,(R (R Z7542 u101 101) u119 119),Z1863,Z1863⟩,Z3109⟩,⟨⟨Z331,Z5832,Z331,Z331⟩,⟨Z1191,(R Z7023 u119 119),Z1191,Z1191⟩,⟨(R u105 (R Z2131 u97 97) 105),(R (R Z7839 u119 119) u125 125),(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,Z3455⟩,⟨⟨Z502,Z6212,Z502,Z502⟩,⟨(R u32 Z1432 32),(R Z7207 u101 101),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2361 48),Z3758⟩,⟨⟨(R Z666 u69 69),(R (R Z6612 u101 101) u118 118),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1645 96),Z7401,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2673,Z5058⟩⟩,⟨⟨⟨Z182,Z5583,Z182,Z182⟩,⟨Z1017,Z6911,Z1017,Z1017⟩,⟨Z1948,(R Z7597 u101 101),Z1948,Z1948⟩,(R Z3236 u59 59)⟩,⟨⟨Z354,Z5930,Z354,Z354⟩,⟨(R u96 Z1241 96),(R Z7074 u101 101),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u122 Z2176 122),Z3500⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6294,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1504,(R Z7256 u125 125),Z1504,Z1504⟩,(R u48 Z2404 48),Z3821⟩,⟨⟨Z723,Z6721,Z723,Z723⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7435,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2797,Z5147⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z5713,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1039,Z6948,Z1039,Z1039⟩,⟨Z2010,(R Z7700 u118 118),Z2010,Z2010⟩,Z3331⟩,⟨⟨Z391,(R Z6016 u119 119),Z391,Z391⟩,⟨(R Z1333 u58 58),(R Z7099 u101 101),(R Z1333 u58 58),(R Z1333 u58 58)⟩,(R u123 Z2235 123),Z3615⟩,⟨⟨Z563,Z6380,Z563,Z563⟩,⟨(R u96 Z1556 96),Z7296,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2437 112),Z3866⟩,⟨⟨Z764,Z6768,Z764,Z764⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7460 u125 125),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u122 Z2985 122),Z5257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5284,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z774,Z6783,Z774,Z774⟩,⟨Z1809,(R Z7474 u118 118),Z1809,Z1809⟩,(R u122 (R Z2995 u121 121) 122)⟩,⟨⟨Z261,Z5728,Z261,Z261⟩,⟨(R u117 (R u85 Z1077 85) 117),(R Z6954 u118 118),(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨(R Z2028 u119 119),(R (R Z7708 u101 101) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3341⟩,⟨⟨(R u65 Z434 65),Z6042,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u122 Z1342 122),Z7118,(R u122 Z1342 122),(R u122 Z1342 122)⟩,(R u48 Z2249 48),Z3620⟩,⟨⟨Z587,Z6412,Z587,Z587⟩,⟨(R u96 Z1561 96),(R Z7306 u125 125),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2461 48),Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5393,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z920,Z6830,Z920,Z920⟩,⟨Z1846,(R Z7521 u125 125),Z1846,Z1846⟩,(R (R Z3075 u58 58) u59 59)⟩,⟨⟨Z299,Z5787,Z299,Z299⟩,⟨(R Z1147 u118 118),Z6992,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2065 112),(R (R Z7772 u101 101) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3424⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z6130,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u123 Z1401 123),(R Z7159 u119 119),(R u123 Z1401 123),(R u123 Z1401 123)⟩,(R u112 Z2287 112),Z3668⟩,⟨⟨Z628,Z6536,Z628,Z628⟩,⟨(R u96 Z1606 96),(R Z7361 u125 125),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2487 112),Z4932⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5440,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z986 u81 81) u115 115),Z6886,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1868,(R (R Z7563 u119 119) u125 125),Z1868,Z1868⟩,Z3121⟩,⟨⟨Z336,Z5852,Z336,Z336⟩,⟨(R u32 Z1210 32),Z7042,(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2154,Z3463⟩,⟨⟨Z509,Z6240,Z509,Z509⟩,⟨(R u96 Z1450 96),Z7239,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2376 112),Z3763⟩,⟨⟨Z676,(R Z6660 u119 119),Z676,Z676⟩,⟨(R u96 Z1650 96),(R Z7407 u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z2678 u114 114) u115 115),Z5083⟩⟩,⟨⟨⟨Z187,Z5649,Z187,Z187⟩,⟨Z1025,(R Z6931 u125 125),Z1025,Z1025⟩,⟨(R Z1972 u101 101),(R (R Z7611 u101 101) u125 125),(R Z1972 u101 101),(R Z1972 u101 101)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z365,Z5963,Z365,Z365⟩,⟨Z1254,Z7084,Z1254,Z1254⟩,(R u123 (R u105 Z2218 105) 123),Z3512⟩,⟨⟨Z544,Z6315,Z544,Z544⟩,⟨(R u32 Z1522 32),(R Z7264 u125 125),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2410 48),Z3829⟩,⟨⟨Z738,Z6735,Z738,Z738⟩,⟨Z1753,(R Z7443 u125 125),Z1753,Z1753⟩,(R (R Z2813 u51 51) u53 53),Z5183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5312,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z6788 u118 118),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z7485 u119 119) u125 125),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,(R u123 Z3031 123)⟩,⟨⟨Z285,Z5733,Z285,Z285⟩,⟨Z1114,Z6961,Z1114,Z1114⟩,⟨(R u48 Z2035 48),(R (R Z7723 u118 118) u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3357⟩,⟨⟨(R u65 Z443 65),Z6063,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u122 Z1351 122),(R Z7123 u118 118),(R u122 Z1351 122),(R u122 Z1351 122)⟩,(R u48 Z2259 48),Z3639⟩,⟨⟨Z593,(R Z6420 u101 101),Z593,Z593⟩,⟨(R u32 Z1575 32),(R Z7324 u101 101),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2473 112),Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5416,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z931 u81 81) u114 114),(R Z6838 u125 125),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1853,(R Z7527 u119 119),Z1853,Z1853⟩,(R u123 (R u122 Z3081 122) 123)⟩,⟨⟨Z308,Z5809,Z308,Z308⟩,⟨Z1167,(R Z7001 u101 101),Z1167,Z1167⟩,⟨(R u112 Z2073 112),(R (R Z7793 u119 119) u125 125),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3434⟩,⟨⟨Z489,Z6148,Z489,Z489⟩,⟨Z1407,(R Z7187 u125 125),Z1407,Z1407⟩,(R u105 Z2328 105),Z3708⟩,⟨⟨Z645,(R Z6570 u101 101),Z645,Z645⟩,⟨(R u32 Z1629 32),(R Z7369 u125 125),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2647,Z4953⟩⟩,⟨⟨⟨Z175,Z5480,Z175,Z175⟩,⟨Z992,(R Z6893 u101 101),Z992,Z992⟩,⟨(R (R Z1892 u33 33) u53 53),Z7582,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R Z3184 u58 58)⟩,⟨⟨Z346,Z5865,Z346,Z346⟩,⟨(R u32 Z1219 32),Z7057,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u105 Z2164 105),Z3488⟩,⟨⟨Z518,Z6260,Z518,Z518⟩,⟨(R u96 Z1458 96),(R Z7244 u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2386 112),Z3795⟩,⟨⟨Z695,(R (R Z6686 u118 118) u125 125),Z695,Z695⟩,⟨(R u96 Z1654 96),Z7414,(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2750,Z5107⟩⟩,⟨⟨⟨Z191,Z5679,Z191,Z191⟩,⟨Z1030,Z6936,Z1030,Z1030⟩,⟨(R Z1976 u118 118),Z7688,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z377,Z5986,Z377,Z377⟩,⟨Z1286,Z7089,Z1286,Z1286⟩,(R u105 Z2226 105),Z3533⟩,⟨⟨Z548,(R Z6330 u118 118),Z548,Z548⟩,⟨(R u32 Z1532 32),(R Z7278 u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2430 112),Z3858⟩,⟨⟨Z743,(R Z6747 u125 125),Z743,Z743⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z7448 u118 118),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,Z2865,Z5189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5365,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u112 (R u96 Z819 96) 112),(R Z6798 u101 101),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1821,(R Z7493 u101 101),Z1821,Z1821⟩,(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩,⟨⟨Z289,Z5746,Z289,Z289⟩,⟨Z1121,(R Z6967 u119 119),Z1121,Z1121⟩,⟨(R u48 Z2044 48),(R (R Z7743 u101 101) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3395⟩,⟨⟨(R u105 (R u65 Z450 65) 105),(R Z6088 u119 119),(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨Z1362,Z7131,Z1362,Z1362⟩,(R u112 Z2273 112),Z3645⟩,⟨⟨Z616,(R Z6446 u125 125),Z616,Z616⟩,⟨(R u32 Z1582 32),(R Z7345 u101 101),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2477 112),Z4800⟩⟩,⟨⟨⟨Z139,Z5432,Z139,Z139⟩,⟨Z936,(R Z6848 u101 101),Z936,Z936⟩,⟨Z1858,(R Z7538 u125 125),Z1858,Z1858⟩,(R u122 Z3093 122)⟩,⟨⟨(R u5 Z315 5),Z5828,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u85 Z1185 85),(R (R Z7011 u101 101) u118 118),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u105 Z2113 105),(R (R (R Z7811 u101 101) u118 118) u125 125),(R u105 Z2113 105),(R u105 Z2113 105)⟩,Z3451⟩,⟨⟨Z499,(R Z6168 u125 125),Z499,Z499⟩,⟨(R u32 Z1426 32),Z7193,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2350 48),Z3733⟩,⟨⟨Z654,(R Z6588 u119 119),Z654,Z654⟩,⟨(R u32 Z1642 32),(R (R Z7391 u118 118) u125 125),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2652 u50 50) u51 51),Z5028⟩⟩,⟨⟨⟨Z179,Z5558,Z179,Z179⟩,⟨Z1005,Z6906,Z1005,Z1005⟩,⟨Z1934,(R Z7589 u101 101),Z1934,Z1934⟩,(R Z3233 u59 59)⟩,⟨⟨(R Z350 u69 69),Z5871,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1235 96),Z7071,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u122 (R u105 Z2170 105) 122),Z3495⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z6276 u118 118),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1498,Z7251,Z1498,Z1498⟩,(R u112 Z2390 112),Z3811⟩,⟨⟨Z718,Z6716,Z718,Z718⟩,⟨(R u96 Z1658 96),(R Z7419 u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2759 u50 50) u53 53),Z5137⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z5704,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1036,(R Z6941 u118 118),Z1036,Z1036⟩,⟨Z1991,(R Z7693 u119 119),Z1991,Z1991⟩,Z3322⟩,⟨⟨Z382,(R Z5998 u101 101),Z382,Z382⟩,⟨(R (R Z1306 u81 81) u121 121),Z7096,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,(R u105 Z2230 105),Z3589⟩,⟨⟨Z560,Z6358,Z560,Z560⟩,⟨(R u96 Z1547 96),(R (R Z7286 u118 118) u125 125),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2434 112),Z3862⟩,⟨⟨Z748,(R Z6756 u101 101),Z748,Z748⟩,⟨Z1770,Z7455,Z1770,Z1770⟩,(R Z2892 u118 118),Z5217⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5373,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z904 u2 2) u17 17),Z6808,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1834,(R Z7514 u101 101),Z1834,Z1834⟩,(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩,⟨⟨(R Z295 u69 69),Z5764,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1127 85),(R Z6984 u101 101),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2050 48),(R (R Z7762 u118 118) u125 125),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3413⟩,⟨⟨Z472,Z6108,Z472,Z472⟩,⟨(R u123 Z1390 123),Z7139,(R u123 Z1390 123),(R u123 Z1390 123)⟩,(R u112 Z2280 112),Z3653⟩,⟨⟨Z621,(R Z6502 u101 101),Z621,Z621⟩,⟨(R u96 Z1602 96),(R Z7352 u125 125),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2481 112),Z4900⟩⟩,⟨⟨⟨Z160,Z5436,Z160,Z160⟩,⟨Z967,(R (R Z6862 u101 101) u125 125),Z967,Z967⟩,⟨Z1864,(R (R Z7545 u101 101) u125 125),Z1864,Z1864⟩,(R u57 Z3111 57)⟩,⟨⟨Z332,Z5833,Z332,Z332⟩,⟨(R Z1199 u119 119),(R Z7026 u125 125),(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R (R u105 (R Z2133 u97 97) 105) u121 121),Z3456⟩,⟨⟨Z503,(R Z6216 u118 118),Z503,Z503⟩,⟨(R u96 Z1440 96),(R Z7211 u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2362 48),Z3759⟩,⟨⟨(R Z668 u69 69),(R (R Z6616 u101 101) u119 119),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1646 96),Z7402,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2674,Z5060⟩⟩,⟨⟨⟨Z183,Z5586,Z183,Z183⟩,⟨Z1018,(R Z6916 u125 125),Z1018,Z1018⟩,⟨Z1950,(R Z7604 u125 125),Z1950,Z1950⟩,(R (R Z3261 u119 119) u125 125)⟩,⟨⟨Z356,(R Z5934 u118 118),Z356,Z356⟩,⟨(R u96 Z1242 96),Z7076,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u122 Z2179 122),Z3501⟩,⟨⟨Z539,Z6298,Z539,Z539⟩,⟨(R u85 Z1506 85),(R Z7257 u101 101),(R u85 Z1506 85),(R u85 Z1506 85)⟩,(R u48 Z2406 48),Z3823⟩,⟨⟨Z724,(R Z6723 u101 101),Z724,Z724⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7436 u101 101),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2807,Z5152⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z5720,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1040,Z6949,Z1040,Z1040⟩,⟨Z2021,(R Z7701 u119 119),Z2021,Z2021⟩,Z3333⟩,⟨⟨Z398,(R Z6026 u125 125),Z398,Z398⟩,⟨(R u122 Z1337 122),Z7101,(R u122 Z1337 122),(R u122 Z1337 122)⟩,Z2242,Z3616⟩,⟨⟨Z564,(R Z6384 u118 118),Z564,Z564⟩,⟨(R u96 Z1557 96),Z7297,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2456 48),Z3868⟩,⟨⟨Z765,(R Z6778 u125 125),Z765,Z765⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7462 u101 101),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u122 Z2988 122),Z5263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5305,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z775,Z6784,Z775,Z775⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7478 u125 125),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩,⟨⟨Z262,Z5729,Z262,Z262⟩,⟨(R u117 (R u85 Z1083 85) 117),(R Z6955 u119 119),(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,⟨(R (R Z2029 u101 101) u119 119),(R (R Z7711 u101 101) u125 125),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,Z3351⟩,⟨⟨(R u65 Z437 65),Z6050,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u122 Z1343 122),Z7119,(R u122 Z1343 122),(R u122 Z1343 122)⟩,(R u48 Z2253 48),Z3632⟩,⟨⟨Z588,Z6414,Z588,Z588⟩,⟨Z1572,(R Z7312 u101 101),Z1572,Z1572⟩,(R u48 Z2463 48),Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5394,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z921,(R Z6831 u101 101),Z921,Z921⟩,⟨Z1847,(R Z7523 u101 101),Z1847,Z1847⟩,(R Z3077 u59 59)⟩,⟨⟨Z300,Z5788,Z300,Z300⟩,⟨Z1148,(R Z6993 u101 101),Z1148,Z1148⟩,⟨(R u112 Z2067 112),(R (R Z7775 u101 101) u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3427⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6136,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u123 Z1402 123),(R Z7162 u125 125),(R u123 Z1402 123),(R u123 Z1402 123)⟩,Z2295,Z3672⟩,⟨⟨(R u5 Z633 5),Z6548,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1607 96),(R Z7362 u101 101),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2628,Z4939⟩⟩,⟨⟨⟨Z172,Z5442,Z172,Z172⟩,⟨(R (R Z988 u81 81) u115 115),Z6887,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1869,Z7578,Z1869,Z1869⟩,(R u57 Z3124 57)⟩,⟨⟨Z343,Z5859,Z343,Z343⟩,⟨(R u32 Z1215 32),Z7044,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R Z2158 u41 41),Z3464⟩,⟨⟨Z510,Z6244,Z510,Z510⟩,⟨(R u96 Z1451 96),(R Z7240 u101 101),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2377 112),Z3764⟩,⟨⟨Z689,(R Z6670 u125 125),Z689,Z689⟩,⟨(R u96 Z1651 96),(R Z7410 u125 125),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R Z2680 u114 114),Z5089⟩⟩,⟨⟨⟨Z188,Z5652,Z188,Z188⟩,⟨Z1027,Z6932,Z1027,Z1027⟩,⟨(R (R Z1973 u101 101) u118 118),(R Z7622 u125 125),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z366,Z5964,Z366,Z366⟩,⟨(R u57 Z1258 57),Z7085,(R u57 Z1258 57),(R u57 Z1258 57)⟩,(R u105 Z2219 105),Z3527⟩,⟨⟨Z545,Z6316,Z545,Z545⟩,⟨(R u32 Z1523 32),(R Z7266 u101 101),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2411 48),Z3830⟩,⟨⟨Z739,Z6737,Z739,Z739⟩,⟨Z1756,Z7444,Z1756,Z1756⟩,Z2840,Z5184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5314,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u48 (R u32 Z796 32) 48),(R Z6792 u125 125),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,Z7490,Z1818,Z1818⟩,(R u123 Z3032 123)⟩,⟨⟨Z286,Z5743,Z286,Z286⟩,⟨(R Z1116 u21 21),Z6962,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u48 Z2038 48),(R (R Z7729 u119 119) u125 125),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3359⟩,⟨⟨(R u65 Z446 65),(R Z6070 u101 101),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u122 Z1353 122),(R Z7124 u119 119),(R u122 Z1353 122),(R u122 Z1353 122)⟩,(R u48 Z2260 48),Z3641⟩,⟨⟨Z612,Z6428,Z612,Z612⟩,⟨(R u32 Z1576 32),(R Z7331 u125 125),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2474 112),Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5417,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z932 u81 81) u114 114),(R Z6840 u101 101),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1854,(R Z7530 u125 125),Z1854,Z1854⟩,(R u123 Z3086 123)⟩,⟨⟨Z309,Z5813,Z309,Z309⟩,⟨(R u85 Z1175 85),Z7003,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2074 112),(R (R Z7803 u101 101) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3436⟩,⟨⟨Z491,(R Z6152 u118 118),Z491,Z491⟩,⟨(R u32 Z1419 32),Z7188,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u105 Z2334 105),Z3710⟩,⟨⟨Z647,(R Z6572 u101 101),Z647,Z647⟩,⟨(R u32 Z1633 32),(R (R Z7372 u101 101) u118 118),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2648,Z4959⟩⟩,⟨⟨⟨Z176,Z5505,Z176,Z176⟩,⟨Z993,Z6895,Z993,Z993⟩,⟨Z1924,(R Z7583 u118 118),Z1924,Z1924⟩,(R u122 Z3203 122)⟩,⟨⟨(R Z347 u69 69),Z5868,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u32 Z1221 32),(R Z7067 u125 125),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u122 (R u105 Z2165 105) 122),Z3489⟩,⟨⟨Z519,(R Z6262 u101 101),Z519,Z519⟩,⟨Z1485,(R Z7247 u125 125),Z1485,Z1485⟩,(R u112 Z2387 112),Z3799⟩,⟨⟨Z697,(R (R Z6688 u118 118) u125 125),Z697,Z697⟩,⟨(R u96 Z1655 96),(R Z7415 u101 101),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2754,Z5116⟩⟩,⟨⟨⟨Z192,Z5686,Z192,Z192⟩,⟨Z1031,Z6937,Z1031,Z1031⟩,⟨Z1977,(R Z7689 u101 101),Z1977,Z1977⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z378,Z5992,Z378,Z378⟩,⟨(R (R Z1302 u81 81) u121 121),(R Z7090 u118 118),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,(R u123 (R u105 Z2227 105) 123),Z3564⟩,⟨⟨Z555,(R Z6332 u118 118),Z555,Z555⟩,⟨(R u32 Z1534 32),(R Z7279 u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2431 112),Z3859⟩,⟨⟨Z745,Z6753,Z745,Z745⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z7449 u119 119),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,Z2866,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5368,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u112 (R u96 Z822 96) 112),(R Z6802 u119 119),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1822,(R Z7497 u119 119),Z1822,Z1822⟩,(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩,⟨⟨Z290,Z5747,Z290,Z290⟩,⟨(R u85 Z1122 85),(R Z6970 u125 125),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2045 48),(R (R Z7744 u101 101) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3397⟩,⟨⟨(R u105 (R u65 Z452 65) 105),(R Z6098 u125 125),(R u105 (R u65 Z452 65) 105),(R u105 (R u65 Z452 65) 105)⟩,⟨Z1371,(R Z7133 u119 119),Z1371,Z1371⟩,(R u112 Z2274 112),Z3647⟩,⟨⟨Z617,(R Z6448 u125 125),Z617,Z617⟩,⟨(R u96 Z1599 96),Z7347,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2478 112),Z4848⟩⟩,⟨⟨⟨Z141,Z5433,Z141,Z141⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6850,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1859,(R Z7540 u101 101),Z1859,Z1859⟩,(R u57 Z3106 57)⟩,⟨⟨(R u5 Z316 5),Z5830,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R u85 Z1186 85),(R (R Z7015 u101 101) u125 125),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u105 Z2116 105),(R (R (R Z7814 u101 101) u119 119) u125 125),(R u105 Z2116 105),(R u105 Z2116 105)⟩,Z3452⟩,⟨⟨Z500,Z6172,Z500,Z500⟩,⟨(R u32 Z1430 32),(R Z7194 u101 101),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2352 48),Z3735⟩,⟨⟨Z660,(R Z6600 u125 125),Z660,Z660⟩,⟨(R u96 Z1643 96),(R (R Z7394 u119 119) u125 125),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2671,Z5053⟩⟩,⟨⟨⟨Z180,Z5564,Z180,Z180⟩,⟨Z1015,Z6907,Z1015,Z1015⟩,⟨Z1943,Z7591,Z1943,Z1943⟩,(R Z3234 u59 59)⟩,⟨⟨(R Z352 u69 69),Z5872,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1236 96),Z7072,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u105 Z2171 105),Z3496⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z6280 u119 119),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u85 Z1500 85),(R Z7252 u118 118),(R u85 Z1500 85),(R u85 Z1500 85)⟩,Z2401,Z3813⟩,⟨⟨Z720,Z6717,Z720,Z720⟩,⟨Z1712,(R Z7422 u125 125),Z1712,Z1712⟩,Z2795,Z5143⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z5706,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1037,(R Z6942 u119 119),Z1037,Z1037⟩,⟨Z1993,(R Z7697 u101 101),Z1993,Z1993⟩,Z3326⟩,⟨⟨Z385,Z6008,Z385,Z385⟩,⟨Z1307,Z7097,Z1307,Z1307⟩,(R u123 (R u105 Z2231 105) 123),Z3613⟩,⟨⟨Z561,Z6366,Z561,Z561⟩,⟨(R u96 Z1548 96),(R (R Z7289 u119 119) u125 125),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2435 112),Z3863⟩,⟨⟨Z749,Z6758,Z749,Z749⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7456 u118 118),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u57 (R u49 Z2911 49) 57),Z5236⟩⟩⟩,⟨⟨⟨⟨Z87,Z5374,Z87,Z87⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6810 u101 101),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1843,Z7516,Z1843,Z1843⟩,Z3052⟩,⟨⟨(R Z296 u69 69),Z5765,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1129 85),Z6986,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u112 Z2058 112),(R (R Z7765 u119 119) u125 125),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3417⟩,⟨⟨Z475,Z6110,Z475,Z475⟩,⟨(R u123 Z1395 123),(R Z7144 u125 125),(R u123 Z1395 123),(R u123 Z1395 123)⟩,(R u112 Z2281 112),Z3656⟩,⟨⟨Z622,(R Z6504 u101 101),Z622,Z622⟩,⟨(R u96 Z1603 96),Z7353,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2482 112),Z4903⟩⟩,⟨⟨⟨Z161,Z5437,Z161,Z161⟩,⟨Z968,(R Z6873 u125 125),Z968,Z968⟩,⟨Z1865,(R Z7553 u119 119),Z1865,Z1865⟩,(R u57 Z3112 57)⟩,⟨⟨Z333,Z5834,Z333,Z333⟩,⟨(R u32 Z1203 32),(R (R Z7030 u118 118) u125 125),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R (R u105 (R Z2134 u97 97) 105) u121 121),Z3458⟩,⟨⟨Z504,(R Z6220 u119 119),Z504,Z504⟩,⟨(R u96 Z1444 96),(R Z7219 u101 101),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2363 48),Z3760⟩,⟨⟨(R Z669 u69 69),(R (R Z6626 u101 101) u125 125),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1647 96),(R Z7403 u101 101),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R Z2675 u114 114) u115 115),Z5062⟩⟩,⟨⟨⟨Z184,Z5597,Z184,Z184⟩,⟨Z1019,Z6918,Z1019,Z1019⟩,⟨Z1963,(R Z7606 u101 101),Z1963,Z1963⟩,Z3264⟩,⟨⟨Z357,(R Z5951 u125 125),Z357,Z357⟩,⟨(R u96 Z1244 96),(R Z7077 u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u122 Z2182 122),Z3503⟩,⟨⟨Z541,Z6306,Z541,Z541⟩,⟨(R u85 Z1509 85),Z7259,(R u85 Z1509 85),(R u85 Z1509 85)⟩,(R u48 Z2407 48),Z3826⟩,⟨⟨Z735,Z6725,Z735,Z735⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7438,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R (R Z2808 u51 51) u53 53),Z5160⟩⟩,⟨⟨⟨Z247,Z5723,Z247,Z247⟩,⟨Z1041,Z6950,Z1041,Z1041⟩,⟨(R (R Z2024 u101 101) u119 119),(R Z7704 u125 125),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,Z3335⟩,⟨⟨Z403,Z6036,Z403,Z403⟩,⟨Z1338,(R Z7102 u118 118),Z1338,Z1338⟩,(R u48 Z2243 48),Z3617⟩,⟨⟨Z565,(R Z6388 u119 119),Z565,Z565⟩,⟨(R u96 Z1558 96),Z7298,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2457 48),Z3874⟩,⟨⟨Z768,Z6779,Z768,Z768⟩,⟨Z1796,(R (R Z7463 u101 101) u118 118),Z1796,Z1796⟩,(R u122 Z2991 122),Z5266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z5306,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z777,(R Z6785 u101 101),Z777,Z777⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z7479 u118 118) u119 119),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩,⟨⟨Z267,Z5730,Z267,Z267⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z6958 u125 125),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2030,(R Z7719 u119 119),Z2030,Z2030⟩,Z3352⟩,⟨⟨(R u65 Z440 65),Z6058,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u122 Z1348 122),(R Z7120 u101 101),(R u122 Z1348 122),(R u122 Z1348 122)⟩,(R u48 Z2254 48),Z3633⟩,⟨⟨Z590,Z6416,Z590,Z590⟩,⟨(R u32 Z1573 32),(R Z7316 u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2471 48),Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5413,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z923,Z6833,Z923,Z923⟩,⟨Z1850,Z7525,Z1850,Z1850⟩,(R Z3078 u58 58)⟩,⟨⟨(R u5 Z302 5),Z5795,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨Z1155,Z6995,Z1155,Z1155⟩,⟨(R u112 Z2070 112),(R Z7786 u125 125),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3430⟩,⟨⟨Z486,(R Z6138 u101 101),Z486,Z486⟩,⟨(R u123 Z1404 123),(R (R Z7166 u118 118) u125 125),(R u123 Z1404 123),(R u123 Z1404 123)⟩,Z2315,Z3675⟩,⟨⟨Z634,(R Z6552 u118 118),Z634,Z634⟩,⟨(R u96 Z1608 96),Z7364,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2645,Z4942⟩⟩,⟨⟨⟨Z173,Z5453,Z173,Z173⟩,⟨Z989,Z6888,Z989,Z989⟩,⟨Z1870,Z7579,Z1870,Z1870⟩,Z3158⟩,⟨⟨Z344,Z5862,Z344,Z344⟩,⟨(R u32 Z1216 32),(R Z7052 u125 125),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R (R Z2159 u41 41) u58 58),Z3465⟩,⟨⟨Z511,Z6250,Z511,Z511⟩,⟨(R u96 Z1452 96),Z7242,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2378 112),Z3793⟩,⟨⟨Z692,(R Z6672 u125 125),Z692,Z692⟩,⟨(R u96 Z1652 96),Z7412,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2748,Z5091⟩⟩,⟨⟨⟨Z189,Z5658,Z189,Z189⟩,⟨Z1028,Z6933,Z1028,Z1028⟩,⟨(R (R Z1974 u101 101) u118 118),(R (R Z7626 u118 118) u125 125),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z374,Z5968,Z374,Z374⟩,⟨Z1281,Z7086,Z1281,Z1281⟩,(R u123 Z2223 123),Z3528⟩,⟨⟨Z546,(R Z6318 u101 101),Z546,Z546⟩,⟨(R u32 Z1530 32),(R (R Z7268 u101 101) u119 119),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2428 112),Z3831⟩,⟨⟨Z741,(R Z6740 u101 101),Z741,Z741⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z7445 u101 101),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2841,Z5185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5362,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z6795,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1819,Z7491,Z1819,Z1819⟩,(R u123 Z3035 123)⟩,⟨⟨Z287,Z5744,Z287,Z287⟩,⟨(R Z1119 u21 21),(R Z6963 u101 101),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u48 Z2039 48),(R Z7733 u101 101),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3393⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z6080,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨Z1354,(R Z7127 u125 125),Z1354,Z1354⟩,(R u48 Z2261 48),Z3642⟩,⟨⟨Z613,(R Z6432 u118 118),Z613,Z613⟩,⟨(R u32 Z1578 32),Z7343,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2475 112),Z4763⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5418,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z933 u81 81) u114 114),Z6842,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1856,(R Z7531 u101 101),Z1856,Z1856⟩,(R u123 Z3087 123)⟩,⟨⟨Z310,Z5815,Z310,Z310⟩,⟨(R u85 Z1177 85),(R Z7008 u125 125),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2076 112),(R (R Z7804 u101 101) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3437⟩,⟨⟨Z492,(R Z6156 u119 119),Z492,Z492⟩,⟨(R u32 Z1420 32),Z7191,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R (R Z2345 u101 101) u125 125),Z3716⟩,⟨⟨Z650,Z6580,Z650,Z650⟩,⟨(R u32 Z1636 32),(R (R Z7376 u101 101) u125 125),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R (R Z2649 u50 50) u51 51),Z5001⟩⟩,⟨⟨⟨Z177,Z5508,Z177,Z177⟩,⟨Z996,(R Z6900 u125 125),Z996,Z996⟩,⟨Z1930,(R Z7584 u119 119),Z1930,Z1930⟩,(R (R Z3208 u118 118) u125 125)⟩,⟨⟨(R Z348 u69 69),Z5869,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1229 96),Z7068,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u105 Z2167 105),Z3491⟩,⟨⟨Z522,(R Z6264 u101 101),Z522,Z522⟩,⟨(R Z1487 u21 21),Z7248,(R Z1487 u21 21),(R Z1487 u21 21)⟩,(R u112 Z2388 112),Z3800⟩,⟨⟨Z702,(R (R Z6700 u119 119) u125 125),Z702,Z702⟩,⟨(R u96 Z1656 96),Z7417,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z2755 u50 50) u53 53),Z5122⟩⟩,⟨⟨⟨Z193,Z5692,Z193,Z193⟩,⟨Z1034,(R Z6938 u101 101),Z1034,Z1034⟩,⟨Z1989,Z7691,Z1989,Z1989⟩,Z3318⟩,⟨⟨Z379,Z5994,Z379,Z379⟩,⟨(R (R Z1304 u81 81) u121 121),(R Z7091 u119 119),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,(R u105 Z2228 105),Z3566⟩,⟨⟨Z557,(R Z6336 u119 119),Z557,Z557⟩,⟨(R u32 Z1535 32),(R Z7282 u125 125),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2432 112),Z3860⟩,⟨⟨Z746,Z6754,Z746,Z746⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z7452 u125 125),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,Z2885,Z5209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5369,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u112 (R u96 Z823 96) 112),(R Z6805 u125 125),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1824,Z7512,Z1824,Z1824⟩,(R u123 (R Z3048 u121 121) 123)⟩,⟨⟨Z293,Z5749,Z293,Z293⟩,⟨(R u85 Z1124 85),Z6982,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2047 48),(R (R Z7747 u101 101) u125 125),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3399⟩,⟨⟨Z459,(R Z6100 u125 125),Z459,Z459⟩,⟨Z1374,(R Z7136 u125 125),Z1374,Z1374⟩,(R u112 Z2275 112),Z3649⟩,⟨⟨Z618,Z6498,Z618,Z618⟩,⟨(R u96 Z1600 96),(R Z7348 u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2479 112),Z4854⟩⟩,⟨⟨⟨Z158,Z5434,Z158,Z158⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6855 u125 125),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1860,(R (R Z7541 u101 101) u118 118),Z1860,Z1860⟩,Z3108⟩,⟨⟨Z320,Z5831,Z320,Z320⟩,⟨(R u85 Z1188 85),(R Z7022 u118 118),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R Z7836 u118 118) u125 125),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,Z3454⟩,⟨⟨Z501,(R Z6202 u101 101),Z501,Z501⟩,⟨(R u32 Z1431 32),(R Z7201 u125 125),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2360 48),Z3756⟩,⟨⟨(R Z665 u69 69),(R Z6608 u101 101),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1644 96),Z7400,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2672,Z5056⟩⟩,⟨⟨⟨Z181,Z5577,Z181,Z181⟩,⟨Z1016,Z6908,Z1016,Z1016⟩,⟨Z1946,(R Z7596 u125 125),Z1946,Z1946⟩,Z3235⟩,⟨⟨Z353,Z5874,Z353,Z353⟩,⟨(R u96 Z1238 96),Z7073,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u122 (R u105 Z2172 105) 122),Z3498⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6290 u125 125),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u85 Z1503 85),(R Z7253 u119 119),(R u85 Z1503 85),(R u85 Z1503 85)⟩,(R u48 Z2403 48),Z3817⟩,⟨⟨Z721,Z6720,Z721,Z721⟩,⟨Z1723,Z7434,Z1723,Z1723⟩,Z2796,Z5146⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z5707,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1038,(R Z6945 u125 125),Z1038,Z1038⟩,⟨Z1996,Z7699,Z1996,Z1996⟩,Z3328⟩,⟨⟨Z386,(R Z6012 u118 118),Z386,Z386⟩,⟨Z1315,Z7098,Z1315,Z1315⟩,(R u123 Z2232 123),Z3614⟩,⟨⟨Z562,(R Z6370 u101 101),Z562,Z562⟩,⟨(R u96 Z1549 96),Z7293,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2436 112),Z3864⟩,⟨⟨Z761,(R Z6763 u125 125),Z761,Z761⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7457 u119 119),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u122 Z2984 122),Z5242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5381,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6817 u125 125),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1844,(R Z7517 u118 118),Z1844,Z1844⟩,(R (R Z3073 u58 58) u59 59)⟩,⟨⟨(R Z297 u69 69),Z5784,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1133,(R Z6987 u118 118),Z1133,Z1133⟩,⟨(R u112 Z2061 112),(R Z7770 u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3420⟩,⟨⟨Z478,Z6126,Z478,Z478⟩,⟨Z1397,(R Z7146 u101 101),Z1397,Z1397⟩,(R u112 Z2285 112),Z3661⟩,⟨⟨(R u5 Z626 5),Z6512,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u96 Z1604 96),(R Z7354 u101 101),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2484 112),Z4916⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5438,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z984 u81 81) u115 115),(R (R Z6877 u118 118) u125 125),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1866,(R (R Z7557 u118 118) u119 119),Z1866,Z1866⟩,Z3115⟩,⟨⟨Z334,Z5837,Z334,Z334⟩,⟨(R u32 Z1206 32),(R (R Z7033 u119 119) u125 125),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R (R u105 (R Z2135 u97 97) 105) u121 121),Z3460⟩,⟨⟨Z507,Z6234,Z507,Z507⟩,⟨(R u96 Z1445 96),(R Z7226 u125 125),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2364 48),Z3761⟩,⟨⟨(R Z670 u69 69),(R (R Z6628 u101 101) u125 125),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1648 96),Z7405,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z2676 u114 114) u115 115),Z5068⟩⟩,⟨⟨⟨Z185,Z5603,Z185,Z185⟩,⟨Z1022,Z6921,Z1022,Z1022⟩,⟨Z1968,(R (R Z7607 u101 101) u118 118),Z1968,Z1968⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z359,Z5956,Z359,Z359⟩,⟨(R u96 Z1245 96),(R Z7078 u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2189,Z3505⟩,⟨⟨Z542,Z6310,Z542,Z542⟩,⟨(R Z1515 u125 125),(R Z7260 u118 118),(R Z1515 u125 125),(R Z1515 u125 125)⟩,(R u48 Z2408 48),Z3827⟩,⟨⟨Z736,(R Z6730 u125 125),Z736,Z736⟩,⟨Z1749,(R Z7439 u118 118),Z1749,Z1749⟩,(R (R Z2809 u51 51) u53 53),Z5164⟩⟩,⟨⟨⟨(R u5 Z249 5),Z5724,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u85 Z1070 85),(R Z6951 u101 101),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2025 u101 101),(R Z7706 u101 101),(R Z2025 u101 101),(R Z2025 u101 101)⟩,Z3337⟩,⟨⟨Z404,Z6038,Z404,Z404⟩,⟨(R u122 Z1340 122),(R Z7103 u119 119),(R u122 Z1340 122),(R u122 Z1340 122)⟩,(R u48 Z2247 48),Z3618⟩,⟨⟨Z567,(R Z6398 u125 125),Z567,Z567⟩,⟨(R u96 Z1559 96),(R Z7299 u101 101),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2458 48),Z3875⟩,⟨⟨Z771,Z6780,Z771,Z771⟩,⟨Z1798,(R (R Z7464 u101 101) u119 119),Z1798,Z1798⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z5267⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25513 ok25513)
