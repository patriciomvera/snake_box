import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
private def s43455 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3285391) (lf 7453376393276635529224) (lf 1138823)) (node (lf 1319069) (lf 8043483061248158040088) (lf 7453250307880231714852) (lf 1319069)) (node (lf 516157) (lf 9371729708147047514152) (lf 516157) (lf 516157)) (node (lf 14832738461) (lf 725157614727577612) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217805837) (lf 3424565) (lf 9224137725765430362124) (lf 42334217805837)) (node (lf 129205167038635) (lf 9371765728147973521432) (lf 9224444009022999085138) (lf 129205167038635)) (node (lf 181424653697099) (lf 9298140892434703007788) (lf 181424653697099) (lf 181424653697099)) (node (lf 66528037642281) (lf 93469293232148) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161207443) (lf 3211631) (lf 909809593067159572) (lf 14161207443)) (node (lf 3288702993) (lf 6715398554930970476572) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125265038) (lf 9372026953419035902006) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1648386740299874350) (lf 945846087204503585) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 120407060603027) (lf 8855148803294062952464) (lf 7453223278585886048278) (lf 120407060603027)) (node (lf 67624059232299) (lf 6862972508620426952734) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901705) (lf 9298140911126400680014) (lf 8120901705) (lf 8120901705)) (node (lf 1693423836756377656) (lf 1157562557281550418) (lf 1693423836756377656) (lf 1693423836756377656)))) (node (node (node (lf 13355835527) (lf 3490065) (lf 9224011624975863758860) (lf 13355835527)) (node (lf 161631833489447) (lf 9297870665461944008728) (lf 8560235096289913225252) (lf 161631833489447)) (node (lf 2105533) (lf 8043681228427855724584) (lf 2105533) (lf 2105533)) (node (lf 14967070879) (lf 1157533965281181708) (lf 14967070879) (lf 14967070879))) (node (node (lf 25840603766799) (lf 3227975) (lf 765690004797292558) (lf 25840603766799)) (node (lf 59926403915789) (lf 9371846792941266337816) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 7600959373956556062766) (lf 1679437) (lf 1679437)) (node (lf 1080992019110232232) (lf 738678859641421846) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1252030385236410391) (lf 3449251) (lf 747687700647411732) (lf 1252030385236410391)) (node (lf 1387141674337476628) (lf 7600896313666168111132) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 16174948553) (lf 8855401027962940342330) (lf 16174948553) (lf 16174948553)) (node (lf 9372026984762366017742) (lf 945847192018108454) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1286173) (lf 8043555114444149587984) (lf 8707628897198181531670) (lf 1286173)) (node (lf 12550758555) (lf 8043600158137004769310) (lf 12550758555) (lf 12550758555)) (node (lf 67626206978075) (lf 9372081014206750490710) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204713140459) (lf 6051171642093026263048) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 92918464454791) (lf 3293467) (lf 6272568601973985820684) (lf 92918464454791)) (node (lf 26940786663461) (lf 9371702677753190219800) (lf 8707755006783841157158) (lf 26940786663461)) (node (lf 118211393167559) (lf 9298140890235679752232) (lf 118211393167559) (lf 118211393167559)) (node (lf 729121) (lf 1157507577135939598) (lf 729121) (lf 729121))) (node (node (lf 113811198697611) (lf 3457357) (lf 7748326143371455447054) (lf 113811198697611)) (node (lf 1062952877763674276) (lf 9371927857734559154200) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14832738445) (lf 8855401021365870575662) (lf 14832738445) (lf 14832738445)) (node (lf 68727060930605) (lf 1157555956185153558) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7895918115861830975622) (lf 3441023) (lf 891806189405683732) (lf 7895918115861830975622)) (node (lf 12416639127) (lf 8855364982673246896156) (lf 12416639127) (lf 12416639127)) (node (lf 1744981) (lf 8043744296414825070664) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837136) (lf 1044928582843695146) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 990895282853224602) (lf 7527109330774125920272) (lf 7748380193164053757978) (lf 990895282853224602)) (node (lf 12685107381) (lf 8043699237328807100446) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 93469293944874) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020102025499227553884) (lf 6124994647185017716744) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 13624254603) (lf 3260711) (lf 7748371178268217606156) (lf 13624254603)) (node (lf 128104447385737) (lf 9297942723055982067736) (lf 7748542331546732412970) (lf 128104447385737)) (node (lf 12101532535098593320968) (lf 7600896322462261133356) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1712289) (lf 1157552657113350158) (lf 1712289) (lf 1712289))) (node (node (lf 26939175837705) (lf 3318163) (lf 7748398200965493506062) (lf 26939175837705)) (node (lf 96218744414351) (lf 7895918118056491204636) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967751) (lf 8043744285419708792884) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057627309) (lf 1157552657918656538) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 972878685320454294) (lf 6346382602065745772560) (lf 1071967769371164692) (lf 972878685320454294)) (node (lf 8120639541) (lf 6715371534432717832222) (lf 8120639541) (lf 8120639541)) (node (lf 12617996333166656897094) (lf 9371873843126332932172) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 17114800311) (lf 1126008769299300422) (lf 17114800311) (lf 17114800311))) (node (node (lf 86441664369572614550798350) (lf 8855419019271705673744) (lf 8781559990880253329434) (lf 86441664369572614550798350)) (node (lf 4228309023) (lf 9298239963929923944478) (lf 4228309023) (lf 4228309023)) (node (lf 8389369947) (lf 747686057956655112) (lf 8389369947) (lf 8389369947)) (node (lf 17114816703) (lf 8560027915313891016712) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 106505) (lf 3449251) (lf 9224263824355973709832) (lf 106505)) (node (lf 3020234789) (lf 6420178589958019465240) (lf 9224137738959569895460) (lf 3020234789)) (node (lf 499761) (lf 8855256902879259574312) (lf 499761) (lf 499761)) (node (lf 6376087631) (lf 141296639574028) (lf 6376087631) (lf 6376087631))) (node (node (lf 112710479093899) (lf 3473723) (lf 9224263826554996965388) (lf 112710479093899)) (node (lf 129205167022219) (lf 7896044216647034552344) (lf 129205167022219) (lf 129205167022219)) (node (lf 129206509478091) (lf 9298276000423524368428) (lf 129206509478091) (lf 129206509478091)) (node (lf 1621361844068098088) (lf 111059332055060) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1946361877) (lf 3342703) (lf 1071939182068416532) (lf 1946361877)) (node (lf 7583703057) (lf 8043564128240474112028) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 8855337977568157040698) (lf 5436465169) (lf 5436465169)) (node (lf 132507192058063) (lf 1044925284308811812) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 102815008776339) (lf 6420223621556246741008) (lf 8781388851895389683734) (lf 102815008776339)) (node (lf 67623924883483) (lf 7895990176750040891422) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384969) (lf 9372026966613175435342) (lf 14564384969) (lf 14564384969)) (node (lf 2039993) (lf 1126027460996972648) (lf 2039993) (lf 2039993)))) (node (node (node (lf 7305658333200028598407) (lf 3277079) (lf 747674506507747340) (lf 7305658333200028598407)) (node (lf 127005338443943) (lf 6641584554839210524696) (lf 8781695104366632828964) (lf 127005338443943)) (node (lf 1153025970829459616) (lf 9150503887250951602216) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 17114587343) (lf 945844441829752844) (lf 17114587343) (lf 17114587343))) (node (node (lf 1216014783430656015) (lf 3375433) (lf 1044913185855012878) (lf 1216014783430656015)) (node (lf 90673421238059478307651596) (lf 9371864807339775852568) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249052440094493458444) (lf 9371846805035894243374) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16846266603) (lf 765700457405693974) (lf 16846266603) (lf 16846266603))) (node (node (lf 87421443301523) (lf 3187075) (lf 945846087204503572) (lf 87421443301523)) (node (lf 1515701) (lf 8855274910680699322396) (lf 1515701) (lf 1515701)) (node (lf 50033618231379) (lf 9150566947541339553850) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372026984762097385646) (lf 1062940782329954342) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 33537051025421) (lf 6862972500923845558288) (lf 6125057707475405668378) (lf 33537051025421)) (node (lf 9224227824150619963546) (lf 7600896314765679738910) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 67626341195803) (lf 9298276025712291807322) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578791611) (lf 693629111150739464) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 92919001391241) (lf 3440925) (lf 9224047653772882788364) (lf 92919001391241)) (node (lf 57727649128487) (lf 9371720692151699734552) (lf 9224281855247157641254) (lf 57727649128487)) (node (lf 127007083520135) (lf 9298275998224501112872) (lf 127007083520135) (lf 127007083520135)) (node (lf 1827033) (lf 1157515273717448718) (lf 1827033) (lf 1827033))) (node (node (lf 113811198828687) (lf 3277139) (lf 7305649321597894688782) (lf 113811198828687)) (node (lf 1433647) (lf 9372062965723380514840) (lf 1433647) (lf 1433647)) (node (lf 61028331806791) (lf 8855419035764380090414) (lf 61028331806791) (lf 61028331806791)) (node (lf 1639378441600868396) (lf 1157515274522755098) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 7896026205551422750854) (lf 5829855753602429288464) (lf 1062942977795899412) (lf 7896026205551422750854)) (node (lf 1564855) (lf 8043744272225569259548) (lf 1564855) (lf 1564855)) (node (lf 1531274456747122708) (lf 9371909869724328706120) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 24831279186) (lf 1071950180607967274) (lf 24831279186) (lf 24831279186))) (node (node (lf 17044242358287) (lf 9371783738148436525072) (lf 7453250302382673575962) (lf 17044242358287)) (node (lf 12685058221) (lf 7896134291938117009438) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 725156514947497992) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025498287898684) (lf 6125012661583527231496) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 11476885643) (lf 3162411) (lf 9224110704167666089996) (lf 11476885643)) (node (lf 1044936279962468488) (lf 7527082313574408159256) (lf 9224281857446180896810) (lf 1044936279962468488)) (node (lf 13490512009) (lf 9150485875051465343020) (lf 13490512009) (lf 13490512009)) (node (lf 16040927463) (lf 1157555955648282638) (lf 16040927463) (lf 16040927463))) (node (node (lf 82209907356971112272592904) (lf 3473761) (lf 8560199055398266290190) (lf 82209907356971112272592904)) (node (lf 105015105872015) (lf 9297870667660967264284) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532717255) (lf 8043618185729653817398) (lf 131405532717255) (lf 131405532717255)) (node (lf 1080994218401956012) (lf 1157555956453589018) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 32437673631771) (lf 7526974222785304559632) (lf 1071972167417741332) (lf 32437673631771)) (node (lf 12416639157) (lf 7600815249972386922526) (lf 12416639157) (lf 12416639157)) (node (lf 14430134471) (lf 9371927886321861476428) (lf 14430134471) (lf 14430134471)) (node (lf 17114652855) (lf 1044946175029739594) (lf 17114652855) (lf 17114652855))) (node (node (lf 122608365592719) (lf 9298275985030361579536) (lf 8781596019677272358938) (lf 122608365592719)) (node (lf 8523341855) (lf 6420241649148895789096) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 891801246032773128) (lf 6241820701) (lf 6241820701)) (node (lf 2105473) (lf 6272640657369000624136) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 303117) (lf 3383707) (lf 8781695088973470040072) (lf 303117)) (node (lf 98967590600869) (lf 7379409281792660979736) (lf 8707755005684329529380) (lf 98967590600869)) (node (lf 1056817) (lf 7527109343968265453608) (lf 1056817) (lf 1056817)) (node (lf 8523604055) (lf 1157509776025010188) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552868493) (lf 3408193) (lf 8781596011980690964492) (lf 112711552868493)) (node (lf 1053944578930204810) (lf 7527172385566955733016) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 129206375243915) (lf 7379535394676855488558) (lf 129206375243915) (lf 129206375243915)) (node (lf 136904835915945) (lf 141302814277652) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5704458261) (lf 3457393) (lf 765696601867108372) (lf 5704458261)) (node (lf 12550856851) (lf 6862999529118679597084) (lf 12550856851) (lf 12550856851)) (node (lf 5436416017) (lf 9298077849736501100602) (lf 5436416017) (lf 5436416017)) (node (lf 132507191861423) (lf 1125990077601628196) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 120409073901723) (lf 8855193839290336739344) (lf 7748380190965030502422) (lf 120409073901723)) (node (lf 94905178124558541550600218) (lf 9297942726354516951070) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885013) (lf 9372026969911710318676) (lf 16711885013) (lf 16711885013)) (node (lf 69827377979451) (lf 1157562559026380908) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 4899086345) (lf 3408153) (lf 945832893064839180) (lf 4899086345)) (node (lf 100617059360903) (lf 7527028270378879615000) (lf 9224443983734231646244) (lf 100617059360903)) (node (lf 1736904) (lf 9150512894450206359592) (lf 1736904) (lf 1736904)) (node (lf 778329) (lf 1157554856002420748) (lf 778329) (lf 778329))) (node (node (lf 87420906365063) (lf 3162443) (lf 6051207674188580175886) (lf 87420906365063)) (node (lf 95119232770189) (lf 8855364980474223640600) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 9371864819434403758126) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 909815645481811990) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615582834823) (lf 3416479) (lf 1125990074983677972) (lf 100615582834823)) (node (lf 12416622757) (lf 7600959364060951412764) (lf 12416622757) (lf 12416622757)) (node (lf 1522266157846528083) (lf 9372026955618059157562) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 62129856946257) (lf 1125991177113255974) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 85837127537679366701088780) (lf 7895990169053459496976) (lf 7748371185964799000602) (lf 85837127537679366701088780)) (node (lf 4094124061) (lf 8855274911780210950174) (lf 4094124061) (lf 4094124061)) (node (lf 67626072629275) (lf 9372081028500401651824) (lf 67626072629275) (lf 67626072629275)) (node (lf 1144052860663447738) (lf 891787497707831304) (lf 1144052860663447738) (lf 1144052860663447738)))) (node (node (node (lf 756688309946753158) (lf 3359007) (lf 7453178237092054122508) (lf 756688309946753158)) (node (lf 101716168335525) (lf 7379481339386699038744) (lf 9224317884044176670758) (lf 101716168335525)) (node (lf 1035941177416278150) (lf 7527055302971760164908) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1810649) (lf 1157518572252381198) (lf 1810649) (lf 1810649))) (node (node (lf 7600842271574581174410) (lf 3539285) (lf 8781388847497343172622) (lf 7600842271574581174410)) (node (lf 34637770743847) (lf 6420178592157042720796) (lf 34637770743847) (lf 34637770743847)) (node (lf 52232104534031) (lf 9298239972726016966702) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104396091627) (lf 1157518573057687578) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 48929945346057) (lf 6715299469142098378768) (lf 945864778902454292) (lf 48929945346057)) (node (lf 12819292327) (lf 9371927859933582409756) (lf 12819292327) (lf 12819292327)) (node (lf 1777877) (lf 9150666034429723279432) (lf 1777877) (lf 1777877)) (node (lf 16980287669) (lf 1157536168196784198) (lf 16980287669) (lf 16980287669))) (node (node (lf 52228882915343) (lf 7600977371862391160848) (lf 9224137733462011756570) (lf 52228882915343)) (node (lf 16980091053) (lf 9371873817837565493278) (lf 16980091053) (lf 16980091053)) (node (lf 8191345281055680184474) (lf 88519813005320) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513899808129212) (lf 8559982879317617229832) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1155085) (lf 3309867) (lf 7748380185467472363532) (lf 1155085)) (node (lf 1342104577880981547) (lf 6863008534118911098904) (lf 8707773038774536716358) (lf 1342104577880981547)) (node (lf 15638077641) (lf 8855355984270085161004) (lf 15638077641) (lf 15638077641)) (node (lf 1958119) (lf 88521021014036) (lf 1958119) (lf 1958119))) (node (node (lf 79724190736521) (lf 3178857) (lf 8781596013080202592270) (lf 79724190736521)) (node (lf 855780147877691534) (lf 8043537106642709839900) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131406606491847) (lf 9371864823832450269238) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826572574799) (lf 1157516374705487908) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1270046982769180699) (lf 6198817656675055681552) (lf 1126027458379579412) (lf 1270046982769180699)) (node (lf 12416622761) (lf 6862963501421172195358) (lf 12416622761) (lf 12416622761)) (node (lf 14430036119) (lf 9372062994310682837068) (lf 14430036119) (lf 14430036119)) (node (lf 139654621610166) (lf 1071967772794011722) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 8191210140627843104910) (lf 6198808653873847435288) (lf 7305658340891777351716) (lf 8191210140627843104910)) (node (lf 17114325179) (lf 6862972514117985091624) (lf 17114325179) (lf 17114325179)) (node (lf 14832853205) (lf 945844441561317384) (lf 14832853205) (lf 14832853205)) (node (lf 1056881) (lf 8781397851398063046664) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 11208302727) (lf 3375377) (lf 6124958620587021942796) (lf 11208302727)) (node (lf 1368103) (lf 7895918115857467949080) (lf 8560199067492894195748) (lf 1368103)) (node (lf 1564833) (lf 9371783751342576058408) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 1157516373094875148) (lf 8523603999) (lf 8523603999))) (node (node (lf 918828891648401546) (lf 3522881) (lf 675618010907705358) (lf 918828891648401546)) (node (lf 33538124898341) (lf 8043681219631762702360) (lf 33538124898341) (lf 33538124898341)) (node (lf 981897982156300426) (lf 8855274920576303972398) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132506789159081) (lf 141303216979988) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 30238650343447) (lf 3252619) (lf 1044919782924828692) (lf 30238650343447)) (node (lf 12483723410) (lf 8043600157037493141532) (lf 12483723410) (lf 12483723410)) (node (lf 16174948559) (lf 9298086856935755857978) (lf 16174948559) (lf 16174948559)) (node (lf 140203773452495) (lf 891803996489564198) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 8043618172539944263826) (lf 6862963493724590800912) (lf 9224119716864478986262) (lf 8043618172539944263826)) (node (lf 12819325099) (lf 7896017198347805163550) (lf 12819325099) (lf 12819325099)) (node (lf 16711884953) (lf 9371927891819419615318) (lf 16711884953) (lf 16711884953)) (node (lf 8523833435) (lf 6051162634893771505672) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 22541666230281) (lf 3522841) (lf 1125976880844013580) (lf 22541666230281)) (node (lf 1035923583082487942) (lf 8043537104443686584344) (lf 8781415882289246978086) (lf 1035923583082487942)) (node (lf 1468220762757857351) (lf 9150548923247225389096) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 761937) (lf 1157562552583929868) (lf 761937) (lf 761937))) (node (node (lf 113810124972175) (lf 3293515) (lf 6051225688587089690638) (lf 113810124972175)) (node (lf 103915460010125) (lf 7896161310237346398232) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 8855364992568851546158) (lf 121509793849485) (lf 121509793849485)) (node (lf 15772246187) (lf 1157552657650221078) (lf 15772246187) (lf 15772246187))) (node (node (lf 118208171532435) (lf 3539325) (lf 945847186716147732) (lf 118208171532435)) (node (lf 34638307581975) (lf 8043699236229295472668) (lf 34638307581975) (lf 34638307581975)) (node (lf 119861130461395) (lf 8043708267617806041160) (lf 119861130461395) (lf 119861130461395)) (node (lf 111225898279995991730552880) (lf 909820594022334506) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 103914386186381) (lf 6862999522521609830416) (lf 9224110711864247484442) (lf 103914386186381)) (node (lf 8389107765) (lf 7527172388865490616350) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439179) (lf 10805583892) (lf 121510733439179) (lf 121510733439179)) (node (lf 1144052309766652090) (lf 1062924286098046984) (lf 1144052309766652090) (lf 1144052309766652090)))) (node (node (node (lf 900812294652559497) (lf 3178789) (lf 6125057699778824273932) (lf 900812294652559497)) (node (lf 128105521160359) (lf 7895990173451506008088) (lf 7748524317148222898218) (lf 128105521160359)) (node (lf 57729796874311) (lf 9297942734051098345516) (lf 57729796874311) (lf 57729796874311)) (node (lf 1777873) (lf 1157536164438687758) (lf 1777873) (lf 1777873))) (node (node (lf 9346855575561) (lf 3359067) (lf 7748380186566983991310) (lf 9346855575561)) (node (lf 34637770711055) (lf 7379409283991684235292) (lf 34637770711055) (lf 34637770711055)) (node (lf 61029271330831) (lf 9372080992216517935150) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104127639725) (lf 1157536165243994138) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84628054252200188107194376) (lf 8043465042451602014224) (lf 1126008766681628692) (lf 84628054252200188107194376)) (node (lf 3825655849) (lf 9372080982320913285148) (lf 3825655849) (lf 3825655849)) (node (lf 48934106587159) (lf 9372081006510169096264) (lf 48934106587159) (lf 48934106587159)) (node (lf 16913170612) (lf 1062958374515998790) (lf 16913170612) (lf 16913170612))) (node (node (lf 52231030431767) (lf 9371864802941729341456) (lf 9224263834251578359834) (lf 52231030431767)) (node (lf 4228341807) (lf 9150566932148176764958) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956382669815962) (lf 725164211529007112) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138711704186097745982) (lf 6272631650169745866760) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 24740957921293) (lf 3457325) (lf 7453250294686092181516) (lf 24740957921293)) (node (lf 163831125229611) (lf 7822239225953552613400) (lf 8781695123058330501190) (lf 163831125229611)) (node (lf 8560262142083443769480) (lf 8855364991469339918380) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892519) (lf 90168610816020) (lf 1892519) (lf 1892519))) (node (node (lf 936836693155233928) (lf 3195245) (lf 738672804676943892) (lf 936836693155233928)) (node (lf 1071961176664227982) (lf 7527046286976412385308) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092566125297862) (lf 8855419040162426601526) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1648386740367253582) (lf 1157533966891794468) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 87421711769739) (lf 7526983229984559317008) (lf 6051225692985136201750) (lf 87421711769739)) (node (lf 16711622825) (lf 9297933719155262193694) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 9298122896727891165262) (lf 8120901719) (lf 8120901719)) (node (lf 139653413519542) (lf 1157552661676752978) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 270365) (lf 7379400274593406222360) (lf 8707610890496253411364) (lf 270365)) (node (lf 12819226783) (lf 8043564134837543878696) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 1071945231127920648) (lf 14832804045) (lf 14832804045)) (node (lf 2105585) (lf 7748398197666958622728) (lf 2105585) (lf 2105585)))))) (node (node (node (node (node (lf 1204359) (lf 3318163) (lf 7748524298456525225992) (lf 1204359)) (node (lf 1319065) (lf 9371648634557661675544) (lf 7748398213060121411620) (lf 1319065)) (node (lf 516153) (lf 7379508369780556333096) (lf 516153) (lf 516153)) (node (lf 16980353181) (lf 1157503178955145228) (lf 16980353181) (lf 16980353181))) (node (node (lf 95117487743115) (lf 3359031) (lf 7453376395475658784780) (lf 95117487743115)) (node (lf 129204227498123) (lf 7379535382582227583000) (lf 129204227498123) (lf 129204227498123)) (node (lf 181425459003467) (lf 9371927868729675431980) (lf 181425459003467) (lf 181425459003467)) (node (lf 62129453998121) (lf 141298653020180) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1269907) (lf 3244399) (lf 945838390622994452) (lf 1269907)) (node (lf 7583703085) (lf 6862972507520915324956) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092016033906830) (lf 9372062982216054931510) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735787) (lf 945846092506480676) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 102814874558603) (lf 9297870661063897497616) (lf 7748371183765775745046) (lf 102814874558603)) (node (lf 67624059232283) (lf 7379481342685233922078) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973286937) (lf 9371927887421373104206) (lf 5973286937) (lf 5973286937)) (node (lf 13872528070709319761976) (lf 1157554862176436328) (lf 13872528070709319761976) (lf 13872528070709319761976)))) (node (node (node (lf 11208417415) (lf 3522833) (lf 675616911396077580) (lf 11208417415)) (node (lf 161631833538599) (lf 9371657641756916432920) (lf 8707809048879858073636) (lf 161631833538599)) (node (lf 1515681) (lf 9150485872852442087464) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 909815644810723340) (lf 14967038159) (lf 14967038159))) (node (node (lf 43432789811215) (lf 3260743) (lf 891790796242714638) (lf 43432789811215)) (node (lf 59927477723149) (lf 7600977376260437671960) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928820162635) (lf 7896107279136445759534) (lf 59928820162635) (lf 59928820162635)) (node (lf 1117020816129196200) (lf 1157515274254319638) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1252047977422454807) (lf 3473785) (lf 765702099425329172) (lf 1252047977422454807)) (node (lf 1387141674136010772) (lf 7822257242551085383708) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 14027399313) (lf 9298122885732774887482) (lf 14027399313) (lf 14027399313)) (node (lf 9372026984762366017710) (lf 1157540564095877158) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 15944730714125) (lf 9297933711458680799248) (lf 8781415873493153955862) (lf 15944730714125)) (node (lf 16845856939) (lf 9371765731446508404766) (lf 16845856939) (lf 16845856939)) (node (lf 52232909905995) (lf 9150666044325327929434) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204713140411) (lf 6124958618387998687240) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 110510650499207) (lf 3326235) (lf 7453160222693544607756) (lf 110510650499207)) (node (lf 31338833174565) (lf 7379472332187444281368) (lf 8781541983078813581350) (lf 31338833174565)) (node (lf 127007486189767) (lf 9150666016837537234984) (lf 127007486189767) (lf 127007486189767)) (node (lf 1056849) (lf 725164211931660302) (lf 1056849) (lf 1056849))) (node (node (lf 96217938911367) (lf 3490125) (lf 8781343811501069385742) (lf 96217938911367)) (node (lf 1062944631225090188) (lf 9150666008041444212760) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906480269) (lf 9150548926545760272430) (lf 15906480269) (lf 15906480269)) (node (lf 62129722466349) (lf 1125988427595989014) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7896026205551489900690) (lf 3473791) (lf 909820588183601172) (lf 7896026205551489900690)) (node (lf 1515703) (lf 9371873816738053865500) (lf 1515703) (lf 1515703)) (node (lf 12544200349672429731860) (lf 8855401035659521736776) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1153054011731804368) (lf 1157552658992398378) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 8117414157133615939724) (lf 7600896307069098344464) (lf 8781397861293667696666) (lf 8117414157133615939724)) (node (lf 12685107373) (lf 8855355976573503766558) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356811) (lf 141303082745889) (lf 138003676356811) (lf 138003676356811)) (node (lf 14020102025499227553852) (lf 7748308125674411048968) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 10403045515) (lf 3309863) (lf 8560027917512914272268) (lf 10403045515)) (node (lf 828755251310133384) (lf 9371729699350954491928) (lf 8560199070791429079082) (lf 828755251310133384)) (node (lf 14027399367) (lf 8043618180232095678508) (lf 14027399367) (lf 14027399367)) (node (lf 9445732885817342951584) (lf 1062938032275816462) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 44531361882121) (lf 3375457) (lf 8781415869095107444750) (lf 44531361882121)) (node (lf 131403384971431) (lf 8043492070646436053020) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858267791) (lf 9371927873127721943092) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127393965) (lf 1062938033081122842) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7969822190145161576584) (lf 6420169578360718196752) (lf 1126010965704917012) (lf 7969822190145161576584)) (node (lf 3825541145) (lf 6862945487022662680606) (lf 3825541145) (lf 3825541145)) (node (lf 12617996333166656897046) (lf 8043744298613848326220) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 16711999671) (lf 1157562556476244038) (lf 16711999671) (lf 16711999671))) (node (node (lf 86441664369572614550765582) (lf 9298140877041540218896) (lf 9224281848650087874586) (lf 86441664369572614550765582)) (node (lf 8523341879) (lf 9372026940224896368670) (lf 8523341879) (lf 8523341879)) (node (lf 6241869853) (lf 1157516372826439688) (lf 6241869853) (lf 6241869853)) (node (lf 17114718399) (lf 8707601867903835865096) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 172041) (lf 3482023) (lf 7748542312855034740744) (lf 172041)) (node (lf 1315079681447624741) (lf 6641539518842936737816) (lf 7453376408669798318116) (lf 1315079681447624741)) (node (lf 1056829) (lf 9150404808059149271080) (lf 1056829) (lf 1056829)) (node (lf 8523604059) (lf 725162012774154252) (lf 8523604059) (lf 8523604059))) (node (node (lf 112711552835723) (lf 3506491) (lf 7748542315054057996300) (lf 112711552835723)) (node (lf 837765199746654346) (lf 8043618169236979400728) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 113813212455051) (lf 9372062976718496792620) (lf 113813212455051) (lf 113813212455051)) (node (lf 1621357445551554600) (lf 141300800765972) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 29139004497941) (lf 3375473) (lf 1125982378402168852) (lf 29139004497941)) (node (lf 12550856885) (lf 8855220867485170778140) (lf 12550856885) (lf 12550856885)) (node (lf 7583965261) (lf 9150485882748046737466) (lf 7583965261) (lf 7583965261)) (node (lf 132507192058031) (lf 1157552658589745188) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120407194820755) (lf 7379454313390888255504) (lf 9224110709665224228886) (lf 120407194820755)) (node (lf 11584834534455803985946) (lf 8043564129339985739806) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 16711885015) (lf 9372062995410194464846) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 1157562558757945448) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1122313) (lf 3293463) (lf 765688905285664780) (lf 1122313)) (node (lf 100616656707719) (lf 6715371531134182948888) (lf 9224416962136467374116) (lf 100616656707719)) (node (lf 14295867593) (lf 9371864816135868874792) (lf 14295867593) (lf 14295867593)) (node (lf 14966972575) (lf 1157540562351046668) (lf 14966972575) (lf 14966972575))) (node (node (lf 1216014783430770703) (lf 3457353) (lf 1062927584632930318) (lf 1216014783430770703)) (node (lf 90673421238057828838834188) (lf 7822347312344609701912) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947084) (lf 7600977388355065577518) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 1157518572789252118) (lf 15906726091) (lf 15906726091))) (node (node (lf 100615582834835) (lf 3219847) (lf 1044925280483049492) (lf 100615582834835)) (node (lf 12685058213) (lf 9150422815860589019164) (lf 12685058213) (lf 12685058213)) (node (lf 5839167571) (lf 9298140900131284402234) (lf 5839167571) (lf 5839167571)) (node (lf 9372022478413690945710) (lf 1157554857747251238) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 51129237069837) (lf 7379481334988652527632) (lf 6272631660065350516762) (lf 51129237069837)) (node (lf 1548349) (lf 7822257243650597011486) (lf 1548349) (lf 1548349)) (node (lf 67626072694859) (lf 9372081016405773746266) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578660539) (lf 738665108095533064) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 110511187435657) (lf 3473693) (lf 6051225687487578062860) (lf 110511187435657)) (node (lf 57727112241161) (lf 6641611576436974796824) (lf 8560235097389424853030) (lf 57727112241161)) (node (lf 118211393151111) (lf 9372062974519473537064) (lf 118211393151111) (lf 118211393151111)) (node (lf 1827025) (lf 747686058359308302) (lf 1827025) (lf 1827025))) (node (node (lf 6420178585566483398790) (lf 3293523) (lf 7453223274187839537166) (lf 6420178585566483398790)) (node (lf 26941189349415) (lf 9372080980121890029592) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232104534087) (lf 9298140893534214635566) (lf 52232104534087) (lf 52232104534087)) (node (lf 1639371844329504812) (lf 747686059164614682) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 1253401) (lf 6198790635077291409424) (lf 1071950177184858132) (lf 1253401)) (node (lf 12282290327) (lf 8855419025868775440412) (lf 12282290327) (lf 12282290327)) (node (lf 14564368595) (lf 8855419050058031251528) (lf 14564368595) (lf 14564368595)) (node (lf 16980582613) (lf 1157555957527330858) (lf 16980582613) (lf 16980582613))) (node (node (lf 34636696870935) (lf 7600959357463881646096) (lf 7748398207562563272730) (lf 34636696870935)) (node (lf 12685058205) (lf 8043708244528061857822) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855771) (lf 1157502079175065608) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599021) (lf 6272586614173472079880) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 13624369291) (lf 3195179) (lf 6272640659568023879692) (lf 13624369291)) (node (lf 1044936279962452104) (lf 7600869289869380583448) (lf 9224317886243199926314) (lf 1044936279962452104)) (node (lf 128107132035271) (lf 9371846803936382615596) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908967) (lf 1125988427059118094) (lf 1908967) (lf 1908967))) (node (node (lf 82209907429036952849072140) (lf 3490145) (lf 8707773007988211138574) (lf 82209907429036952849072140)) (node (lf 131404458746023) (lf 9371657643955939688476) (lf 131404458746023) (lf 131404458746023)) (node (lf 113813078204559) (lf 8855337975369133785142) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135037413930401964) (lf 1125988427864424474) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 50029859676187) (lf 7600761199080276983824) (lf 1126015363751493652) (lf 50029859676187)) (node (lf 12416639145) (lf 8043537107742221467678) (lf 12416639145) (lf 12416639145)) (node (lf 14430134423) (lf 9150666036628746534988) (lf 14430134423) (lf 14430134423)) (node (lf 17114521783) (lf 1157552661139882058) (lf 17114521783) (lf 17114521783))) (node (node (lf 7010483411371519295630) (lf 9372062961325334003728) (lf 8707908122574102265882) (lf 7010483411371519295630)) (node (lf 12819325111) (lf 8043555127638289121320) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 1157533965012746248) (lf 8389369933) (lf 8389369933)) (node (lf 1056895) (lf 7305658325498614562824) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 303125) (lf 3211535) (lf 8781713103371979554824) (lf 303125)) (node (lf 11544101029) (lf 7526983234382605828120) (lf 8781541981979301953572) (lf 11544101029)) (node (lf 96718788214909369626001440) (lf 8043618178033072422952) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054815) (lf 738678858970333196) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552966797) (lf 3440961) (lf 9224317869750525509644) (lf 112711552966797)) (node (lf 1053944579064422538) (lf 7600959361861928157208) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 129207314800843) (lf 7527109347266800336942) (lf 129207314800843) (lf 129207314800843)) (node (lf 128108608430249) (lf 129753177489428) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46732801155093) (lf 3482023) (lf 891797393312530452) (lf 46732801155093)) (node (lf 102266796671122) (lf 8043591149838238384156) (lf 102266796671122) (lf 102266796671122)) (node (lf 7583965201) (lf 9371864826031473524794) (lf 7583965201) (lf 7583965201)) (node (lf 140203773485263) (lf 1157562554194542628) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 120409073868939) (lf 9371702673355143708688) (lf 8560036930209727168534) (lf 120409073868939)) (node (lf 12685107371) (lf 9371729702649489375262) (lf 12685107371) (lf 12685107371)) (node (lf 14564368537) (lf 9372081013107238862932) (lf 14564368537) (lf 14564368537)) (node (lf 8389615707) (lf 1126030759531855982) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 2751668233) (lf 3424537) (lf 1044912086343385100) (lf 2751668233)) (node (lf 127005338427527) (lf 7600815246673852039192) (lf 7305676356389798494246) (lf 127005338427527)) (node (lf 1736908) (lf 9298086847040151207976) (lf 1736908) (lf 1736908)) (node (lf 778321) (lf 1071945231396356108) (lf 778321) (lf 778321))) (node (node (lf 96216999387271) (lf 3195211) (lf 6124994650483552600078) (lf 96216999387271)) (node (lf 130303739125925) (lf 9150512885654113337368) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832738507) (lf 7822347324439237607470) (lf 14832738507) (lf 14832738507)) (node (lf 16040943787) (lf 1157536164975558678) (lf 16040943787) (lf 16040943787))) (node (node (lf 118207768879239) (lf 3441021) (lf 765703198936973332) (lf 118207768879239)) (node (lf 12685058213) (lf 8043681221830785957916) (lf 12685058213) (lf 12685058213)) (node (lf 120410953392339) (lf 9372062984415078187066) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129856946225) (lf 1157562554328760358) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 85837127663781805736280084) (lf 8043564121643404345360) (lf 8560027925209495666714) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 9150422816960100646942) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357961290) (lf 9372081032898448162936) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1144052860663316666) (lf 909801896485748744) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 900803498022609030) (lf 3408159) (lf 7748326142271943819276) (lf 900803498022609030)) (node (lf 92919941079177) (lf 7527055291976643887128) (lf 8781695105466144456742) (lf 92919941079177)) (node (lf 1035945575462789254) (lf 7600842279266732589100) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1810641) (lf 891801246435426318) (lf 1810641) (lf 1810641))) (node (node (lf 7600842271574581174406) (lf 3359063) (lf 9224110705267177717774) (lf 7600842271574581174406)) (node (lf 25841409253391) (lf 6641539521041959993372) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556239) (lf 9372026949020989390894) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057873101) (lf 891801247240732698) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 31337759285257) (lf 6862873421732043227152) (lf 1044943972181000212) (lf 31337759285257)) (node (lf 12282290327) (lf 9298239962830412316700) (lf 12282290327) (lf 12282290327)) (node (lf 1810645) (lf 9298239987019668127816) (lf 1810645) (lf 1810645)) (node (lf 16913465556) (lf 1157540566243360838) (lf 16913465556) (lf 16913465556))) (node (node (lf 52231030431771) (lf 7896125277042280857616) (lf 7453376403172240179226) (lf 52231030431771)) (node (lf 16980091037) (lf 8043735266125826129950) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675162) (lf 141296371138568) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089087) (lf 8781343808202534502408) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1946296333) (lf 3326251) (lf 8781397853597086302220) (lf 1946296333)) (node (lf 1342104577880981547) (lf 7379517368183718068248) (lf 8781560015069509140550) (lf 1342104577880981547)) (node (lf 14027399305) (lf 9150503889449974857772) (lf 14027399305) (lf 14027399305)) (node (lf 16040911047) (lf 84671052595220) (lf 16040911047) (lf 16040911047))) (node (node (lf 114908697059469) (lf 3309929) (lf 9224317870850037137422) (lf 114908697059469)) (node (lf 1071961176664260774) (lf 9371702679952213475356) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 122609439662223) (lf 9371873831031705026614) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826572574767) (lf 765702107411333156) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1270064576834273307) (lf 6346391609265000529936) (lf 1071986461069115412) (lf 1270064576834273307)) (node (lf 12416622745) (lf 7527046288075924013086) (lf 12416622745) (lf 12416622745)) (node (lf 8191327264458147414166) (lf 9372081008709192351820) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139654621479094) (lf 1157555959674814538) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 8191210140627843072142) (lf 6420169582758764707864) (lf 7453232293481722200100) (lf 8191210140627843072142)) (node (lf 12819292335) (lf 7379481348182792060968) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 1157540562082611208) (lf 14832853197) (lf 14832853197)) (node (lf 2105599) (lf 9224119709167897591816) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 13355786375) (lf 3408145) (lf 6272532573176966791180) (lf 13355786375)) (node (lf 30239724216359) (lf 8043492068447412797464) (lf 8707773020082839044132) (lf 30239724216359)) (node (lf 2105535) (lf 7600959370658021179432) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 765700456734605324) (lf 14967070935) (lf 14967070935))) (node (node (lf 918828892453707914) (lf 3547567) (lf 693632409685622798) (lf 918828892453707914)) (node (lf 24741897609229) (lf 8855337958876459368472) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053955576194228362) (lf 9150422825756193669166) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 136904835670185) (lf 137449758998548) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 47830836387863) (lf 3375481) (lf 1062934181702746132) (lf 47830836387863)) (node (lf 12483739794) (lf 9371765730346996776988) (lf 12483739794) (lf 12483739794)) (node (lf 14027432137) (lf 9371873833230728282170) (lf 14027432137) (lf 14027432137)) (node (lf 140203773452463) (lf 1157533967026012198) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8043618172539944263818) (lf 7527046280379342618640) (lf 7453250300183650320406) (lf 8043618172539944263818)) (node (lf 12819325083) (lf 8043591150937750011934) (lf 12819325083) (lf 12819325083)) (node (lf 1794139) (lf 9150666042126304673878) (lf 1794139) (lf 1794139)) (node (lf 8523833403) (lf 6124949611188743929864) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 40133852274697) (lf 3195163) (lf 5682272791614206427148) (lf 40133852274697)) (node (lf 1035927981128999046) (lf 8855193843688383250456) (lf 9224137740059081523238) (lf 1035927981128999046)) (node (lf 179225630408775) (lf 9298122875837170237480) (lf 179225630408775) (lf 179225630408775)) (node (lf 1056861) (lf 88520215658510) (lf 1056861) (lf 1056861))) (node (node (lf 113811198713999) (lf 3342667) (lf 6125012664882062114830) (lf 113811198713999)) (node (lf 130304812884133) (lf 8043744270026546003992) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871693) (lf 9150512897748741242926) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 1062938032812687382) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 100615985488007) (lf 3359103) (lf 1062940778772611092) (lf 100615985488007)) (node (lf 11437260579666835849238) (lf 9298077833243826683932) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 117661972979858) (lf 8855365006862502707272) (lf 117661972979858) (lf 117661972979858)) (node (lf 111225898279994892218925104) (lf 1157536166317735978) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 121506572230797) (lf 8043591143241168617488) (lf 6272640667264605274138) (lf 121506572230797)) (node (lf 4094009373) (lf 7600959365160463040542) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139083) (lf 88521021857818) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 1071931485487005704) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9597722763) (lf 3162407) (lf 6272631652368769122316) (lf 9597722763)) (node (lf 128104447402121) (lf 8043564126041450856472) (lf 8707755008982864412714) (lf 128104447402121)) (node (lf 57730333745223) (lf 9371729710346070769708) (lf 57730333745223) (lf 57730333745223)) (node (lf 2105561) (lf 945844441963970574) (lf 2105561) (lf 2105561))) (node (node (lf 26939175854093) (lf 3391835) (lf 8560036925811680657422) (lf 26939175854093)) (node (lf 61027123585063) (lf 7526983236581629083676) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929465414) (lf 9371765743541136310324) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307900154029) (lf 945844442769276954) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 101715094462601) (lf 9371630615761105649680) (lf 945866977925742612) (lf 101715094462601)) (node (lf 3825655833) (lf 6346436652957855711262) (lf 3825655833) (lf 3825655833)) (node (lf 48934106488855) (lf 8043708269816829296716) (lf 48934106488855) (lf 48934106488855)) (node (lf 138555109834932) (lf 1157554859894734918) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 86440483642843358226989070) (lf 8043708236831480463376) (lf 7748542322750639390746) (lf 86440483642843358226989070)) (node (lf 4228341791) (lf 9298140884738121613342) (lf 4228341791) (lf 4228341791)) (node (lf 1810525) (lf 1157509775756574728) (lf 1810525) (lf 1810525)) (node (lf 14093889002892771967038) (lf 7305649318299359805448) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 42333143965709) (lf 3506477) (lf 7748398199865981878284) (lf 42333143965709)) (node (lf 102816082665643) (lf 7896026202248525037592) (lf 8781713137456840015942) (lf 102816082665643)) (node (lf 1663051) (lf 9371873825534146887724) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 141298250317844) (lf 15503777959) (lf 15503777959))) (node (node (lf 936836693155217544) (lf 3309933) (lf 747680004065902612) (lf 936836693155217544)) (node (lf 3288719405) (lf 8043555121041219354652) (lf 3288719405) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 9150566945342316298294) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1648386740367253550) (lf 909817295487451172) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 102815008792731) (lf 7600770206279531741200) (lf 6125057705276382412822) (lf 102815008792731)) (node (lf 16711622809) (lf 9371720695450234617886) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 9371909873022863589454) (lf 5973401625) (lf 5973401625)) (node (lf 2039929) (lf 1062964971585765458) (lf 2039929) (lf 2039929))) (node (node (lf 270361) (lf 7526974227183351070744) (lf 8781397866791225835556) (lf 270361)) (node (lf 17114325167) (lf 8855220874082240544808) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 1157555955245629448) (lf 16980353237) (lf 16980353237)) (node (lf 3187075) (lf 8560054936911655288840) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 1204363) (lf 3350935) (lf 8707754990291166740488) (lf 1204363)) (node (lf 1319057) (lf 6198817661073102192664) (lf 8560054952304818077732) (lf 1319057)) (node (lf 516145) (lf 7379517376979811090472) (lf 516145) (lf 516145)) (node (lf 1826911) (lf 88520081440780) (lf 1826911) (lf 1826911))) (node (node (lf 112709673787531) (lf 3359035) (lf 7748524300655548481548) (lf 112709673787531)) (node (lf 102816082649227) (lf 7527109335172172431384) (lf 102816082649227) (lf 102816082649227)) (node (lf 181425459019851) (lf 9150666019036560490540) (lf 181425459019851) (lf 181425459019851)) (node (lf 66527500509225) (lf 108862456250388) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14161240211) (lf 3285391) (lf 1044917583901540372) (lf 14161240211)) (node (lf 3288670225) (lf 7527055294175667142684) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 9372080996614564446262) (lf 5436465229) (lf 5436465229)) (node (lf 132507192090799) (lf 945846090358997028) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 120407060603019) (lf 9371657637358869921808) (lf 8560027923010472411158) (lf 120407060603019)) (node (lf 34638576050203) (lf 7527055295275178770462) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901657) (lf 9150666037728258162766) (lf 8120901657) (lf 8120901657)) (node (lf 13872528070709319761976) (lf 1071984265468428392) (lf 13872528070709319761976) (lf 13872528070709319761976)))) (node (node (node (lf 13355901063) (lf 3211543) (lf 693631310173995020) (lf 13355901063)) (node (lf 100617059377319) (lf 6346436649659320827928) (lf 8781596025174830497828) (lf 100617059377319)) (node (lf 2105529) (lf 9298059825442386935848) (lf 2105529) (lf 2105529)) (node (lf 17114587351) (lf 909804099200434188) (lf 17114587351) (lf 17114587351))) (node (node (lf 43433863553039) (lf 3293511) (lf 909805195020632078) (lf 43433863553039)) (node (lf 90671650296583557193433100) (lf 8043699234030272217112) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59929625469003) (lf 8855337970971087274030) (lf 59929625469003) (lf 59929625469003)) (node (lf 1117024664621220008) (lf 747686058896179222) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1252047979033067543) (lf 3506553) (lf 891802890870751252) (lf 1252047979033067543)) (node (lf 11363464596172608667668) (lf 7896044218846057807900) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16174948497) (lf 9371909862027747311674) (lf 16174948497) (lf 16174948497)) (node (lf 8855513644349823500462) (lf 1044926383820439590) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 33537051025429) (lf 9371720687753653223440) (lf 9224137731262988501014) (lf 33537051025429)) (node (lf 16845856923) (lf 7379535385880762466334) (lf 16845856923) (lf 16845856923)) (node (lf 52232909905947) (lf 9298239996915272777818) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067163867) (lf 6272532570977943535624) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 92919001325703) (lf 3375389) (lf 7748308127873434304524) (lf 92919001325703)) (node (lf 22542605918217) (lf 7600833261072361553944) (lf 9224263840848648126502) (lf 22542605918217)) (node (lf 113812943986823) (lf 9298239969427482083368) (lf 113812943986823) (lf 113812943986823)) (node (lf 106390194915959185433296928) (lf 1157509776159227918) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113810124955783) (lf 3539279) (lf 6125057700878335901710) (lf 113810124955783)) (node (lf 1062952877763674252) (lf 9372026936926361485336) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898132620) (lf 9298122879135705120814) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792233005) (lf 1157562553255018518) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7896026202252887867526) (lf 3506559) (lf 945849385739436052) (lf 7896026202252887867526)) (node (lf 12416639143) (lf 8043735265026314502172) (lf 12416639143) (lf 12416639143)) (node (lf 12544200349672429731860) (lf 9150548940839411433544) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1153054011597586640) (lf 1062942981353209898) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 990895282853224588) (lf 8043618164838932889616) (lf 9224119719063502241818) (lf 990895282853224588)) (node (lf 12685107357) (lf 9298077834343338311710) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 141303216980001) (lf 122610245001371) (lf 122610245001371)) (node (lf 14020102025499227422780) (lf 8559964864919107715080) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 11476787339) (lf 3326247) (lf 8707601870102859120652) (lf 11476787339)) (node (lf 1044936279962468516) (lf 6715425574329711493144) (lf 8707773023381373927466) (lf 1044936279962468516)) (node (lf 14564270279) (lf 9297996777246626889772) (lf 14564270279) (lf 14564270279)) (node (lf 1925351) (lf 1157554856136638478) (lf 1925351) (lf 1925351))) (node (node (lf 44533509398537) (lf 3408225) (lf 9224137726864941989902) (lf 44533509398537)) (node (lf 105015105904783) (lf 8855148809891132719132) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967695) (lf 9372026952319524274228) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135039063399416012) (lf 1157554856941944858) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 972878685320454280) (lf 6641530507245635469328) (lf 1044950569250865172) (lf 972878685320454280)) (node (lf 8120639529) (lf 7379454321087469649950) (lf 8120639529) (lf 8120639529)) (node (lf 14564384967) (lf 8855419052257054507084) (lf 14564384967) (lf 14564384967)) (node (lf 16711868599) (lf 945866983227408458) (lf 16711868599) (lf 16711868599))) (node (node (lf 87421577519247) (lf 9371927853336512643088) (lf 8560235090792355086362) (lf 87421577519247)) (node (lf 4228243487) (lf 9298275992726942973982) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 765700456466169864) (lf 6241820749) (lf 6241820749)) (node (lf 140203773386943) (lf 8781388844198808289288) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 303113) (lf 3514795) (lf 8781559980984648679432) (lf 303113)) (node (lf 99517413531813) (lf 6715326495137909162008) (lf 7748524313849688014884) (lf 99517413531813)) (node (lf 466993) (lf 9371765736944066543656) (lf 466993) (lf 466993)) (node (lf 6376087583) (lf 1157507577001721868) (lf 6376087583) (lf 6376087583))) (node (node (lf 95118293082253) (lf 3350935) (lf 8781559983183671934988) (lf 95118293082253)) (node (lf 1053944579064430763) (lf 8855274908481676066840) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 129207314784459) (lf 9372080991117006307372) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803303) (lf 115459526115348) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 46731190542357) (lf 3408241) (lf 738675003700232212) (lf 46731190542357)) (node (lf 12282405011) (lf 9297942725255005323292) (lf 12282405011) (lf 12282405011)) (node (lf 5436448785) (lf 8043699252721969889338) (lf 5436448785) (lf 5436448785)) (node (lf 140203907735759) (lf 1157554857613033508) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 102815008776331) (lf 7895963147455695224848) (lf 6272640665065582018582) (lf 102815008776331)) (node (lf 11585104751533025091626) (lf 8855220868584682405918) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14564384921) (lf 9372081009808703979598) (lf 14564384921) (lf 14564384921)) (node (lf 8523849851) (lf 1157555961956515948) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1677860873) (lf 3326231) (lf 891789696731086860) (lf 1677860873)) (node (lf 127005875314855) (lf 6862945483724127797272) (lf 8781713118765142343716) (lf 127005875314855)) (node (lf 14228750536) (lf 8043708250025619996712) (lf 14228750536) (lf 14228750536)) (node (lf 17114587295) (lf 1044923633632083980) (lf 17114587295) (lf 17114587295))) (node (node (lf 96216999387275) (lf 3490121) (lf 1071934784021889038) (lf 96216999387275)) (node (lf 90673421238059478307602444) (lf 7896134288639582126104) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124504285802504204) (lf 8855355985369596788782) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 15906726059) (lf 891801246972297238) (lf 15906726059) (lf 15906726059))) (node (node (lf 118207768879251) (lf 3375485) (lf 1062939679260966932) (lf 118207768879251)) (node (lf 1548469) (lf 9297996768450533867548) (lf 1548469) (lf 1548469)) (node (lf 6107603027) (lf 9371927876426256826426) (lf 6107603027) (lf 6107603027)) (node (lf 1974385) (lf 1071947981584711718) (lf 1974385) (lf 1974385))) (node (node (lf 51129237020685) (lf 7527055287578597376016) (lf 7305649328194964455450) (lf 51129237020685)) (node (lf 4094124085) (lf 7896044219945569435678) (lf 4094124085) (lf 4094124085)) (node (lf 50033349713947) (lf 9298276037806919712880) (lf 50033349713947) (lf 50033349713947)) (node (lf 138004481663163) (lf 747672307484491784) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 110512261177481) (lf 3490077) (lf 6125012663782550487052) (lf 110512261177481)) (node (lf 57727112224777) (lf 6715398552731947221016) (lf 8707809049979369701414) (lf 57727112224777)) (node (lf 1035945575865450695) (lf 9372080988917983051816) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 2105567) (lf 1157516373229092878) (lf 2105567) (lf 2105567))) (node (node (lf 7600770206283894702214) (lf 3391829) (lf 7748371179367729233934) (lf 7600770206283894702214)) (node (lf 26941189349391) (lf 6198817663272125448220) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028197556295) (lf 9371927869829187059758) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788193594314162220) (lf 1157516374034399258) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 13745439023113) (lf 6346364587667236257808) (lf 1125993373518610452) (lf 13745439023113)) (node (lf 1499303) (lf 9150566931048665137180) (lf 1499303) (lf 1499303)) (node (lf 14832804051) (lf 9298140907827865796680) (lf 14832804051) (lf 14832804051)) (node (lf 16980582581) (lf 1157562554597195818) (lf 16980582581) (lf 16980582581))) (node (node (lf 52228882915351) (lf 7896107262643771342864) (lf 8560054946807259938842) (lf 52228882915351)) (node (lf 16980091061) (lf 8855364983772758523934) (lf 16980091061) (lf 16980091061)) (node (lf 138003407790235) (lf 725157614459142152) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599005) (lf 7453178234893030866952) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 13624500363) (lf 3244331) (lf 7305658327697637818380) (lf 13624500363)) (node (lf 1400875) (lf 7896017195049270280216) (lf 7748542346939895201862) (lf 1400875)) (node (lf 128107668906183) (lf 7600977387255553949740) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257863) (lf 1157562552718147598) (lf 15638257863) (lf 15638257863))) (node (node (lf 82209907429036952849072136) (lf 3514795) (lf 8781559984283183562766) (lf 82209907429036952849072136)) (node (lf 131403384938639) (lf 6862945485923151052828) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439694991) (lf 9150485880549023481910) (lf 122609439694991) (lf 122609439694991)) (node (lf 1135039063399170220) (lf 1157562553523453978) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 50031738724379) (lf 8043483056850111528976) (lf 1062977062656868372) (lf 50031738724379)) (node (lf 12416639129) (lf 8855193846986918133790) (lf 12416639129) (lf 12416639129)) (node (lf 14967038151) (lf 9372026965513663807564) (lf 14967038151) (lf 14967038151)) (node (lf 15503909047) (lf 1062960573539254346) (lf 15503909047) (lf 15503909047))) (node (node (lf 8191075032088930599054) (lf 9372080975723843518480) (lf 8781695098869074690074) (lf 8191075032088930599054)) (node (lf 12819325103) (lf 8855211866882985787432) (lf 12819325103) (lf 12819325103)) (node (lf 6241755165) (lf 909815644542287880) (lf 6241755165) (lf 6241755165)) (node (lf 1056893) (lf 7453232278088559411208) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 9597689991) (lf 3244303) (lf 639588114242846732) (lf 9597689991)) (node (lf 12080971941) (lf 7600770210677578252312) (lf 9224263839749136498724) (lf 12080971941)) (node (lf 1564861) (lf 8855274917277769089064) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 1157515273583230988) (lf 8523604047) (lf 8523604047))) (node (node (lf 774704907479523466) (lf 3473729) (lf 8781695091172493295628) (lf 774704907479523466)) (node (lf 1417261) (lf 7822320290746845429784) (lf 1417261) (lf 1417261)) (node (lf 120410416439435) (lf 7600896323561772761134) (lf 120410416439435) (lf 120410416439435)) (node (lf 136905372803273) (lf 141303082745876) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3557007381) (lf 3506545) (lf 909811792090447892) (lf 3557007381)) (node (lf 12483739828) (lf 6863008536317934354460) (lf 12483739828) (lf 12483739828)) (node (lf 14027448525) (lf 8043708259921224646714) (lf 14027448525) (lf 14027448525)) (node (lf 140203773485231) (lf 765703206922960934) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6862900449933387776138) (lf 6420241635954756255760) (lf 8707610882799672016918) (lf 6862900449933387776138)) (node (lf 16845873339) (lf 6862999530218191224862) (lf 16845873339) (lf 16845873339)) (node (lf 16711885001) (lf 8855419057754612645974) (lf 16711885001) (lf 16711885001)) (node (lf 8389615675) (lf 1157562559160598638) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4899151881) (lf 3473689) (lf 1062926485121302540) (lf 4899151881)) (node (lf 127005875298439) (lf 7822176175558769311768) (lf 7453250308979743342630) (lf 127005875298439)) (node (lf 1630279) (lf 8043744278822639026216) (lf 1630279) (lf 1630279)) (node (lf 1056863) (lf 1157555955514064908) (lf 1056863) (lf 1056863))) (node (node (lf 113809185431687) (lf 3244363) (lf 6272568603073497448462) (lf 113809185431687)) (node (lf 103915460059277) (lf 9298086838244058185752) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906480331) (lf 7896134300734210031662) (lf 15906480331) (lf 15906480331)) (node (lf 16846250187) (lf 945844442500841494) (lf 16846250187) (lf 16846250187))) (node (node (lf 118209782161559) (lf 3473789) (lf 891803990382395412) (lf 118209782161559)) (node (lf 1499191) (lf 9371846795140289593372) (lf 1499191) (lf 1499191)) (node (lf 118211795902611) (lf 9372080998813587701818) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129722499121) (lf 891806195512819754) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 85837127663781805736280076) (lf 8855220860888101011472) (lf 8707601877799440515098) (lf 85837127663781805736280076)) (node (lf 4094074925) (lf 9297996769550045495326) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608357357961242) (lf 88520082333708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372081034554964132026) (lf 945830694041583624) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 900812294115631238) (lf 3490079) (lf 8781343810401557757964) (lf 900812294115631238)) (node (lf 128104447402149) (lf 7600842268271616311320) (lf 9224443984833743274022) (lf 128104447402149)) (node (lf 1035945575865442438) (lf 8043564137036567134252) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2105565) (lf 1157533965415399438) (lf 2105565) (lf 2105565))) (node (node (lf 7600842271574514024582) (lf 3424599) (lf 7305658328797149446158) (lf 7600842271574514024582)) (node (lf 61026049810471) (lf 6715326497336932417564) (lf 61026049810471) (lf 61026049810471)) (node (lf 61029271330887) (lf 9298276001523035996206) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507057873069) (lf 1157533966220705818) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 84628054252200188107210772) (lf 7600743184681767469072) (lf 1062958370958917652) (lf 84628054252200188107210772)) (node (lf 1515577) (lf 9372026939125384740892) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 9372026963314640552008) (lf 1761367) (lf 1761367)) (node (lf 16913465524) (lf 1044943976006484038) (lf 16913465524) (lf 16913465524))) (node (node (lf 34636696838159) (lf 8043699229632225706000) (lf 7748524308352129875994) (lf 34636696838159)) (node (lf 1564735) (lf 8043744273325080887326) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 725162012505718792) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093889002893577404478) (lf 9224065665972369047560) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 3020038157) (lf 3391789) (lf 9224119711366920847372) (lf 3020038157)) (node (lf 163830319906859) (lf 7527091320773662916632) (lf 9224281872839343685702) (lf 163830319906859)) (node (lf 14564270217) (lf 9371864818334892130348) (lf 14564270217) (lf 14564270217)) (node (lf 16040911015) (lf 141297579147284) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059465) (lf 3342697) (lf 9224443971639603740686) (lf 114908697059465)) (node (lf 1071952929991475342) (lf 6420241642551826022428) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 131405532684431) (lf 9371900852629469298742) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856700463) (lf 1157518573728776228) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1270064576834289691) (lf 6862900443329807499280) (lf 1126029657402867732) (lf 1270064576834289691)) (node (lf 16711622837) (lf 8043555122140730982430) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 8043735292514105196622) (lf 1777753) (lf 1777753)) (node (lf 136354878636214) (lf 1157562556744679498) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 1318945) (lf 6715317487938654404632) (lf 7748380198661611896868) (lf 1318945)) (node (lf 12819292319) (lf 7600842277067709333544) (lf 12819292319) (lf 12819292319)) (node (lf 16980353243) (lf 1157552656710696968) (lf 16980353243) (lf 16980353243)) (node (lf 2105597) (lf 7305676339897124077576) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 10134610055) (lf 3440913) (lf 7305550241306580729868) (lf 10134610055)) (node (lf 1324087980348211239) (lf 8855148807692109463576) (lf 8781559996377811468324) (lf 1324087980348211239)) (node (lf 1548473) (lf 7822320299542938452008) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 1157518572118163468) (lf 14967070927) (lf 14967070927))) (node (node (lf 918828892453732493) (lf 3162439) (lf 738668406630416398) (lf 918828892453732493)) (node (lf 59926403964965) (lf 9150485864056349065240) (lf 59926403964965) (lf 59926403964965)) (node (lf 1053962173263995018) (lf 9297996778346138517550) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1117024664621465800) (lf 141304022384660) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 47832447000599) (lf 3408249) (lf 1071941381091704852) (lf 47832447000599)) (node (lf 1482805) (lf 7379535384781250838556) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 8043735281518988918842) (lf 16174948557) (lf 16174948557)) (node (lf 131407143362735) (lf 909818394999078950) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 8043618171440365453450) (lf 7600833256674315042832) (lf 7748398205363540017174) (lf 8043618171440365453450)) (node (lf 16845889723) (lf 6863008537417445982238) (lf 16845889723) (lf 16845889723)) (node (lf 51133398278171) (lf 9372026971011221946454) (lf 51133398278171) (lf 51133398278171)) (node (lf 69827243499579) (lf 8781280757807751200776) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 40134926016521) (lf 3244315) (lf 6051207673089068548108) (lf 40134926016521)) (node (lf 1035927981531652230) (lf 9150341748868272947224) (lf 7748524314949199642662) (lf 1035927981531652230)) (node (lf 179226167279687) (lf 8855419032465845207080) (lf 179226167279687) (lf 179226167279687)) (node (lf 729169) (lf 141296773791758) (lf 729169) (lf 729169))) (node (node (lf 96217938911371) (lf 3375437) (lf 6272586617472006963214) (lf 96217938911371)) (node (lf 130303739076749) (lf 9150548914451132366872) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906513101) (lf 9298086850338686091310) (lf 15906513101) (lf 15906513101)) (node (lf 1941613) (lf 1157554856673509398) (lf 1941613) (lf 1941613))) (node (node (lf 118209782210711) (lf 3383707) (lf 1071947978161569812) (lf 118209782210711)) (node (lf 1396149973103861782) (lf 9371864809538799108124) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 119860996235410) (lf 9150512912042392404040) (lf 119860996235410) (lf 119860996235410)) (node (lf 9445818464107210014928) (lf 945849391041364010) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 846764701413228684) (lf 7527091316375616405520) (lf 7305658335394219212826) (lf 846764701413228684)) (node (lf 8389107757) (lf 8043681222930297585694) (lf 8389107757) (lf 8389107757)) (node (lf 121510733373595) (lf 91270270689318) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732019293) (lf 1125974681820758024) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 10403029131) (lf 3211559) (lf 7305649320498383061004) (lf 10403029131)) (node (lf 101716168319113) (lf 8855220865286147522584) (lf 8781541985277836836906) (lf 101716168319113)) (node (lf 57729259986953) (lf 9371765739143089799212) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777825) (lf 1157540562485264398) (lf 1777825) (lf 1777825))) (node (node (lf 26939175854089) (lf 3490139) (lf 8781397854696597929998) (lf 26939175854089)) (node (lf 61026049777679) (lf 7600770212876601507868) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300615) (lf 8043618184630142189620) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091597) (lf 1157540563290570778) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 828750302635278472) (lf 5829873768000938803216) (lf 1044946171204288532) (lf 828750302635278472)) (node (lf 8120639543) (lf 6420223629252828135454) (lf 8120639543) (lf 8120639543)) (node (lf 52232641470487) (lf 8855365009061525962828) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114800359) (lf 1071965573770756166) (lf 17114800359) (lf 17114800359))) (node (node (lf 86441664234464075638292494) (lf 8855364976076177129488) (lf 8560199061995336056858) (lf 86441664234464075638292494)) (node (lf 8523341883) (lf 9371927861033094037534) (lf 8523341883) (lf 8523341883)) (node (lf 6241869909) (lf 738678858701897736) (lf 6241869909) (lf 6241869909)) (node (lf 17114816751) (lf 7453223270889304653832) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 42334217707533) (lf 3522861) (lf 8560054939110678544396) (lf 42334217707533)) (node (lf 96218878664843) (lf 8043600154838469885976) (lf 8781596046065551425610) (lf 96218878664843)) (node (lf 50033081294923) (lf 8855401020266358947884) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908841) (lf 91270269943828) (lf 1908841) (lf 1908841))) (node (node (lf 10403111059) (lf 3342701) (lf 765694402843820052) (lf 10403111059)) (node (lf 3288719377) (lf 9297933718055750565916) (lf 3288719377) (lf 3288719377)) (node (lf 8781587041621250719886) (lf 9371927874227233570870) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1648379043718479918) (lf 909817293339967524) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 120407194837147) (lf 7895918111459421437968) (lf 6272631657866327261206) (lf 120407194837147)) (node (lf 1531963) (lf 6641611579735509680158) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 8855419053356566134862) (lf 8120901717) (lf 8120901717)) (node (lf 1693423836756508760) (lf 1157554860700041298) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 270353) (lf 7600761203478323494936) (lf 9224119724561060380708) (lf 270353)) (node (lf 17114325151) (lf 9150368779262130241576) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 1125988426656464904) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 8781415865796572561416) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 9799024774) (lf 3416479) (lf 8781541966586139164680) (lf 9799024774)) (node (lf 1351717) (lf 6346391613663047041048) (lf 8781415881189735350308) (lf 1351717)) (node (lf 499769) (lf 8043600163634562908200) (lf 499769) (lf 499769)) (node (lf 6376087639) (lf 76974471151628) (lf 6376087639) (lf 6376087639))) (node (node (lf 95118293049483) (lf 3391803) (lf 8781541968785162420236) (lf 95118293049483)) (node (lf 129205167055019) (lf 7600896311467144855576) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416455883) (lf 9372026947921477763116) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098120) (lf 111061479538708) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1728659) (lf 3309935) (lf 1062931982679457812) (lf 1728659)) (node (lf 7583703081) (lf 7600842270470639566876) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 8043681238323460374586) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735783) (lf 1157540563961659428) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 120409073885339) (lf 6346436645261274316816) (lf 8707601875600417259542) (lf 120409073885339)) (node (lf 67624193450011) (lf 7600842271570151194654) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384981) (lf 9298239990318203011150) (lf 14564384981) (lf 14564384981)) (node (lf 2040041) (lf 1157555961688080488) (lf 2040041) (lf 2040041)))) (node (node (node (lf 13356032135) (lf 3227927) (lf 738667307118788620) (lf 13356032135)) (node (lf 96218610196615) (lf 6420223625954293252120) (lf 9224317882944665042980) (lf 96218610196615)) (node (lf 2105505) (lf 9371846801737359360040) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 1157536164304470028) (lf 14967038111) (lf 14967038111))) (node (node (lf 43433863667727) (lf 3342663) (lf 945833992576466958) (lf 43433863667727)) (node (lf 90673421238059478307651620) (lf 9298077831044803428376) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551710733) (lf 9150485876150976970798) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 1157516373765963798) (lf 16040960235) (lf 16040960235))) (node (node (lf 1252047979033116695) (lf 3539321) (lf 909817289648668692) (lf 1252047979033116695)) (node (lf 12416622757) (lf 8043618171436002656284) (lf 12416622757) (lf 12416622757)) (node (lf 1728595) (lf 8855419042361449857082) (lf 1728595) (lf 1728595)) (node (lf 9372026984762365821102) (lf 1157552658723962918) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 51129237069845) (lf 6715398548333900709904) (lf 8781695096670051434518) (lf 51129237069845)) (node (lf 138001260044443) (lf 7527109338470707314718) (lf 138001260044443) (lf 138001260044443)) (node (lf 52232909840411) (lf 9372026973210245202010) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067163835) (lf 675614712372822024) (lf 139105067163835) (lf 139105067163835)))) (node (node (node (lf 110512261111943) (lf 3391773) (lf 8559964867118130970636) (lf 110512261111943)) (node (lf 57727112241189) (lf 7895981166252251250712) (lf 7748542329347709157414) (lf 57727112241189)) (node (lf 118210990497927) (lf 9372026945722454507560) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827037) (lf 738678859104550926) (lf 1827037) (lf 1827037))) (node (node (lf 113811198697607) (lf 3227987) (lf 6272631653468280750094) (lf 113811198697607)) (node (lf 1062952877763625100) (lf 9298275989428408090648) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1695823) (lf 9371909855430677545006) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868428) (lf 738678859909857306) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 7896026205551489900678) (lf 3539327) (lf 1044928579017981972) (lf 7896026205551489900678)) (node (lf 12819292327) (lf 9371900838335818137628) (lf 12819292327) (lf 12819292327)) (node (lf 1531274456545771540) (lf 9298122893429356281928) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1007699) (lf 1157554858015686698) (lf 1007699) (lf 1007699))) (node (node (lf 1302559) (lf 9297996761853464100880) (lf 7305676349792728727578) (lf 1302559)) (node (lf 16980091067) (lf 9371864810638310735902) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855819) (lf 137449759055994) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672121417788) (lf 6051225685288554807304) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13624270987) (lf 3457321) (lf 8781388846397831544844) (lf 13624270987)) (node (lf 1044928033423917192) (lf 7379508360984463310872) (lf 8781559999676346351658) (lf 1044928033423917192)) (node (lf 15638012103) (lf 9371783753541599313964) (lf 15638012103) (lf 15638012103)) (node (lf 1917158) (lf 1071945231530573838) (lf 1917158) (lf 1917158))) (node (node (lf 82208726765350394861289480) (lf 3440993) (lf 7748542316153569624078) (lf 82208726765350394861289480)) (node (lf 131403384971407) (lf 9150296715071022415900) (lf 131403384971407) (lf 131403384971407)) (node (lf 122609439695047) (lf 9372080995515052818484) (lf 122609439695047) (lf 122609439695047)) (node (lf 1135039063399415980) (lf 1071945232335880218) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1269787) (lf 6862891436130552741904) (lf 1062964968028782612) (lf 1269787)) (node (lf 8120639513) (lf 7527028273677414498334) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631447) (lf 9298140910026889052236) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114652887) (lf 1157540566511796298) (lf 17114652887) (lf 17114652887))) (node (node (lf 122606218043535) (lf 9372026932528314974224) (lf 8707809043382299934746) (lf 122606218043535)) (node (lf 8523341871) (lf 9372080983420424912926) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 1157518571849728008) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099197104318) (lf 9224110701968642834440) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 172045) (lf 3547567) (lf 8781596009781667708936) (lf 172045)) (node (lf 98967590600869) (lf 6862900447727854010392) (lf 8560181053094384680996) (lf 98967590600869)) (node (lf 1056825) (lf 7379535391378320605224) (lf 1056825) (lf 1056825)) (node (lf 6376054863) (lf 725164211797442572) (lf 6376054863) (lf 6376054863))) (node (node (lf 112710479126669) (lf 3375425) (lf 9224281840953506480140) (lf 112710479126669)) (node (lf 1053937981860438154) (lf 9297996766251510611992) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 120410282221707) (lf 7600878309163263246382) (lf 120410282221707) (lf 120410282221707)) (node (lf 132506789404873) (lf 141301337702420) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3556974613) (lf 3441009) (lf 747682203089190932) (lf 3556974613)) (node (lf 12550840467) (lf 9371729701549977747484) (lf 12550840467) (lf 12550840467)) (node (lf 7583965257) (lf 8855355991966666555450) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735727) (lf 1157555957124677668) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 120407194820747) (lf 8043537100045640073232) (lf 7305658333195195957270) (lf 120407194820747)) (node (lf 11585104751533025091610) (lf 9150368773764572102686) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564368585) (lf 8855401042256591503444) (lf 14564368585) (lf 14564368585)) (node (lf 69827377979483) (lf 1126029660020228204) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 2751602697) (lf 3375385) (lf 909804095509004300) (lf 2751602697)) (node (lf 127004935774343) (lf 7379454317788934766616) (lf 9224434976534976888868) (lf 127004935774343)) (node (lf 1671368) (lf 8855364989270316662824) (lf 1671368) (lf 1671368)) (node (lf 778333) (lf 1157552656979132428) (lf 778333) (lf 778333))) (node (node (lf 113809185431691) (lf 3539273) (lf 1125977980355641358) (lf 113809185431691)) (node (lf 103915460059301) (lf 8043708241229526974488) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027432139) (lf 9298077843139431333934) (lf 14027432139) (lf 14027432139)) (node (lf 16846282987) (lf 1157533965952270358) (lf 16846282987) (lf 16846282987))) (node (node (lf 118208171548823) (lf 3391869) (lf 1071946878649925652) (lf 118208171548823)) (node (lf 1482917) (lf 9371783744745506291740) (lf 1482917) (lf 1482917)) (node (lf 6107619411) (lf 9150666026733141884986) (lf 6107619411) (lf 6107619411)) (node (lf 62129856946281) (lf 1157555957258895398) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 85835946946058649289785356) (lf 7600842263873569800208) (lf 7453223280784909303834) (lf 85835946946058649289785356)) (node (lf 4094124077) (lf 8043618172535514284062) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 9372063014101892137072) (lf 67626072694811) (lf 67626072694811)) (node (lf 1144052860663447770) (lf 765686706262409224) (lf 1144052860663447770) (lf 1144052860663447770)))) (node (node (node (lf 110512261243017) (lf 3522845) (lf 6272586616372495335436) (lf 110512261243017)) (node (lf 89464347826477860678565896) (lf 6862972505321892069400) (lf 8781596026274342125606) (lf 89464347826477860678565896)) (node (lf 963883583378350214) (lf 6862972516317008347180) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1826977) (lf 765700456868823054) (lf 1826977) (lf 1826977))) (node (node (lf 7600842263877932630150) (lf 3424597) (lf 8707601871202370748430) (lf 7600842263877932630150)) (node (lf 61026184060967) (lf 6346391615862070296604) (lf 61026184060967) (lf 61026184060967)) (node (lf 43435743043599) (lf 9150666020136072118318) (lf 43435743043599) (lf 43435743043599)) (node (lf 1639378441399271468) (lf 765700457674129434) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 48929945346069) (lf 6420151563962208682000) (lf 909835981346619412) (lf 48929945346069)) (node (lf 1499287) (lf 9298140883638609985564) (lf 1499287) (lf 1499287)) (node (lf 1745107) (lf 9371927884122838220872) (lf 1745107) (lf 1745107)) (node (lf 16711852213) (lf 909835987185123398) (lf 16711852213) (lf 16711852213))) (node (node (lf 34636696870927) (lf 9371846788543219826704) (lf 8781415875692177211418) (lf 34636696870927)) (node (lf 12684992669) (lf 9298086841542593069086) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675210) (lf 1157503178686709768) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598973) (lf 7748326140072920563720) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 7453250302387237781643) (lf 3260715) (lf 7453232280287582666764) (lf 7453250302387237781643)) (node (lf 32438747504683) (lf 8043591147639215128600) (lf 8560199086184591867974) (lf 32438747504683)) (node (lf 128106595147913) (lf 8043699245025388494892) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 88520752545812) (lf 15638257831) (lf 15638257831))) (node (node (lf 82209907429036952849055752) (lf 3539297) (lf 9224281842053018107918) (lf 82209907429036952849055752)) (node (lf 131404458745999) (lf 7379454319987958022172) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532717199) (lf 9371846809433940754486) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 747687708901818404) (lf 1957999) (lf 1957999))) (node (node (lf 50031738740763) (lf 9371648630159615164432) (lf 1071984262045827092) (lf 50031738740763)) (node (lf 16711622839) (lf 6420241643651337650206) (lf 16711622839) (lf 16711622839)) (node (lf 122609976533143) (lf 9298276018015710412876) (lf 122609976533143) (lf 122609976533143)) (node (lf 139654621610198) (lf 1157554860163170378) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 8191210140627843104918) (lf 5829873772398985314328) (lf 6272640672762163413028) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 9150359772062875484200) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 1157536164036034568) (lf 8389369885) (lf 8389369885)) (node (lf 1056889) (lf 7748380183268449107976) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 10134560903) (lf 3293455) (lf 6051171644292049518604) (lf 10134560903)) (node (lf 12081004709) (lf 7822131139562495524888) (lf 7748542328248197529636) (lf 12081004709)) (node (lf 1564857) (lf 9150422822457658785832) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 747686058225090572) (lf 6375989279) (lf 6375989279))) (node (node (lf 918820095555379338) (lf 3506497) (lf 9224443970540092112908) (lf 918820095555379338)) (node (lf 26941055131685) (lf 7896107267041817853976) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053962173398221003) (lf 8043618181331607306286) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 136905372803241) (lf 130852689133588) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1237015) (lf 3359091) (lf 945840589646282772) (lf 1237015)) (node (lf 12215287954) (lf 7896026204447548293148) (lf 12215287954) (lf 12215287954)) (node (lf 14027448521) (lf 8855364999165921312826) (lf 14027448521) (lf 14027448521)) (node (lf 131407411798191) (lf 1157518573862993958) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 8043492070650799079562) (lf 6641602564839673528336) (lf 8781397859094644441110) (lf 8043492070650799079562)) (node (lf 138001394393259) (lf 7600869293167915466782) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564270233) (lf 9298140915524447191126) (lf 14564270233) (lf 14564270233)) (node (lf 68727731871803) (lf 630578715964833800) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 4899282953) (lf 3490073) (lf 1071933684510261260) (lf 4899282953)) (node (lf 1035927981531660455) (lf 7895963151853741735960) (lf 7748398214159633039398) (lf 1035927981531660455)) (node (lf 47834058006599) (lf 8855401018067335692328) (lf 47834058006599) (lf 47834058006599)) (node (lf 761945) (lf 1125988426924900364) (lf 761945) (lf 761945))) (node (node (lf 96217938927759) (lf 3260747) (lf 9224047654872394416142) (lf 96217938927759)) (node (lf 130303739125901) (lf 9371873814539030609944) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980237) (lf 8043708253324154880046) (lf 13758980237) (lf 13758980237)) (node (lf 16846250155) (lf 1044923634303172630) (lf 16846250155) (lf 16846250155))) (node (node (lf 100615985488019) (lf 3506557) (lf 909818389160312852) (lf 100615985488019)) (node (lf 31339772698647) (lf 7600977378459460927516) (lf 31339772698647) (lf 31339772698647)) (node (lf 120410819158163) (lf 9371864833728054919240) (lf 120410819158163) (lf 120410819158163)) (node (lf 111225898279995991998988336) (lf 1157533967294447658) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 85837127663781805736230924) (lf 9371729694952907980816) (lf 8781388854094412939290) (lf 85837127663781805736230924)) (node (lf 4094074909) (lf 9371783745845017919518) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357895706) (lf 88520216551438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1135045110511911098) (lf 1044909887320129544) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 900812294652502150) (lf 3522847) (lf 9224065668171392303116) (lf 900812294652502150)) (node (lf 101716168335497) (lf 7822203197156533583896) (lf 7453376411968333201450) (lf 101716168335497)) (node (lf 1646665) (lf 8855220876281263800364) (lf 1646665) (lf 1646665)) (node (lf 1810593) (lf 909815644944941070) (lf 1810593) (lf 1810593))) (node (node (lf 1187857) (lf 3539287) (lf 7453232281387094294542) (lf 1187857)) (node (lf 61026049810447) (lf 6862900449926877265948) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197523471) (lf 9372062977818008420398) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127639757) (lf 909815645750247450) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84628054252200188107210760) (lf 7895891089861657165840) (lf 1071965570347876372) (lf 84628054252200188107210760)) (node (lf 3825655861) (lf 9372062967922403770396) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587207) (lf 9372062992111659581512) (lf 48934106587207) (lf 48934106587207)) (node (lf 16644735156) (lf 1157552660871446598) (lf 16644735156) (lf 16644735156))) (node (node (lf 52228882882575) (lf 9298077826646756917264) (lf 8560181047596826542106) (lf 52228882882575)) (node (lf 4228341815) (lf 8855419026968287068190) (lf 4228341815) (lf 4228341815)) (node (lf 9224362949183415074970) (lf 1157507576733286408) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093889002893577273406) (lf 6125057697579801018376) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 5167521805) (lf 3440941) (lf 7305676342096147333132) (lf 5167521805)) (node (lf 163831125213227) (lf 7600878297068635340824) (lf 9224317901636362715206) (lf 163831125213227)) (node (lf 15638012041) (lf 8043708252224643252268) (lf 15638012041) (lf 15638012041)) (node (lf 1892551) (lf 90170758299668) (lf 1892551) (lf 1892551))) (node (node (lf 936836693155233932) (lf 3178861) (lf 693636807732150292) (lf 936836693155233932)) (node (lf 1071961176664260750) (lf 6862963500321660567580) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131406606491791) (lf 9371909859828724056118) (lf 131406606491791) (lf 131406606491791)) (node (lf 69826438094895) (lf 891802896977936420) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 87421711769747) (lf 7379409277394614468624) (lf 1126030756914511892) (lf 87421711769747)) (node (lf 12416524441) (lf 8855211861385427648542) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 8043744299713359953998) (lf 5973401685) (lf 5973401685)) (node (lf 1144050660230742198) (lf 1044950573076250706) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 270367) (lf 6862891440528599253016) (lf 8560036937906308562980) (lf 270367)) (node (lf 17114325175) (lf 7895990182247599030312) (lf 17114325175) (lf 17114325175)) (node (lf 14832853149) (lf 1157554855733985288) (lf 14832853149) (lf 14832853149)) (node (lf 2105593) (lf 7453250292487068925960) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 11208351879) (lf 3457297) (lf 8781289767206029213708) (lf 11208351879)) (node (lf 161631296618535) (lf 9150296712871999160344) (lf 9224281854147646013476) (lf 161631296618535)) (node (lf 1548449) (lf 7896107275837910876200) (lf 1548449) (lf 1548449)) (node (lf 17114587355) (lf 891801246301208588) (lf 17114587355) (lf 17114587355))) (node (node (lf 1171471) (lf 3211591) (lf 747675606019375118) (lf 1171471)) (node (lf 59926403964941) (lf 9298059816646293913624) (lf 59926403964941) (lf 59926403964941)) (node (lf 1053962173398212746) (lf 9371783754641110941742) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1117024664621465768) (lf 725164212468531222) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 47832447049751) (lf 3424633) (lf 1125984577425457172) (lf 47832447049751)) (node (lf 11363464596172608667668) (lf 7527109337371195686940) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027432081) (lf 8043744288718243676218) (lf 14027432081) (lf 14027432081)) (node (lf 140203773255855) (lf 1157536166049300518) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 8043618172539877081226) (lf 7822194185559232315408) (lf 8560054944608236683286) (lf 8043618172539877081226)) (node (lf 138001528610987) (lf 7600878300367170224158) (lf 138001528610987) (lf 138001528610987)) (node (lf 51133398212635) (lf 9372062999808240975958) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255135803) (lf 639585915219591176) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 40134926082057) (lf 3277083) (lf 6124994649384040972300) (lf 40134926082057)) (node (lf 1384489) (lf 9297915701458217795608) (lf 8560181054193896308774) (lf 1384489)) (node (lf 179226167328839) (lf 9150566937645734903848) (lf 179226167328839) (lf 179226167328839)) (node (lf 1056857) (lf 725162012908371982) (lf 1056857) (lf 1056857))) (node (node (lf 113810124955787) (lf 3391821) (lf 7453178238191565750286) (lf 113810124955787)) (node (lf 846771849111306380) (lf 9371909843336049639448) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027432077) (lf 9371873826633658515502) (lf 14027432077) (lf 14027432077)) (node (lf 68727060930637) (lf 1071945232067444758) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6715326495144419672198) (lf 3408255) (lf 1125991174495322132) (lf 6715326495144419672198)) (node (lf 12416639143) (lf 8043708243428550230044) (lf 12416639143) (lf 12416639143)) (node (lf 119861130453138) (lf 9298086864632337252424) (lf 119861130453138) (lf 119861130453138)) (node (lf 1153054011731837160) (lf 1157540564364312618) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 990879889489084556) (lf 9371765723749927010320) (lf 7453232287984164061210) (lf 990879889489084556)) (node (lf 8389107741) (lf 7600977379558972555294) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066955) (lf 141298653020193) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727732019261) (lf 6051207670890045292552) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 11476770955) (lf 3227943) (lf 7453223273088327909388) (lf 11476770955)) (node (lf 128105521160357) (lf 9150368770466037219352) (lf 9224263843047671382058) (lf 128105521160357)) (node (lf 57729796874249) (lf 7527109346167288709164) (lf 57729796874249) (lf 57729796874249)) (node (lf 2105553) (lf 1044923633766301710) (lf 2105553) (lf 2105553))) (node (node (lf 44531361898505) (lf 3539291) (lf 9224119712466432475150) (lf 44531361898505)) (node (lf 105015105904807) (lf 7822131141761518780444) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300559) (lf 9371864822732938641460) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091565) (lf 1044923634571608090) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 972865490711134344) (lf 6198808649475800924176) (lf 1062960569982205972) (lf 972865490711134344)) (node (lf 3825639449) (lf 6641584558137745408030) (lf 3825639449) (lf 3825639449)) (node (lf 47834326425623) (lf 9298086866831360507980) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114800343) (lf 1157555959406379078) (lf 17114800343) (lf 17114800343))) (node (node (lf 86441664369572614550798358) (lf 8043735258429244735504) (lf 8707773014585280905242) (lf 86441664369572614550798358)) (node (lf 4228309039) (lf 9150666011339979096094) (lf 4228309039) (lf 4228309039)) (node (lf 6241869901) (lf 1157515273314795528) (lf 6241869901) (lf 6241869901)) (node (lf 17114816735) (lf 7748371176069194350600) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 5167620109) (lf 3391797) (lf 8781415867995595816972) (lf 5167620109)) (node (lf 102815948431499) (lf 9150404799263056248856) (lf 9224317903835385970762) (lf 102815948431499)) (node (lf 1486237360290627659) (lf 8855419034664868462636) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 66528037642313) (lf 141298384551956) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1237139) (lf 3162479) (lf 891795194289242132) (lf 1237139)) (node (lf 7583703087) (lf 9371720694350722990108) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297806) (lf 9150666024534118629430) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503584177088541343790) (lf 1157536165915082788) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 102814874558611) (lf 8043492064049366286352) (lf 7305649325995941199894) (lf 102814874558611)) (node (lf 33539064422427) (lf 6715398556030482104350) (lf 33539064422427) (lf 33539064422427)) (node (lf 5973385241) (lf 9150566958536455831630) (lf 5973385241) (lf 5973385241)) (node (lf 1693423836756508728) (lf 1157555960211685458) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 1319071) (lf 7895909108658213191704) (lf 7305676355290286866468) (lf 1319071)) (node (lf 9371806279240076607646) (lf 9297942731852075089960) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353229) (lf 1157562552315494408) (lf 16980353229) (lf 16980353229)) (node (lf 3252619) (lf 9224137723566407106568) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p43455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4005914d25be10ec45188011052048c2aa853f22894c7e10c81170062035c005800d0056025404b84a1267e4c7c9aec43b113e4d563fe88b309014d163ee86710ef14cfe15888c50d9a489c99cc007267200a2366c6b70d994ce62b4853ea63f002c8a692dfa4b619dc8a0525b8cce1abc8a551498d66245e3398666871b05d409083b1071a4c7c469c93d11091fee0d0800b001a4d543fd48c5820e44a23fdc095012e1d2415884b7224d1d2625b91428d9b0e8c149460f8cee15863578666881700bc0e4935925be00bc01681c9263a0cd426d81a101ae002c00684c708164d1426984cf0b62087c43088011052048c2aa86cd0002017c2b0809d0c6a183a366c095012e158415882b7242248b491786770d99183e8ff82bd24b515862619148881700bc48b8561077e102c96f800d0012002c0fe80dd09b600bc01681c9263a4d1c307847d0d9d1b363ee87788c1f178c0068009001607f406e802f005a4c749a381a1043e131c01680df03fa035c0048861100220a409185550c1e4cfc000805f00c2495c31ac67708a9158696f85e3001a002400581fd01ba136c017802d03924c749a38339066e06849a7931f036e2044423884b11a6201c405889111824ce401781c926b21fc431f8635005e00b40e480df01ae002c004800d26b61d243fd88f70d9a4d142b088c50245158626785ad0ac14d6e23e84a8a6b302ac9abc8150ffe217c10f5345a6aa025404b934505620adc25b921aa6ab017c0309142a5bf00bc0e4935507624b7a9aac4db005e072496f8009001607f406e802f005a4c7498f8811110a0ce419a81a101ae00341be935307191f6e3f586150fb54d4e3a3831b000a041c04a9145056244a296fd2df02e94d463f587daa63f2114447931ea69f1fb42f78413036e22449a6c931108d4d2e3f887392693104c488891311294d1e1dd82a510ea21e4403880b1122212c98fd31f26714d169a282bd097648029a2c4b724c94d0e15e8216a68305d441f8801116e12122adc55f0ab616cc32288d9127a238a99fd33f012d183e30784cf0ab619144728807117e12a436752dfa5be20ea99fc4a10d9d4cf602f82b101294cee0908829100221841105339866e0ce42095337865e409a99ac93d11a54cce4349331925223da997d2d909054cb61be831a89b7136c017932b85a64ca696f932790d609d2991c27510d21fec47b86ce89b700bc01681c905a64c7419c8337034203740fe80d70016002400682950776136c0db88471096201c405889110f2104c15687ed0fe2381c04e84a10d8e245e47b87fb0e93216c10f463b8ff623dc36344db839200b401782d3263a0cd419b83392646048c1dd800d001207f406e829501be035c317863b0bc6104c44788911022201c48b893b10ea0ab410f885d10be1ff43ff883b11662054481817501560df41c487d709b6157c3a45325820e40c226dc5e30aaa0684005800909b61bec3979325205a40cc3c386770ee94c9604a800506354c8e169802f118b20a44008861043d136e317863b0bda104c241889909b6203c462532190fe2204403880911222124209931f8c7606da98ec21d0242218498dc90510514c663fc87f50fe636343798d86a62f0b5416e8e50a61f1fe43fa87f319b2334c35f8cb0982f195432681070206174a60ac41b0d621ae41794c0f8ff21fdc60b8c0f0cfe3052463c2190ff21fd43f986550c9a106c46386af0f5e1ec41d1930f0e421c8c17880c1018e13bc2e89315820e001a954d2a908754c4e47088a4a6230b4c13c530f8ce2231a986c0150199366e3fc87f71b3520164028872a6171214984d2d904f14c1e966843aa60b2014432530390ca10fc980c805114d4bfe4958812a5fb1fe43fb869d0d3e115c11f843b25f7087c954c8a511c2218a67fc7f90fee1a0c3428cfe9b371a0c3428d9aa51b246445a48c78fea1fcc95487af2592231c94652f98ff21fd497552f7896e10ca946d2db1e0e004c74748c7a5521fd43f987b10b361fdc3a992db0a824bdc1d188c71d06004c77a48c786fa4a3c43687ff118e4a3297bcf0f00263a62978c7f90fea4bc297ac1a302e54bce00b80069197238446548c9920a2322978c2b30dcd4bbe233869ca5db0b5413a52eb896a1b92974c2dd04454b9e3fe885d04414b9633684f890b324a442c52e3a5b60b02970c0f1002a016c06752dfa52a087a96ec05b25a94b6e3fb87f5065e1d5295dd2d709094ae63fc87f525764ae296cc87125af238445c52d58042001a965c7f90fee1fcc6258c430de62ff2954c7f50fe61ad495492cb0f654af695e831aa5a71334968c485259f10fc966d2a711654b2e32a864d0ba24b263fb87f50a9e1d4a963c7f70fe615a43b752c58a9e10ca961c10706354b0614a8274a57f14cc3a952bd866a088a95dc7f90fea1b0c3628cd0a573316435f8c56a55319943fb87f325521dc295bc0ff256b007400352b380b64ac600a8006a55f0a7478752ad80b6001a955c223252e09e2954c7f50fee4a22953c92b113d4a9648c886ca5473ba47b985ad1efd4a8614f84a718dd4a7e6c186f31af94a7636186c51b494a6e947929984464a5e435929592562172949c4cd087d4a4676082d51d554a3e16a8278a51b4a2c2aa8530a5171fdc3fa87f30ee64a261858754a50f0d34942c6790ee14a0e7bf82d51e45) (q (ReplayFast.packedGroup 6 0xb5c5b391608ab7156c2d6822d014a05b42cd838d034207240b3809f26aa000474780a5059200b406b800b001a448c16b936d066a048441287fd10d622cc9bc536da25e4db48904e8f839206841c6816d045a02942ad802d01ae3a3c19a8121104a1ff443588b326ed4de613b8481052a128404e5377a6ee02742508480a6ef002c14a82b904ee44cc19f9365868e3a0e7408e8308513a3e04f8167039206841c6859b02da08b4052855b0b5a4d540008117005a00bc06b800b00563a3c04e84a126ca0b2416b848111661ff441281230aaa14fc89c916926db19d411e535581ae002c0068095012e0a54250935522464b6624092d904ed4d5606b80970942025408b802d005e002c0158e8f066a04849aa88249d1f0c6c18b93671d1d156e116816d071a0724005800d0ab6018491a8c1123e6480490f82d716ce4872608d369042e0da41958c10a6d30c6c9b48316a46b00b4005800d052a4db419a8121104a1ff44359377052a0ae413b92351e723cec19f8b848ab705b40d081c9005a035c0068095012e0a542ad936b066a048441287fd10d612dc9bbc27724014dae18d83c324b7130c1604efd8cea08da2adc1a101ae025404b838d001608ce15c855b096e08cc744c369182344dc7458e87170b0d1c214423384660c622adc4b726d508b62f1816d071a06840e480d7001608b40018005020e025404b82950942156c2d6913922d64d8c269916916cf1abc409c6750ccd156e0e4802d01be07f400584b722b644dc74491430b4a09c443587fd102620940558123098e15542ad936f229d08ce25b913722c63a2c7438215073a0944214422d9dfa08cc0b6838d0392059c08b802d005e027c005800d16ce0cd40908825104e1ff43ff886b102a02ac23e84d304f244cc8918b85042608b492d914c970b022c5c2830b041a30425c2c319042a4d9c1128b8496cf3bf42d68233000205b42cd838d034207240b38117005a035c04f800b001a0c6c18b936716ce02742509375224609e49b1886b098e134c26787fd104a048c2aa853f23ea4894906867508a94dd61978316a6cb0c5c193831b07823a04741936522992d9e2cd8031005a00bc005800d00560a540458e8f16ce11f405588130ffa21ac5dcc27122452d9e5b38a1317720dc49b9c2030b2e058a747c3271d1e083429e853f140a161c9b8c20302c53bf6119806102da072477e802d066a048441287fd10d6002c13c91429dfb08cc03080010bc605b41c681c9005a037c0fe800b001a0c6c18b936923e6480477e827910d61ff440988250156048c26386090aaa156c905936f8cf611529b4c3c126d14db69b591268467178c0b6838d0342072408b802d005e037c0fe80d70016003404a8097052a08cc138886b0ffa204c41280ab0246048419a85550c12166c00384b726da16b4267853f06360c5c74791f5004e4832747c3c3064e45ac7468e8f26c94db69b6936b86364dac18b536da3e63bf4013855b24154dae1e19369864e458c7458e8726cb0e7421442338942059c04f800b096e001c9b29133046a08cc117831b16ba4d9e0ff83ef03d54d9600591432266009c9b184d3099e496c92f536381564d862409359902624ac459531d8cf219dc96fc029000d13a605584dba6722282205c6af0ff50e361c6802f005a072426d800b0012102c274902b26c24c749ac82dd014a01b499d908d0ce24b7a9b0c00b00121d1c992535fa52a22ca9acc02b0012002c08b84db005e00b40e4838d2056102c10c809f263a0b74052933b000e00a4004867725be4cfe35c8666a67712149a088b306fa1ff418d8825066a048298ec00d0012002c98e8335266e0c5a96fd08d10c31acc3334635877e4d3a274c38d005e00b40e484db02ce03740fe809f0016002481584e9000a4cfc16e8635212e1cfe35987fa8c6b00bc01683a306360cd499d44e9805e00b410c800b0012003481c8e09204e1adc1d186cd05220b2433382b3263a19c43359035066a40dc17c90330e7e0c541fc872f041a2db2205c38d005e072426d8117001600242cd840b0b5e16c4992902b25be086404f8009005618d42ae8007098e00a4274886105ba4d629a9c0ab268f217c99cc9191029218699c90908c6b4ce4845440b8b360e34017802d0392136c10c8167022e03740fe809f00160024015840b08f616b4992863510c24cfc16e9039264a1adc1d187b906361dac3ee853f21214cfe08b800b0012003498e8335268e0c6c1cc83a3050a09fc71b81eb16dd2186004800b264a00bc0168219022e00ac43083a30d9a0c6c16483352639218699c90928c6b01bc99c907a8817072400580090c6a218420592df80da40ba205c009039218d496f886108164c7e16486cca5bf425c847907f8d621fea430d08120fe41e4414c6b50ff719c4333440b8392102c01793588817002c00484c7205e102c036902a8c6b00bc016800b00120b7410f885f10c21ffc4008815105202ac09184c709ae1554817840b000201b431a90768817102c2aec6b9093d102e84090790d6a127a1c6c02d0392136c0d080dd01ae027c20582c905ba0b6405287fb25be0e340d0800b001a4d04242837d11661ff44128121066a4d4a1c6c02d03fa0e3424245598aba1564322438d8016002445988b70ffa2004412883f07194b7e2cd85ad0b624c7c002805f005a) (ReplayFast.packedGroup 6 0x4dfc0f58a11140a27bc50593ab276a4ede1008428a76b0eac1e783d3140e28849d88a130856085c135869b0eb54ece2ba85950b1e287c50b83610bce0d1a9d8c5eb0d8a0ab4256887b118723b446153af911e4eb649e893aa757002c00687e90fe61fd43fb8a231442287c1dc8361064a21fc403889108260f741f1817102424ea641d892b10494e9e3f487f30fea1fdc5118a21143e0f9c9d1c3b906c20e320f5c02b005a059c116937f022e027c0ff81eb03da0fe420a86470c56070431a53a194a20294549538b8d261a6c3bb5377a44e16b490f5327875a0d5c1c6532194c6029455b52df949a029453b4e79800e2d7c5b0c269004e11e25afc25508ce4b7a41eca4b014a29aa31ac9f3014a27f21c6c325082621fc4988890868f1fbc2a488cd063f201c48e8780845b07240b38117005a00bc06e81fd013e002c004800d045a1e2c1a38355082e10749aa838d140a0dc41b58a0b141a0edc9b68e8f075209b418f8881264220241ef887714120a9413d8a06871b107420b835506e60ddc1b6937716c62d845af83a9076e09b418f8881264220241ef887716ba0a9413d8b5a868f08b41c681c9022e00c401680dd03fa002c004800d00564c9c9bf8a11068e38248138e071c0a40a431a8429107a0cbc505483d87aa0edc73c8a170bd220f273cc3b707aa10ac50985ed107b06dc42388071122104c1ab8351141918d69c883c3055e283c1c4902a8a8f246441e4347805600b408b9327039200c40068009001607f4017822d26fe284450280dd27160f542a3832f04c609ac73c867d0d360d1c50f8a0d06ba4e8431a8a170ea228822a3c02d141600b41db803114221e2c0b381fd001600249d1843325ee151c26085270b5e175c50d53a381ae0684016803114221e2c0b380df03fa002c004842b012e284c03085ed036e212c40588c1095216c450d85f10a9e175a9d0c57d0bd2152446688cf100e202448e88490f0a101c0db538b805600b499381a101ae002c006938b27424e941e483c1012a283c02f838922454e860d0933d06564e829c5c02d006228440178a0501ae002c006802b27464e941358467224a4e2c04e8095096e017c89391230b62133c1c49340a7170ad41e1938b22454e9673b8e7b08514e8e99e821705724e863c581671d060ea49c5c389141d08b61c681c902ce045c018802d005e027c0058009001a00ac116938b082e4d549d08a05204e094481453a18846045c9cdc377272f2d949c7c59702bd4e2e116838d022e00b401781fd00160024006802b264e4e2c9c79397266e4e1a9cbc005207240a49cd9397073e0b7c149539f873a0d1c18a539d8cf6199a9cdc4150d6e1aa416253998d521baa9c7c02b005a045c993800d0012002c0fe802f045a0e349c59039271e40a29cbc415058a4e5635493938cf2199a9c7c39d068e0c6a9c5c1c9022e4d94502938f27154e461958216a71f4d949c28a0b076e4e341e88a210fda17bc0db884d101a24dc3e2538d9c123814214538ba70e38248138e0527130cac2145387842e409a9c2c3c9041a4e0e70a8e1308514e061e4820d057d4dfe08b9364a6db0edc9b64547876e10ac50b85e9036e212440488cf0a8d4df67888f1308514dee10193710cb610a29bcc92111014d8e35b8666a64f059c04f81ff03d6059c993816d26c54dde1d8835506e60ddc1b68b5f16c24db61eb936ba6420c7a9b4c3c908514d96101815ca6c7106404f81ed07f21924310862b26e2296c0528aaea6ab07fc0f5533b8d52199a993c419013e07b41f783f90c9218ac9b89235950e02945274e8f96c60ddc5074e7f909a104c5dcc80d112d200673e8e7f08511d2651f937318490b8e78a8f17085108d65c19373141108b61c681a10392035c005800d045a017c04a80970562128489891210d9a12dc16482e3224e44bc26993628467153c29e422d871a06840e4802d01ae08b41198005012a025c14a82350942000c005800d118a448c89084b7224e120c45988b90ffa200c41288710246048413a855f066a0b24892867b047908d625081c9005a08d424188b3116e1ff44008825107e04840ba833506fa21ba11ac2950392002c7478749046a0df44378335024220945c2c7fd264d21be1978314846b05d4138883f120a21ba119c22d071a06840e4802d046608d499d802d01ae00345dc8335024220943fe883b10d622cc0ba837d063248d41b48295079209d48f78ef31dea2e125dcc0d706360df40ba883f100221bc45b923506fa002c0068295177108d6119822d071a06840e4802d013e08d499dc0a526754cb64598484846b045c01680d7001608d419a8121104a1ff441d886b116605d41be831906d20cac91a829504ea4d94899423582ce00bc06b800b06360c5c1be9367064e05d441f880110de22dc11a9235813a3a262508482846b0f041be8295041a09c45ae83ed1d0508ce0068233046a0184608c00b224d08d6119822d071a068406b8095012e0a540e4802d001a12dc003920123e6487c608827526d60b5c11a856124393046435886f0ffa2004412883f024205d42adc335265908ce1c681a1039208cc030800b26d2304415c923506fa3a2418c423381ae002c04a8233012d08b61c681a101ae002c0b6822d014a156c0028107012a025c14a84a11d1e16b496c91449d1f12dc89b91632286))) (q (ReplayFast.packedGroup 6 0x104a224ca410fd628ac9938a2906ea1dca0cec64b084a105c0fe809f06e20dac1bc93e314d20674003822700520be417884490d660a4439086990e8a0acc133419d83fa20f496f9327246905f608b809f03fe105c0f9862d0c4e188430281fd02fa27c45208a39146e1fac2f18529036228d442288471022201c46c88e50c8a15642bc85b527ca28f20bec117013e07fc20b81f30c5a189c1b583790ee504869e881ff022e00c4016802f013e00ac09083f507f206740be8a2f144e0294519862b0a2e07b40bb817927de001c2808efd005105f60ce812107fa0fe41fa83ef08360f549e881ff022e00c401680dd01be07f404f800b001200340158a3f0c5607b40bb817902fa4e2c5508a8314a229cc9f18a990fd61e7430593a1117a198c2ba8a91153a0d743eb893b1022246c3c04a918b22162c54a8529152d22f630587eb0a32145454d8a910de6177c3ec893b102222f448584ad0e721b0c33e8a4327a7083413553a18bfa1804216538b8a2e4fbc27d85010d62001c24e93bb045e1c8c34c84b50e8928fe09083fd07f20fd49e88031005a00ac9d08a3f0c92192c31393d2947f00b49e8812107f2003400581fd01ba0fbc91a83f525be0ff499087eb264e20f401893a1005606740ff8117013e07b40bb817902fa1ddc04f8a3f263b4c743b84a3f8d3609a43a78679047a1de4223853d0ae5067609083fd07f20fd41f7841b07aa4f440ff81eb006200b401780dd03fa002c004819d145e27c45208a2d1456289c3f583b1014a06bc5198845108e18ac28b8811100e2214448841306ba28f41c785950f3a1e443318a390bea28fa0cec12107fa0fe41fa83ef08360f549e881ff03d6045c018802d01ba07f404f800b001200ac9c593f527d218ac0ce81eca7d30ff41fc83f507de0f549f453f7909a0e3c406888aa7eb27e45508a8314e61fac1d881af108a211c4088807110a2244209835d153a0e3c3c8874d153d06760ce87778b124fd20cec517022e035c0058009001a00ac3318777033a000c9b786930d361dc23bbc517000201ac9b784fb0d261a6c2208776a7d307f496f93a1264248d431a87eb076206bc42388071122104c1ae93e70d360cbc13553e79566029452f538b82420ff41fc83f507de106c9e881ff022e00c401680dd03fa035c04f800b0012003401593e727c618ac28b938b03da162422085730cc604149f453e3a7c62a829c5c11703fe07b49c593f58b2a1dca9f9c46509f54fc62438432a7df1114003538b8a2e045c06b800b00120034015866327d2000c9c5936ea7db13ec28093eb8d621c8a9b7c51726de11e29f4c517033a000403584fb08ce4dbe221823d04d106760ce85f3012e4dba9f3c1fd25be48d431a883d26db0d5c9b6412183fe045c04f935503e61934090817702f60c641e58428a7bf1aec33353d3951e1dca9b7ce79204d4cde199902682430034004800b022e048406b809f26aa07fc0f9864d26d24cdc564c05d01292a3e34d8479104b19dc3bc4121822e027c0ff81f30c5a189c310860527a207ac016802f01be07f40058009001a00ac9b78a69024228a44f88a3d147228dc1db88248243045c04f935502060482534c7eb0fde2b22412c5e3035e15e49e942bb901e23ba090c00d0012002c06b93d1013e045c9aa81ff03e619349ef802b01be0374017802d03d64dbc316862b0c4e188432586490c8e071c0fe819d00020174034806b270e409c703902b205e0a5421483ab07a20aec262842f14d24f9c31a8a8f035e0cd44238121100e209444887fd10d609d413b80a507b22acc1b08412a7cf0bc412a822908aa11e2547c1fd25be4c8431a8357264e0f8c9a78a8e94d329bc535847d14d14dbe08b809f03fe07cc31686270c4218140fe936f145227c45208a39146e0edc0d787eb0bc6211442385291022201c51a88d911ca15642da93e58f1e1d2c51f536f813e07fc0f9862b0c4e1884326864b0c92191c9aa80d727be040c9b753e38fd64f865398a67264e2a0a9b7c19d000201740359387204e10a415d84c5085e1a6c134936f08f14f7e0ff818d27ba0f0c21453dd812a4e1a9e8c1ff022e027c01593d1082e07cc324815ea7b715e49d553d98f064f5e404891ea7ab06c49e9c645108e24c447253d183fe057608b815c8a5317742944e7f9cfe06ba9cdc413054a20ee448822d926221d20f5c117006200b401780dd01be07f404f800b001a059c0e4822d03d6105c20e842326aa4e6c4f78a0506e20dac1bc8a0b141a287c3f7932702e220ec3fe8825024607042edc5db0bee17f450d8a170a53181c29453cf88560262993c3d7264d4f3613d822705e14e6e211811700564e6a9d5c7ef064a0c7c43f41eb845a07240b3802d00564dfc0f589ef04024eac20a81c1279717f43008432a79312dc27d53c78d62199a2a1c2010c02024c0e145298aee14a43228543278b23949e1c931119923ae40688eb0c894efe1f693bf141d4f062d89340a77f0f541f983fb141a288c9dec7eb264d4eae0e4802d0056003400480df01ba00bc0b3822d26fe07ac4f78201140a4eac1e581c10bfa180430193b91426288450383bd27614eee222802890ef1fd43fb87f91442287c50e85e7077a15f43608549055a233c4908876a7734e149dac09308654eae015800d001207f406f80dd005e00b401881c9045a) (q (ReplayFast.packedGroup 6 0xbc06e81fd01ae027c0058009001a00ac9b98a0513e202840ea81d70146289c51981b1035e38248138e05042a084c41e83c903320e6e1f68428835f0034004800b0056045c9b98a0513e228cc0d8851700ba025c0d78a290736106420d83ed07e60664515861d0be6047c3318589146d0e6e56483c9001600349d2933d05ee087638e8e82835f27c40058009001a0edc0d78845102224ec10e83ed07e628b49b68a2a843b2b2402e8097146616f40cc81950c3a17cc243810509fe173c388871f0f1628ec52087f10fad06c6738910d1cea39cc10a8213107a0f2451c84290bc60fec1f681b1148228b4422879d102224ec3eb4179824207ac018802d01ba07f406b809f001600240068a3f02f2087450889f9014207540eb80a314a22a4c1cd8e091c0e409c7028e79271217042148a43055e0f0c178822527c10e6e081839a8b834e249c28a42873701745648007032a0c4e1f693cc843b05e4090809f043a106420d8313107a0e6c0cc43138012002c0908179043a4e1c51f8117006200b4015819b07f60fb41f981990892040c0ca800100d640bc3bb859b005600b401881170242066c0058009083610642e0826905d608a481b831309a6118c24293072059170623884670cc640b430d85c1099e48d4818538780ba0e6c99bc10303294c8630e8662843b08740bc80d70016002400692df159238247028429043a0034004800b01ae05e496f8ac9266d0c4e33184790c3611520cdc31307fd06660cd8005033120f628b861d089220f49aa52df841a0f249d24e8b8c36198a741c7170ccd1d163fc85210e892e0e326864f08512d7e349866688db187428b841b083217cc243866309fe13ec23682eb04d127f64fe8a6b150e4db453b488193de2834507936d141518d63fc8744843b087408181788b7b128414a800b001a0df41e193a5267a3a0c96c85bd085212dc74545bd896e3a1a189c0a5014608d210eca3f02f204840f5802d01ba07f40058009001a00ac10e831305920fb40cc81950b360174034806b270e40ac817829504ea21c440188b927421212189c41b0832027c189805d00d6381c96f839b0c6a0662189c41b0832027c0cb819507e20c4c28b93ef0c3a13ec2de883da7e2163c3314313a5be1fac990421d947e05e409081eb022e00b406e81fd01ae027c0058009001a00ac10e82c906260174034806b1c12381c9c38e0520560bc48178295085208941e18275033221c42cd8803117212140518a0d141e4c9c5054313832a4f741e18b5f2749087604f831300ba01ac70493871c0a10a41e18199043a18d630e9355089317c42f98432843b38247028429075607f431a821d10790c4e06b8197032a4f741e1938d013e035c04b83130647146c9f7861d090e13ea189c1fd0c6a20f41db821d835e21244048881064505e651f812103d600c401680dd03fa035c0058009001a0c4c002821d142202845288449000a05e45c18bbb87f60fb41f993e2843b0c4c00281eb01ae002c004800d043a11268868449204921ce359872287ff28540508a54843b2eec20d8419062600140018a3f024207ac018802d005e037406b809f00160024006802b02f20a5488690251ce64cf415e80972222128428d84b7098244549e892df098e4d5443984810c9218a423c88b307fe09543fe8335221e2174169821ca7a300b406e81fd00160034164827510e2200c45c84812743028c9df8a0a9dfb22442094bbb862600140f580d7001600240068bbb27423bf404a9024a7433b242248e1097770c4c00281eb01ae002c004800d02f22e0e738910d1cea2e0c8124313947e04840f58031005a03740fe800b001200345dd83d5062628440508a511cf30fec1f683f327ea4f8a189c1eb00160c4c006832f22192d7e5af8007044e09a2189c02b1776106c20c8a3f03d6045c06b809f00160024006910d204a4cf410b9111052a0af41898517274210cc97b84c101164d543248e78a743145c0f5800b22360024812800d221a045c018809f0056163c73c806127420b2413a886b0ffa227c48093e508ce4f4413482eb09fd4f96263843b22254f46263846709e2446488e93af8e5e1bf29d0c02b013e002c0f5858f022e145c006910d1cf20004004902500c24e8401685530b1e145c20d8419013e4d54311887308f21a4c34d876e90e7145c88d841b08ce13c488c8745223a0b5c3978a5c87ff131c005802b07fe4dbc1be846704ee444c439930108754e8628b862907f60fdc27d846726dd0c4e004800b01ba00b451f8bbb03d600ac73992df07da0fcc189538b823e29da96fc3d503fa18d441e83b7035e211c403889108260d5c1b092df27ce1a6c1a88268a7130eec0d7884510962044405893b10f20a9413682f70dde1c7c9a88aa0977707ac0058009001a2eec738910d1cea4e229bfc2d3043d4d5628b93f30cc5293650680a1149948d62af8aac9dfb08347639368977739c48868e75204a085c5c1c2b908512a461f98772947f00ac9bf4449841a02520cec19d014a028c5c1419d97760284650417d84c609ac337823c82f3025410b904a824307ac08b8031005a00bc06e80df03fa027c0058009001a00ac0ff93d102420d5420b935503e6181431086270c5618b40be817b02ee05e40ce8a41147228b43f583dd0f3a11241b48a29075a22f63eb85b5a75e) (ReplayFast.packedGroup 6 0x12b22edc3cb040210a41fd83ed07e60e6c53488250a2e0e342ed890b157a2afc5448ab9157615f4547490b823e29e42948a7c8bb70f2c10085fd0382071402e85778206067a1cdc74f07361d345258ab5156e2a1c55587ed14c50d5e0eb80a1022e07f404f819b102a296408f8a4d0bb6295c2bb83570fd21fd453083d58bce19149e2854886af145c1c68a5b0a521fb43f78a610e9a297a115c3cb040207f404f822b149e0d5c32d85890b2a242a1abca4f07aa28545258357183a0f2c100890b88520fec3b943d5949e28341ea87e90fe61fd43fb87f91446288450f8a1d0c2a0f8c1ae86f126a224ec408888f1216104c39c83bd0cfa4f4c50343d5949e0f2c100842907aa0fec1f68a23141e18545298a65143e29c450b857d14262a3c50d85f71d152a3e3f585dd0f3a11b6322846d0fad29c61e582010bfa07040e2805d02064c72532c7eb0e9e1d3450b8a2114c70ecc3c885e71805294e1e5820108520fec527839b0ee5284e30a87eb0a3614845098a1d0bca1bc4322935108db4eb4471439b8d3609a41148778845707f404f819b07361924328865b0b1216542c78a19143e285c3f78529143621dc529846d035f08ac0c28495035d11b643b846d0ee5294e1e593b690ef0f2c302c20103020702236c5170c0a061423646058a2e0f2c10081c3035e0184236d3ef0fc614021cdc517102a28641cd846d143e1fbc2ed8a170a52286c1c6841b10ee4ee450345db879608042fe81c1038a0174186822ba7de001c115802888db145c3fb874f071a1d3450b8a1b14421fb4294439b902a0d5c60e881514320d5c2ed438d8402298a1abc51704021fdc547874f0c520c8e21986010cc508d6015800d0016037c06e802d006204840bc815d03fa027c11a81d503ae028c30283230aea196c2c485950b1e294c4128a4f04020e3453d8abd06ae1fbc99393ab15120eac1cd438d8402047c53f8a790fde0d841c6852908520d1c53e85e508da29d2412caad149e4e2a191ca650646145c4128a4b149e08045388a7b157a1fbc9938a89078a0fb460e842894e3047c53f838d14e230763f9877294e3080421483fb07da2a04538882714fa298e2fb9320871b0d843f783ab07190c8e1008a4f14ee0d5c60e832315661fbc9938a87078a10a43fa8a63156930761fd83ed156e4ef45434a6594d6292c529ca6d023e2994527c3f31845292e28b8623088211e4280866b1d05209628b87f70d360c8c3bb847907f60fcc41246058142080408b81fd013e066c52586050aea1924328865b0b1216542c78a5914be295c3f783610a520d1c52d85e514a627c624393548c0b145c05081d703aa07f404f860514be1fbc1b0881514b2047c5268a4f13e21fd45308a6387720e324f8c20113e2198a527c5f70bfa296c2948a5693e318743148a5b14c6209c4f88a4e93f31cbc3c1482786c21fbc4fc48158a2e188c220877708f213ec280866b0fe61fe49f546058142075c0ea820103fa027c3fb877714b2047c41e8a4d14b61d8453187eb0a52295c3a58c1d14c108d6015800d0016037c06e802d006204840bc815d03fa027c505823505924efc6118a0d0c0a0c8c50f460582f20804090802d01ba07f4005800d0fde0d849938605141e02ac1e2881508521ffc3fa88271442048c1dc93da9847089417882f904d22bbe33488608c0b0d843f78201264e283c1e284290fe61fd43fc8a23144228741f183b90de216d43ed432384021fdc34d842904d60f3c10b42359416080408b81fd013e066c11a86050aea19442c485950b1e4ecc50c8a1f142e28843f783610a520f4c1a38a1b038217940c081850646284a302ca0b274e145c100877714322bbc6118a1f0fde1812611c761107a288c50d87eb0c160f9c2948a170e96288460ec3b90bc21e3c601c7d70f8a24ec49e892c95df1ddc50c8aef0bb7287c3f785db0a2e08042de4aef8a2e1a6c23c844526dd28fe2a18a128c0b18142ed86628c0b0d843f786050c3a18a450d8a2307ce27c450789f9875a1e7445e49f184020f141f584288eef145c10086232796198a2dec663067318a43b9415d840205720d7c53b0ba105e609081eb006200b401780dd03fa002c004817906aa06bc2de8a2f16ca2bbc1b9837b03aa300c19c8c228b7b0d541b8837706f2299c50889f90b7a2a720d7c179082e0d5409081eb022e00b401780dd03fa027c0058009005606bc3bb8a0513e202840ea80a3144e28cc4fe8e7f07620edc1dd8a2d145228941b4837504f60bc417b86750e3e08ec0008003263927f628b84250fd61fbc3f88a41147a220651d871f0d2a1d0a3bbc4230b83045c9c741af82f21094211841706aa04840f5802d01ba07f404f800b001200341b8836b06ee0de40d785c10eee409c128821711020bc23bbc37706d60dc4212842303fa035c04f805d1592025c3bb888184f6066444080a3107a27f23bbc41d082e0bc4128925a8b8307f452685c101420f7c4f78a0b0672287a2e0ca0913e6292c52f85bd83aa0ce61db87ef1cfd06c605280a3141106be1bb836b06e2105c1aa81fd01ae027c886902504a24cf4887911105e20b4c52689f314960ce41db936a82f304840f58117006200b401780df03fa002c004802b02f206bc5178b6515de4dc40eb85750b26166460e8c230bd21fbc9ea41af82f204840f58117005a)))) (q (q (ReplayFast.packedGroup 6 0x34143f4864d084e106c2f783bf0c8a06d420981d902ce07bc5d1488191022812503c08b000d28163fb87f50ea527f61b28367181a013c54049f9860e0c24606804d137d220641287f30ff234043fa8d05085633c435f8df708ee3e0a412c7490fe61fdc68187f90fea1b94440882493e316c47b3493b8612144c39d48258ff21fd43a486e50dce1fcc32a84270842209458d80930389209641286bd0fe61fdc68187f91a021fd468287e90cb6109c21285ef077e1f24485892f081a0d941b38807181a2a0448681650e76013c2878cee92170efc2f787850f92247445ac931125d22062be8581110233d2436c65f084e21b2440c42b19dd21b604880fa90730c743aa48279e16004c74848258e921fcc3fb8d030ff234043fa867f19de16f437248158e6e027c37782f68eef203c41c47498fee1994394c7f30ee11c9e0b685e58f2e3bb22edccf30c2e2e8a2e0c103075116f621587528aeb3d1c718829b1e1914a639486650e4d10b632d8427084a058400b816487ab19542138421038908ae1d2822a876b091c62343ab9e8e3e3416a8f2a87373d8c2668f94871b21b445a82750d8a120a1b7c063033d0d5e3fc87f50d4e1b921aac6710e410ce61d2819486472194980843c846b106c013802105e108c60318006835f1d1c7bf419b8ff21fd435686e4831b0fbc0c681f0830f08340be4179841a098a0aec15d07660ebc57e415d95ee0ef459641218fde15e4303864481bf104c3c193d71125035e32687f327d900be20d864d03e100a6018802d005e037406f81fd013e002c006802b024205e4100815d06aa10940cd8029140a28bc05081d503ae028c5138a3313fa035c51a83230aea192432885890b2a28dc51e852906ad035e28b84250402045c2fe858f0cc60e3431486231472290451b811f14560dbc1b48a3d1452209c5168231068e0e6a014c19b06aa045c0fe80d7013e0dc41b58379030e08d405181af14e62a4c5338a9d023e1fbc54b93e100520d1c1cd8a950afa4eac1dc8a9f0c060ce21cdc5fd06710d1e0c1817f000d0ce620e8313840207020d7c37906d60dc41aa81af068e0c4c1cd882514da2af42be93ab076a291c19c83ad04f62a2219cc37906d6105c19c82f687371624525431386f20dac1b8841d082e0d545358a7715662aac3f7857d264e4eac54383b5062629121a3c555023e209453b8a7f0afa0d1c28b87ef0bca242c53a861d090e13fc19cc71f0ee506be1bc836b084a08042fe858f035e145c52585bc835f0de41b58371083a29ac53b8ab30fde4c9c0d78a86846b027c1bc836b06e2107420b835503fa28445058a0d143e1fbc9938e8f046a285c2be93ab076a281c189c27b05e209449da82be846b027c20e80d7035f17f410081c1038a060c0bf800706264f3a0c3c36b0336027c0d88a4d07fe061c050811f14a229642c48814830f066c0d883ff06d629341bc8371084a10741aa81fd1422282c50f87ef264e3a3c0d78a170afa4eac1da8a07046a162450c8529068e286c2f28187147d08d628b8777071a28642948a1a835f06c41ff851706d60de421282010bfa163c33187770671066e100811706ee0db40cd81af180a047c60f858d02bd06be10085c083370ddc1008117272d05760bc8121022e00c4016802f01ba037c0fe809f00160024006802b033605745028a2f014207540eb80a3144e28cc0d782350fd21fd43fb8749147a0e6c1ea8a3487371fe451d8e091cf610ac1098a31057a1afc74a42358796080411a83ab064616241cd423184624eea1d5c3cb0a2e08042fe858f0cc6188c1cdca37023e28ac1f98428835f045c51481af0fd21fd43fb8749274628f20d7ca29145e080411a81af146a0c8c2ba86490ca216242ca8a37147a14a41b0835794720d1c2f289f114610c8e51a8517071a0c8c51c8529146d06be517858f035d08d63f7823514790c8e28b82010c460c8a11ac5170fd61fc44408a40835f28bc28b8201022e17f43318623146e047c51583f3035e10a20f5c05d013106be51783ab079e0f4c5128749276210ac518419b82f2080409081eb006200b406e80df03fa035c04f800b00120034015815d0336284405081d503ae028c5288a93035e0f2c1ab8429046a0fcc539811f07362a5a014c44b044e00a21cdc58708610d5e3fc8a9b0fea2a7c20d8e091cea4b7c02e8a4301321b042618e94846b0f2c100842907f60fb41f98aa1150629cc08f8a970c4608d454e8357152a15f45478a99071a14542164357840217f43318515085d08d63a784308457040c18d41af8402299c5dd81af08521fa43fa87f7153e4e8c54e41af97760f141e783d3153e1fb49f0822506320bc417c80050e2e0a420cdc02b001a002400580df01ba00b4018812102f2057410081eb022e08d41e5822b06ae1924328865b0b1216542c7819b08520fec548419b8142045c0fe809f0336296452f8a57023e1fbc526852914b621dc0d743578146075c0ea81fd01ae027c1ab839b0fd21fd43fb85db1276292c5598ab515560f562be83d49277293c3fb8c1c904b29e408f8ab88bb7106c7048e7525be01749e7439b8796080408b842907f60fb41f9839b14d2176c5258ab7150e29dc559835d14e22aac2be8a8f155e17dc30d86630a3614845518ab10bca191447188e511ce20444038809127622fc48f935113f2) (q (ReplayFast.packedGroup 6 0x109c20d8023003e291675c81ef1cc207245e34a43807237d2520c7f70fe635c43fc8d6d147e30ac34092db011a287c4408421058e195432684270836040c07f89f91d2207047708eb903de2aa404b814d178e290c6fa4a3fa5b6023450f888108420b1c3f987f71ae21fe46b6864d084e109420d826b04ca00640038a3f1a6e19fc5208ee101fe27e475c81ef00a62f1c521c0f103923982520d2db143e10941358265003202344408a0c947f023421092db058e1fcc038802b0fee35c43fc8d6d0fd2013402789d9155207f4184851301de16141b38a2d945a207250fd2db011a1fcc3fb8d710fea35cc3fc8d6d084a31d43608f830cfe1a0469b8c2b04d600ac02689d910ee2cf41ea87f90fe635b44ec8513011a1fd46b98c750d82370c1de83030fd201c404c80ef00be018402e881b143e201c49787c2947b19ac34f4a39803a03e251ac65f084e027404d805b01f128c62098893145b202448f87809457197c32d8425008e2d82514c02704d118f63fc87f70cde095434f408d8ff21fd421086ed011a066c1abd2db057d0c1e3fb87f50ea9023603887f50ff21bb4183802b056e1af43f98d6d0fd2197c32a864d084e108420d86e506ae1aa4355863d167a02344ec81c103fa0c24289810301de4acc41082f709fe20346588d61122a1bd439b4a27908e24c441843078fea1fe437682bd0fe61094513826b060e30aa513c7f50ff21bb415b80710d7a1fcc6b687e90cbe193420d867d0dca0d5c35486ab0c7a2cf404689d903fa0c24289873b122a203441080eb013e0bdc27f8a23996202946b0463d8fe61fd46b987e90caa1934210841b03f217bc1df87c9126e203442681b502ce0ea42ea8d1302da35a2183c7f50ff21bb435e87f70fe635c46b98d6d0fd20d9418386811446023459e85ef077e242c3e4863d126a1cec488c80b1221288e3fb87f31ae21fe46b68681060e0d9435e87e90cb6109c21289d90a261cec4878809123e1e142c281651551288600f80f8943f1e2c3f987f51ae61954326842108360ea42ea8a1d9a261e5c6b449fd86ce242a4dfc19b057d22ae32f84270842001c440820d00aa020c07b80650589220621082c700be0b0243bc1a1052a1b0403c809d1c6120963c284611246244c45545db884a4ac413440b78fe61fe468087f71a0602dc677867f0b02143c3fa8d050fd2196c32a8427084a10843aa85db18ba0c0c36083bd0e7624344878807101224bc48f87c90f0a17bc2f08367163633f454081c110ee05940b0818525e5176e2ed87f70fea1fe405b869d0eaa19bc35288250fe610942108179041a00ac16082c700be22044fc8a80910301c43f987f91a021fdc68180b719de19fc2c0850f0fd20d9c3c2891f101222040fd881d163602344df830901dd220603887f30ff234043fb8d03016e33bc33f85810fea34143f4890b11021afc4df809119e127e632d8427084a058421680ff000d176e3f987f91a021fd468288250fee340c05b8cef0cfe3e0c35f8cf10d8231742c0865b084e10942ed80710122024c04589bf163622041b38a8102ca058440ac0ff25e5176e3f987f91a021fdc68180b719de19fc74887f51a0a20947c186bf19e21b0462e865f0cb61954213842508420b1c1628e2f098a07140368b1b03463b842ed8a8102ca058407e92f28bb7081c3f987f91a021fdc68180b719de19fc2c087e906ce042c3c28cdb124608344058c0d10ce0c1c01f824e83b31bd47c640b78cbe0764015865b016e11e433e87f30ff234045098cf10a161fd468286bf0bd61fa44fe8071095a22fc46088071016243449a873b08121f2205bc8250fe61fe468087f51a0a284c67886bf1b86142c2f581d900561fdc68187e9084a106c2338a1d1f061a04606826b04d219ec11e89fd00e2287c25689f9117e201c40d88e5121a191405b89bf01320c2407582b1102902de3f9865f084e03e405d80b70bb527f63f98a1319e20764015865f084e03ec4fe89be943f28743f987f91a021fd46828a1319e21afc0ec802b104a197c213800500ba016c0178ee501f239945d189bf0392028c75e8cf30882052250ec7f30ff234043fa8d05142633c435f81d9005620943268427084a108420d8021004a111c0f9937b1d7a33dc5d1811b1501285e07e8006942710ac50249f983b200ac3f987f71a06196c21384250b0a059454048818fea1fcc68283bf0bde1fe46808513061207f43fb8d030fd2109c3c2891d123e201c4048847103a239c0da80eb0c8a059c0e8809f005e2e8a0ecc8250fe61fdc68187f91a021fd46828425110219f43408c0d03b237dc13586c10d7e3174678820d0eb710ac3ad41d98fe61fe468087f71a0622043408c0d0fea34144fc804f009a2a044df81fb0a26076467885eb0d7e27f403880ef1036201c45f84ac93fb1fcc3fc8d010fea341435f88251c6201ec50e41d98fe61fe468087f71a0622043408c0d009a26fc0278a81008e27f44fc81d90856284c50b8c5d00f228761ea8b1a942f1fcc3fc8d010fee340c3408c0d104a1fd421082c7041a1d6a509c7f50fe634143fb88250ff234042108e310d821d6c62e820d058d07663f987f91a02144c3fb8d030b0a07ec32a8427084201c4077881b103a207c40388091016211c419889511d2055c0ec8b1b01120704506c103000d076608b87f50fe6) (ReplayFast.packedGroup 6 0xc04643817919ca042c3c28b5512360704408816714b12a563f987f902622b140fd807115292a6e3f987f902622b140fd807105fa2a5654a80ea953329fc04f833b145619f43f987f902622b144f3817b0fee36bc1b3858503f601c43f480c5018e2f8c66983e505fa2a5407580e70c6605340f188511022246c3c24a958fe61fdc3fc8daf06ce16143f48a81a7b2207253fc7f30ff204c456289e7067621fc32f8a2b0d2600043268425083629fc40f84fb01ae12dc11382f101320ac4131481f86761fcc3fc89e70fee36bc0988ac50b0a07ec03887f51b621fa46c48a2d19a614a405282fd1cd2395407584d5099a207c72c880b096e23a402285eb0c8928b63fc87f30836089c17882f90d661c8243fc00300021fe43f987f70c9a109c212841b004a008401381f304d22f8c3368a810d3a36749f7811b1b12028c720433b8fe61fe44f38003000204c456281fb00e2311c01c83050676276443f8809103a03bc0738509013e36249f78a7e90ff00e43f987f70ff236bc1b3858503f61fa432f865b1066247c0ab811710fe2a4c23c487f800600043fc87f30c9a109c20d93ef004236246e781f301462f8a19dc7f30ff2279c623830502622b1401c87f71b5e0d9c2c281fb00e21fa400a801b067628b4077433b8fe61fe432f833a82f71fcc3fc89e702f621fc2868511008a284c6aa417b8fe61fdc3fc8daf02622b141b3858503f61fa4212841b05fa0c141808cd3188e321c113817b02b2374c41b8015101a0bc449282b104ca2a4e33e878290ff1fcc3fc89e70fee36bc0988ac506ce16140388425152200ac01c8c4715264b6c131417b805610943f987f90072311c5498263040e00ec6aa8a2b0cfa1fdc6d783670b0a1fa40bd817919ca21fc1924a938ff21fcc32684270836007c01182271c7a07cc66980a117c505ee3fa87f30ff236c432a8427084a10841df83b907662d546728d31038205e40bd801f044e2f8c71e80a119a52a460fd815901de2a26419892110392a1e32f865b084a09a423c89d895031fe43f9865f084e112c00d84471b1203e46aa89e70076028c6e74a7f8fe61fe432f842701f2279c19dc64d0a1214346c493c9008904c63f987f714fa0cec09881330ee50cee53e833b0fe61fdc096812b0ee50cee53e811700e21fe43f987f70fea109c003805f00b601740308a7f005e2d545f1833b016e04d46ce8613150205a49448d3095070b5c7974a818fea1fcc3fc8db1077e17bc0fc87e90842106c0da8845109a20444068851126e077c3e283db0f160ea4698433b8fea1fcc3fc8db1077e17bc0fc87e90caa19341f0833b036a21144268811101a214449b81df0f8a18343c585d51b4d0cee1f087f30fee1fe46d7835d0fea36c41df85ef0fd21954326816b1b4e17543c588c70f8a0cec4968883927a220a53fc655084e108402e81c094fb196c213842502c129e635e87c894ef157c6ce4a75924a29ce476883694e33c6c79b82d51ebd29ae16a8de694d33d5c7b584cd1f0d299e6548cbf086e331a526c7f90fee1fcc6d78d571b16367c66b84370dea3d7a0dbc3bf036d292e3fc87f3149619fc5264a4b8ff21fcc5258d5494cb10949e94a438d02290a531c7f90fea1b9a530c7f90fee1fd434e86650dcd297e32288331242239a52dc80b103d296642881e094af24f44284a218fee1fcc5104a53869a0c5a528c05d005d28862b8876e811b1fe43fa87f3011a28846d84a4f81f6279a526c685188d292e3408c26947b15cc3b74a238c8a1e149eb88e694431b0c6464a1f99b21bd46c649bf8ff21fd421089bf0dd902363fc87f3011927663fc87f70d4a1fcc6d78ac5188e3554342803f1be9061e2b98772811b1afc3628c86808b01141ea8071143e19f496d87f70fe635c43fc8d6d0fd2197c3268425011a10b455481fb0b0a1e1448f8809103a243c5268a2113b20c2428980ef01d61ce4015809f0dde098c01382270a02288a046ca1f0ff21fdc51e92db011a1fcc3fc8d6d0fea35cc52586c118ea22040038a1f08420b041ea87f70cbe1954213842502061d540e0830d012e10bc23b80f904c60b840c34045a5b602343f987f91ada1fd46b98a4b0d8231d444087f71ae20d941b0835d1856337c05b8045061a001a510c65f084e10940208a2104c521fe3c2887f12622472022c7f70fe635c432d842506ce0d7455480b7008a04c49b84a4d943e1fe43fb8a3c9497023496d8a479e1a004c74a4a4588ee10ba520c7f90fee19bc12d869e87ab4b6c04687f90fe635b43fa8d7308420b1c63a8a4113b221dc1ea8b3c94834b6c04687f90fe635b43fa8d7308420b1c63a86c10aea197c21380fb01ee019400a80070fe60f5459e808d0ff235b43fa8d7308424b6c1638c750d8238c474a81a302063b9251fc80f1045287e3fb87f31ae21fe46b68a3f18561a047488a4125b63c2c0468a1f1102001c4fc8aa9148e3ae4522814d002a37d2523c017004637d41228f26948b1fcc3fa8d730842023496d8a1f05821fdc6b887f91ada28fc6158681148222040038a451dc20e8468983b313f22aa42c2836504da1fa43268427083607cc5e383db0f0a0e2c469891a948b4b6c3fb87f31ae21fe46b68a3f18561a04785864d084e106c0b38a471e4e09146fa8017002a2912523c7f70fe635c43fc8d6d147e30ac3408ee10c9a))) (q (ReplayFast.packedGroup 6 0x36e3fc87f30cb61094202830501b6311c0f1804f17c604bc9b845e58fe61fe43fb8daf08b216046aa85791b3a18c4418838b158a0d8444888530fea36c41df81f901621fa4706812f026a2f8c05b83e10826078c18280dd188e013c6e544598fe61fe43fb8daf06c224741dac7e90f010e36024804b14950e2e1b081f90b0a042c0aa40b185b602c2183c16b0bc90b6e3fb87f3250d0b3e489886684931fdc394422f81fa05de02e80068273248441941318c9a109c20d80ff020607ba074c8930825037e213805b14a1030e32a8427084205dc0e040b181621fe43f987f70186037c00380e917c604dc09c877281d31fcc3fc8131158a1fdc6d783670b0a1fa418f87f50fe61fe46d88421018602c406f800701fa195421381c116aa0efc2f78131158a04040fd80710fd21934423892f036a1f140b5878b0ba6369a06fc7f90fea1fcc213841b00be016c02e822f05e200bc6698be30142279c0428083008a1bb40468f4701d23caa061c13101861fcc3fc8ac501be08bc0588007060e1fe43f9864d084e106c1868103016e07bc08c8be2845f1fd43f987f91b62195432684210836017c02d805d00c2393446383a90baa39b469887971b4d037e06180b10fe61fe40988ac50c9a109c20d809f03e62f8c08c81c9016e037c003805f00ba3b440748ecc81bf1fe43f98655084e1084186810319ca070473a810b16a9030e058841b01be092416780c322920be2073c46f0d39030e05880df04921fcc3fb87f91b5e04c456283670b0a07ec0388425013e030c01580f102ae279c0288053106611bc4048265103a0ac40738301190d030e05880df0492030c15882db045e0cee3368666845f375c75387f90fe6109475c8269045d0b6e3fc87f7084a199410992ef04d10b3e05880df049209b475387f30fee1fe46d78131158a0d9c0fd80710fea36c43f48cd305563b0416e82db059e39041c580c3040e0ac464383bd27350b2e41d841285571fe43f9867310e5092675387f90fe63aac0748e410492334c94882a589ea14a2124cea71d5603a472087f30ff2109420d82f309ea19cc228846708d23ae41348dd7045f092c62340e98ff21fcc20d809f05a60bc466940df9d4e1fe43f9841b01be390407482f106763aaa074c7f30fee1fe46d78131158a0d9c2c281fb0fd203a40158157106e20344928a930fe61fdc3fc8daf02622b141b3858503f603a40158157106620244738831100e21d4423864d0836109c06f81f317c639047578ea7084a3ae41178265076a3a8a117c26d0fe61fdc3fc8daf02622b142c281fb00e21fd46d887e9040e0ac464383bd054a0aac1808249011a279c6238045009a023c6aa8b5508b217bc0da81d10c8903a602f87f30ff2193420d842701be07cc5f18e411d5e3a9c098865f01f22a1c11789e705920be4051866925f9037e7538eaf0262037c16480e901860b2c15882e704263b0411f821f10be1ffc48186fa81d3027c05887f30fee1fe46d78131158a0d9c2c281fb00e200ac078815713ce01440298833047e115c404821f103a218c07488030a12229421d42cb88360bcc75582c91d4e3abc3fc87f30fea36c43fb8a870cd21a7c97e823f098e087c390885d10be1a9c60a86af0ffa1ffc75e8eb31d8a21ac1c6879704f1037e02d8ea70fe61fdc3fc8daf02622b141b3858503f61fd46d887e919a60e2c543822f0cfa3aac94882d1059619a439186a70d5e3af476287bf01bd0e2e04f87f30fee1fe46d78131158a0d9c2c281fb00e200ac078815713ce20cc17e8809103a039a117c0b101860ac40038217061e0a2a061cdd71d4e1fe43f9842504c63a8c1228c4681631fcc3fc8131158a0004061822f0042007400f80b3016a334c6c4852901623abc7538ec12522133475986b9051e024424d40b18fe61fe40618131158a08bc0588be3016a362430b80b319a60f940108015003e2a1c33e809f0fee36bc1b3858503f601c43fa8db10fd219542138421023202dc3c1891b123a20444038851108e07840b381c116aa17bc0b481b71a62042c1858ce4845f1fcc3fb87f91b5e0d9c2c287e90cbe1934213841b01f2005c00c8043008207cc52586a517c63ae47308f2703aa0724770878312362044442822f05e23d0c19dc2d319a508be3fa87f30ff236c413683a11a620ecc1c540c38fe61fe43fb841b13ce0cec061802b002a00640238d550a2208bc33e881f19a62a5417c481f8fe61fe43fb8daf02622b141b3858503f601c43f482fd150203ba117c7f30ff2279c19d80c3008e3554288864d002a106c213801703e62f8c00c802b084a099411782f119a6028440f8e4d262e19c4734481f8ff21fcc0618019083600544f3802b0676011c6aa8511084a099411782f10036197c40f422f840e1fcc3fc8131158a07ec03887f51b6209b41588c87077a0c0415280ef044f21d4498881a81af1fe43f9865f01ae14a2061c33b0fe61fe44f38131158a197c212887f0186355401d851114b229fc54c8269044e08bc40fc0d7103d2a663fc87f7152b19a434e4a7f9b9e37ac3fc87f30cbe19342808dfb09ae362252cc00300021fe43fb801f0bb605ee335869c81870cec0bd87f30ff2279c3fb8daf02622b141b3858503f61fa432a8427084a1084515867d14fe027c00f8a991b12142454d8cd301862f8c30b8a95080a) (q (ReplayFast.packedGroup 6 0x10840408c870bca1d2696d82c68bcb1fcc3fc87f51b6217bc1df8833158a1fdc6d7858506ce1fa418fc6bd063e1f221dac847100e24743f987f910662b143fb8daf0b0a0d9c1da45799db2129c708438d81b6045c3fc87f30cb6193421384250836059c0f78be302d6206c6d3418f8242036c08b87f50fe61fe46d883bf0bde1fdc6d787e90cb619543268427084a106c2be818f02ce07bc5f1816b1b4e17542e8878b0a4e1f144998809119e1514086880c831f1fcc3fb87f91b5e1fd46d880db022e0efc2f7865b084e1094406857d03f20d9c0868159144e06ca090c38d02421fe43f9818f1b4e172403580db0af2045c3fc87f30cb6193421384250836001c00a801b03e615cc5f18d9d023620322bcc5cd182d0e3609087f90fe6063c6d385cd182e1fe43f9812102ce15e41c68d908af31fcc3fb87f91b5e106c210842501b6045c9bd8ac50b0a1fd46d883bf0bde07e408681b30af221221c6c7f30ff2106c210842501b6045c9bd8ac50cbe109c05880fb13ce04840c78da70b9201ac32d864d000e0e342f28039188e28ac43f86930ae6200c6ce811b17c517963f987f90cbe109c05880fb13ce372c03d842b07a90e363f987f908361084212811726f62b1432f8427016203ec4f3865b0c9a35544ec803b10fe37cc2b98a771bd5063e090806b01b6045c3f987f90cb61934213841b031e182430686071b122f8c6ce81f3018a13ac2b98105000d0c860858320831f1fd43f987f91b62063c69887970719063e2cd812102ce036c08b87f90fe6196c2138425020605840c78ac50216339418587490bc9200e32681170836109c0f987f70fe6196c0108a3c8bcb193406d81170836109c090806b0342065c0f9849f018a001a1efc35d07be104a0c7c0db022e02c43fc87f30cb6109c21281611c12063c562438d8242059c23d87f50fe61fe46d883bf0bde1fa42db88d9102224b43e2412181b6045c05887f90fea1fcc3268427083607bc5f181211b4e05ac3068e1110662b1408c80b7031e042c672838d1dda1ad43d7438d8fea1fcc3fc8db10f2e0c2c698418f8fe61fdc3fc8daf06ce16143fa8db1077e17bc0fc80b10fd2197c21381b3108e201c41888e502b2191401580e3149d048606d81170fe61fe432d8427084a20343f987f90242200c6c8810d1ce904863f987f90836193406d8117084e07bc5f1842102d234c41c68121103e36444198ac5021a17943c583a900da063a419c0db022e29f240fc7f30ff2036c08b84270cb6109440dc803101b0584562418f831e001a401c7f30ff2106c32680db022e109c0f78be30fea36c43fb8daf0fd219542c283670236367429985d30f161ffe1df85ef0ffd04863f987f90836193406d8117084e07bc5f18169024234c23ffc7c5063f0c7c49745e58fea1fcc3fc8db1077e17bc3fb8daf0fd215f43e289330af3202446785488243045c3fc87f30cb6109c2128311016e0584090445988420afc3fc87f5008a1bb40468574871b108420d86b90d6a0ea20c7c7f30ff2106c32680db022e109c0f78be301b60724058818f1c06068c71e418f822e1094210841b002a008400f937b150e04a633586668243046456240db8fea1fcc3fc8db1077e17bc3f480db100e24bc53c818f25b6036c40380b10ff21fcc32f8655084a108420d82c7098a321c1c684591c1a4e0c14e8e1d00da15e49798121025236442158d548af302c407f8e0c88b30e343f987f90162108496d82c7190e195432f818f098a109c03c829f0542279c77a8ea301f601b440a438d8fe61fe406d8807125e1fd46d883bf0bde1fa43e4418fa5b602c43fc87f3084201140c782c7190e02340edc0811c61063e96d80b1137d04be00a812e826701b4003412f80ca001a096c6bd0cbe1954210806900d60b14262808d008904863f987f9119a1fd46d885ef0fee36bc2be85490ff21fcc32d8427084a043409041298fe61fe432f8427016203ec4f3865b084a372c01d812182ca2b1206dc7f50fe61fe46d883bf03f202c43fb8daf0cbe109c418891d01b633940908ac50b0a0d9c0ab81550056043407d8d9113ce00e401d8c471aaa04a4103820d190e01e4180842b008a14349d841298fd21094549826a8243196c213842502c2247405887f30fee1fe46d787e90cbe109c0968d9d0af204844f380fb071a012462383650f0504863f987f70ff236bc0968d9d01b63394097812906ca048462341298fe61fe40968d9d123a1fcc3fb87f91b5e15e41da4121884e109432d8165005610b43f987f70ff236bc2bc88e510361fd46d885ef03f21fa40278d550a22191409080ed0c26369c04f8be3025200bc0c78006825f02c43fc87f3060a0c0417e8c47190e334c9c0827d13f104b63f987f911221fd46d883bf03f21fdc6d787e9025e04b409a813317c602dc1ae83e108261fcc3fc80db19ca214c0fc80b10fee36bc32f865b084e10940b284590bca279c02480f7071a1a9404f8e911c5e068c0ed45e581621fe43f9830506020bf46238c8719a64e0413e800688b31fe43f9804b009e279c1828c4681b7224442988310fea1fcc3fc8db1077e07e405887f71b5e1fa432f842706c20e2c56284590c6215e42c08d9d1aaa29f4097813517c602dc1f0841303c6027c07b89e701b617923fec65b084e109409681608e53196c213842502c9) (ReplayFast.packedGroup 6 0xfc01d814d189a27b475c8a6501f603e451a92ad096e03f47b585d11dc216b46d540b7a5921fcc3fa87b519ce2d640fc87f71b6602c43f484270cbe196c32a864d084a012c0b28479159602dc1b3858500e2284c6b98a350a1617b45328c4d0d02290c7488df51ef21e144f6814d123a247c0418eb91262248400388bf11ce03f425486451dc211ec2d285d11b55012e3fa87f30fee36cc025836506ce31340278aca809700ac3fa87f30fee36cc05887e900962b2c2c285590d02313402689ed0f0202c428983090fea1fcc3fb8db30b0a07e448f8925124223b440e883701de056403d810d1ae610ac6c945598fea1fcc3fb8db300962b2c2c2846900564b240fc80b10fd2196c3268e911ef21e14086891f124a364c49088ed0856239c41b8d7302ae142c2f681170ab21dfe2b98da0809700ac0fc87f50fe61fdc6d980b10fd2012c02789ed189a0c2428986810efe247c3a98921085620746b9807b01dd200e287867f0b0220923dac7f70fea20e23a4c05d141912467ab8f791d72157c6d0431f853a3c2a0dbc5ef036e12443e442838ff21fd418f8044816f0a0c05b8a0c8ddb11a421746db83f60d9c2c2815514ea1e1229bc5ef077e1f240d98491926e0f7e476884c876b11a402b4283816e1fdc3fa82830eaa0c3c003435d8ff21fd4332867b0cda19cc3738f2f1e4e1cbc79542818502199a1abc35716a22cbc0b78aea86af20cc5db816b1a590c1e774872f1dc10a0e1418357060e1954210842703861fcc32f818f0d5a1ae4262804506ba023477287b51f223dbc2d88b5086bb0a0c0c786ad08421d221abc7f50fe61adc3d843078caa193405b85d30fee1fd41ab875285070a0c32a80b70fee1fd43f9864d060e1ec435a87530ba20d5e29b8006860f305c00342838caa108421381c3016e1fcc14192db060e0d5c6968b2f02d60d745db435788424b6c32a8427038602dc3f9835716a220cc1aec131000d0d5e21082bf0fea1fcc212841b02da2d6457f87971e9a38e414d937c860f108415f87f50fe638447688eed1d920a6c6468c830f2e319a141c7f50fe61eca05bc421050601941ab80b6854f05bc77640db8fea1fcc06d41358fea1fcc32a864d0baa1aa43d8412d901e215a05bc28300ce019404f86550842109c09681c30ff21fdc3fa87f30c9a106c1da86650ea6124435e86ed0d5210ac2ea83a92592114422980af017e030439382a7026a02dc7138e1d1c2238ac13785ad1a5902de05887f70fea1fcc3f4865b084e109405b816500f227ac4f689cf12b619fc2c089fc826b1fd43f98c8d16f6320c1838c66816f07e405882ff0fee1fd43f987e90cb6109c212802b00a6058409a80b706ba144c03c80ed191a322c41083bf17720f7a1aec0b10fee1fd43f987e913d627b44e7835d0cfe160448542a78fe62bfc153826f165d124603280670cbe195421384c507aa03ec057846908a10ed603380650caa108421381c30fe6197c53184c5008a0f5404687b5015e02b458780b10fe6200c7c686f516850a0e32a8421084e04b40e187f90fea197c20d80f705060ed403683d5091e122c248880305ee201c37386da900f19542108427038602c43fa87f3100e2d643608afe900f109c017865f01ee02c43fa87f3100e1b044f68cd91b1a01e40528e02900f02c43f98c7b18b62dec64186f502d63ba236dc41b05ee197c21380f70fe63d1c7188e651f1a0b5c4db8b0f00f2316a1eac7f90fea0114376808d0db50ed632f842701ee195421081c30fe601bc1ea84c5008a02343da8e31076a25ba3dacee51c62068c74a43d58ff21fd435686e6854f02c43fb87f50fe61fa42128b5716b225bc57f8b2f15d605740fe851306121b041ed83d515e61ed44978935100e202c448890d10f2104c39d82a706ce19f433f8207140609ac0278b348f6b1fd43f98b590fd2195432687c90f8617843c585d516a10f56340836505574d2439d4283825a109c32f80f70caa10840e180b10fee1fd43f9864d084a2044036827d050609fc15584ff10364b6c40f92c904ca17443da884707aa219c41d8b570d022bca433c0b10fee1fcc4f586811325211e23480549077195432685d1084e00bc3f983d5107620cc7088e4501b2376a41dc0b10fee1fcc6998681183120ce0b6816917b9207e336846708a1206e40882832739204621083568e4f1fcc3938b0e901b3ccc7668f1710130e2413b48038ff21fcc33987208e4f1fd43f98cd9199a1c9c64f438d82da3bb2096c65f0caa109c210812d00c601a407b81c5071a011436d92db137d1b6e3f984211c620b142f2c3b512de02044d243b580f601f457f438d8caa01ac32f80630ff21fd42628a0508560ed41c686e687ab193432a85cf0cbe109c07b87f31c5e3dac6fa8e611ef23e2c06c85ab13c90ed632f864d0cca1a9c27f8450871b1b6c0c7c6770ccd0486234805281b71aa43da40b18fe61fe421380b10caa108406d81c516a9036e05887f30ff2197c21384250842106c06d8117031e03ec9bd89e7158a0484022807b1b960534704431f8dda0234718419b884208349c0819b058d048632f80b1024219542f284c4831f04843fa87f30ff236c41df85ef01621fdc6d787e90cbe19544198ac50b0a0d9c0c783d5063e13120c7c1f90fea1fcc3fc8db10bde0efc015818f1b220e341da81b50162))))) (q (q (q (ReplayFast.packedGroup 6 0xa0c79b48338de231b43608d5e904b197c326841b00c2016c79d8e5110423d2c27f82f709a6208c7a380df0e5e19ac7a140df81be1fe43fa8cb9179a361c05089dd010a020c6ae86c518f1208e33287f90fea130c37248218cca197c32688030ce613ea40fc7f90fea19943728f47008a106c7a5872f099a1bdc79b8cad103719ec179480f8cee1402405c19d1395201e213802f0842106c98b88c7170e2c1c1d481691929200e3fc87f3083614a4390867505e11ed60fc810d06c605623c2c6fd09021dfe96b89068eb74a5c13947398a3617cc33146db8fe21ce20e2c20103891a9613d82c48d27041c29f450f877e1f1a285c6470c961312283c5890c46145c33144a9803a032a222c061093110b62c6816087173e1c16a8f2686cb197c32a8421058a13141ea43238646088209ac2e10525036e09a80da85ff11a413542838ff21fdc33692ee849f017c00341c186ca093a0d6c677258d066e25b80b780c2025a059c5850a260c240fe867f007603bc2308823113622ba025c0a51cd10126476882080831fd43f987f71b6602c43f4804b0cfa01242168acb03f60d9c2c28785123e248440e890f016e01c4059804113da0c24289873901de1bbc01d80391ab23134349819b1b1a28b40e0419b8cbe1934222850080831fe43fb84270cbe03e402180410d4902ce05b80710fea1fcc3fb8db3009210b45658367009619f43f485850f0a247c490890f103a07ec058809f02f627b405980b519b2363417f85070dea1ce20bdc3090a2603aa05bc7f50fe61fdc6d98049085a2b2c1b3804b0cfa1fa42c28785123e248440e81fb0162109c32a8425084207145ac80b713da0c24289817b0336027c00f80eb01da01e403d803b007232346b98d59189a05e43ad419b81621fcc3fa8049016e27b418487e90fee36cc2168acb06ce012c33e85850f0a247c490890f0a261ce4377865f0c9a106c0cd81ad004a008c28082f9143d070637a8cd8835b06b406c8e3d029a39020d6ce09029a38320cdc7f30fea012405b89ed02f602c428984210caa109c0e28b590fee36cc2168acb06ce012c33e87e90b0a1e1449288ed106e247c49088e703f6193420d8dcf1b96374c0ab81ad022e19140f981d717cd05ee05883090fd21fd43f987f71b6601242168acb06ce012c33e85850f0a247c490890f0a261ce4377881d03f6109c32f864d083600ac00d8019002e005407681f30a020be45f38d8d014e336205bc4270cbe03ec00a80f68093012c05b8477009602dc520867d0fea1fcc3fb8db301621fe43f4865f0c9a106c6ac86a50d3a143c2c0866d0cd205ec0248acb00a60d9c07887850a020be448f8d8d19b2248437a82ff121e1ce2024c7f50fe602c432f864d083627e4024806100be037c02d89ed09f20bc45f38d8d19b2028437a8e6882f71084212804b016e1fe43fb86a504c21fd434e87550cd219b43f980b1084e197c32d86550c9a106c0e28b5902f62b2c0b089f9009203fc4f6819b11560afc036806500d209fc13e84f903e234d409a8cd91b1a20cc37a8ee883371fd43f9865f0caa32345308079050638c470a84c5053a01b470e417b816e1fdc3fa87f31ab200ac6d980b10fd20d9c40140b78fea1fcc3fb8db3084e109432d8165159616141b3804b0cfa1fa43c2892511da20dc0fd817b022e055c05b891f1242239c48e8931117e197c32a842125921b6c2158d730382071407d8b5913da0e2c01c807b19ce31340cd8282838302c428587f50fe61fa421386550c9a1084038822f03822d642f68645095211ec2e88dab0b46169c76e46db8fea1fcc3f4804b0cfa109c212865b02ca2b2c3fb8db302f6045c36d86550842364c219810d16b207040e2808914191df616d826282f702dc025846702f50d1e3f987f70edd05ee32d804b0c9a4b242b987f70fe619ac3b740b78fee012c3fc817a80971fd43f987f71b6602c4213865b0caa1094210804b0382071402e80b7068e0594565877d1ab219fc7488df5029a285c75c477d8fea1fcc3fb8db3084e109432d834702ca2b2c2c28367016e108432a804b038a01c40e0805d01621fa432f8479000e06046d586770f021d4c3b7891d085611044988d731b1a22fc28584918bbe4d6a1a3c0b708421954213804b038a070402e81670fea1fcc3fb8db301621fa432d864d084a00ac0038347020a030c0c080fd1a6a2f9c6d5816107b607dc3068acb06ce16143c0891b127a214440181df1ab2046c234877e816f1fd43f987f71b6602c43f4842d15960d9c05b802b0f6a02dc00b801b0fea1fcc3fb8db30162196c3268047259231342b986810921156675c855f1ef102de3f987f5085a2b2c3fb8db30162109c32f865b0ab235645158479189a008452180f913d9012e3fa87f30fee36cc05884270cbe02dc2168acb009615643be8d5901f628ac4f68a431899012e3fa87f30fee36cc05b842d15960d9c5ac80b10fd200ac02587b5900635623bec7f30fea02dc00084270cbe196c2ac8d5908f2284c01080f9012d15663f987f5085a2b2c3fb8db306ce02c43f484270cbe19fc4018e91007605344f68a391d7102de3f987f50f6a339c3fb8db301621fa496480b71ab2143c33f85810ab200ac23088ad11da24943be455981621fd43f987f71b6619fc7bc8e91084e197c32d86550c9a10940b28df51596) (q (ReplayFast.packedGroup 6 0x36c37384c5085d036e13e880708f619943fc87f508420a5416286e50942120445c88e110e209dc13a837d01b620321b2c27d100e19943fc87f50fe619d440886e706ca231c3d887af1c323cac1be859b104b129c14f891c86cb11ec32a8421084e070c1b2865f098a1fe43fa864d08360ea42ea8833104a219c49789c1163e343c43b8d10925f11ec4c985b110e9219e3fc87f513652096419865f08f6195426287f504de20946578791136d20ce23d86550c9a17543fa8833132621d42d8895a906711ec32a864d0baa197c26289bf136d209623d8993071221d205ec65f0c9a208427f408d811a02f403180670ce2209446386791e3d20960338f7300c61954210842700b6070c13e880708360ea40ed86f58cf20bca0edced91eea0e2432a864d0baa1fd40ed86791e3e0b5422ccc970f1e32720edc7f301621c9c37a8d1a817b023413e88070cca1fe43fa87f3084e197c32a84210836200c17b8e691cb2018403580f71c06070c05e86e71cca0a7c0ed84590f5e123c1ea883318e1116672287f30842106c73683a90712313c63386f718c1076e3fc87f30bca4ae437b86f318f102f6210806104fa19943fc87f525d60b12046c27d100e19943fc87f50fe6197c32a847b125e1b9c412805b00c613144e780bd118e1ec43d7837d0b360234022848311722384438827704f2076437b86f31ab9076671a829f1f19023632a8421084e070c33287f90fea1b9c13e88070836213404682c905e64c2c33d84cd1c42129c7ad408d8cca1fe43fa86e7109a11ec13e880703b202340ed930b25721bc471880811615076e3fc86f70de64c645a086c503b5023633287f90fea1b9c32f8655098a09f42138365011a116407d8f2b04a6084a0ecc7f904ee21c447088b9090a076437886f718ad213671a84a71f1907663f980b1011a076462d40bd939e1954210842700b6018c0e186650ff21fd4373865f08f6131413e88070c9a106c1d485d513a22764466884d071a02b405e8866909b19943fc87f50dce197c23d8655098a0114426887e93b301143fc8d651a1a356c37888ae93a311ec32a864d0baa108421381c30ff21fcc43a8993071216c468a8d27164e34b463186f1010238d24e7c06300b619943fc87f50dce09f440387f30cea14a416480ad017a219c46387b10f5e3864795837d0b36129c997827890cf11ec32a8421084e070c1b2865f098a1fd4326841b0752175443389b7137e273c3c7879d1a21273e3fc87f51aca2ce46b3887713a926fe62f879d18dd26de23d86550c9a175432f84c51c723bb47c892a1053e317c0b78b7290cf11ec32a864d0baa108421381c30cbe13143fc87f510ea219c4c983890b6226ce6938b271a5621dc4e249938af23b92433c47b0caa19342ea87f512b616c4433495b98c61e4464048759c72129c7c848258cca1fe43fa892f0dce11ec13e88070836208417b8e691cca21d402e8825118e3934337867b1cc2395439784cd18f20a7496d8e48904b09f4403892f08f6208420d82f71cd221d402e8e450caa1934210882490eb19943fc87f50dce399423d865f0caa21d42628e0305aa0a7c2538c50925f09f433287f90fea1084408808b0dca4b8a412c3a90baa39b441283890b623452408c27d1021247e1be859b123b4cbc13b490f88f6195432685d509061204466838d871a233e37b86f501610e363fc87270de23264585879d0719233677485b11f29203640682d5115f3ba41c48f9490cf219c77648ad935a2744053897884fb1fcc33287f504fa22ae1d187b090eb197c32a86650ff21fd437384c50c9a380c72c8e4d1cca19d433d84a709fe39a472a84cd106d09f6338806d0caa01a432685d5084e0194017842100be070c32f80f7083613fc13e8ed91cb23dcc43a88938cf20be243ac7f90fe621d433c8f1f05ba26d44d786f1136d21d63fc87f310ea028c0528b8d0de22e4a13ec06d0caa01a432685d5084e0194017805f0cbe03dc20d827d104a134c2678ee91f2a3d7c2d8867b05f22246442897f014e26ca442c0a3014a2e2a412ce69099a19dc72a427d80da1934032865f09fe195403485d5084e00bc210805f038603dc3fa87f304fa3ba471a8e691f2a16c46c08b3f1b06276c5e5879100f2028468a8c7704f632da13ec06d0caa01a432685d5084e0194017842100be070c32f80f7104a39b4776887f04fa09fc4398875138605a44b5487f9c7219943fc87f50cbe195437384c51f22129c41b487590e60284583816b196d21ce3fc87f317a22f343798b86904b01a441285b110cf16ac9648edc909b1e3c6af48258ff21fd43f98d7d1b02360c3798791196e0a1468a48078cca1fe43fa8825100e3d1c37284b5109a01bc4288f4d2592215e3a38f3e90a319943fa87f30f62064c3d7484d909a19e478b484d8caa018c76887f90fea19944038f470dca12d479d86711e9612843fb865f0c9a231c7a685d50b62120c459892b113e19ac33b8f431e6e13e4266843b1afa20ee33f8d7e903f359c6b286c118dd201e33888250842109c32a842508363d2c40f806700d6394417b8ed1038620ec33c867705c63cdc26b88069077019c32f864d0916140441cc443085d207e7a584210d7a0b1470e865f0caa193479d84c5094e10bc40f8837088613e241bc0450ff21fd44198d5c903f3d2c40f84cd1e86) (ReplayFast.packedGroup 6 0x195432685d50842106c1d487f50ce202fc7ba8ed90712036c22c808681b7106c37a40bf8ce2108420d83a90cca1fe43fa80db017e1b9437384a10a860a5413a887111c222e42408483121e23342d882f3099a19ec76a40bf8cee036c33886550c9a1754210841b0752197c27c80bf0fe6106c33c82f3192e1e6464f40bf915e0e247728ed5099a02fc335830681b719c4210841b075219943fc87f501b63e4437286e70942150c14a827510e2238445c8481121e206c1cd40db8ce219dc7ca865f0c9a13e41cd80bf0e5e19ac7c540bf8ff21fd437e87851b0e24043628b84817b195432685d50842106c1d480bd1e9a3cec76885b10ce23d2c46780db017e345206dc65f0c9a0d9205fc8cf0fe64c643c88d82817b108420d83a90cca1fe43fa8671017e02f437392db10460afa05fc6550c9a17547ba8ed91ee60e2416a88cf1e3e036c0c640bd8ce2195432685d50842106c1d487f90cbe02fc05e813103b60b54467818d09f2036c1ae8ecd0b62349a0edc7f90fea3e344668c631a4e1b04695418d8fea1fcc68a8d1b0f1e3462098c7f9115e09bc1c482d51dca3b34337867b01b60c1c76a84cd18f102fe21092e2817b19c4164802f1cda3e5416a8f33003e036c057c00702620352046c78d1a5502263fa80451a221e3c686402f8cca1fe43fa87f3084e197c32a864d0842106c13e8807011a027c40182f7005e1ec43d78851031a02240308495091e03dc0e186e5058a0f54410802f10a2231c4018866811300bc42888c70fe619943fa87b106fa023404f841b04fa200c17b80af100e1fe43fb80bd1ee63c7c16b866f0cf609e47b58f5110d6135c4958cb91976227c33f843a805f023404f841b04fa200c17b80af100e19943fc87f50cbe1954017805d00d6389c05e8f7305ae022437384c51ede4c3c14f82a6811309f440380af100600bc0358f73011a0b5c14a827510d624ac44f808d04fa201c05788031ee60b5c04f80bd08360bdc3fc87f70cd619dc7b58f5109ae10ec65c867f1975021e3f98041199a1e5c64f402f811a027c20d827d10060bdc40386650ff21fd4213865f0caa193421083a9010e1b9c044806101ee070c01785010916125433d83d503b602fc16b892f011a09f440388030c9a197c04f80870cca1fe43fa86e7011200bc280867b00c2106c17b848b092a10841d4842701ee19540e183d5017e20440ed82d7098e001418d833510664ba2017c6550842109c03081c3013e197c07b841b075200bc17b87f90fea21cc247887705ae0e3439382a7135e2c1c64a89b300f238e243bc6550842109c0e18ee9115e076457b8b7102d6318a439c6550842109c0e1809f0cbe03dc20d83a9005e0bdc3fc87f507aa076c410c2d7054e208465c8cbd135e21dc58348218de226d40518b8c854f315c3788c5283b719542108427038622bc71a81d918be2bdc03d8998811319943fc87f5010e1b9c210827d08360ea4046809f10060bdc05788071db202f47b98f7500de3dbc16b81db07124ae40448c92810f023404f827d0cca1fe43fa8421010e02f4030848b1041021e43f842104fa106c1d48427011a027c017880305ee201c3fa8655010e01840e1895b0e4e26a41c68873197a32dc1538c9493531fd47ca88af08b10e3639387f9071a1bc4664495b84fa200c046880705ae0b4c4334087884209f420d83a9011a027c40182f7015e201c7b9806f010e076a43fc27d0cca1fe43fa86550c9a10842ea848f00c2208637282c49007023404f827d100e19943fc87f50fe6109c32f86550842106c33a882110061c74030806b0916125407b81c30dca1ebc16283a907aa02fc40882d310fe24be64c8b03193a21dc4d4487f811a09f44038675013e208403087f90fea1994401848b0dca1c7403584950fe61ebc21082c508360ea4213865f01ee19540e183d5017e204416984c7000a0c6c19a82231067218c4708817015202ac419816f0f3a3bb2419c7f90fea332466588771611204670c829f1e5502fe213809f005e02fc1698c5118aa2dbc62792b902de3b9205fc7f51e6602fc76640af811a027c13e88070cca1fe43fa87f3083611ec057882105ee24bc02e885112b6204437388331326076416b887f197e32f43c78cb693271fcc4c98c7a902324bc02e8810936709bc3c88cbc9327197c23d8655098a1fe46368c7918a61bcc4264833925e017432f847b0caa19943fc87f50dce1314046809f083609f441082f7100e134c419884d03b20b4c628495b8caa193423d892f10a24b242e7492f811a027c13e847b104202bc40386650fea1fcc40688c70f621ebc1be859b1066121445c88e110e209e416b88678cf23cba419c4d3099e3cbc33d8f5e901b027c20d82f708f619543268421075217544068833192a345416b88cc906711ec32a864d0baa109c04f802f09a623345d780a7192d203623d86550c9a1754213809f005e1fd43f988af05ae134c4398cbf197a32dc153c791054d036e32f864d0cea19ec27c408d81b6019c32f808d0c9a19c41b2c67709f1036e04680af04fa201c33287f90fea1fcc213865f0caa108420d8e5900c201ac245849501ee380c0e18e450dca1ebc1628e651cda0ea41ea829f017f0e244ad878f18c902be263827d0cca1fe43fa865f0caa193423d80bd00b6018c05780bf01820d9427c867b0886))) (q (ReplayFast.packedGroup 6 0x217434186811a1506be00e838c830f362c65d86f31b09011e02381870cf21fcc33287f50836109421082e3118e0e943d841878fe619943fa80470f621fdc32d864d083619c433586790cee0bcc1d288c71c9a06bc21b831101fe061a21bc6710cd619e433b81af0fe619943fa87b1074a231c7978f1b1e4e206c19a834f0eda229421b481b8cee00bc3f987f70cb619343b984cba56a15ca0d7c7f30cca1fd43d883a5118e3cbc78d8f270f5e166c1be802f0ff21fdc32f864d0b8e041c27c8f1f0bb609f4266816309964c2a043c7f9035d011e0438671008e394433b8f4d1e961fdc3fa87f3084a108420d8f370cd619e47a182f305c6206c3b98335069e3aac4338f3f0abe10dc43fc30d0ea910de01787f904fa176c21b81630de606ba433c02f0842106c083882304fa176c1d4816310ba1bc4379889e90bb058c3fc87f7060e1e446078d2f0d0a3422183c7f90fee1fd4183481b8cf219ac01786650fee196c3268421083615543b6835d0752206c081857304fa176c2e4816303b6127c263843f11422464481882110a30e2c13986fc90431fe43fa821b0de631143c78c3c808f19e402341af986e366c6a141638fee1fcc0588a4b10ce1a0c6ab40478cee106c33882f3008e040c043802f0cd621442ed827d02c60cd41a7876d1046208443f81af10ba10dc457c7471ea510de16887f90fe6229444f84c7086e299c3788ca4914b3a9c2af8f22913f088c431886511c22234452890908761bf433f868325950b463fc87f705a121763fc87f50fe63d5c75c8f790abe331c6608cc50de21e4406d482190421d1c9414163820619ac13e802f0bb6106c17986650ff21fdc3f9865b0c9a1dcc18d881b0aaa0df42b985c9093e131c43f81630716036c139885d199d09ce3408683194d036e33287f90fea3d5c21f889f125621ac13982950dce036a419cf2f10663e1a1c5c7f50fe630045ff878f17f1058e081802f084a108420d838b02c60b5400380151bc6002c400416394e2040c13e802f0bb6109c32d84251e5e3b044198007002a058c6fd845d1d320534517487f8ff21fdc7ca88211f160d94439cccf17f621763428ca490a300bc332865f0c9a39b4280849f0b921d1c72e48238b9214fa40dc103003a21ca1c6c0fd03ca05221b2c6650ff21fd439792eb1f21011e33c804685a3330c5fb86811981011e168867d0842106c1d48671005e1fe43fb87f50fe61094179838d017a0d9464e8c9b1932327c3c786810cfe325c5f88c91182e09a4023800686cb19c41688677071a108420d83a906ba02f43268427069e07bc3b680870ff2196c2128a7110360b541b28ea70de634845d8811b02c22a3240dce691dd23b0440d8c17020e4a0c2d7855f1a3d206e797867d005e176c13e8833181d0d9605883650e5e12d41d54727919e1fe43f98d170de6346a1c6c41b08420ea433287f90fea1094799882106ba0cd4111885d125621ac13a82950dce3e4414e838c86bb19dc3fb87f30cb619343b9872706350b4633c842108360ea433887f90fee1fcc179866b0cee3e2c7c38ee107163c9c7ab838904f20b4464f8c9910d60cd4378892b0ee6227c1ae4811866a0c6a401c7f70fea4afa393c0ff020e15ca1b2c0b1008219943fc87f50dca011435f83aa83b71fe43fb81db19fe33ac3408cec85a33e2c77083892555076e3fc87f71812302c33f8c04810f021c0ed8e510ce219e47a58f3b005e1fe43fb865f0c9a106c179866b0cee3d0c79b84f9099a040c2ed827d0e4e20420edc08703b6396433c86711ee600bc3fc87f708360bcc78f82d50cd619dc7b581030bb609f41b28bf317f619fc5fe41db810e19c401784270cbe196c3268425083619ac33c867705e613e40ed849505a2040c2ed827d103621fc5348851099a3c6c401837d04f221ac495885d043e092c4118dea900719dc3fc87f506361db440186f119321e4466848518cd619dc13e802f0cf2176c7af8f2f10a20df413c886b12562174419821e90ff1fd43f98cbf197a21de3c8878f26150b4633586790cee076c20d82f3005e1fe43fb838b14e2208408185db04fa0b4446787278e4e132e3798c2f1b0a1a1469d42d18cd619e41c58f2f05a200bc24a810310a219e4797866b0cee09f42ed87f90fee20cc26587db985e30c433f8c1a8997219c6e281670fea132c3ed894511da21540f08873002a37ec22e8c2516ca1e3c0c88c2090e700bc00348678fee1fcc5258c4a90a319e4797866b0cee09f401785db0fea0c6c3b688031066303c3c88c33100e10dc6124833884e196c212824b1bf6208e00a816100ad20867ca82d51e65076e20d82f30ff21fd43f98e6d1cd239847268e55262e133465f8cbd19721e4439781db1cc9206e7c5839b10231fe43fb8cbb197219fc65048078fea30ec6cd8d469007292c52647278fee1fcc5258d8a892b00740f280d4891f24ac480448ba606088a22cc67f18710f566cb87911b310e3696d937c86cb3dac017824b256237ba1aec555087d0c1e6d68c450d0a354a13ec02f0cbe196c958847883b719943fc87f50dca1b9c250829525b104c63ce87970081036e14a8f83053a084c78540bd8f361e5402040878caa1934210841b0752175405e80871e9a3cec76885b10ce219dc7a58f3b0fea1fcc32f864d1e6e13e4266818d1b0602fe3c88d80810f) (q (ReplayFast.packedGroup 6 0x14043fc87f7197232ec5fa868101b63d0a064c0470ce200bc2a1809f08360be4326865f0a0219ac33287f70fea1fcc2138773066a0d3c0f980c902624a2c3d8839b04fa132a1cdc7f90fee1fd43f98cb9197e32ec65e8c950f223d8c7c5867f125d09f626b892a8437108420d88c7075104c64528f1a8193027c3fc87f70fe6109c32f8cb51982331c6618b890de2028c7c389b105a219fc07c804d194500be023809f083619c417c864d0cbe1404335802f0cca196c32a839b05260e842e9855d043609f43b6857303b60324098427d808e19c404f802f0cca106c17c883284370f5413e8f5e8263193432a85d30ff21fdc65c8cbb196e2fd40c686811f15032632686550ba6197c04f85010ff21fcc0648f1b1e5e3c8c79984d702624a7a064c64d0cbe027c28082dd1ebe3e1c9518f730192133c10d8c2c9037206c1398bfd0cfe2fca403c867187e19fc61048038ff21fd42acccb90d8232f22a1c54305a60b747a5454395063c5a0edc02f084a205413440878fee021c0ed4459887e10de953886a87ab134c26b8f50873719941c6c7f50fe622aa043c7f7010e366c22c427d899e3dca023c679008d076e0438d450d02307a023c677008d063609889f11db904c62d785ab1db103263fc87f719f633e43408c06817f04142e74047808e19943fa87f31156011c01786650fea197c32688030ce219ac09883a102060a4c2ed827d017e3d7c7b18f5702c60e3442e87910de2063427c80c907aa067a05fc047100604c41d0835d0eda0d3c19a802f0cca0a4c164866b020609f42ed8671017e3ccc7c58f951d8a088c2ac88630abe23847c088b910461a4c7ba859b073610da05fc047100604c41d0835d0eda0cd4017866505260b24335810304fa19c42a181db1e4e088c431886511c2223445c8909017e208c2d9c7471ef102fe017866505260b2432f864d09f229a47b580bf0b3610de23f8365894210ba0edc3a106ba1db40818436831b30cc3418d3e8263011c401866b0ce200bc3fb87f50262041c2ed827d03b63d7c7b18f1b1eae0d940c683d5257e4a2a1eac27d005e176c7ab81631e3619943fc87f5071a21743c886f10e5e3d6c37292f1090e3be41238c32831b19ac7ab86711ebe041c13e802f0d2615743b68821100e1fdc0c6436582c63b547b18f5f0fee197c32a864d0baa13e47a885b110ce1bc441d8d3883b7200c023866b0262041c13e802f0bb6149c33887f70fea1fa4213864d08360f547998f8b1f2a058c413876d0ad60d740ed81ef07c6214423d8365060e16cc95f886690ff10fc37e886d921e22822d9c5e10c1616cc3eb88dd11da2512428c27d005e176c32f864d084a108420d84f910da001c13d8015042637fc006937c904f19c47ca866b1f1600bc33287f70fe6195432687730d260cd42ea88271f221cbc945829105260a54164822310ca223447e89090d961bf425084c70935209e33292f887ab011c40181310fee1fd41ea92bf020e19ac21b882690674a2c14944378cd610da2a1c8030cd619c47c38437a51610da1eac66b0262041c13e802f0bb61a4c2aa876d0ad60f542ae8543100f031c0034543805e199424e84a10aba131c20d864d084e07bc33587f708420a3c2a1883310fe3c9c21f88a11232240c42881630de6201c433487f884200bc332849d051e150c2ae84c70fee1fd421f88a11232240c43f838b0e021bf41398ee1113e1e34665489f8f1e2c340b58b9090ff2084413d2db104d20860b1882103b520ce14a866b0ce23e1c0b1843f113a24a447b88331f1a1e3436748338cca4bc415b8f0f002238d21eac131020e1a4c3b6835d0ad61554335827d005e176c33886650ff21fd432f864d09f221fc164827b0dce20cc1ea8a6902c61bc4433878f060d0f563fa843f1142246448183d50e0120ce3fc87f51ee620cc7c688cd187a31043608bea90ff197c338864d09f2106c21381310d2615ac0f781070cd609f443641318262132e4578f628263193432a85d30cd600bc3fb87f310fe176c0988f331f02132c2aa855f0ee60d3c76244cb8ce23e543358f8b04fa00bc32d864d099615660b187f70fe61dcc04383350de61bc42454131805e196c32684cb02610f563cc878d1b0106361c58273103504c6335827d005e176c33886650fee1fcc3b98335069e06342ae84c725160a4c1ea82c9114a1564497838d10ba04c433f8900900f1fe43fa86f30f1e0c1c5f08b5302d63b820c6c41b0c9a109c0f7865f09f2201c452892b12b60b240c6822310ca2234484886311c222e43fb892f113e1bf433f86831861256e32f864d09f221b2403c65f0c9a13e44ad89a914d2201c0b18d9b0f1e30d24d4c7f50fe635e46bd878f1aed21b60178665051e0354068801510da10ba4adc7f50fe635246a0878f1a8d21fe32687f70fea1fcc32d80ff0ae621fc3b9492fa552088a1eac7f50fe60f540988d250f1e348a0c6c4cd1ece157c75940bf8fea1c040c68131017d24ae7bf855f1d81243e48c890292031a0c61f489f9dc23dac439c5b10909200e023802f0cca197c32a864d083639b472a867105f239a4280829307423914439928b1006174a439c02f0cca1fe43f9849f1cb213342d8929f196d0f563fa87f307aa347a433c7f90fee352c6d186851879206e3fc87f710e510de05e838d805e1fdc2ed827d181e) (ReplayFast.packedGroup 6 0x31225c2cb3d08a12d665ac821296c31d1c7c5413182621ab42134b59844a1dc2098c1310836109c3538b5785b60bca5aac6550c9a14cc2e748f5a60a23d25a9c6a70ccd279e4f384808b83108420d85c096871e346a64b41839202aa59ec41b0042009c17c4a9f85b63c8a098ca9f02612cbe16e821e9637006c2294131805e04c4587c6ad0ccd2c360d685d083b7134c0ed4b0b88821dba09bc13703dd2bce0d685ce9597040c1184ac58cbe03dc07c8abf80ba2af600d8006956322d44524a95a57621c2098c02f0fee1fcc0988770830f2ac43fc87f70fe6061a1c5cab10fee197c32684ff157232ea098c7db005e199c3548a95035a0d3414181310caa19342e7838b156f4b6c78980131d390e2e1418747084a3c8c79f92db25063c1c1328247071505f664a87f90fe62adc64f40e7805e2a1c3fc87f7084a0994073817c95731094210841b262e2acc1714ab78de2326255ac02704c5290694a8a4095670b5c16a8e4c8fff3d343ff8e6c886f10dc13a42a78ff21fcc153435386a608f24a1c91112852ac646787f90fee1fcc66786f119ad2abe3788cac955b1e4c3cc8040955700bc123824d047e3cbc5518dfa854f2aac1538c5a9557233c3fc87f318f21bcc63d4aa98d56018425d849a9547006411c4aa181b6233c0644a9f8d56109a535c0db049629aa54ecdfb1f0e092c7974a9b9de23c2c7878ef505aa036a54cca991bea091c6f14a99848a09347934a95805e1fe43f986a70e452a4e355849a951f24dc3e44a8d80ce001a543c0270479013e027837702c92a0e2a88a8188ca10c253fc5cb020a14f253cc4570d4129de18c831706fa0cd494d4a75899a1202538c62909f129a675c8eb70851299e3e288b51df928b6516827494cb19a4333493d852a24f2531c90104ed2986339845094b338ac714842894a33b7476d8428949f1d443db47458e8a10bc526c51d0c69292e2c98160947319bc51c4a4388ba10ea520c335044128f628c84509473095411c45b58b6a1f62485c4691215279e4f388ba945b120436186fc945720144844a2788ee10c2270c4e113a12886083831886cb133c1b2843a943f166c7444a1788ce10ba502c457085d27f6989843e93f314643a049f18e5e1a2a0ddc197040206ec33149eb86ba21c24dac0271369279e402827493bb11a421849d986ce0aea4e8c46308a1273e16b8274936b19b44da485590aa104a445c855111526fe1698222936f4a6413a49b588ce114a4d9c4a10a8210ca4d8c37d062926a6169827492b7117421e493d847e084a49dc4cf259e1202498c39506310cc61988251042924ae45a87c492531304219492187ea07ca48cc3350455244e16482749217131c228490581fe0d2c18d4903869608aa480c295042d23de1e182c491e323ac4a248ef865e23b61d288e982060c62473c06301fa4ad21b2c48108ae0d92472c4690036014a471c4a70901238607f831a91bb133c21f48db8e6e226e48888ae901b0f7454747ff84da20320fcc7ed0ffd06de0fc81b6911b1fb4485453783f24d3a1ffc1f90a6d06c60d883fe8f6b15fc3da450f8fda143a3c1c7ef0f0506d60fc81b4836707e40d947d78fd61f5a3ecc7eb0fb11f563f587d48f031fbc3c047c38fda1f0a077c1fd01dd03ae0fe80ea8e771fc439d415983f605620aac1fb02a9055e0fd81568f8b1fb43e247c98fda1f223e0c7ed0f811f1e3f687c68e6f1fc439b487d913621f2427c89b109d2156476885490872234421482d911a20b2420c8e1108120ae470882a9183244c4604879922621e246ac92111a9236649888da917f24c445f48879262221a466c93d11b120fe482883e917324a4478464591de1912457c8e90c8922ae4738644914b2394322489791c61912209c8970825225644a841283ef1fe401787f30e4107760fb81dc83bf07dc0ef41e183ee0782076c1fd01d9078e0fb81e2900f1adc403442d840610b2352c3c30d4905ee0fe817a913f1fc449d40d7805e035a44cc02f144105e61b88178911f233c98c40fb840a03ea07cc20501f103de10280f6837f08040df41bd840206f20e1c201038507ce0ff81f283df07fc0f747438ff21d0a3a0c7f90e811cf63fc873c82cb080c0b2415f8406057a0b0c20302c107b60ff81ec83e307fc0f847e78fe61f9a3e8c7f50fa1208e02f8822849300bc124455d80da1572433c7bb0f6d0aee209864505762262432c413071e234c447485d911e104a428c4131136226241dc05b01e202621b7c0fd03ca0dba419c0f10199125603184948a070b7416b923289fb140c32584fc904f0194170801f01a904d60328134868f00bc1a3438d8d6e0e32411c6ad056e0a42410d2cd0909206e170801f0479205e123820a900f231c1d387f50fe61ec23edc64d0cb61fdc3f9802f0ede1dc41a792c90ae5132e03280d4884f00bc33343d5866a1554245439ba6a6088a1aec8e1102d09f69578f4a84374b6c13240c98ff2032410d86850d0234ea10dc7f90fee36143418d3c805f4b2433b802e83b71fe43fb8bf519761a0465c402f8cf200ba098c5b31f15036e3fb881a81931fe43fb87da808f1fdc403402f808e196c32686710cd600bc06485550eda15cc1ae81db06fa036c13e821b074a04c213ecf1b09ae3cba098c4cb008e135c7bf87471f29036e0238543013e106c17c864d0cbe)))) (q (q (ReplayFast.packedGroup 6 0x84c21287db004e063600d828304d102ee136802f0ff21fdc05d80d70fb639240138235003627ac7788ddf0d3e0b4c785824b17d102ee05d80d780421f6a05dc26d005e1fe43fb865f0c9a106c3ed8027004a08d400d89eb03e603e434f8a9916b6261c5f480a1001a373a057c2db0fb628ec057841b01760bcc0178747113102ee3ed80d7015e0b9c05d8aaa815f1f6c78f80d7031a02bc7b982d51e76201c555418d8ff21fcc15240af81ae063479d8b0b0fb6019401080ae831b1f6c0c6826d01ae3c7c010821b1596231a585c18d1ee600bc3fc87f70fe6197c32684f917e63dac585869c97e704c47b7802f0ff21fdc3f980470e5e2c2c652418d81ae1fe43f9852909ea1f6a06bc02f0cce2fcc0c6813108360bc435d80d715572aac51d4bf39cb2063479d8f1f05a604c47b787f50fe6231c1d2822b0f620cd43578f7325d2217c9528275053a4b6c77f4899a6c63dd20c6c7db035a0a040c645779a5605a45a7428191321f6a0c6c655071a19342e78f751cb204c47b7802f0ff21fd420d81f31d6615dc1d08ed9031a07245eb8bdb0d820a045ba45778caa0e3432685cf1eea1fd43f985771db206340e48bdd17b61e445d7457780d215da2e0c3a90b8205da5f8c5b107124c2a5f6cab51ad502263fa80451ace1e44044481f8ff21fd440f4b85869604fa5b6c65f0c9a106c27f82f7054d2ad63fb87f51ade1b046394aab8e8e3dd2550d3d711552a6e47589250f0129ae0178451167a2a8251dc1ad1ecd28a6013823a93d7109400d8ab4932715541a3431f82620c7c7c14991a54e10ea447c0b10d7e0102423c1c902ea4ea4093483786ba02aa401c019000d1ca60e4872784f227ac0554721975a2e7408e8a0e8d0b1e3c5db463d80da0a422edc061000d1606036829282fb1c9c0be454380c212dc24d45358582025222fc4a1090222c499885350e5e117c36545358cbe106c17b864d09fe14d440182d70a8514d632f81310942106c17b864d09fe108415382c10a6a279c2a1cf4305061f6a29ac54305ae18f47a1445f8cbe193427f87db01921fdc3fa85bd08360bdc32f864d09fe200c14a845f1e9620dc362888e88bf0b5c14e92db1e1d10e6098865f0caa108416284c51326200c21c8e3505ae387221cc4a7053e20dc7a541d9884204c416284d31e9607644cd80a518a10eae0d68f7e8717133c9ae43078e5e133469d4273a54e10e210dc131005e4f7a0b1c6c504e9011e3ed8163156e07f402340b98562084a023c02f26c6086c05c80471e9619f409887f7084a108420d82db25b60bcc1608f0f04ca0a745558bee8437115c02380b9071a0b6c32f864d170a13fc397867d0ff21fdc212841b05e6333c18382730436310a183c1310ff21fdc212842108360b8c96d82c11de20a746424273847e0b24010865b084a29ac02b889902c107f60178560819319f451480c8825b150c73440b985b6011c22b802f26c604c479588c70cfa1fdc20d80bb05e63e341d580b904e64b2c1c580630206176a05dc02f0ff21fcc3578bf30e4102e609887f90fee106c17983ab199d011e96d804680971284376404785b61f6c33f80b1008e182c33e86850b02058c22b802f0ff21fa432f842504ca0c1c2f0804b03fa027c010845308a2211c2188729147607ec1c68f751bfe117c01d8645132204b407d80bb01724ab45fd8b6d0a6a0f9c0f085ad1f01211e3ed845703fa008416d867d084a099402a87db03fa04c432f865501e2131437641fd8096011c16d867d084a099418385e10fb619fc058860b02c6115c017865f0c9a07f400d845110c213fa0fec3070cfe02c42c0868508ae00bc3fc87e90cbe193407c899103fa144445288eb116a2514423845109fe1bbc3ec84010f89211e3fc80b10c9a106c01281f316da0a861f487d680970b6c33e842504ca1f6c342867f08ae00bc3fc87f30cbe0a842288bf10192008400d823501f214a45fd804b13210a860b1867f05b619f421282650d0a1fe4210813105822fb45f58307077a0a843ed80b108ae197c326841b17e613fc179802117f62a6c1d583e705f60a745fb80f1108d2fde6df8047060e178433f80b10c161a142c087f90fd2379c22f82bb0e520d9c51d4bf3805e1fe43f9841b09ea1abc178872297d704c4212842108363e449be829d1e9915d649588a4854315d41508ef5053e3852150c29d0542387238bc65f0c9a1c5c06084fe808f011c3ed4b55a75a1f5a023c67f0d0a058c22b802f0fee1fd43f98667008e3dd49b186af0ee23cec5aa8754808f00bc33e86850cce115c32a864d084a2fac0d680470fee00bc3f98771066a1094210841b26c61abc7a58bf1098e0b6c24282e325ce22ca5f8c67d005e28a4228823515412fae01787f30fee06b43b886850cfe115c33e87f50caa193421287550cce2d5435780478b9e4b6c5f5804696ab0b6c136867d02621fe4212842108360bcc96d830b058209946078bed04de2fea514c02f084a114400d8a2882c7058c058878d02c61e2c3fc87f50caa193496485cf155a36920b1c4570cfa10945aa878d02c64b6c5f5c2db04c92f460988747035a3df25c2c02f170a061a5e3c02f10c12d5633f84570fee1fd43c5802f0fe610c45568da916aa1dba5ddc4c70a512ee610682c097474c242404b89848e087a183c4570fee1fd418386830cfe) (q (ReplayFast.packedGroup 6 0xc7c057864d0836129c70181fd09fe0bdc21c83471099061632a87db0fea1fcc3268185161a1eca0c2c38d03fa231c017841b0cce1eb45ab842102620b1418f865f0caa1314152837d0fb602bc0c285ad035a2a7a0c2c1310cbe1954262831f015e3b4477485791c220a7c0eb92d882ff04c432f8655098a0c7c04480af0ff21fd432681d51dda175443a817f00ca39b40e48adb17822f0c5e2816d0d822e9c13f8b7282ff022471c8131015e21d432a864d0baa3bb432f84c5063e108420d82c51e9a0ea4152829f03ee05bc62f40e78192024c044802f0ff21fdc3f986550c9a106c02e805b00be039c0fe82351dda17547368f4d039205fc0c2852905e2076c0fb8b5917d5061604481fd1e9a195432685d51dda1c5c0c281db82624b6c4404185863e06140ed81f7959e2dd40b68b7083b71fe43fa826f17621b045da4185863e02bc3fc87f504362e443608b8c82ff02bc3ed802f0ff21fcc39181f70592131c05592ff10d622cc13a8481052a12840258a3481cf017c02d805d0fb605fc0c280e7075506160bf88c70fb6021c017865f0c9a13fc22a8555015e1fdc3fa87f30caa149c2e887b30ee20df419a82db1d9a39342d6884682ff197c32684ff01121ffc05740e78fb6021c017865f00b6193427f84550836017c17b805d0fee1fd43f988c70ea61d540bf81830f664b6c18580e68307195432685330ba105fe20d82f70cbe193427f8087015e00bc3fc87f70d3e08e47938e4d1572076a064c655084203240bf8183030a0c4a1a3c8cf2572075a0c1c7f50fe6195421087b303060c4a0ebc7f9119e2aba0bfc0c9010e1fd43f981d70f66001c32a842102fe0c4a0ebc0870caa10843028006819319542108313012603240eac31f011202bc098865f0caa1084034805d00c63d3416284c501ee21d471c8e6d03130a7c5b9899b01b7028c05089e6818703c402940b3810e04c432f8655255a1312058c7f50fe6062c0c487b28127045c326841b03de036c0f9408f810e001a020c1170c9a106c0208a7d011e07cc0f78093077e075a049c1310cbe195418f8045098a027c03880b100821b040448087015e1fd43f987e90186024c50181d50f1a07ec2c2818b0312041428980b302f62d443d98749147e3e042d1864481871fcc57f80c32559075e098865f0caa0c7c02284c502ce01c40208089088d07565038afe811f04c432f8655063e01142628071008202243f98347011e07542258a0283ab023c1a381310cbe195418f8045098a01c405880410d8202243f987e903f60d9c2c285b30b8207540eb877d0f1a0efc2f781b507be4d34209873511491e3657f809112dd1df60eb858503f6197c32a8131063e01142628071008202c43f987e90612144c0598749115e296c01480ee8e9317bc2f38b3508562d1a2e0c07108962baa2d9c08f068e16ca2dec1b502f6296c42545b38b0a0d9c32f865502620c7c02284c500e202c42d980910b8205ec2de881c8b8316141b3865f0caa04c418f8045098a01c402087f312de0efc2f781b5109216f69eb87808b67197c32a8131063e011426280710162010436080890fe62bfc225c3bf088f17bc0da83df126e1f12047c65f0caa04c418f8045098a01c405880410d821fdc3fa87f30126023c52489a5016616f463543478caa10840b3831302ce195402080890fb602bc3f9864d035a17441a385ad16a22b041b3858503f10d1e3ed831f050602c40448f811ef207f43978f7e863f4b6c0988a46808b223c02242a58ff21fd41528c6f19021afc63f42a5852a1fe43fa929d103d02263fb87f9005e022434f869d0fb611bc21292db0ef902263ed81ad0b660a9404488570e8e00bc4308f7e854b2ab432a878b0c9a173c09887f90fea1d1c7be872f01621e346d24089955a022211ac0870842106c2e040898f161f6c32a864d15e61f6c04481ad05490226136878b010e04c4210841b05a208d440f80890b820b1211ac235063e284c02387f516850c7e11a80470fee1fd43f980450b7a353a152c7db054a223c5e842a5854a0b465e887da854b02bc043802f0fee1fd43f984250842106c253874714b20a943c68771251234aa152c4250842106c1c4874914a108d696485b2831b0e2413c412d820e4ab206dc0630193021c50640bb8592279a043c7db0192021c01787f90fee1094210841b004e0b8c1a3844b088e1a74793804701b602ea064c02f0ff21fdc064869d025a1f6a064c7db019204b6223834681b71acc0fb40c9810e06b40648f431ef2201c5b040c984320d1c2258021005e1fe43f9841b008e199c05d85290d660bc205dc0c9084a006c13480210c9a106c01281f3167a29ac06d8a9d1cd2029c5b240878ff21fcc13680bb0fb608d40108087025a14a42258346810f1f6c00d826d046a02ec212808705063c9c13482a4810f1f6c00d826d046a02ec212808704d20634152c99305a106366fa800b1d21021e043829504ea21ac94a802f0ff21fdc34f823f043d035e22b843a810f021c05dc0270fb5021e4c9818d01ae02ec3ed826d08360bc43fc87f3004a006c4f582a505a204b4294844b2776021a168c0db088e0b42096c26d156604b20c6c425042606343ed42a5805e1fe43fb8425063e098c34f421b8fe6316c3fa8c59026200bc3fc87230a521abc26389e710ee4ae47c840bb8176) (ReplayFast.packedGroup 6 0x1c0cb8e9f002e3762423c13901d1210e1df87c4903b1e0c9eb881c907b0814101823f007201646e448378f521f9a416c3950f6112261b6823a86df0dc41b4823a81a7199412e8041055e122414840d181a2000406941c580c607941b780fd032a17dc0e2481f88de006c2284807a13a072488647ff92fa04644ab47fd87824b0a3fcc36904291fde02b80510b12148c04946db8612144c36d47f586ce16140ab8a8901d91fce05083e503c51fa61b5822504d1159e1b3878083e718b40f941f1802e052209ec107027a0c6c9b383ef03e2159c3f4413d820e0fd409e81f10fd3188429f47db896e10ba3d6c665047a08ec18b831b07da0dc419680408f1b163c2c384528efb0ae4020474980ce13ac24d47398d6213bc24d4735906e241a38bc8a108751c161fe862d03e11bae2fa87d08d8b0b7c02040df8562037a32ac66b26c5037e14880df0ca916462ca85910861198e35c83f307d6160232fc433093a10bc2c7861d0be2145c04940b38c3602ca32ac2b10172197c10b464185220a3c10b86410782195232fc3c10081196e359828e8cab0fb4020464d8c020712320c21706e2084a31ec25d042902e615880b906e2085a302c62703e1170642188ba854f009c15345218a421d0a2d9c01f0cea0bb411e45a38bf2024a2ccc571028915e601384548a0f01b424d44898782085a22fc6290fcd112e1e28094888f19ec54344398d3609aa214c5c70a7d02ce2c480b2884f134c2424397872e0a42212c36b06c110861498361051d04f61fa813d0c4e07ca20dc4d3076b12149ac80aa875718ac316872a871b1ae431e43618786010216dc01f05b5094e10282030032094a1a3c1ff04062e1218fc1ff04020e840ca425384a6014217fc20503fe0b6e17080ca85a34c4c47942a78cf61142152c6650dd61b9c28e87428507148439e42818c4e07b213ec127087e20b4453422f802e08ba12cc665003611a4376843108a6114426085150b0e188c049424987de18840c881ee8473016c078883b012e08d61e7831284371abc53241fd8c6e18fc320879107ba299a080c1010ad614ea0edc5ef116a4d3411687c7036a0e2415441d586c21e020ddc4b5152506261e886e30fa1061e1968314830b16640b0417f8daa1c143a0417d8c6a1d043e8868f0ac1051e1e681438cce1abc3e841318286000c0a340e7898610ba06fc05f051e0fb414840c981f2025a05ec259068a08ea017c02f26d102ee01781ba816700bc39c40b1805e141a057c02f1079024e0178662808310a4017c041005e1ad4213408f85aa327a044c57717b5021e0b58b2c805f2adc3fb802f0fe61dc43b780bd0e8e2ab402082db0cce305416892db008200bc33386b9084204c416087f70fea021c044808f251205f2047c0410d721ac413e4089808200bc33386b10fee1fd41538f7f0ea61d54299830b18c5021e020848909260a92041c68b127a1b2a022c4b7148901060208089008a0a047624047898e02ea022c2810192010418f80af011e0e340fe8ec1008e011405981d51c81011e020838d03fa3b0418f87db015e106c2538e0d00b60a0c11c8e4105ee3ae4269872f01bd011602080c9011e0e340fe8ec11d5602bc32f864d0836011402d8e4109fe0bdc26982d71955011618f80450192023c1c6818500823aac18f87db015e04c432f86550c9a108420d805d00c6131470682c503e62b1472084a7031101060ed817f0082021c3fb87f501262f940ed838d084204c418f80470ff236b43618c89058a07f420d805b0106061c17b89e91cd2028466a4087808e12843ed86ed022e076c3fb80410ff2011c18f86bf071a108409886c5190a0b140fe80870cb610949b880e7016237ec0c380c9255902c60fd87f700821fe4023831f0d7e02bc25284a3111e02243f481510162086c5ef40b1822e076c3fb80410ff2011c18f86bf071a108409886c5190a0b1404380b0843718641f4846c83b7011c0208117063e02243ed865b084a012c9b88dff01ce053474e40e78ff21fdc3fa8ac30d7e2b1a064c103005e1fdc3fa87f30caa193407380050191061e3778041005e197c326841b09fe061c9b182f683ab134c22f40b18c9a106c0f981ef01624ab20c1c6f10de6279a023d2db008202243ed81310fee109421081d5050608d416081831f162fac0238c6908d209ac0ed8bee830701040ea87db010e00bc3fb87f30436114c228843104721dc408187f50fe6060c18887b28473021c32f864d0471086e509821a84734ab40fe84fe846b021c017805f000e4d8c3ed82830112021c0178235047e076c23483b50ffa114a11ac7db050602247c5804700820c7c3fc87f7084a2f1c7ca872f18860bfc6a8421b8fb60a0c3ed86ed084204c418f80410ff21fdc6b58ab505820224017842504d630a49b181db9f1637fc1268f1283ab0c7c09887f90fee197c32a8421098a0b1c5f64041808207520eccae1023227fa0ebcad5023627d20eac08f0fee1fd43aa830d049106b659c8bc102d234320bfc08f0192040c32a802f0fee1fd43f9864d01cf17443d983110ee10326043931480831f6c002804101260324073817f030a018c562838d035a07f42108131058a0c7c32f864d083613fc17b81d51c0639a45b6829f1ca10756098865f0caa131418f80af03b210e20d6c42102620b1432f8655098a))) (q (ReplayFast.packedGroup 6 0x564423c1a301dd10e60ff87f10fde2f5c55a8bd8867b08a40ff816915860814016897e864b1ad433342299586108c10281ff03ea0804571896d07b60cf45a782290e9a1d2c5898b45075a0d7c089857f1b721f545788ab516960c24074813926f20564192802b0076081c21c8b328fab00e4182884702b108a632b841f04020cf45a787d103fe2b8c1ed820512da2b0c3308b4d06ce16143ea863516960c2428988830f42225c1d783ad15f62c4c333822915e200e4340878312460cbc52d82c700e203ba114c423083e083416082c704ca017c1148292912f0804102896d061216141b387ef03ea2144493856691070804102896d0cc20cf45a78ac3169a0d9c2c287d50c6a2d2c18487ef0cae107c3e881ff15c60f6c04681f50f720d5c35b86af0c3221741bf88bc90bb3d247a0872f1e891f561008b4d0fde195c20f87d103fe2b8c1ed820512da07d4330867d04361e0c3a0892716960c2442883af075a2bec58987bd0f72199435b8bb90d3d1ef63d08128867b07fc1008ae307b62b0c1d9833d169a0d9c2c287bc8f7f16142b347bd8fda0804102896d011a07fc0fa86610f7a19f43c1891b124e4eb442882fd06122c245a587410e1e1bbc3ea83568f7b1fb4100820512da07d433086350f7a2d2a309c10706361dac349433d87661fb43dd81ff04022b8c1ed820512da2b0c04681f50cc20cf43d983571f1e184c31a8f8916961cbc18487d5127e251c45a88510f8a0d7c2f38b130e431d3c5a24613811a0804102896d03fe2b8c2d48dfd007600e4599869b15e116a610282030b52184c34d80508c27081410180528b53005400b8e6b03923b0a2b1c059007237f21c1c6af0f6d0cf61d987ed03fe080457183db040a25b4561808d03ea198410187610ebe2c64098811906b63b0c3ee874116960c2442e80e591060cf2046c64f03fe080420c82030f1602343f3867107061d843af813101ca158c1c48ac30c2605a45a48b19023e16a2309c1ff040604c45d08bd5023a16a64308ea88ac707fc1018657083e1e2c3e8820503ea08043308baf138a34ac5938a8b1a3e33a43f685ef077e15ec309835b07c21e1c31a8d270612144c15d40e58f16193c20c87e70cae107c3e881ff03ea080c2d085af0b522c0436d80870fda03940b58ab70e422eb42bd88ab11aa158a072c7ed03fe080c098820503ea080456b8967162a2c9408c835b07c215ec2b18ebb11ae4cd43df877710ba225c0728156960307fc1008b0a8707023432b841f0f161f440ff820107062c04585c16f02da1e5c5744b018f16193c20c87e7040a08045778b01156e05ac4b385130a122ca43868b2096031b6c2c283670cae107c3c587d1010e1fb42d485a115ff07d454d4af3840a07fc4ba830917612bbe0ff8201176605ac595408783fe08040434ab7840a07fc4ba85130a122ec43868ba88db707fc100820313ee05ac50743838f16195c20f87d1040a07fc0fa866104061b6c31a8ab707062ebc4e28d2b151634a469387ed0f030efc1b3858506121e0451f877710a2073c0e58a3182f6068c0aa4383840a07fc0fa8383070e2b0c0b48bd917b625fc5188bd6956f08140fa820104062c9c5a78b4d12da28045a58383070e28c63f683670b0a1ef61848a308f03249c3c046db8f16193c20c808d0fce195c20f87d103fe080433e8ab707060e1c3de86db158f2d340b48bd88db72b0c10281f504021fbc1b385850f06246c4918927110624444288ac715721b6c0b486170c2607344b68b3f16920cf417e871f0ed62c0236dc6ef040a07fc4bf86db05fa2f5c3878b8a958f1bbc10281ff158e05a44bf86db0a122f5c3868bca958f1bbc102820112da1b6c2848b4b0e1a2cfa3dec3890cae107c3c587d103fe08045628b4f0f7a2bbc7a24ac582d217bc5ed4ac383fe08041018a1b02d2280255cc7ef14470d9c2c28a22956f1bbc10281ff03ea08041018baf138a34ac5938a8b1a521fb42f783670b0a1e0c491892512221b6c693870d1a2a185c28488ea956b198434b8634811b07fc100808d06ad2ace0768a5b1129023632b841f0f161f445568aab01192abe08c835b10aa078a556c1ff04021e743c88088955707fc100878f010f021c5da4a9f8c9e1984032806d09fd2a761028201083e0b04163805f012d2a6676b8e0f094e3b8a549c4b70a8612743a480af085d14d620f8201040a14d2449c3fb0e36224a403c80721f12a262fb8234950f0e4c18c8005052108c600a823082cb0dcc2c9816494fb0b5c37e44ad802212b22bec57d0f01141e35c850694d715442a9809294cf12d424e4a658d660b9c14943b589a60b741da4a498d521f2c3db4a478e1214643a14a3b88d22c6a51ac2e500812856081831906d20c6a212c4b709310fae1f58217084a0852509c6b1093d28360dd861d0939281e1a183290629280e01080cc91170f6c1c8888b03c11a8633684670d410ce6081833893ff0814100809686ab1f741aa49f5865e08524f5c20503fe106406880cd003e0bca4f4c1ff0406285408e8bc8934b08140ff930c932728bc08d8b6492df37c422e8f76919f08141018050918f08140ff802109d6033244cc23f111f087c765488188ae014a18fc103063d21de3c3875490eb0cbc3ac4857803e032a426c1b303be295c422484b83fe080c000805d02823a7a424c1ff0402) (q (ReplayFast.packedGroup 6 0x5ac306896703c60d5c3f582291652144c0bf87d10f721ad41f08aef0e961d345918b110bba15fc08988a51d0e4f0c2d6854487c3195c20f817f0fa2078c3dc86b50cca0814100817902d6259c1148b290a2607fc1ab87eb0c1a1b6c1b385850aee167c33f8b1d07ca08040bc816b04520f84594459f83ea3da43c1859f154115de3bd82050402259c594851303ea19f434e8783124a23ac1f2c5df0bba2c7c2158b2282ff05fc102820102f205ac4b382291652144c0ff81e306ae1fac30686db011a07d404387b30bc23e3c7c9872f1f120f945118aee87cb081410089670b5237f401d8039163a1a6c576417f840a08040bc816b12ce08a4594851303fe078c1ab87eb02fe183436d808d03ea107c32b86ef0fb225142b187d1010e1784475858507ca2bba2b1c6af0f710f9649f88b5128a07d410085e10f8a23ac1dc857f16221d3c591422983fe08040f1835702fe08140bc816b12ce183436d808d0cc2080c3a086350dde19f40d387d90f6625049eb822915de2ad434a856315d908a61b385850f05078e102820102f205ac4b3808d03fe19840f18b290e8218d419e870d16060344050821b1cd5078e100817902d61b6c04681ff0406078c11483e515de1d843af8b15026204643ee8ec287cb0814100816b12ce2c0c050851306121fc430686db03ea16141f28645147e00b407643e5840208140ff841f0cae17842ee859d165a2c8c3e887a10cce1c64068854f1cb508a60bc816b0402078c581820512ce183436d864f08321f9c1148aef0b0a0f842f08b2d0f42199c2b387670ed2246c5928b1514ae047c3f941e382fe05e4306816b0db6193c100841903a61f9c1148aef0b0a0f842f08b2d0f42199c2b3876711261da448d8b25013e2c5452b811f03c50f860bc86db0b0a0d9c102820102d6259c28987f10c1a2bfa114c419040205ac36d842303fe107c10187610ebe2c5409881191d763afc397878714d1074e38a81cb8e36199a0bfc205040205e40b589670db607fc20283e9039e072c1f283e106ae2c0c58a833d0ec22ca45778513005a1fd20bcc1ff040205fc5d781791a4e074c1f483e506ae0cf464b41d3840205fc59381ff175e19840bc8d270e8218d40d38577077e17bc3778203151608a4694858506ce1c1c10289c5011a07d40e983570c321f644a2894711d6214428482fd1a2a1c4464b41d38cc21d0410289c503fe2ebc0fa833d0e1a325c68a82fd0c2e142415d41a7883e195c10d87d082f3080c0bf8a8b045234a42c283670e0e08045938205138a07fc5d7842303ea107c32b83090a261e042bb87d1034e05541db83bb034a06a466e8c63152200ac01c8c13041a05e413582c10cde4d8a0d3c203151608144e281ff175e08041f481cf03960f941f083570fea325c67487bd005600e43f48c1282ab074c28983090576104c0d381ab009229cc0bd81c902a9074e18481d303a20734209804914e628c2114c70702fe080c5458201040a27140ff8baf011a20d4114836306b60d7c6098ce919ba2ad43b08d2706ae144c30c82031516080459381ff175e07d43a7874d1a3a15dc2f4857f0ae91c1e0bf81ff175e023410086610fe21fac3f68dc71a4e0d5c2bb84398f421d043838666845305fc42388350452080c5458201164e08144e281ff175e02340fa84131dfa29cc45a881d182600e43da84391a3920760bf8847106a08a410289c5011a2ad440e85131a4d211e0ff8baf04020fa41f083570ec233a241ac20102fe2c9c0ff8baf076e0efc66e874d0aed20761018a8b04022c9c0ff8baf03ea104c77e8a73116a10e468e85e90afe043415d81cd02a918fe53980490b06225a21cc74b0aee17bc3e24229840a2714182830918262ad4693417f811a08140ff81f5158608a40b483b112fe05fc31f86370afe160c2c28bd3177a2f640e081f9059e2144182830916d623545eb42cf83fe0d7c3a78b9a83f307fc49c874b11ad07060ff820107ae0f745d0876106ad05fe0ff822902d208144bf83b1158602340fa820102fe2dac01c830506c607e41ab843917ae1fc428987d507ae2e843b08bd90d02070440e80ee83830d8c182803903fe080420f807100f2068c0fb8159058e20d410382cf03811f561b183050072104c3ea8049108d10e610281ff12fe07d433087410e1a0cf45e580d11716142444283d91b6e2aca0fccac306c608140ff816912fe0c1401c83b103ea19843f583dd0faa214420981a3128e012407786330a261f645eb86ef0e8105fe0ff822902d208144bf8ac3011a07d4100843902fe100c1ad836706be2e845ec8b9b156a2f5c289876106ae1d945ea86110fae2514475874d158905fe114816903fe0234100817f07ae0f745d0835712462f6c0ff876103f22f62478c64f083223c2491c41f0cae1f443d087690ccd23c63f382f30c2b1adc3db433d8cc21c3c3a0417f845205a421c820503fe25fc04681f50402107c3308657067a0c0417e830903ee2e2c5eb817f0e82235437787110e1e2ef45e583570f72144430a87d10fb22b14478433d845205a40ff833d17362b0c102897f03ea10e41d880e90272214449c89230ea22adc5e9433d83ea08a40b48439076203a409c8ac302160cf40ac4ab7821a00b40ac492384520ec40b4808d03fe2b1446bc7c517b5235633086990c69225e01d85111107) (ReplayFast.packedGroup 6 0xdfc357817d034e15dc5e64439821a39c20d3c1ff0cc218d438681a7179d0dfe060817f028602340ff82010332193c102841f0cc21d045d88bcd07ca1eec3db86b50d6e29c427f8ecf00420dfa1f2cee31dce07fc10286610e8226043e982010df223fc99886c70d92128403d8295013a383a060c17f011a07fc10081990c9e081420f86610ac61ee43d987410d6a1adc3dd8bb1179a3b3c27c84ff004203045c6837f819609bc02d82c516ed030676b8ee3040a0804060837f0942025c54c437f890218ec458417f828602340ff82010332198432b8419098e0dfc1f285630f721d0477386b50d6e2f5c5f186f71dae2e3423e82f702fe2f0a1f2c66107ca1d0410d863487cb131c10281ff13022f843d083e5171a05e6068817887cb07fc102898117ae1f4c77182c907ca072c77343e5898e081410086fb11fe4cc436386c9094201ec23e8295092e0274828437f898e02340ff82010332198432b87bb02fa1d047738bd70f6e1ad435b8ed708fa134c5e18e4302ff131402d89ea82fb1eec1c14143811a07fc1008199040a198456b8ae312ba050c57287410c6a069c57487971dd61ecc19e870d02f9050e0ff820115c62b5c0cc808d1dc6198432b81431dce05fc57487970d7e1b047758adb159e1ecc3db86b50d6e3b5c2628ecf01160dfc26384d313d6390a1bfc64f040a07fc100866115ba279c53884ff03fb0b2401080ca82ff07fc1008199011a3b8c0a18ee70e5e3b7c102895d0a260c2410189ef15c62b5c6dd81f5083e195c3e887bd0f162bac1ee860b028e2b4c3a6875115ce2b7c2c2880c828f0eb41af88648287080410281ff12ba02340cc841f0cae051c57487d10ac6050c38d871902fb2b440688add02f3029472141438cae107c0a1414783fe08045718ad7033202343dd879707063baa046c1ff0402107c32b808d02f205f40b7816d028e07f4377817f06ae158c1ee87d10fb22ba449f85e1076624aa0bfc17902fa05bc0b6822903fa051c100820503fe25740bf8ae50a261fc404681f5083e195c3ee87d115d217841d9857483fb07fc100817902fa05bc0b6817f15ca080c4f781fd0cca0dfc3b381290ed204c45708ad5023a3afc75d872f1d6d0dfe0fe8665028e08040bc817d02de08140ff816d12ba05fc572851306121fc410189ef011a07d420f865706ae1ee41ee87d11f1e3e4c574872f0bc20ecc3e28f89126e24e4337866d11d621447988f610af6160c1b1835b064508a610081ff040627bc2bd858515c21d7c57341fd828e08040bc817d02de08140ff816d12ba05fc572851306121fc410189ef011a07d41148ae90bc20ecc3e2893711d615fc2bd858515be2b84573874f0ebe2b4c1ab835f03f908a60a3820102f205f40b7820503fe05b44ae817f15ca144c18487f1040627bc0fa841f0cae1f44114874d0ea22b9c56f866726c60d9c2c285dd0f4222ac475835727ae0f743c184130cfa0dfc42e42298cae107c3e88147040205e40be816f040a07fc0b6895d02fe2b9418487f1040627bc04681f50cc2106456983ad06be08a41ab87b907ba1ad435b841310a201244a387d90de62b4417b809f02f601c426282c515b601f40fb42298cae107c3e881e38f42199a0a3c17902fa05bc10081ff02da193c20c86070c16169c2d2860915c20d5c56e8439040205e40be816d02de07fc3048add0c160d5c32b871903c60ecc1d68ae9028e2b4a0f1c17d02f205bc0b681ff0402182c1ab860915ba1c7c56883d90dde080c4f7860715c21d7c57383670c6208144ae817f15ca144c18487f10cba07d4330934b082619f433f804914e62b642208479005603bc007815882ff05e40be816d02de07fc10086610e8205fc305860906ae1c3456e417f82f205f40b7816d03c605fc0ff82010cc21d0431a81a715d20ecc2f087ed011a07d42ba41e383fe080c10089ef0b06161456c822915cd05fe0be81ff02f205bc0b682010cc21d0431a81a715d20ecc3f686ef040a257410189ef011a07d431985090a222b7456c83b90e2208a41ab8ad115ce0f7417e83670b6905f60bc808d040a07fc0fa8201083e198432b86db02fe2b5c4ba83e503c62bbc1b385370c66144c284851117622ea45d2874107721c440be86ef06ae2e0404383e705fa0efc2da453783fe05fc0bc86db04022b5c0f18aef0b0a0f942f181f50a6e0d5c305856791d624942b3453782f21b6c0f18aef0b0a0d9c1f281ff040205fc56b85e303ea14dc54d46958c6a19f43c145a98eee28fc441453782f207fc0bf86070b4e16943048bad175214dc2cfc7130aef1c6433345378c9e106421cc7e70ece0c94327866109f215a47b243e18d6a04a21dcc6610e1a1d020f1c3e503fe05fc0bc820107c20ee40f186070c162eb43af835687cb07fc0bf808d040219843f887eb0fda371c5d8835708722ed21dcc1ff02fe080456b81790db615fc2bd858317562eb45d2875f06ae08a457983e50e9e1d943a58b95173a021c1dc810b06be0f8c29b43e583fe08144ba820115ae01ec2158ba68453198411443e183fe08144ba86610a2614445d88ba504531a5431a41e382f207fc100817f15ae178c0fa88eb0c8a24dc3bb817903fe08040bf8ad70bc61b6c04681ff040a25d41008ad710862ed43a5874d17562e541af8ab682ff05e436d820503fe07d4100841f0cae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bea151c2050402018404a41d3818218341ed847b03fe08040cc808d1dc6031c76781d31c86078442988d905464c8c033820503fe0b2406880cb09de007c77382d51d950a8e2f087970b6d074e04681ff040206640638ecf01823b8c050827510d24cc4367879703a61ad477541fd84c2084a0e9c1ff040206644338eea82f302340ff82010332031c060841f02f2383c16281a780e62be20bccecf13fe016c0308e4301b63b5a063c1a702f207fc1008199011a031c0e98205083e195c14a809d1c1e07f403c8b39163e0a8c3c587970fa22cea151c0c102f207fc1008199011a031c0e98205052a027470781fd00f22ce43068b1f1dc60a8c1368eeb11161adc3dc80a305220a3459b871f153d07f60ff8201033202347718179040a0a5404e8e0f0546031c0e9826d0182193c33089c113aa183419e8eeb111607f404f84fb0c1e13fa19ec205083e195c3c587970fa2275a0fec0c103fe08040cc808d018e074c0bc820513aa18344e08ee3052a027470782a304da3bac44586b70f72027c29b88ac834f05e40ff82010332023477180c71dae074c13680c1040a069c763933d1c1e0e440fe8eeb0c2a1eec36788f911f64a5496b848309020cf44b489c1001e178c1ed8580867b131c0ff80a302c6390c413888e83fb07fc1008199011a05e406381d30c9e107c32b84190f161f442ba833d0fce1acc0fe433d867a359c3ce8d7283fb07fc1008199011a031c0e981790cae107c3c587d10aea07f43c5817903fe08040cc808d018e074c3278419067a1fec3f345758f16193c20c8d11067a1cfc3f34391811a07fc1008199040a4cf4707800f072114de4498666872302340ff82010332031c76b820502f2074c13680c1083e195c2ba853712d227044ea85e3076206cc1ed860d108a2134469811902360e444de89d30f161e743cb876b0fa227b22bac17903fe08040cc808d018e074c13680c104062a1455289fb07b6178c2ba8581876206cc1c888d3108915d620f865704061e2c3cb87d1154d14de11f8205040600e46ec80510002000c00a801b1092390c769811b12750cf650e878f0f2234320d3c1ff0402066404680c703a6069c30a8eeb02f20cf43ca87931a190f963c3869c86ff1e1c34f433d834e185404681ff040206647758179018e074c68881fd8f3e359a0d3c20702f2107c32b87d10d6e1ee435b8a9d0cce0a341488065112505e632b80c70cc20804262820503fe0664046933d028f3b1c0098e7082871d1c52840c783fe08040cc808d0aba050c35c85810c9e19840638ecb05c24e7428040c79dce1ae42c082c9098e01b477182050832080c10c82f9118e031c769866702f2115c0298dd908ba051a0bcc43b1142243c9d781478cd63b7a0a1c6b90b02157438e86668183050c0a38179018207fc1008199011a3b8c0d38ee70e5e1ef476f41d3840a08042508a99013a4cf454e41a7834e05e20becee70e5e04a476f4143828605f41d8814702f203040ff82010332023477182050cc2074c77387b70d6a1adc76b8ecf067a0dfc35f83831c860f9402d89eb098e29c40fe89e687cb07fc20f86610cae13141628b728707134c16b89e686ff193c10281ff083e19845ed898316f2178c16280710b7a027c26984ff179d0cf61d8820503fe1064360826f053e2f6c4c18b910bc616f404f82f683a70e0c0bc41a78fba051a0bec179028e1f740a181ff175e178c1028975028e05e406082010332023477186610cae3b9c3978edf02521ad435b87a11dae3b3c5da83bf0d7e1b045d392d9098a134c03885bc828f05e40608143011a07fc10081990ac61ee43d98ee70d6a1adc0a38bb70de6069c5c0414783fe08040cc808d1dc603040bc85631dce1cbc76f841f0f721adc35a86650f661e2c0a1820508320ec40be85e3028e26140e982f7013e16f40388079058a2dea0e9cecf03fe107c5c982d705aa09bc7218ecb16f6007c51c82c0828f178c7718ee70e5e1ccc3988dbb03fe07d410183dd0c161bcc0d38a09028e2df43a68ab9171d069e77386f11d9e3b5c10281ff08320bdc0e9897b13d6016c7078a99034d074e20c82f31dc63b9c3978edf0cca1cb4327866109f2119c350869d044a1d3418a41a780f2060a0becee31dce1cbc76f87330e5a36ec32781ff03ea19841018a1b17ba0f743788bcb028e13e45cd874d25dd05e604681ff0402066432784191dd605e40be87e702ff05fc3cb879117b905fe3428bae82fb07fc1008199011a3bac0bc817d02fe2ebc5c0878f03a62eda0bfc1ff0f2e1e445c581d317b905f60ff8201033202347758179040a05f43cb879112fe2f740b1859f179505f60ff8201033202347758179040a2ebc4ba878f02c62edc2cf8ba882f307fc1008199011a3bac32b841f0fa22f6c3cf8bb482c70b2410281ff098e05e2060c08d03fe08040cc8205083e198432b80c10fa23bac0b1874102fa2f6c5da89830f3a2f9c19e870d034e05e45c8417d8cc207fc32b841f01821f44046820103323bac0b186350e8205fc5d7878f02fa2eda0bfc1ff0f2e1e445ee817d8e0604a20b1cbb117ae1e5c5f040c1828607fc1008199011a3b8c0bf80c10fa605f4164833d179a1c7c77383e50f761bfc3db890712121ad435b92d7100a3b5c7678163090105f6060817f03fe05f45c383b9171905f6060817f03fe) (q (ReplayFast.packedGroup 6 0x42e20c86ef0de9031e0478047018207fc10081990216058c33386d30daa031c631410b811e011c06081ff040206647758b5304da0e040ff82010332042c3c880470cc21064773817d0e861e1c3b8834d1d960bcc16a8ccb0da2199a085c04703fe08040cc8dbb0d7a107c1018ac116a2199c0e98dab0bde0ffc3e4810b126e338c1ef832f036a01c403c82bf1905074e02381ff0402066410286d70db235a404e85e51c1d05f63cd8163808e07fc10081991a5a349c33386ab0d4e3b5c77386f30de24c2a047c04703fe08040cc8eeb02c605f43cc808f03671a9c3fd41838612144c46d408f9d9609b420c8ee705e6023a0bec1ff040206643cf8eea82c707fc100819902c63baa0bdc58513b1058e02381ff04020664211841f08324e4c3558ed70b5629441a692c282a31aac090c06109761272063c295040a080404e8e0f00fa01e458f40c1883e07fc10081991dd608140638183084610640608142818f07fc10081991dd60814101896d12b227144f2879113c6031c3a8843913bd031e101820512b208044b681ff033226ec0858e708183041c51087510a790236083853c811719c4773404783fe08040cc8205083e195c0468ee3018e3b3c023808b053a3b1c0be86610402058c102808b052a0254030805b0c9e03040e9820101160a540b1820503fe066404680c71d9e02540308ed7013a128424088b325fe016c7218047138609bc05440c183fe08040cc808d02c6022c14a8205012a016c72180611dae134c2678ee70c1e3b4a045c16300e2011c06380c103fe08040cc808d1dc636ec10281f5083e080c09082c1011612844ff806100b63b5c72184a3094a06cc4b68959138a05ec1d883db03c206d44ed8845269a185c2678a57114a3b4c0ef86ed02a237620d9c08b0942107c04681ff040206640b189ff00c23b5c2198423083206cc2d581dc836702340ff82010332058c04584a113fe018476b847d1dc6129403880470182081477581e112d606cc4e141e18116058c25089ff00c2016c327866103a713fc35785770ac506ce1ed83b127ee06d2045c163008e02340ff82010332081404589c113aa0cf44ff89691dd601840d98ed68117031c20f81210582011c04681ff040206641028657011605f63e88eeb02f605f40c1c1830f2e1e3c4e44183938e1e744f6417d82f602340ff820103323bac32b841f0fa2193c20c87e70ce202340ff82010332108c20f84190cce1ac476b85ab14a2153c3a9875f0a7105ee04681ff040206647758657083e1f440238205138a278c3c889e5065e21bc3b08754811704840b1808b02f6060c0e98047040a07fc1008199011a3b8c35a849f077227840be86b50aed074e0bd81830242058c04580c703fe08040cc808d1d9e3b5c24188bb100a09d40e987dd1dcd074e164820503fe0e0c16a8e4310ae3b2a0c1c047011a07fc1008199018e3b3c10286610ac61ee44f287411dce1ad40c189e082f70484063841f0582011c0ff8201033202340bd81d28307060c76b41d3840a08044b3820312a639c4085832f137105ee0b1808d03fe08040cc820502f6066c76b417b818e107c09082c1008e06cc0e9817a83bb153c52841d3840a08041d6832f12c905ee060860d01820f6c3c5808d02f6214c443838e82f702340ff82010332031c767817b018106ce06083db0c1a058c038808d03fe08040cc80c71d9e178c1d881b5108a295c0bdc17b03c104860b18071008e02340ff82010332031c76780c1040a02744cc89a112c212841ed860d0242178c1d881b50f16211452b88cd03c216dc0bdc3831dce05e63ee856282c7011c04681ff040206640638ecf1dc6081420f86610cae383c162829f02c6131454c899a82c707fc1008199011a011c063841f058a3b8c7678e0f053e08144cc89a102421e2c4b083b10bc603043068203129a11ec35a85b711be213c0d9810b021a265c527899e8243081420f86570fa23bac3cb89a2808f02340ff82010332031c76780c11dc60814101804702c63b5c0bd800100c2019c0bc8e0f1c86376414f80a10146014c13a8457024221ac4c88ed282f7128420f86570832127424c86b50d621f44775845f13fe3b3c77182050402107c70782c500f60a7c2f28afb0f1e2bf20bcc06100ce383c06c8e4282c7128476782050402107c23d8a99013a0a5416080970002016c2178e43014209d44358871254e4a540b192d700b6390c0bc846706ca3b4a0b1c2050406014411f816282f3016c721865d0cc2376423c8029000a3a7c2b8884a808f07fc1008199011a3b8c0638ecf018208141018047052a0a7414f8ec71c1e0254000800500b601847218ed70142028c1098481047e22cc94a81631bb222640148b851d3d058e129888e808f02340ff82010332031c76780c11dc60814330865702f2074c76b84c501b601c4721805b02c6376400a89a5008e032a0b1cecf01b6390c10281ff02f6120c45988bb254e4a5440282750592058c06584a90042007c74f8ed31d9610ec21f803d023e08820bdcecf03ba036c6dd860d0d9e1b2c2f0817a83bb23ec47e92d7100a12040b1827482f707d410082030a2605ec40c8a5b14ae22bc0ee81e102a210041ed85bd13ed074e10080c7040a107c0e9819b0589074e0ff8201033202341518e0f0722074c0398af687230a8c707820100e6) (ReplayFast.packedGroup 6 0x76c151851303f207dc3718bc100f617b40b189150092230c47580eb0956134404f847b17961c7c27f4163840a07fc4bf85130c9e106439d81630d021bbc5b5822d8fce08943b4936305e507e62898079055221ec1168049121a03bc39d802b007219f43f48b6a83b707fc102897f0c9e080433084190dba1c3c36f8bc1013a1d0c3f3807b0cd64d8c70d41b7840a07fc045815502d225fc02382010fe21fb41518bdb0dba1b7c5e0809d00f636d20bfc20503fe022c0aa816912fe011c327820108320c0417e830903ee2e2c15186d50dbe05fc0d4c70f0f6e1f9a0bfc20503fe022c0aa816912fe0c24151804704020c040fb86e1178201ec36f80890daa0bf45c587b302fe38dc411817d0ccd06960ff808b02aa05a41d88ac303ea08040d286370af615fc2c28bd517a607743af82cf06ae21440fc874b155906960ff808b02aa05a456180470d7a08040d2835b06ce0d7c5d081dd17361d841ab874d01122b14556850f125a4eb43eb86110eca2f520d2c20503fe022c0aa816912fe0ec456181f5040222544288efd082621e44608911127218fc5de81a50faa06a40db82bb0bda17a40d6842b17a506de045815502d207fc5b58bbd040a25fc1d880470d7a198431781b70e6e0a8c34c874303b602243e3817f0e1a1c3c4428bca83b708140ff808b02aa05a44bf83b1008e1af410086df0dba07dc5e08079095a0ab20dbc09f03fe022c0aa8169008e193c100866108321bbc26c8bcb0a0211042218bd50c220d5c0d5d33b0fcd06a60fa815507623bf40d28851127222544888a5b040a07fc045816912fe011c35e864f040210640d580eb0c5e01e403d81f7035a1b8c370808905461f1c0b1878b02fe1bbc3f341a5840a07fc045815502d225fc1d880470d7a08042868513035a0a8c36e86e1011207dc03c81da82ab022c023820503fe07d4100866104062ebc54589c5034a06a40db81dd0fde161452483ff06ae0fa40aa8d27076e19f43a186a7081e3454252ca470ccd103e0fa808b03fe2ebc10289c504062a2c0db81dd0fde16140d481a50402011c52483ff06ae0fa40aa8d270c321af428480a303560c0463186df011217bc4758a8e8357225415d8a5b035603aa1dbc7ef0d7a22343c18d2b124e1b7c428830118c506de04588470352069410289c504062a2c0ff8baf008e1af40fa820114920ffc1ab87eb036e349c184815510a218dc2bf89391a3a1f243a58d2a836f0a3402341a9834a08144e28203151607fc5d7808b008e1af40fa8201081e0d6c1b3835f03a6077466e876106ae18643a6874f011234742f7857f021a1f240db893700f201ec4758c63035a144c3708d26834b022c023840708120eec0d483b7034a0efc6318cdd1a561b7c69384a5040a2714289820315162a442bf85851a3a1d3c0ee44a598c6011c36c8cdd040a27141018a8b084600ac01c803b1826341c251c20d16be09aa23ec7c90a1a2ac2155c3090a260aaa21cc201040a25b4593808b008e0c041848afb0dbe0a8a1ffc64f08320e460d987e6870317843e0426f8dba2aaa090c5131136227a071c1ff0402022c0238a490702044c0b5826f06ae182c3f5820512ea178c36d81f50e961d345d58b950afe04341af80e28227022c1c086db008e292435e820503fe07d4100896715ae09bc30683570fd60e443a5874d16462c442ee857f06be044c071ce9b0b6216bc74385450d56048446893c31c0a1ddc45280e302b10e460ff820115ae0fa43068087155617841c887c08703011c524808b0d7a07fc100816d02de09bc1ab879d0c160f741c08ae907660f7e3e1839196aa24b21c0c1ff040608044f7874b0e9a2b7c569833d82263a6a151c1ff04022d2c0b48bd6851b19843c381b30e8509be32784190fce1d745a941dd811607746944089811607fc100808883c31064148828d00ca0be20eec1ff04022b1a0e9c08b03fe08046748b9d02d62c520dac0610939050e9ca8046818f081410089a100f62bea045c047149207fc100819901163b3c063867103a5031e02381ff040206640458ecf0d5a193c20c8ee70fce031c0da8a9f0286299c76b41d3961e011a0a1c1ff04020664773864f08321f9c06381b51dd6108c20f847b03ba050a0dac1ff04020664023808b1d9e208c7078eeb040a157476b81b509a613347218ed300ca280a0dac047040a08044ed8d831a2a2cfc3c8807900f6360463b86e31ab5031e20c81ff0402066477380c70592011c0458ecf0d5a3bac2118205083e080c0da8e4300ca04d41488ecb05663b1c0e98ed70b5629440ee80cd134a000c00e80211bb2098c29f8e9f1da609142aa84cd14662da408c848a83bb193c33084f90ad21a4a0e9c1ff040206640458ecf008e1ab403282911dd6193c20c87e7093a1b8c3c9879f0f3234d20dac1ff0402066420c80c7008e022c76786ad013e4e4c17c40c783fe08040cc804701163b3c4118e0f0d5a0a3415980111d8d030610281ff1796276c0508cb68117011c0d9864f08321f9c045408f89de284a045c08f0182031c04581ff040206643278661036a027c44286711dce0b5c4078cb6836b19c40ff82010332081472180d10cca011c32786610cee13e40338a66811709b404580c682171064178867505ed022e0ff82010332042c045417d8cc2106438587430cde0bca0b1c3090e6d))) (q (ReplayFast.packedGroup 6 0x7fc101820102de27bc1b3820512ba1fbc02381f501d2177c56d86dd0dc62b940fb8309075e22f2074c04701160224043816d02de03841ee860b0f3a03740ff8203040227bc2c287ef03ea11b2070c201040a07fc4ae850d0a262b6c36e8ae4810f03743f780890116011c35e820503fe07d410086db0b0a0d9c52480e102d6178c4ba83ff06ae182c086803b0a2203ac07488eb08120c0449b87c903ee1b7c043410d811207fc100808b008e2924070816b07fe0d5c305820512ea178c06e86db0b0a1fbc0fa810d0a1a159a086c089011603840b581ff174a1b6c5d38139021903a60ff820512ea07d45d88af30a2603a2086c1ff01160224070816b0bc6037436d83670b0a04342158baa821b04340ac8549278620c209cc1ff040a00b44ba40e18116022436d82050402259c01681ff0402022c0238a4907fe0d5c0448ad70c1a08144b380dd0db60d9c2c287ef0d7a07d40a1815516520384204830115ee1b8436f8b1f08fa021a070c20103ea1b6c102896703fe2b5c306815516520fa4070850d027209bc58f41558612144c07041438402022c0238a4901121b6c2f085dd0b42021c59187511622043c74d40e181c2191451f80ec8273081410089670d7a07d431c850d163e1b8436e815d010e214449c87c682271a0444f40eb80761444074c5a90c89038e330870d0e8503760748089011603740b581ff02da2ecc2f180470d7a08043308a4907fe038c1ab80870c162aac1df87c9125a4eb4075840515e61f6434b86ef0e8503ae06e808b011205b40b581ff1766038c04383bf0bc6011c35e87c9125a4eb41008a4907fe0d5c555860b01d6100c3eb40eb81ba022c044816d02d607fc5d980e3010e0efc2f180470d7a1f2449c820114920ffc1ab87eb01d207d442880eb07c6074a075c7eb03fe07d420c885107ce2e04112876303662c3c17940e98112022c06e816b03fe05b45d98203141e08144ba85e3008e1af45b183630072038c04383bf0f9224cc09c93790f6a2eac3a7832117290376044808b022607fc1008aef02de2b9a044c08b008e081410080eb164e25b407483090546022414681dc8113011c07580e901160804593820512da0c2415180dd06022bec36a840d03fe2b8c1018a010b0a02240ab811902362c645a4876d0ccd022607580e908720224100820512da0c0457d804701162c9c18482a30dc22ce42f5850d081210440ff8ae30d7a07d44188139116a22ac3e3861702fe2cfa070c1c903a2297c0ab40dd840208144b6830515e20bf4584830115f6080c50084230cc200ac01d80e101ba2ccc34c826b04d21d0c15e82ed1c0103a60ff820101d62b8c1018a01040a25b4593808b008e108c0a18155039203a420383af075a2bec58986d90e9a07742c2816302ae00ac01c803b15e2128c5994163808e08040758155013e07fc571820512da028458480a3167e05ec593808b06ae058c0e883db16aa20ba0bdc64f08321c7c44981aa81d303a40b1c20101d607fc0458b2702c6011a0aac20101d62c9c04581ff008e05540b1c78b07fe1e6c1ab4155840203ac1018a01040a25b4016815481d3080c10080eb1402050c0b181dd06ce1fbc59381ff15c60f6c0fa80e927ae080c10080eb1402058c3df81dc82c7080c10080eb1402011c524874d0e962c4c19e8b4482ab080410280eb12da05540768819275a012459381ff15c60f6c1018a010116058c0ee87f50232046c0e68b1916921f5c3b5835682c7050c10080eb164e07fc57183db03ea05ec0d28413075a058a0d2c2010116011c0ff87eb1b8e0d5c354875d0ccd05ee101820101d628041af81638e9a2c4a0a1c20101d607fc571808b02860d5c0b1817b0c5e2c9c04483b307b6011c35e83de828708040ff80eb15c608144b6864f083206dc59f81a501422c2438f88f102861f9a0d2c0eb040202240b185e7168a07fc04585eb035a18bc59383b30fda055457183db04062804102896d03ea06920dbc20101d602240b185e7168a07fc04585eb035a18bc59383b30fda055457183db04062804102896d03ea028c0d2caaf16321d840ee8367112a296c076803b08562cca0bdc08903fe08040758b270116011c32784190f161e441c8835682c708040758b2701120ecc3f6815503fe2b8c1ed8203140208144b6808b03ea058c3c8835702fe2cfc0518617155e05ec58c876103b905fe3c5864f083207fc100808b011203ac593879106ae167c3f34163840203ac59383b30fda05540ff8ae307b6080c500808b008e1af40fa87c7126e24e4428835b06ce0d7c58c81dd16261d841ab861911d615fc3904155840203ac59381ff15c60f6c1018a01040a25b404580470d7a07d432186390a1a144c28481ad05462cfc37086d30dba02240ae81550f8e24e4428836306ce2bc40ee869709490556045864f03fe080420c878b0f220d5c38687e681d7022c02386bd03fe0554561816902fe06dc0d28403070e07040ee858501d60224562850f126604e40b1810902b1058e045815502d207fc102897f158605fc0db81a50806011c35e838701d62b14044850f126e18fc5de893512220f645c583d7174200ac01c8b6b0fd219f434c889f054503ae0458155158605a40bf81b7034a07040ee858503fe08041ee835707b22e2c1eb8ba1070a08144bf83b1008e1af432781f50cc2) (q (ReplayFast.packedGroup 6 0x12e20c0c181037d134607f91048973040c88b44b1820646c2256c4e90875083e134820e8957135c16b8728894b07248c144a38b9a127a248c2c9275d11f6164892e88df0b5c236c4d710fd117e14e89a8887303c4028442581fe43e2208c23f00a10b4621d82d113e1103e00680131f691036009915a881300340098fb2880703c4001840285230e8c1484407918a10160058fde8807030c0b6c16d00a910060099150877f0efc028410d8dfa04345c443ff8692117a1fcc0f107b6188406643e7869a206a1edc003000a0f6a1f2c909275d0f8e2af843e87bf0e540c3415982b20e8c3668a0714690f6e07892e1019a0fe40f743d78abe10f219fc33f04790efe9b281610b2e01521dec6470ca215ca1dcc0950132180418943b780822e0c32e857287670184146809309ba126a1d6c4e705190e5e1008205012908de1a6823687230f241e0838c870f0d3c115438187e600ba1bfc56d09fd0dee1fd8770851b12c41464367846a02621b1c3c506250d56020834506a90d6e00c823a86af00641aac25704750d4e1a98b99023229b21a9c11f023a282a1a3c097079e026219ec05f02b10c861fd87e6863f041c52943058b5a120a02bc25b00ad04e61a5813886030d34081831685ff0b545c442fd820e0c5a16dc389251d0b3e1d18822856b17c42fc849c85570e8c51042a9803611bc22942a3874223a20acc2b502b10a3625c809284df02cc24f425185aa29da05dc05d017508b60308a928453197c24d41578a2a055a0fcc36b0ff107de25a8a0c83e7141424841e18cd60f920eec66b06fd076e3558a6683ab1abc1aa41d380c2109205ec66b0179074603282fe839b03fc1a341cb80ca0b6a0b1c6b902c503b601180ec81d703fc07540dd87e203720e0c06514c906de03388c6835b19b440f41ab87fa07ca0d4c069063d0696083853a830b0dec0c241898bfe0622027c597009d060e197886f06fa298a0bfc2b3042d05ee11d823d04a21b120b6c37702c1058e036849c82bb0f442fd87d082b31adc1cb41578a2e10ba0aac54f0861050e26b82dd091504e607f83168243176432385d682270b749748701021b243c42f40ed8cf20d4a075c34f062d03a615e821281c31994257842f0a2e126a06ec7ab0117187c3f34087808e07fc1008ae3011607fc101820113de08a404380dd15d21fb42f0820512ba2b7428481f50c1219143bb80e115ce0d9c47589250cc203a4075869515c903ae0ff82010452037457487ed040a257456e850903ea191451f88eb126e0c2407780ed00e2029456886a5159e0ef436087c881d307fc101820113de0d9c04380dd15d21fb42f08229040a257428481f50c12229445f88eb124a108c015803900762b3456c8ab90afa075433e8adf15a609ac215820d15b62b3c03e849081c71974211866104d215e423c40e1845207fc101820113de08144ae865d084619843b0875f15aa2b841ad811d02ae00ac01c803b159a2b6434d847904d219dc2bc408b8b3e022a06ec41f0cae1e8c3e8408b840208140ff895d008e2b8c04383b915ca144c10189ef0c9e07d420c87e70f521e8c57485e10cce1d743b3876915ce2b8456a81310c0e047475f8ab90e5e3aea043c1ff040208144ae80870a1a144c284851115b62b9456e8ad90da6038c3478666810f06cc0ff82010c9e10643f387a315d217843f6878b0d7a08a40fa808715c2181c47589370701022633c8774810f1aa43b38666808f07fc100808b01d20d5c044808702de05b402380e101ba181c570876726760ffa070c78b07fd03760ff8201011603a41ab80dd0112021c0b6820302de27bc2c2820512ba1fbc02386bd0c9e07d420c80eb08020f5c1ec8ad515a204e40708ae90f8e24dc475850d0a262b6c57286d30351038602380dd0fde022c044808702da05bc0ff8203040227bc2c280eb080203a41ab83d715aa0f645688139024221f41c28405040a257435e864f03ea106407088af1222043456d814303ee1b7c572818302261bbc1168acc828701f4154410d81c21af40ff82010dba1b5c371810d15c904e60ff82010bc2177c5748adb0dae072c32784190fce1da499d410d840208140ff895d0832044c39b8acd0dde08940f082f281d707fc100808b01ba0224043816d040605bc4f783670b0a08144ae87ef008e1af40fa80eb021a07dc1d781210bc2177c2ee8ae915b62b7c36e8ae5055619fc2158ad8824324e435e81ff03ea080432287c701c22ba2086c201040a07fc4ae81f5021a1914286851315b61b84572410d83fe080409040eb81ba022c044808702da07fc101820102de27bc1b3820512ba1fbc02381f5021a07dc07581218bc2177c57486e315b503ae045820103fe0224043816f03ea03743f7816d040a257410189ef06ce04340fb8585008e1af421180eb15d2038445789110db21b7c57283090242044c15d867d159a0eb4569820d0cce19e4132410d875e0c0442840eb81ba022c044808702da07fc101820102de27bc1b38585040a25743f780470d7a07d41d987c710a224dc184830111d62b940fb850d0dc22b6a074c0dd01160224043816d03fe080c100816f13de0d9c2c2820512ba1fbc02386bd03ea1e7430583dd01d22ba42f083b30f8e24dc49c88eb10a21434289830115b62b9437081f681d3021c1ee80890c161e7406e808b02da) (ReplayFast.packedGroup 6 0x13fc33b842303fe080420f86570b9e011c1d48103032e000422887ed06161e4c10a47eda6ea1b1a3f5d33b058909c63e287eb0446217c95282711e723cf42d68ece8fd73c7479085ad1d951f4e32786570ba20e942e74749866a1f143638295040a080c10680510e9209d44358871252a4b5c18592e9008e3c742cd84268f8b108c20f84190fd51d2632786610dde027c27f841905e6108c20f8f391bca0b8c26982dd0fc11b1e1028201083e0b0415f86c701ce025c02e87c50d52199c3e986770d52199c32e866108f21a3e34787488fd70b5c16e82e28fc308141018a55135e00e45fa47d9839207fc4f48b9e8fa70814100809700ba1f1435486670002039c2118661040611dc02882650cea1f4a3eac2050402001404b47d38e861d263e58748818308140ff889101811f2626684d31ca51f1e54a82748f8b193c32b85d501751b1e20f82c109860afa1d3c64f03fe080432b8197032a0e9c2e7427f8c9e195c13f80690d8d1f0e0048e2c8f8309341258eee833b08140ff819c8f7f13bc17940bb808e197432781ff083e198420c83a9020602ea0cec19d0f7e26ac05389768f7f08140ff880a8f7b3afc75483831c7d1c9633887248f77032c068802109f11ed63da8f5d1ca60e0c79a47b5884607fc20f841904061ebc7a482e31c9e3aa426982dd1276295408d8b868f5f1e747338e4b0f430b5426689e68f3b133c1c189e705a63cb22ccc0250b311e5e00a8a8c8f2b0fc41d4479388d2119c13443638bfa0d8a3c8c32f0ead1e3e1b082168f070d343fe831e846f19e411b478180ce03523bbc32f063d1dae11e801904d51d9e86b90dd099a43523afc743036618d22fdc5870bf6024a3aec05d00c217523adc017027d08d62fe82348de31d2c8e986f124d91d2e3a592770b6247523a5c5ad0b5647623a4c6650dc90ac600283188517017c158828a87d70cbc1f5461f85aa087a1c0c36905220e0436645f18f961aa452487b10c3e17c42e845a18b4209d239dc6b70f711cde39a91b9236216ac8d74735a6ee16c42d792168d831b0492891c10b62491a360c6c10b5e16ac8df46c18d824712108c32f0421040608381010ad60d3c07581f102ca04c2399c34d0cf21de2398c9111111180e26381ba83df032c0f780ce8387180c0e147298bfa0c4a390c06d0d991c7e001832f062e0fae1f583188e3b000c259853a8e37153c29d47198be2161c30d809289671c6421840b3816612cc058849e8e3310cc059853c8b4710c421785870b4511ae2358a3d0d390316062819e86ab19e41aa415980ca056224cc5170931178602f85e080af006402b41d180ca0742174c67905d10f9e33c83e689e7008427942918d6e0a420fbc6ab03ed030e00a80c2894701ac25142a98cda0aa20e6c02303991c46078801500a91086055859b06fa071c0cf433f87a20b12170c7cb0f5d074633c801f05c2074419f842086b719bc12d835a81bf017c06f46d584c20852210c2e105d21082137c06709d6008413746d18da21b52387c7cb27311c369d7886d08751c2e07f90fe8bc31adc2f046d5a54e4a5421d86d5043d1b7e1cc86de89471ad4251470787ae4b3418246ff873a1f843d846fb85aa087c34186fc8df3085410b823f052a1d6c10f42e986a20ba411e46f78e82078237ac7870ea515162d684cd0a891bce335933e8de316bc93a46e3865e27d410b825d0efa0e7436fc34910dd1b762d68484844f089c15646db865e4d0a36cc0ff220d1b5611f8a788da70b4c87846d18e5a1bf2367c2950dd11b2e3e587588d93053409246c78ba2011a362c1c902e91906356864089e319dc2784641800a0acc32046c18b5a492235fc2d50b3d1a961c493108d4318943f3469f8206470221cc00308710ffe1ff81288d3303fc87e46958206426a342c1032231110619a813084df1144137845487ff1994342878708820ffc3b7468593f20782340c0ff21f5197e07f91088ca703fc8be46458bfa032224cc6530c96146c2e984988c871d1c89f463f8e8e492231dc74722c5020e39780828c731d1c8dc463781fe442a319c103223918c63c3875684df06dc275826f0e9118be19782168c2f03fc88046158206447a308c215052a08fc994460985aa09d449e821e8c0f0ac410b42938d6e0a4a300c0ff230117be3a392308bdb1d1c90f45eb8b62120a2f4c787042e05763ab815d0ea9179e11f89f48bcb1e1c3b745e181be0ac41cb45dd8206472a2ecc1c90af90eb635a83ac8173001415880b9042e0c3c1958a350515175e19789008b8319dc9b145bd81fe040c87b45b781fe040c8bc45b585ba02aa2d4c1c909a616022d3c2dd275d16960838103218106f61e281bc8b434ccc365459f853a09d22cbc2950a1113ce2b684f308a9161624185c102e9160e14a891289e315b4278845486ab0b7c1aa458185ba15f22bfc10322250ece0788096875b0eb42e185bb076515f639a93ae8af7040c88643ad893e0eb424e457987e60bc22bbc2d704f1132e12484ca87ff0ffc3ba45758aca114a2b3c10722cd158e125821e8abb041c8ad4505820e1412274c10709d1152624192cd07ad151641083e28a7f133c96845398e5e043229bc1032229143e083810323b51426250883a8897112c1dc450581fe460a274c0ff2205137607f919c83df18ac0f744d98206041c82941bf820e)))) (q (q (ReplayFast.packedGroup 6 0x193c0ff82010cae1dbc2e7810300c6065a21bc7bd1d6110467b4819d8cba193c330843508ba13ec23c819c81c713e417980d08093038c024841f08161dbc02e81b305890f66031805b0fd61dba10ec21d0ccd0ec6250891c8283108c1028203047e09a4440832281c70124071829502810d7e1698f48828300041af800503fe080c1ec81410762155478e8f151e5a3c6446e87c5086d0f6610281ff0c9e198427c841905e60344000835f082610441ec844105a60b5c7964441800208140ff820304ea29544d78b8710d64a9c21d843f08ae00ec08d80531ba90f6620c82f30402080c7ae850307b23a12209c4131e9e1f247ae4413899e135c7b8441188320bcc327866109f208041018f391e923cd474084cf0f8a0f66583810914a90ec60ff8203027e050419a855507163d240a18f34871726a494b89be86bf08140ff864f0cc213e420c82f301a2392c73384111c9d0876327841f0cae2d4c35782c50eba02ea06bc34f027d0126024835f1e2a0a5421181ff0402107c20c880101ae1dbc0818195032e0df42cd891d094227fc0078e1681af102c3ce404980920d7c10e8003002a0e2c06b87f503fe08040ca837d0b361b1c14a820504ee21ac438929525ae121426380d10592179c10f40d781ae1e721c5c049002a000c3ce86c7084607fc10081970ede1abc333866904d227d210ec049040a07fc065879d043a03321afc049040a07fc1af82c9019600543f9435f80923c7479c92c110d64a5410f823f1d0e0814101800b1bda005402842cd83fe080c9539295087e088c2aa84408093012472b838b1e3a0b4c14a82750092395c1c58f1d05a6038c7a7841905e221ac9539295137e087c11f87f3040a07fc101805900a2115c00b843d1d62047408f8a0880930e2c071864f0cc213ec20c82f10d8e012416684a113fe38040078e3a859b1e741c58295059a166c48e837d01ae07fc1009336859b07fc10080d70206065a06bc40b0edd01261028201040601242678f1905a60b344b180d7129d0b3616984cf03fe080410181b101462b4406bc1091d09012614a86a70e4a035c96c89e70902036c1d883d905a60b344598f19254e01cc0ff8203036210ec6de820503fe07d41018457007614446f080ef00b20124106841306be2e5a06bc725040607fc0d88295094227fc03d8e171c3e26a4169886b254e4a5406b472583fe080458380a115b91a9e1028201040626bc4aa896b05a6108c20f8419021220021c5c0e30c9e198427d841905e21e74211820503fe080420f82031e720b8c79a8e4f099e1ebc4bd89550d4e025c250838b1276120422b8555023622cc754929502620cd4110823f007e01646f246a79e6a133c100820512d607fc20f82c51c361a9c03f88ac8d4f1a9c39247af8f5e133c0ff8201083e080c0d880a115ba1fbc1628e1b0d4e01ec3928bbe8fdf133c10282010406025c250838b1276120422b803b1166379494a805300b2005c11f8ea9023a08823d7c4cf040a07fc100820314aa26bc5c387af012e12841c5893b08ae00ec08d8de51d521ed600b80528f5f08144d78201160e107c1628e1b0d4e01ec65587258dc21c923cec0e30d8e0a543278423040a080420f86610832080c27c82f313d61e7415e87af1e723d241718f351c9e386c3e482dd160e26bc06c807b1bca1ed4440838a8f5f1b1c3ce82bd0c9e198407184f913d610641798295040a08043f787af0fe23d747968e671c66133c16987f88fe31ebc20c82f3040a08043e487f11c96380416a87f9960e01ec4d747f188320bcc102820104061f1413a8b0714aa26bc435807b254e4a5470b8e1f01af087c06b883c8fdf193c33084f90fde3dc23cec64f0cc2038c27c89eb08320bcc14a82050402107c162809709421fc4003879d0f691ebe3d78e5307063d723dac41905e6193c33084f90846081420f82031e723d241718f351c9e1f243da82dd0716005c52a89af007637923f8c41f058a081410080970942193c33080e309f227ac20c82f3052a1e7479c80ff0f691e763f88f5d1ee21e7473347f18c9e198427c87ef07061ebc72947ef840a07fc1018f4f1e3a395c26b82dd14aa26bc5c389b7005a04646f688151d61038e3f7876f01c6081410188e50c1e3a5c0058df88edf193c20f865708321dba3f7c0e30fde040c102820311ca1fc43face81001637923f8c7f10fe737b40058e868fe30a5410281ff0402107c20581b3058a017404b80bb032a128448f47ef840a080c74b800b11ca37e23f6cc8f134e028c5bf47d396a60b123a4c20503fe13d450140e38c9e107c32b84190e92038c02d8063058a19dc33386a90edf0ea42ea8046889b0cbc17e42718d52063a071c29501c609c42264749852a038c13884190dde0bcc10281ff019611367278e4b082338ec16a827510d64a5410282030016187c2088dcc84e3006c0108dcd001638ea071c4190dde0bcc36382950c9e198404f84ff0cee1dbc071844d008e03041be83a504e20cd43a4845100064dd23a4c4230f2627d2226c64f03fe080432b87d30ba2040c476822b032a00043a440e38cee1b1c2b4844d08aa006c23380e313e91dbe33b864f0cc21bbc04f84ff0d8e07fc100865708321f9c3f681070ad2113422a87790ede1a4c000801b0baa065418582150d36038a3f6c4190c9e1bbc3638661013e) (q (ReplayFast.packedGroup 6 0x814101847700a500ee35b833a80731adc01c833b040a07fc0e580d9007200840db874901960334263803b007a06dc010864f0cae06a41d18047025a174201ec009001a384a01dc42304d20b241028201267a00f401d8f2d1e4a385c78e8f290e5e129c3c2403d8566084a01dc20504024cf416487c3040a080499e824b043e218c42f92d7121e002c01d93af1ee2238c719403b84260acc749403981b2054c20c842300f2107c01c865514d2117410286b703be07fc0e582691d4a092c4c58203005a28ba01cc6b7025203640a98039040a07fc0e5842304d200f435b81df040a080c218803f0a9e25bc2af898d007628da01fc0790cba193c106403d884609a435b81df00f2197432782050402198432b803d007e087499e8431085e085410982b3098a05ac106c54f0ae505ae10281ff040625244ab855f023e25bc4a8830d085100e635b81df01b208140ff81cb08461954134816b007208344fa821c841b07fc10189928073081410189cd152e00e460f416b80f21974327857302d61db49b141df8cba19840948478839b0e8c18d416b87464b0a0a9c0d900163a1206cc20503fe072c6f080d907461b3408380471022166c2e38ded02a637a410281ff0396378416482e7044637e443184cd257501f6327820503fe1984066807d0195054e10281ff0042033406584c70592088c9af848481b303641d1804681b306a432786570ba202846e4800f1ba1029619a844c80f303fc03c81ff04060d3c098875b06360e8c052820d0e8e37f2052c1ff020201e421182050402107c20c80a50012003452c933d1e0502961a7807901fe0c6c1d1820504021d1c004800d1c6e4cf4788408189a61b7203ec2e709f101ee72380131c7501e603c80ff0002020203cc1cd00f601f402480ff00f2011c1be8203069e02042cc801d072e380470f8e171c460b3470d407b81fe01ec00e808080f710441af8411090e01f40248079022e108c10281ff03ea080420f841904060734178826300f637041718de51de6091406c898f12be252c4b88989130e178c1dd816b0c1a0bec16c884d03be054c42a407b890e108c20881cd04c6106417884a900fa012403c804706fa0814101807b1dde377416682d301b23bdc4c4894f007e029423389aa80f708140ff8201053600246f082d3132a2dbc57a807b01b510462438423040a080c00b841100a211dc0e682648953121c03e80111df5121e19780ea859b133c1699311059a21aa10ec0a50f823c9203ec21d000201e40238419083e07fc10080ff032e0ea435a80250cc201f424f864f0a0219c410e800100f2011c20c841f03fe080407f8197064a0ea210ec0ff01010296122824b1e1101f610281ff0832007403384a9019a13bc0e682f280f308140ff8419039a140c03c801d00ce12a43df80cc80f307fc10180790aaa0d3c0984079839a140c07f81ff040601e419a875b014201f470b80091bc101f6281820303fe03fc03c83350eb604c42b880a1090e0c6c1be807d1bca37a4052843f20fe0872052c8a1254a4c4203ec1cd0a06080c32e81ff01fe01e419a875b026215c420c82f10142121c102841f0cc21a7479a8e1f05a6036436389ab08f219ac0528129135a1aac24982c500f91b1e102841905e2080c4a7842308ae00fc363826913111a76281820303fe03fc03c83350eb60284243869d087e10f426b845708ba41fc3638f848d3b03fc19a831b06fa140c050800911424a949888e1a80f3073428180ff03fe080c1a785990eb6028403c84879c020d7e0048dcc80f3106417880a10cba107c330835f08f219ac09480a50d621aac24982c50e0601e43e28e3286bf1064178842f0d3a121c33887030f8a0d7c7964703840a07fc3f646c78cd61a7621780a5891a199a050c2050402066a03cc20503fe080403e88ad0142314403c8b04814302840528bbe8a07193c32b85030ba20e1c2e7450383fe0402208c20504061ed21ecc1ff040201a40cb4307860e37421c1c4b5085d0c1e0048e0484ab4d5c054421d9b9a135c6fc4141840a080c028805308ee0502106c56b1be10676005800f1b91035e43b8268814f19c43b887030d39028e024862e810307fc10180d680fb08140ff819d00fa028c0408973014e2652051c20503fe08044b180a712b901f60ff820100fa028c03d8ace833b067403d8724833b0814100899d010225aa024c19d00921b1c205821d00061ddc106421d833a102c3b78103033a012433c821d000d08363b7819d009219e432781ff0402195c2e7821d032d067610680490d8e193c330841909f20f6417b819d04aa08da0cec4190c9e198410684f907b20bdc363804904a60a5432e8479060e140c21784a108220e0c0ce44119bda10447a743078cba1b1c02482530cc2083423c864f09f20f6410282011cae373472f8e671ca60c1c3e4845d057a4d744e58b3100f638020cecf5d1bf206747c245038832193c330820d09f20f6417b86c70092094c6f28f35033a3d02183c6610e86197423c864f09f2395c6e68e5f1cce398c729845d060d0f660248679040a07fc20f801f07b20332106c049004e19e43638253052a0814100841f08320d34223823b0592083412a8301062e0c543b7800526760df45b382c505ee27ac04b84c70942140c79c8f711ed23db4353c72f0b41140e96c87f48883) (ReplayFast.packedGroup 6 0x21e7198e17040a080420c82031c360bcc16a8a5d129e27cc4db851306121cbc1dd822701dd00d606d800b1b92094c70b8035028200547008143007e38ca01ac079086a108c20c841f01b600b401a80a5076d00fe338873f0cce1ac4051403580fa07fc1008203006a076408a832f06a500d60058dc904a6385c03e81ff0402107c0a080010006005470081c90286383c71981950ce200d4185873f0fa6085a01ac20104062c5c0848a7a805b0814101803f086200b401a800f1b9223942a78086806b00b47028dd10862153c101820511ca01f403c865d0c9e15cc09680be805b07fc1018035005a00c450840878832108c20f8a5900fa01e432e864f0ae6387c2af810a807f00fc0438e05022201f41028203001637244728e1f0abe153c71441118aaa01f410282031c0a002c6e488e51c3e157c0d28e28810f003c004808708560442096ce850abe3a32088c55500fa081410181a51ba23a34472855f1d09021e10281ff0402021c4ae807715b5021e10281ff00fe01cc4bc403f88ae036c03e80790cba193c10281ff0406021c0078009017e374447285731d0a041c21e88a11146151c98d8127066a0c6c1be803f1ce205d40b8859b00fe01cc29e842b12f100fe01f81a90145021e0858db508ae01f403c865d0c9e08140ff81f5040219841018e050016372447285731c3e10f445088a30a8e4c6c0938123066a04240a7810f022225745698adf020e0c6c215874f0a660df456d808715c605c4286877115d6182c2ef8e0f114a19c401f8231117e13fc0f98adc821707fc100820315c228640848e0481b7036c00881058026381206dc423083e10649c1800f1ced031e2d68530817f08140ff820112fa01cc57040bb847e4caa024c2050402027404b805f009102de03387388143193c0ff82010cae011c05f819480fb01e403e84a101421f5409640a180fa128421980c7017601e405b8e3f01423ac432786610cae153c75a827f074e3a7c2e885ad008e09ec06084fb09fe1d1c33993631d85031e03c807d040a0804250809d025902ee03c80a100fa128410282011d52012404e8e0b02d601e403e84a10142012475882050402027470584a71d761c3c761864f0cae10cc2a78eb50b9e16ac06340b780f20284758807d0942081410080b70176036c75d8a9d094e0a9206dc07901423ac405b80bb056e0acc70580111d4102ee03c806500fa128410282010cc2027470584a71d761ab4374828f05ce04a43a140b780f23ac403e84a1040a0804024809d1c16129c75d870f258a1102050c079025a01f42508205040202da01fc105007d01f603c812d00f201f40508eb080fb11ec03e80490176036c08586670d5e1aa41cb805b02a61e9c3d280468217036c03c807d1d5211ec02482050402042c1cb8ac900b63a7c71f81df090222ec402867100f238fc32781ff0402198475f84ff05ae2e1c583816904f1042e024810b00b60e5a06dc1b708f601f4024820500f202ec06d817d1336382c10081a682fb0124327820503fe198432b84c50d521f2c373866702fa0344523870925c9036e0db80bb08f601f403c84370d5e204c03c8e3f08f601f40248ea9040a07fc20c8ea505e20b4c4ca80db16dd06de03c8e0b00fa3aa423d804902d502ee23d807d009201e475481b70176382c0b5807d036e011c03c837d1d863aa448e85ab041906de03e847b0ede01e432781ff0402195c2cd85cf0906041445d8805036e06543ae812c836f01e43b780491d520df40c98277072e382c0b5c29b0c5e3a8203ec47b00f2193c330816b00fa38fc1098ead09f6133c1558ec3036e0b3423d864f0cae0872166c6610cae011c0608d5b050a09ec1cb84c4855701e423d864f0cae06a41d180470ba20aac1978ea1002639ba152d33d1c15084e03c82130b3606dc02383a31d85084e03e80791c7e05ac75d8423083e106424188b3252a123c10986b726c64e740ef866d0ce63a9453485a71d7d084e03c8e3f08f6193c33084190426009c00d8ea51baa0a9475b866d0cce1acc75f84ff05f2134c59782dd047e1f82152c07904962cbc39f8ebe842701e471f847b0c9e19848a484ff0c9e195c33b866708aa15a42e78047050e030203ec07902d63aec10281ff0072019476181b700fa00843a480cd01963afc26382c908fe22cc24793af07fe3ada03ec06508f6084c03e421d83521752109c079002a37540058e6e82d705ac03c8ec3035211ec32786570baa1d1c106ceb50a9e02320efc079099e134c75686731d7d06de03c859b0b6216ac74f8eb5020a0f620b5c07902d63a843e586ad0cce06cc0948079054a0adc0088e0a82d701e41028201267a04b60968e0a82a701e475d8eb11c7e3aa4327866108323afc21b84ff0e820bdc26982d70ab1038e3278423040a07fc3308419040609a4472812f01c504b60078e6e807f07fc100803e81b30804102819b042e4cf4024403980ca00e201fc5c900d6065a01ac20503fe080c4bb8035129100e61028203007200544d29363007e110c029403f840a07fc01c801501960b9c33086550e860b244d284c703961adc03c84230406233c03e823f04ca014c22b80d9007e04b47bd8f291eb23aec97d83e2825b0acc25a86e8807f00fc10f886310b64c4c45c843b1eba27c47aa40d98072041c097403f9e323cb43868f24807b))) (q (ReplayFast.packedGroup 6 0xe0e94b92ec8703135c59782dd10be243c37e417588ce05d2024c4d70d560e0c25a845700921c5a1b6c7cb085e1484372436990d6123c3cc870086c300140a7435f85ae273c51593ae86b71dac1324245869a16ca0e8c24503a23fc2122c245048e40421aac5ff0dae1f421a9c5250c6a19a43a0434b820600b2188c64b0cb215ca049c093085d021635a85430fb64bdc28b808482d319dc0b440dda5861dd43b9867101b9098e3c3866504c61a8a170c6a905c10c3618392c2808f011c03380db09be06ea185c7750ee20fc43504307847a0dbc0ff42fb812e2a2404c42f1869a08aa174c463010d0b8e21881e10a3a036a16cc1290cce19dc23c42cd89be126a0bac45308a205d412a41f781fe07da04fc061013d0b0600e92ac857f1abc2bc872a855707249e042a9803e0ba402042a5803e0ba2044c34d01110a8e083802c851b01740cf425ba6264b5c1b2405584b6015213fc45513a207ca13dc2c115520afa137c1c70aaa052212cc67708aa1de431483f10e2620da0cec19d0e09095e1f680a2820b018408242558c46051a0d6c2a9144e1bb40d685870bf2188c0ba808684a719ac2f2424d8cee0c92116c42b047102b62b784e7089d021635a80db0856170c24e40579252021a02ac66f1546006423b8a27148a015c02a851f100602b404280f68453130c522420d8ce20832113c3a3005f0c64017831a832f067c0cb83c50c9905460a88aa90c3a12ec1c181570866163c2248086805f0da41c68663005d087633d8a2883ab29340ea419181e6025a09eca050875040607f8191027a0402034c069045604b4151421386d60102106c7dd0d5e1c8a0d4c6b50351010e291804301f1042e00c810a805b00b49ba420586f20102101c3c300820e7c16240518a3e0142100c05b10760f3c04b41ff87820fb402041f78cde07d6011834b014b029433341db8376076c047838283e74bdc09581d283e3023c24e409f8d6212dc04f41df899a0b54985412f8a9e04ba0ecc4d705ba09520e8d253049a47ea0e5cfb5036f1d1c7de41b1a25a0a7c81341a98b7612720d3c871108205ca0c8c1010ad601e40c88692833b074431683fd032b1adc35987e682fb0e8418d417b84ae01020bac51502e311c4217414f8a9e053a0b5c2d30e4d05a635a826e829f053c29d4159a606087a016c02d07d5054e016871e829f00b42594147805a168a0a0c02d0bf504be016871c825b00b41c0412b805a1c6208dc02d0f1d02ce01680b2823300b43714111805a190206fc02d01bd02e601680b8821700b41aa4105805a0eb207dc02d0519038e016815881b700b453540d9805a05ea069c02d04590306016877c817f00b406940b1805a1fda057c02d1469029601687ac814700b41b040a1805a096204fc02d045100be016802e812700b4058408f805a02ba043c02d01250106016804080fb118c257842e80f700b40108067089e1c6424f405786b6015c095836d149501e61a7831a80e7019c0474051812203ea024c90f254a135c16b8a7d04ea1cb4367404780ce07da01fc0ff069e07c201ec1d9162d00e635a9392806b1334439402d80720804102802d0336193c0ff8661013e00f4023803500be072c1d18397007e09ec024844709f60142024c02d006a017c04f803d008e00e4188880300e500d601c834d005a00d41008205033601242618535000a027c3b7805b000200f401c807d00f219743278661040601cc043807b11ca014c27d842b0a7a15cc3ec8b670825027e01a802d040208140cd8049098601740d48534807b00e40168201040a066c3278657083217442ea810700e64acc401801900be19e45b3834d05ee08f201cc201040a00b40cd864f0cae106401c809f007a017c0d480a1008e175436686b70ff60be2050c03d03520804102802d033600e404f864f0cc2080c03988e509f6017c1cb865704f60e8c2ea805180a20302043c035028d014601a8201040a00b40cd8423083e106402880131df63b1c2d8937c80a33a1c73885b11d3500f601a802d040208140cd8049098614d40008073006a108c102820300a200f41324039806a00e403d802d040208140cd8049006a130c02d873f0a6901ce01a80731bba004c6e84073806a108c20f8419001a002c9d24039806a00b4100820503360124261864f0cae00fc02d83970a6a00e4039827b008e02842ea40738c9e08140ff86610f7500fe03d8035805a0cbc06c402d805a00d401f800f002239da01fc035020a384a01ac035033a0c1a01ac205040611dc1308058805b01f4102820301b600b401a800f0012374447282531d0a39f405180730aaa00fc74b80871c76029408c8142810f041c05f4073801e00246e882531cfa080c10288e51d0a01f40ff8073010e046c01f80a5002a014c05f8457000a033406584c708f902fe00a88cf0f2e038a052ce971d0a193c10281ff0cc210641018e3b05f2140426b81b112a9021e00780091ba2094c73e8203040a23940438e848147003c0048dd104a639f4101820511ca3a1403e80790cba193c74685730abe01cc043c141002a00fc71d81431d2d01ce03e820503fe0804101811f03b201cc3ff4035806a387c101820511ca37240058e04806b3814716802d01b6081c03e86610016372412980350abe046c08f8e29007e1d0c04381a91c1e0724083812f1c01) (q (ReplayFast.packedGroup 6 0xd56094854f079a1bd41aa8432811b199c1fe808d08a7004c88b430b86160c6a1e0c0eb00f20d3c1e08524811b041c2a782330e36186c0464447835a078e23381e287fb14548d843f1820e4b0c23e85248793444c88e836f22210e0e1be92bc86f701e41a7830a84b315c412c436f85aa13341b44147a39a47b40a391d686d70e0c17f4369891e1b42190c74723890af6009911a84c30b5430f92970b3d087616a84cd043a1e6c3cf87010efe121210ec4cd05aa077c1b4827883ef017c40a412d874604b418c4147853a1e82076c4570e210246048834d01220dac33c8331065e054c437823d07da046a068c34d0cf2009c10e83fd272609ac20e836f06f2065418a40a78f0e19e41a681f701120f2418880d1014e1bda05ec6790ee21dd41e4832101da0c440688146815f1e1c33c8027136a11ac05e856d015e036c1e640af8cf20af4020837b088d02461f8852106d6102c04891df23c214ec8df851706e2474c229826104ba47743978381217e0cbc10b8295071a472415882af015d02461b58517222a024428e453b8bce0daa29ac2d50df1114e4fa836b86d646ba1b8c67704ab11a400d825486d7004c88a42638cee000c12ac25508a5078e33587870252098c351841706d60dc41e48771014e21dc0f187e68a2f145c7e64525825219ac3c3819587920652291c4d705ba0562290c74723c5147600790508a2f002c88a4515820e053a1f8c50f029e476a0cac77107e21ea40ca8794811b1bd404685f50f4a1752283c66b267513d627a8fc68a07170c2dd843102ab11d40aa4501a21a003c82544ff89ea3f1c00c850109fe46e2280c747034a46c227fc4f51f8e006433c834d00462d9c0d2823d22f246dc8d882c927260c9435491af236a1cbc1fe91ad0abe133443f44fb825e069227ac00b221913ce03290b889d7133416a84de82db19e4052c34d0149014e0b6805289cf164c2c7805286eb186c1ba41418c4e0502272c7471fa9137e22e92a90ac50f4e3a3914c860f4514009920282731d1c9344023869a19e40118139060e23820b1c3d1058a1bac0b141c387a6070a19ec55125ed024e030854d09be024c19e82fb0a4610ba049c54d0125137e2e480938d26024c0e9444989be1122270c44b255912ee065862b09f112ce283808f02c50d863978360867b152c19e447381a6176a07ac01508e603d40294399853a4caa1b0c56311ea0e620aac473010d02ce1b092c501660552257c2d50d4d125e30d8623092d0b3603382cc895312f4239842e892b29d49669292835706ac1dd44938abe14fa244d305100a1152243c747210111fe007801100123eaa23ec31b07820c5a238c6b102510cf62df833c88cb408c00890f8873f448400890288733092c345420181e20802023c4b5008e10ca0f5c4bf03d509963e78754817f0dac3f483f3073e099417c8065017d0c369d7872f061a23fa1b9c3990081079e03380b700e613bc2f9849506e6079c2e9420b853a082a1c9c393008111660e4827c88ab4c442ad89be889f135c22c8576888b4d1c5a043b18abe049a1b9c01d01a907fe1b881fe84931ae41b984df089503462c4857280a301b403980b709de070417382490cb601440684095812a025c14a83b084ff134c16b930a81a7000c00284b725ee1f6c06984450dda20e43c6846309d6139c322808681a7000c0698665092609fa0f8c665000a038422787db096e150c22581f0889f19ac226d063001e44aa225c00525ee1f6c2a182b5856a163c224c4ed010d110e335920e88831d1c915443d81fe462221bc24b0c3d10a60058fd6884712dc05b428188ca15d20f6c28103da18ac22a437786ee122220fc62307d613fa20cc4d30102104e3bf93ae86bf0a741af441189a60d7a1ffc2ff252e1afa1fbc00508950fbe001800501e20e9c1f780ca81b30af406c433d8b72021a045c78704a61dd41fb808a826f0fd409b429380b60a4c19e80ae87fb009c33d8a3b08d209561f5825508a10fae0ab89d0854317c408e428f8d660a3a042c0610109074610381d080f713ac03d425981fe0962056c6190541009601280ac82fb040c0be43d98ce613821d6c4f5075901e607f8078879f19dc27943cd8f0e1d4c1e6863087931dd43128770878b148c02680f885c7000c0bac66d02e9078621782e303c2192c3a0412b862204aa1ddc7790ee20ef4188862706eb162c04343738d72150a1a8c747215d0d163a391fc865b1d1c8b843298c46021c2b284f883af033427b81d6863f1e24020429b85360e320d8c1b105360a7481a430d91721a220ebc4e5010d047e1fd83ed0f6104763e586a90d960c341e4875306ea1bfc020403d807a075c08f811d13dd0c3638786a90f961b9c28e875326761a343af42fd8fbe0b8206ec34f0ad603720d2c31f069a19e418640dd85fa1a4c0d2874f01b90966012834f00f219dc12c8666857b0d441a2804083fb0ca41968040834f172c53f88ed074a1d4430987b281d320241c481a6813b0eec016409181ce130c9a182bd01d210cc026809d07961ca202cca45144e11dc0fe86d504c2024402c837314950eee08391910e8e04648cc43b78e8e46621d0c32906860c5a017c103074200ba147c2e700ca0a3c02880ce875b008453043a7802a016c07881ee873f0fcc11282f2872f17140e942b187460ac4366438d8c3e) (ReplayFast.packedGroup 6 0xf841e68797089a11fc0ea9066889b0e0c989847f20c63e6481e855f12b50f4608f83cd07a2126a15ec11f057a03ee19e80fa857b05a422941d5816e13bc25a81d4823f0af408f443f89ae160208fc3cd09c20f8429d83cd023e113421f84ad1052419a256c53b07c2047c00783cd089a10fc35a87fb225d10fe16984d709be12b47cc843f000a03fc0ed903d0bb2419221fc4d705a606d41c1903d26260d7421f80ab007f15540e3803e895b135c1698167001e14f4431890707061bec07f8807095914f626b82d326260d7421d80a900ea0e34976868310d6123c53e444d879a113208fc219023e0f3424d451184963f7a230c2d309ae0e0c989835d087e10ec05480ab0aae00c4288846111524eb40568701091224220f8c1f10ccd14ee126845289c3405c007909c8937416c007912288a70f3417dd05d001e44920d4c86308a503ee03086b50352126c24f85c301f506a603084ed089203ec0d441b585a60e0c26b835d168102d603084b70a86055c0da84e1016a0bea1e6c085079914860068fc488a721c422a43cd879a114c1e8c067064a011c1e8445380260f842798011079a40cc023845303620dac81b438390e2218c16a8383251d0f3610c811f079a146e008801320290f361f083cd09e60044169840b0a362e2442f8013254a167c81a8049206d146e009903289e70044009902a89730c744d8827689230cd40a1411f864a19c408f43138cb2194425b831301910af635a82bc879b0c9433b83cc889700347fd42cd896e0b3422543cd879a0c92229c0b709de07521e6c3cd07fb0044009902c82ab055421743d18d6a0e8c1488391858e0e441e882f9905a1da418a411f80da1ad414886cd05f2105408f87cb058d0f3635a83c9856a0af63ed84b70a86023c0da42b580c21f6c97b854301c20ad2059c0b30d250a6e00b85da84e70194173865a83eb0ff409683c9034b04b428a81f4828f114c8d8412d811a04b40a38013034908ce261870e834b19c488e41478ce246da096c08d025a0af40098679221d04b6048808d046613cc28a829b028e04b40098005099a1a142de82470abe056416482d50d9a4442096c12d00260692096c6650746073403c8769025a1ee402f859b25a6157c008903a834b133488c824722220b5417f815904e6218a0a3c091011a08cc28a84f30536133433291b3034a00142db83e3028e0f3445086cd236a243c24841a581220234119851509e60a6c26681a5028f13cc21a8146853719948d8829b0cf2470214dd1e50536472c28d80130971146e0e6812d0022017c829429b848e133416a83ff06d60a6c08691e7052a414c39684c30dd113ce04684f30cee1482279c6772359119e0e6805f02590f36377836d098614021aac4c306d906960d283a310c601e498983e322f1051e04882330a2a46c404686ef235a133433291ab028e0b54150837d174612841b642bd8cf246a2119c66b011906960e68335025a4ba427940d18e360af4119408d81a21cfc04680d106aa0f3423381a502170d3428d8019047a4e4c0858287030d146e1a68317000608ec05e837904d50c5e1a6831706161d3c21884330a36165423c4355811a069406883550e7e02941f8c34d0a490d560d2835483eb0fc48dc41a5a6c603460d280d107920694068808d03ea114a297c4c3107514963c380bc879b029404642bd8aaa166c96941a581220344292808d034a14ec99d834d16ce0294290800d079a157c2978019047a0b2415e859f10d6004c9539293223914be0098fa88a43004c88941a581224cec068808d034a119c1a68b67014a00347e78019047a0b24297446789f602320d2c0d1011a472c0d28019001a3f2a068c525011a02448bc91ab01a246e40fa83f18e8e46c20fac34d07e21482068c34d16ce4cec8db91b508ce46c405291ad0abe13340fa92930006228411e92a5251a243c1648a2c814b009c06882e30149119e1a683f108cd14be8ea91e723d2167c00684cd10d63f3c2478055275e4792292c023011907d61a681f516ce029418d9179236e007c1be855f089e42e2290c34d034a1e0c961851780320ea420b83ed04d608da27fc34d0399119e27f91b283eb03fc0fa408d811a119c8d444f580ca139609681cc88cf004c88741478a2e46ca046c4f509ca0ff40468091028e119a28ec4310783154420142d1898610ca0a3d33b26c615840a385170a3a03fc15e85210006091c1ff872f0022471c1c0904f05a242f422b80f1078210c228ed33b26c6158428e81468a43004c88e451d8a2e0af428e8525239d147612385208a2f46b48da91ab236e1cbc16a84cd0dfa21fc48382738a5e4aea0a3d1b323ae47ac8e691ed028e0a7416a84cd09424bb43e3842f10d614bc22b827289eb0954272c3fd011a13d428b800d09c9145e28b933b26c6158415e851d07fe14ee00991108a2f00347e843fd8a2e0ff2290c3ff0e5e00442904525848e0e6486192b300224152290d04f238e4acc1c090bc8a3b00347e945178a2a114a235c0f1086200541e0c4e700a50b4626682d086df13341b7932c82eb00840ba408d812202341e084678c720f263a38013223d0f061e0933b08164d8c223801322360f2488e911110d61afa1e6c01321ed0f0699d840b26c646dc8d591b505aa0f048bc8447235a13341b7855f10d6125443f86c304e9))))) (q (q (q (ReplayFast.packedGroup 6 0x4c00880a1015a010c009838b053a45b2021c22b066a0e2c14a903300ba05dc07384c300860262056c069228d0286058806f025a069c050822b066a003428380ad05a6086c09d81a925ae096c10683cd0942291450b9004815b02c4037812d04560cd4006801300221e2c056821b00d2452a056c4d305ba4ba4089839b10c6217c1f4861906ba4b5c48780a9079a1bf428683090fae03bc51f8946814308ac19a83a500d20034009801122ba02b405082d322be04ee14e89b6814300343c592610276028410d9266815b01a40e782d30d7a08ac19a878b03ba088c431885f06ba4a9448780ad04364034114908c839f498c83c82291fed06b65248a1f0e1d0436335810c815b135c2bb89cf14fa02a438083dd0532227c398838e8143135c16e92e90286218c42f855f06ba4a9448780a108be29f4054839b0e02227c4a180ac814301e48cd406f80de041c05040e5881645ba050c1ad00de02c40e780a10026039485390a90b5a07442af92d3048507461ea8005089622cc94a8b8905fe0b2436681d081cb004c07284e922ca091c15e80fd881645a2072c0130b5a039424983d4814303f40068013002206b485482472146028430790ac8143428c33b85c10cce4cec0508261215502867d280a1203503f600980b100de06b40e780fd22ca13a412382bd22d2183c8a842bd89a60b742228b2e81fb004c058806f039e039407e824703da102c33b85c126760af48a541ed8816455a07ec0b100de06b40e780e50026134408b80fc83a303fc85a40fd881606b4037800302ce086493c867706e24d8c0f681d104ce03f20e7c3e10026073c85243e1802600341a3d14f06e23eca0d6c06f020e01bc05881ad068e0f8400990a7002616b4227821b2159113e335936306de4282225c4cd0db90f861a3801321490f56205865e839f004c20581ce868f03fc10d8013001a073c26783471f6a45a48818a4505ba12849b08b40868f004c2d680e5092644220e7d1610aba185c26b8346835b06b4009800d039e3e7a1e6c4d3090106b603780b1035a086c171801322a203948ab41ad801a004c7d981ad229d001e097800681fb086422591a705ea0b4c0e48b5c80df145400980fd214e03f400680131f3e03f40098011016201bc1e6846720290f462508548879b4294850824304831334120838284a34b5c1c1406f81fa004c008806f04a2006c003805f20290946233901c80df03f40098167039e02c485190a1215201bc85583ff0487102c85641cf835a428a086c78704a60f543b840fd8022004c08681cf01f907de12d8862839f119c81840fd8162043407e840d04b606a418340fd881602c4086800d00263ed40098167060e45440d6806f22ca091c07e410d801a004c00881cf021a16b407282430d6e124c3fd81f708ce3e720fbd10903ee40da121c1cf021a0394009840b0b5a133c0f8914a821b043405881cf0022102c128846704850d1e16e83139682136c1f14243a086157c1214251869e0732121d08d09220732086c40b039e02c421a84fd04320bd418980130486004c05891610f16135c16981a904a21184989810d087619fc2958cbb0e9e32ca189c0132285090e15a916083e34aec0d4406f803611a400380e700dd073e2058013002202c40e781f101ca090c272805f206d090e05881f101ca004c121914b22de091c15ec39922e5090e009827122ad07c6009801103e2139402f902e83e3004c0f882430cee0af41898399048e4572189c01322bd0af6006926324ce3fdc93282dd0a720a3e00d890a848749bc939925707fe49c20f8c01304e2453a0e7c00d0022090c07281cf041a0a3c32a81f0851f003422f887125ae0c142508a17148a401a121c0b100260864223914e84834b5c36e420da02606b493d41f1a4ba06b47fe41cf851e401c114908681cb16b4006801101020b7426983b5116607240e792ff252a123c0548b2f25d21bf42898243048203bc072881883bb0a3c8418229200104ee92b81ad1fed047e19a82230592083439585190ebd03f68b3826122d103161d183188167102c89740b1816603f41e6813b016203148d840fd879a04ec08f80fd236102ce2e386b50165075606280fc8277021409d408f811e1f6a0cfc87f047e1cb40ee413b833e03140f8813b033e412c004800f1f8e15ec3cb419f827607c40cf80fd2095067e07e813b03e2003c886413b833e031409d405180a200740ea40c5820617342518067074a031456542b589ae27f40d4419f81fa04ee00881f10026409207ec06b0b9a128c35a819f00d603f409d419f82060e940cf86290f71067e11583a51242067a09dc5cd04560e94003813b033d0a3e336933a83e3149c05841d589de0a3c05b416b89ae113c137816a820b12dc030807d020a1bb407c8346820b018408280d3157a0c4a07dc40b2425038600d801722fd02c608f86b501620ad433340b1879a02c483080e1001e2312070c3cd0162047c830879700123f7a058c11f01f60af408f8067079a1ad41f083d1256e075433381f1008e0384058840b08a7419c007912e81631134377873d0161113623f8f990016409a058c2d50d6a02c481e90650abe1cbc43f84c7093e170c06d850281630b5413682c3000610d40078425036244b42af838d0e5e08fc2d08c7d09420ef424b85730b1a02c20eac067256e) (q (ReplayFast.packedGroup 6 0x3f92059c0430162049c06180b30b6e1094005800f01c6102c21e844b099a069c4598863120e4a9c21d84570df610c43298167000a03fc1d186cd207a0f0415082c9216210648c340e381fe3efa059c127018602c4119855f008616b496980b301c6102c2af92d308a6124c868855f022e147422b83d71142228c94688c9090626cc29840b38086002c05940e38086102c7f240c3800619f402180b10432449407782fb0016045c0818fdb025a03ec205813b242216a486480f10a3a038c22b91ff02b208fc1df84170185056630f88f513e1049e0028043016223147828f01241a040c007812d20c2102c91284cd034e218c438890702460c1c36682cf05924ebc911412385aa4bb4947861f04464ebc37e83af06060ab41c28359059503f61b88fdc81df03fc8bf406381e20efc20b841d03de160c1dc40438246000c00280ef022e018c0ba80430162040c0838011002600342ae9165264a3ed407880fd060e0e8c36682cf03820b242b391690a72131c1ed83f9019a18b439d40fd820e03f417f837110c6069c8a840fd820e03f2091c5150086018c0088013001a40c49598fb481df018c0cf80ef0086048c0098011204604bc956412381ba03be031804301de0044822805b256200347e140ef80c6010c0088013058240c2061c2f3074d018e03180b10466030c09380628187018c05880c3046503960ab84ba818703bc09180c300c605d4021801301ca091c2af85ad25a6102c8a58011001a157c08b90371f76147409d845722e60f5c191829d113a228419a8859254a12e4105414b8866115c250870681cb157c2d692d300260392077c0630296004c07785c10afd03be0b38063029600142938043016203ba0a5c0c300c602c40a58233002605640f6840b06e200347dd4159801a05641b882711f5e0ffc7dc4159848e450430f836b07fe218c14a92d7060a128438791548297030c03181750086004c342914722a6052c307916e829716b40a5861f10c6003496b848309421bb47db414b85aa16b4104827510e24b5c24184a1085e10cc23183cf01b5048e0918063000a149c02180b1002616f40b380ee824f02c4021936302ce001429380ac8247030c03181750162049c091823300261a6413083d4824f018c0ba812300261c2c34c83d504e20ffc36c412380261342089c2b70a5d030e02180b10186004400983a3205e281c14940c38226091c031804301620044009800d0812185c29b9143068e102c2af916105aa0bfc1b5815910c6217c14b829909921354989882b11964a941eb928f08ae116c1c284310a8214c42ce816f024e048c19b814b03f6030c71282ba82771aa41aa411382ea02c4009915c81df4d8c056c6cd05ca0a441d180e3054207f416383150ec60992031c00d002600440318043016203bc05682470276157c08981dd035a4acc2058fba835b157c0ee840b206d04ee0068013008604ec95992dd1f6104ee021800d0026004409d83711f2d04ee0068013002204ea056c00d002600440ba804320664acc7db4063808613d412882bd00860c240088013001a02b40d68063038a4ac47d341ad816204b4130800d00260044021840b03590c260ba804301620c2418e812d00c607149588520863b00440ba804304820c7482392b30a410c76160840b21290c268cf82c1002241f215ec0b10086004400680130225098617f935f08950946128804325ba004c12c846484a3003400980110276010a121c3050259069e98992d703c905d602181a702ea067c08b8003020e0044009800d20623ed40788a2708ee139c20141e5899a04f609e8a74833f004c27441758caa07940d381750486157c1288013001a067c10d866b267601bc7dd425182ea069c0f282430abe086c12885ad25a6004c8a54251834e02c411942438486004c2de83d50b5a19ac1b7424380261a620cfc2d5099a067c0ee41758436010c006866b267601bc0ba4233820604b2106c0130ab907960588409043606c6283806e834f06c403481a683bb0b542668158834f06c40d381dc82eb004c0ba8fb083bb010c0d88063256202c40088013001a05d44738fb31f5e3ed409d8fa70456086c2af833503a206b20e2c2c10389074626682d5091507161d288ed00c607940e283cb067106c632a81b10162010c0a7800d002205d40e8821b03ba3fe4805900f03c313340e7c383039e4c4c09ec4a10279077652292b30942422c83d81cf2121074680192b32109073e1288a7481db08fc07641b181de00340098011016204b4021811302ea04ec120821b035b40dc9598fba82773ec4959902c822740bc9598fb281df010c0088013001a13d4056d02b25663eba037c47703c1010e058806f025a040c02140a18022004c8184043802602c4037812d11da08ac1d2831d066a010c05682470442218c42d92d710b2205c14a90a50142082c0d690aa815b004c05090a904560cd410d851b001a004c8568f9f05aa08a44db829d2155028603490a0808702c4037812d11da08ac19a831d034e0e9400680130022010c123822110c6216c9898859102e0a54050820b01de044c0d8805d22ce3ee41178abd220e02b48aa4113a5ae06b2077c0b122be08cc81740a1834e01a40068013014213cc02e8faf228a08bc55e90fd228202b62af88dc814301a48a14043816201bc096822b066a) (ReplayFast.packedGroup 6 0x30447ee402989ae0b5c01483e309b602a2068c0d124010b3e97a9120858f4ce497f88a111660d9215dc00b2261029e25b883a80d74acc7f34007886a001c15d806b02521aac05342bb800e11ec21a802f0cd6199c19286ab00de0926124829ba262002c7f342498e8e08e62029128836b13b41cb40dda4121d1c90140938cd61e1c1bd400789f601ac003809301ba06d422941db801e419a0dac66b064a041c0da84e10f2e08920ddc00b1fb106d6083849b0a0206ec8fe81b5231506ee16b84d705060e2443584ab06d245ea035c43508f601ac01741ab89ae29f20cbc0050203011c0ed406b80d613ec0cb80230cf20d3408080050006199c11d823d064a02f4355823f059244c4918922b0ef60de4917830d04d6131c26b800f21a641a41fc81d2820319e41928100832f01ac27d878b0cf20d3408080030cce08f411d80bd0d560b2411f877b032e1d1c91041978e8e4894901922323621cbc0c68689117221a2080c34d02da11f428b831a80d713ec0ea810300d6008c33c816d069a0c0400f830b03561d3c9c9843325ee12340cb402f805e41fc28a92170e8e102c90f402f820204cc017920b0376487416a92190a4e1d1c90f8057224e003c005905f1fba4acc09d90cb2436135c24483e48377480490c85270e8e487c02b84e5224e017c05ac00f20bd00be09981010162110408080b1026617bc08080b1026606bc01781010266092405a80b10e8e44c414d81bb001e08e4834429b8162018416741bb8162076c40a829a816b06ec16a80b10e8e02d47f386ab08ba0d849174249820200bc09980b105760b1c3cb82bf04921d1c16fd131059f003c83442c781620b1c036881503b61d1c14d42bb83760b1c35c80b581621d1c7f38009016a41a20ddc0b10e8e0aea097d0c7025e3f62017c101026600bc0dd42cb8abe0ad20ddc0b1088100be05885ef016200bc0d7c747242900be167802f02060b2c16a806b08ba10dc1b084df10c6131c98981bb12b60f5c2aa81af230d0b2e3cb80b1059506be1a781ae859f040c03582cf005f00bc16342cf81620b3c97981db05be0b963a390d285bf135c16a82b50912157c48493af230d0b3e16a82cf1f4211741b084df0c06433a167c2d50162135c26f82cb8e8e3f9a163c0b1057f1d1c9044133820204cc28a920d242e488491282bf219a135c16e806b0206076c91193af121200bc2449202857f488403581030f2e3f7c15f802f24050afe125845d05aa056426f8603244504ce0998515242d04ce09985152419024e25b809325ed04ce08085152362489491082bf219a04cc002806d00c2480c830853d070504ce86684d705ba137c7ef81db102a488c0999182857f48949108067057e3f7c0938239896e4bdc11c85fd07650afe22e824b00124184023922302b2480c35c83c9267d0aee869812f1fcd0a6e86991b9231648bc099c1c9087d04be26b82dd09bd04068f9810103aa47f4003874723e9001e081806b000d04060808133002a3f5c09791f50e8e47f4004808520b104ce080813323ea44843a391fd010a0aea099c067262904068fd91f723e243140808001000604bc8fa81db23f21cbc0998fd7002e45ec2af846f0e8e47bc27291fc820347c48fd90c509ae46a408091f502663f5c14d917b07c6228499c8b410e8e0b2416b91fd0e4247ba14dc0ff05360af689082bb801e4162099c00b224104068f890c509ae47dc083810122f6072409991ef05ae15f402491f8855b06cc8b440f7884e134c16b84210aed014e234801b0aa2014c28f80f6853303340219220852f104c36e42938b620e2441240b3804202ca141c3890aed0a061bb842c84c3442c009918a84a307242d883b4846740a40048fac844b113423f800d00263e5a111c2231f42004c7cf4223801a002c84e420b90c621c430441fb84d208520f7d35f25d107b626985b483bb0a7420841cf85ae106a045c66b011505d63ee8174814b19ec05241638312058a0e2c4b3085d04160b48104815f02bc22340bf844a02fa0d6c2df0725067e33b8280825714cc09541818bee0602021c207008505d633882be82cf1aa41b640fd866a05f207dc1c70519033602180fd244a059c86684d305ba033402b80b104b203ec8c1920303520d7496b80a916820f34014812d00ee05be7ef8abf20c1059e02180cd00ae4b74093d061001e44a208bcfdf0012418207ec60f019b010c906840b244a133402b804301f6033490140fb808602c427a81cd00d2433419a834f025a0b74252839a819b133402b81ce815b096c0d44057808602c402b80ad241602c40219127001603f2056c04300ae02c400292170c02449c007905f081648740058fdd0abe03fc081867d0276486c39780fb019a48049b186cd015a0b2423690ca819b4874001800505aa11bc43f90cb098e147407883db07f20a0c06686271b2903ee0588043242e04ec08180050b3614b407d920126c60e8c36680ad11261cea07dd21d01fe040c001800505aa11bc43f90cb098e147407883db050603343238627047210ac6c740c3846a025a059c4e313a1015e059804300ae1094005837101c5015e05980430c1e015c897837100863eac2e0827104c6448c896845705aa0d8202bc0b30c1e02c4119800b06e2010c061867d089a04ec5418fe30b523e841e7826308c6036c02b40c386e2))) (q (ReplayFast.packedGroup 6 0x760009225000e007490e80372312157c02e90d1099e1d1c91881cd00d20cd422c91b6806f001c1a7803680bb001c27a85ee806f07342f7401d8002489400382270bdd00060008005000e10d4081801d012607d402e84fd006e018c90b90cd058e07245a081ed059247d43668735024214fc5e58555033a1cca031c0370abe0f8c01888a121964ce45a0874705921b3490f405d8206024c0fa80ff000e01744629217099a018c39a86b700ed018e24288b3001e002c95390611fbe10ec22b851c80bb040c04981f5003a001c21a855f07ce00c401781290d6e17b200ec0ff000a001c28284250b6e024c8c084cd00ba112c45992a7016a10ec007918508ae40f421784c3230e1d1c14b931f2315000600380010d6e0074272822700be485c83080091fbe0c24031401d8002001c27a81cd00d2089c01b833503ea00742af803104fa0724865401d844e01a40fa81cd066a13d427f834f230242c48bd81ef089500060038001244e024490b80a923060334866801d23ea09440fa817d066a07dc97440cd800e019495882388153485c2668007086a02a427e90cd004647d416e834f01d601e40be8737024232dc143828503fe04a49798c2d0a224882054c00700ca4ac4160811681230004003843508f6024437981328003001c04980010abe0074054803707c6228494685ed0e8e112c8fe90d303ea03f40a140a9812600042af800700ca4ac4054874725263f9c45088a3251a4c6c22581f502fa0cd436491308153024c2f6401d886a19e4184834d0a4a0c5a000c01d000e024c0548435069e01e40be837d03ea1cdc09080cd000201941448037025200bc018826f26810336003834f02fa07d403c837d01d610d497992b709fa00dc2f6934125a6071c2aa813102ca14ac6ba40a9800e10d433c83f10215024e003843508f61ae40488129005d024600386b9272501de9c980638252018a03ac0b10532485a031d221019a47d201bc4cd09ae432a018c5ad25a500a600f816c803b1d1c8c540078a2a00749038007243a489401480311fca00dc8fd8747246206c401fc057245100de912843d020646dc04490d101fe00c47f28003000a114c28e845707ae22843a392a52462018c1a682a507be05ea014c01d244a481c003921d006e00a48db803f2312022403a90d0807f489401491b70b5a008c8fd803f00eb4acc22940298462434426780292312157c3a3923104560cd418491fb05a6122a014d0d1099e08bc833802923f60b4c16380a900ea01dc4f340898b5a124a01fd0d1099e07c201bc01d00673f94018c00b225d00a648185ee803b001c0149201003a041c3298103240615140fa401d8052007428a9202803b007400380292402133401881f5089616b445992a707c645f403c837d268200fc9694031803a001c0149201099a10d411884fd218e02248f782f505ba00c48be87470abe482448c8142806320541c38079032648242d58cb6803b00a4003801d01a2480a00ec0291fb2001c90084cd011247bc00e917d0e8e157c1f192091142228c453928d26364c1422591ab04560cd4110803302490076014800724023f6404491ef099a02440fa844b0b5a22cc96992a70aaa10ec00e8031006e076486340918052001c900808923de133404890c7025e0b7490283870cd648241b485ab26590226266802322fa1d1c1f1920911424a3422582f1235500a628a8007011213340148093020607d40718f051e0223140d3886310e2241c007906101ee47d40918303244103de26681a7120e07d4001805524420d3433c823d05922fc49d79227272a488a071c4cd089622cc9539295091e0f8c07f80e322f610ec05a86fb2309038e0018055069a19e48c2823d05922fc49d7918b272a461a049c10303ea101c02ec4cd089622cc95383e3084a002c07140298112001c014805d061207848fa405d899a0c2402e81f5089616b445988b7254e20fc1f1824122f601e41be827f218a0b04167905880bb08c4049814900ba03dc0b587470abe074415a83350456434a0b5c0ad216103de26690c522f60f8c45082c7254a4a3407b4149857a052400790f9059642720a4d03d0596405a05aca450cd601bc250933b0e8e12542af918a8127005c473834f00f20e1c1be80b503be05ac2d590d2805308e404484cd000e00a404982bb03ea112c2d688b325a64a9c94a855f08763efc0a4917a85770c0400590f922421d1c2af81d112320aea180cfbf1fae1d1c2af81d112323f9a049c4cd012607d42d692d30aaa007403c824106fa09fc8624149806e187a00ec01d069e01e40a4837d038e4d02049c301012502d686280b523f9024e7d5912109d644ac1c38092860302440058223015a3f5a048c2c1044900a604480070046024401440b58b5609fa014cfab21f200a42a28225044607d400f8176812302440fa85ad25a6002c2af8fbe8123002c3a382f11fcd02260038435242e0c0418280ff0206449c30080910502432c044802f08ee289c1e080b48113040c04882812196003c044905e8503135c16b83128113015490c80ff0006147422b83d7113a22e43a3921f0276486c39789f10d0e08fc3bd84390cf20a040444305a42e0c148c0855f061247cc15a90cb25660c2e82f800f224d0c2600c816c860b10d4011802f224e003c82f8303845201ba180c00705ff) (q (ReplayFast.packedGroup 6 0x1cfc01b4019806e10d400080190162008c90082d3005e19a43ee8787021a1dc42638174804700dc21a802f0cd24d8a00cc03720fe17b2000c001003213ec8668027219200dc5b382e48003006427d80270046000407d402389f600645b3873f01ba006427d8b67069a009c33c80770046000c11d823d0cce41fc16482eb0e2a1cdc04687710e660de42aa804103fa061c1be83c704f21d6443885411082232c36285310a0901de27d801902060c245b3824880470d3423e831b0e7e2d9c01186790f2a0ea43b88733082e0bac2c582370ae60d6c31186970a5101a626782aa80ab0fb40d683a88033145400c40398e8e49d200cc10b002600e402a90a7021600e402a80bd0032004c33c8023069a0c24881823d0aba06fc16484cf058e2d0202ac0bd0026015401183092132429434a855f00621d1c8568b67215d015605e8055002610d43a3810500ee008c1848069272a442c30a8123229904163a3802306122d9c88586150112458a03bc0bd00aa006421a867900460d34034823d0cce0bdc35d83fb07da4e7c39992850e9a0c441de80768073042c05e80130072429c02a84350612045c082819722d2135c0894039802604943a38039215d0496082810b002602f43a384350612045c01c914d0c6e1854091c28122ed02f62078223001a004c09181b70046003400982f1017a10240448fa6824700340098039036d045e35c812900d1042e013800d0026042c02a8fb08217004c034915102162d9c052410b8026042c05286792676428c8ab91532282453c0ee9154821719e40098325014b1d1c8ac40698cf21cfc9b1810a804f009c03480a481f312a407c4113a28a459c8b4835f22c903e626182b70d5a1d0c37440c981f20d9c06441058cea4f1a019c01d0065023e0028543096e023c24e40fd803a44ba07dc01d242503be0088013205d038e01483c0819b00347da40b5838606f40c087b68053154c116401f8052040c05a801e80ef0dd43d94063800247fa02bd1a111c6410200fc3e7003e00a408180a4806b0074912401f848a01dc183807700ae018c014810303ea0334200801f0cf20d3411e82c9031a21c496b840d006a038a031c02900ee018c02b8103003e004c00682a50cf20d340088fb503fa08f418a8357206203c412b83f681c7004c8b440cd802645aa03bc0cd014a01da066c1030051024e00e923080ef09143a3809300ee004c8ac40778e8e01da05ec679011901de12280cd005201dc05e810301fe07d400982610a8a45da066c245012502f690f80ab8026458a054c509090501de3a3807681230044009903680ef00a40318077096e1f6c1668665003e0d3405e823b06f21a6c154820104d501de0148063012601d600880132071018e00f82ed0cea16cc03984ef0d621e040c583ab026d015e000920c80970ccc3ac401d8a2a1bbc031801d00ae01dc8fa804b007601d2025c05700ee47d43778063244e012c90b80a9236203f48668251012102a602b91290dde033203bc0570dde018c00e83e7225201dc00580fb1fbd024612c918280ef1bbc031801d0d724e7202bc6ef003a015c2e0806280af1bbc054404b8dde018c00e8677267d0076377806301c603f400e8469003619dc51d83eb06fe114200ec0ef01c61bbc0258063003a47d490b81e30531007603b86ef00c603bc07e804b01c6007408281e3044a088c055805701223f82055c4d305aa06a40f8835d0b3616b405581f5038e0e94146410581c60bfa07ec6ef00c60dc437780630042067c33b83cf0166021c112855300f503be377804b01de018a07dc0270cf611a451d841f054d03de0e481ce81df0bc405240e38dde018c02581690d6a01f419d81d5020a02c407190c523de0bd416b827123ee41648f786ef23f21cf4161872f053e315a071c6ef00c6012c35a939c81c30954068c7470535012e0549203244e018c06891b10096433416b828310d64bfc33b8259230608e41478b40809702a406891b12406489c03180a523ea0b6c43892d70472017490b804b0bd503460549129019b018c081800f001605ba054c06301031d1c1b8829a80d3040c0b64063806e483404980a9241602048f880cd00d246b42d680d121920ed403181c905f603bc070824e81a31adc27a80570886199a066c037010247c4054920b012648348ff80cd235a16b406890c909a60ed40f881c901dd034601b8093010247c40688057241e04a4354806f00c5034601b912500163f6c00a8037255a0bea066d20b05aa040c11583a5066a033486484d303e20e6c17d859b01f50336081823100c5020601b80a92416024c9069125010247fc35b83a300d2241409a91ad22fe43242d6800f0392417420d805f263d020601b80a92416024c90680cd2192134c16b82f1235a16b4040827f11660df497f8905168245fa066c0930052040c05ac34d054a19e49c981fd062a0e5418f8194815300dc04986b5224a0c941e4800f20b9024e01b81af24190246005801d00ae44aa03dc431150224a41e782e880ef06ec891405d88d209544ee807d00b9018e892800b1fb50176332807a806f1454000401d88524482003c4bf02e100060038001244a0074081843d236e00dc868805d0112487202ec1c5096e114a01bc01d000244bc9128007006e47ec229800b1fca044c037922900ae17ba01bc3e7000d) (ReplayFast.packedGroup 6 0x86410b821503f60de40ae403382ae13e2003c32f007227d41a58033000e0a8c034803913ea0cbc10b834b0066001c025804e80d3085c8a2804b02c900e601c8007009b065c0164039865e086403f89f480670cbc01986db042e05744fa80390066001c197821713ea0d2c025403986f208642f4826880670cbc0a98033000e086401c8217042a00b414a823f01fe065c162816302da057420a818710ea164419a855320fe0bcc05d804d0e8e0e348bb404d8e8e01340e3800f204211243c0404d8442218c415800f21120ec48244033800e00cc36d832f042e05744fa83790432035c15189f5065e085c15c820502a6176c07f834b20fe0d24437837d07da1be41f7811e80974bdc3ed8235009a066a019c2a302920cbc00382a30066085c10a8295047e0e3483f916880670cbc003802d13ea085c002823f052a003c26c810102da20244378a4110d50026193863c800f0a8c10c8007001200cc01cc9f5065e085c025802c8013001c10c8069005a27d41978217001200e4025c2e301de1d540c486ed00950026004837113ea002412e832f042e0a54016800506960a8c3a580f5057201041a4886f06fa2474250842f0866013406140f5814a1d1c0079088801300b410c800905c6012a004c32f13ea086403f86db001101fe10b815d06f2035a004c74700124022025c32f0696012c0fd4069800e0a8c10c802d13ea0d2c19780ff042e0a5403486db02ba0614077807f24d903be1bc879304c501fe090915124ee1d2c0778109022a29ba034c2a300d20dc40a1406993ea00b41a582a30432050c17182690097105c0fc813110dd001e025800700d204e410c89f5065e1b6c10b815d06f20ae4102802d01fe0d2c3a385e9069247448d281fb10de02241f683ef21c901a6003804b0546086493089f5065e1b6c10b815d06f20ae4102926b005a177426e80ff069617a41a481fb10de0df41f683ef00d24382003c04b0432001c19780bb00fe27d419786db042e05741bc82b9040a00b407f834b0e8e43bc2f4834903f621bc1f683ee81af17a40fd407f8226012c19780bb000e08644fa832f0db6085c0ae83790e8e01fc4fa832f0db6085c0ae82b9040a00b407f834b00b21d141a4886f03061e541f6886b07de4a9c85b90f517760f8a065c3490635001e02586db086a0a8c01689f5065e03fc10b80bb02ba0de4003927f22b6143c87383890df2002c16482d52016032c93e400793ea0cbc02586db042e05741bc82b9040a02ec01680ff086a0a8c10c8113000e4a0487982ef019601fe3c381fa800f27d4197804b0db6085c0ae83790572081414a80bb005a086403f81fb000e1a5c34d8691086210bc33380db09421aec0b5812f0b4901fe4fa832f0db6085c0ae83790572081405d802d01fe0d2c15180590e8a0d24437818306fa095c3ca88710df20fbc96b811f0b4a2eec439404b8546012c0b4804f890e003c1e9404b8096013c31d804b009e003c3a3908e809f0a8c845800f22b5012e197834b0546048410c81130176013c03f810f065e085c01680ff069627d43a3911f0c6e42bc8bb85ad0366157c16288f701ae057419f91750096061c0c28765094e154c07a84c51ac5043e3a3903880ff013c089832f042e00b41a5800f01fe1d1c82b9097209216b42af81b3058a23dc0ae8187030a1d9455d810f19c1013e1978217052a0d2c151804f206245ac88b85b1025e01fc074404f865e085c14a89f506960a8c007909320a616c409780e90942042408a842f009e29ba0b7c293001e459a0b6c8f7042d04c61d4841d07520cac098416b85de13dc3f2852882d345140b2c00f20f50526849800f22d5050e842800f22a104f614f84a7095d009601280da826f45040079076826b102c806408388ae020a004c00b001240e2099c40b22c104c61e1820e819719c400a80f10182016c3f180cb07ea0eea097c3890b622472092c55f0a45048e35a8667058a0cfc47b82f881af0b1419f841d01ad015e02b919a823f0b54369411780b612fc0c84057a346133402b4113899a082c98992d70279043603292d4810f067c27883d9010d042e96e92b308f100ce019925e820b125449d90e281f712f40b840f985920a2a077d25923aa1bc407440bb842e085414a80ba81c308a407c40dd8cca065205ec0ef061502460488452811f13cc24d408187fa0bea03bc03701f500fe166808e807747d400fc01f000100ce3a39258803300640198515219900ce00c803b219200dc2058032807700cc00c801d0c1e4342019c2e5003314540198019006a4834339912904aa1012019c019000200cc01d801d23f61abc48b91f0807700041a28033803200cc0d7840b01f500ce28a803b010200748978033240e008c02f81da806702c400e921d007e06a496b803308a6006c37681770942090a01fc2e3007d00ee33985610ce60382011d3630ce6007401d803f09c9006628a8001003247d401180370162485c013c21b0531008e8fa8037086a008c913803704b6009c39f9202804f21c435284b10351008e90b8471005d006600c840b006d006600c80010689006600c8023006e009c23d859b0b5a05e41d2812c804f1f7433886af099e121429f88b30aaa4a549a28253023d008e011847b006e19c4267825b10c621c43a3920905a6115407f8103058e462c5a0808c8047)))) (q (q (ReplayFast.packedGroup 6 0x45ea059c6bd04da025a056c2c90099029608e92448133081c03fc013073d011639f8045004201fc048c043011f004c1e9407f8042001c28a8306808b1cfc0228021000e019e3388561057d016e003808e808b008400386710a2a2184901402781e2016c2d8838901310086010802706e214540604021804e01140338007003219dc1e78021016601fa010c6770e8e01ac99d802080d7001c0494021800e09b416180190042086400e80fd20ce48b4057819f04aa096414f922904ce3f940af9189049605345124067804e011400380190042183c1ec80a30e8e0176003805c808b001c28a8035004e001c00c83ad0a2a11a411c402f803201ac8344027805e009c0488515000e006402280ad02a2019c3a380a0808b001c00c800d0176010c35e80a50026030c03380451f79030e3a3806f081d02ee2388007003202940d980ad8086004c054d1750e8e459a052c0430732091c009832d22c90246054814f014900be0038027003200bc0838091000e006402180ad002618ec2ae40ad800e0064054825b10c621c49bf8209135102a608380a5800e00640218013012b0d44853402f804e00bc0a78007003202460218091014a4542048c00700260062017c027029e001c00c8043005e023400980ad22c5023600990ae80cf001c00c804300b900be00380190e8e00bc00980ad22b500be3a380070032004c853402780ce1454013808d005e010c0068011002603fc081874720723ef407192f6811b00bc2078029014100be01784010103010c01cc013014900be021802f00c2001c081803903e90186009863a807316b40218007002602f404880ff02061d1c0408636805f00bc1068061081e004c01c916880c3010c030402f841a1bbc0818043000e103c05080f1005e004c002916b0b620e2415680950ace068414e80e8805f19c4046402780ce14540178026813302540d0817301d220fc14a88b70151009e0038077004e483420581ae804f001c03b802708161d1c07f81030e6e487c8c5829b00ba0206071846b0866115c1e84027800e01dc90b8081000e009a040c103000e0694040921700ee03fc00180050e6e489c1c4809901c611ac0788929086611d40eb84a1038e1612040c007024d019e28a826d000e0204058806701760b04211833d25ee1f6c2a9844903a604ac045810b022e126407981eb037209ea05dc79700f9020628a808101764acc060c40f008602f60068013036d02ee021800701220282040c0812566026600380770816034400382388103001c03b840b036601f411881a5010202463a3805c8103489c90b816f20c101f60038224805f11ec0038219005e11c403b4061800e020405e805d043a024202ec07505bd014e03084b70fb60f1404c4009801203049c88040805312dc97b87db0aa605540da8028804b01f437689dd08d20174012805281470f3c03fc0db00f500e626682d5007221ac45982750b2e1202026c01501e2016c07292e080734a54953843b01da087a003c2a3000e00e4026832f0f961d5447782a1073a08541bc811a8073001c01c86b501460e8c03f886f13ea198c10940a3800e00e404bc32f010a048c10b4039800e00e435b83a300fe0cbc43782b107e6084c4fa407f86560abc54340398072001c034c32f10ee19ac03f87cf0cce1e9c503804080af0e74065404f812e0f142174039817627d411f802d01fe0cbc10b8009009e001c01c806900fe04640518041067e0dc4437826510ea0cd43b0854104421ecc09b88630b364b5c46580570abe14c205dc0390176450c0058ff68177013c01c8007065e01fc07588ef02a60a8c10c802d13ea07ec002841d140e0d0c1bc82f30f221d5406e87cd0f46199c3b986770aaa0c44194858702820b6406a842f094204148a0800b1fe901a60038039054601a408c816880d30cbc034404f8816001a01cc039000e0cbc10c80bb018607ec0278a0702660df429a40c38432001c197807f0816085c10a82f3005a001411f88ef02a60a8c08c816d067e21bc43a87550aa61d843d985d10a16188430e842f01aa115c87690e902b243aa027c32f000e08640fd8a0706fa1be416a800b026900e601c8007065e102c03f88ef02a60a8c10c8217042a02ec016800505e6013c061811900120dc410182c5067e21bc13288750ec2154c3d985d10c42187406a90ad0226428a061c23f005a001c197840b043207ec503834306f2060c3c8875510d621c42a087a3252a232c3b9861f0aaa031c319404f8432001c197807f0816085c179802d000a0a5405d88ef02a60a8c02781190012080c162833f10de099443a83350ec2154c3d985d10c42187406a89b7001e0b5480f404f865e085411f800711de102c10c81fb140e0d0c1bc81830f221d5443588710a821e8c94a88cb0ee6155430f8531001616b47e94039800e0cbc20582a3007249f410b82d50c2100e6003832f08160a8c03480390232013a01cc32f000e102c151806902320dc4007803880ff0e741a4831480d30a8c003840b0432085c0fd8215052a0d0c11f831506fa01a48a2800b1ff101a613b886b252a187c807800b22d1013e8b3916522d204f48184039a0f642440899084800f0cbc0038039009e0acc08886ad04222a1c18c825f06e5013e19785e90073001c01c832f0012085c15786df008100e6197800702fe) (q (ReplayFast.packedGroup 6 0x3fc081802b000646348dd92330abe002405b80312472102c02840098006019c08191330026003c00591ef20d63fa419789f50096085a001c0670206000c8878009001e4132004c0670206000c0138029001202da014c03f0d6a0c82004c10300ce000c013832108f6040c0158067000646f4887840b025a470c0d3800b10e200247e440038056009c03380ff0052000c019840b009a02dc023805300ba465c22588bb100a04a409d805880a7000c033804d016e011c07f8053001e40fa029c00f00f5013601480330816019c0cb803f0132025c04640338052009c0338103020e00cc2d786c1227e00fc01ec00f20e900ce0148067006600f401f8053227e068c83a403d8066009c01e81a30e8e000c03380ff2332017483a40338006009c03380ff0066065c05b87472332157c01881b324a900ce001802700ce03fc019803d0e8e466402e800f018500f603380b7008e000a019c029004e019c01f80c3001e44fc041913a800700ac013806700f2019c015913501fe463c014802702061e2c2059243009a065c06880cf016e41b405a85ad0176068c019800301b60292001c40b00ce00ac07f918f0006001432482fd0c42186c06a806305e605841f9803c8067034453880330c3a0b82026c067005644d40148027009a16b405b803f010d0136033802b248244d40268087801e41b2026c02b00ce102c921913501fe463c0148027007e02dc05d800b1fd604a402640298056009c03380ff0052463c89a8087016e16b43a3924508161aa492192410176003c836800b1fd601bc026c0d7009a48fc26382c9052d021e033802b0052009c35a807881070a7c0744029804e019c0148047016e1ad4321404780ce1a04013855f006244f42058642805300ac013806701fe00a4007903f008e02dc3a3919908161aa48cb844b1176201402cc059016e465c2669195013a01bc01b919306be167c056804e808f03fc0338029008e009a014c029001e020a014c02b004e019c02e86b10d6a1d1c92a8029018101760138067016e0224005804f004e157c03380b7006203fc081874700ba11ac071814a80bb019c02e8ff08107009c033807b016e1ad4061407b804e157c0338747006241d4205907280a71d1c0134047808e0eda015c37100a6019c015405380ce03fc029868106e201660058fc080a70dc4029400983060d24004405380ce014c899800b1fd1014e03380d3016e009c02985ad0106002c131807b00b10176205805c80f7034c05b80030856130403d808701763fc2041c06701a602dc01380530b5a000c13180590856130403d8087017644f202cc433000619dc1f58103000a154c05180c880a7019c081910f00163f22013c067011e041c89c802701ba041c89c86db001e41c2013c0670116023c07281072272040c02c931325ae002c0078fef20e20dc491e8027249e079405b804b014e014a013c10722721a7c0058fef013e102c05b925104b6009c027405980ce041c045808f22721a7c072823f249a004c01d80ff10e2003c00590711fde0dc402c923d2496020c927840b24a2175c4044083920e23cc07f872f13e2020c0d584570782013a072c107227227d406ec0130075023e08380548117019c083923700ab015400f4067820e001c0108067060d00a60818107000a1f6c97b833d005212642a984790892074c0f9808a80cf019c0218021011d019e0108007020e00749018067240d035e07f81030006001441983db25c207a417940cf8366039c26180d7248a14543a3923c805708cc01580ce81af1aa4333868f02cd034607d84bd0816059a067c00f1f35032e89a801323e1031e007913881871d1c83a40c18502013a05dc0f7009d02de05b913700163fb205bc0bb23e60a8c05b92468177004c89b40b7a26e02dc007906e816f046431f408391f623cc21984310942020a057c03723e1018e20b82f2808b011403140798e8e4912027c04f21aa145486c874721be01e405b90d680f3145486c874721be02bc03c90db0cd64cec05d40af8a2a43643a3840b21bd01e628a90d90e8e437c21a90dd21aa11ec3b3851521b201e41d28395073a42ec22588b3254e0f8c8598a431f4602bc0204079a1aa145486c80792166157c1f192d30062228c2cd90bb2636040c476822b142a015c19a83b1038e06641e58040816f427c04280b68177102c03780c11f45013e027851521b209c405d404f8a2a4364061801906960cbc01689f5042e00143a390df01de09942e0875704c61ca4162842b009d030e00683711f450306005909e80d301a419785e881771d1c86f40b7801e4062059c00700860062024c049246500ae015800b046502be20b801701fe0d040ad81450c0a04fa046c01d23f50156198832f00aa4e7c08d834d10dd0156197821706960cc40a9834d0cf221bc11e83c300a901b600f91ee80bb02cc7f9402580d6023402e802500d602ac03580af0a2a004c036917122ee11a416e84d301ce14e4054402580d6004c05b801b08e6009205bc06d00d502be00380ae816700847ff4073802601b6021800d1f7901463a3923a8093001c8ff804324bd005617381c100920144277807303ce0054265404980da014405b84ef00e60b9c1398325002a1eac29480cf0dc20d4a023c24d231e02cc8ca80472166012420591968167021481f80b30022) (ReplayFast.packedGroup 5 0x2400b8247008600448bb916b22b2049488540118002001c07e8247000a010c3a3916922a20e04070872f0151001600380fd0022010c0024009802200040218047000b0014818400380ca00ca000c00302a60002001c0010012000a000c00307ce0002001c02b004e006c21a840b009e000c197807f015d00ae28a80150055014620580268037006c02987470b82007200dc01500a6145401d80570036014202bc0150a2a00ec023801120e1014e28a923d004e44d4001808680a300347f740038006119a027c003018900be001802e809b000c02b404b80060432023c003049d00fe00183a0807b000c27a403380064ac2018c003126100b600192dc8053000c55e40278e8e0072012c0b30049008e2078238803b005401491fc802b000c016400ba41a001c91e40098012085c199867901b1002633c82af01b100163a380748007002c0018009008600143a380130c6d002e00180ff020e001400991028013000c002808f00261a02001c003000e001404780ff0012008c1db4003800a000c07f801d0e7e4622004c005011e03fc0839191000e1412002c003020e002c0028009000e009c01a80150031009e00180050d72002c083803f01410026005808f020e44e406e8003000a1ae4005808f020e037c01340058016023c0018107000a001c00480b9004f031c8384009811e002c0028007020e00249278003016e009c081804f039200c483885e10c0e1b0418780f9083500c600380c6800b023c002800b020e00ae01d800f802644e2002c00b020e002401a802b0016041c2078005020e002c00780a1002608a42b3400f8d7a01ba002c043004e002c0018103020e0014050840f0026003c8b5855d0ace45a48a8916504a2133485380ad0a7100ae083800b001200d41b8840e804f002c0838103011e470400381468017040c013802b001600c40fa400b8056009c005803180060e8c002829126c61adc0cb80850721002e013800b011e02dc01880330a8a032a019c00b011e0024013808d002644f2018c02b0b82000a015c747001600240478027011a00a6009913e804f1d1c001808f00460cbc303800b007a44fa011c9f500060444004800526c61b341d1886f00d202fa005c0090006041c00280070e8e002c03b802300d5002e02180270e8e02ac01486650e8e002c0048043002601cc8bb8255005500a6014800b00861d1c004801322ee063c015c545010100a60218061004f1d1c003800900061ae4058803f00ea024a007c2d10986208c15b83630135002e003810303ea040c00480070016000c35c80b1007e1d1c0089056801700748db40098e7e000e047802700ce))) (q (ReplayFast.packedGroup 3 0x1c01180bd0e8e00ba009c515002e004c00a804500d9005e00a8515002601b400c802d00b5004e28a8207060e1454103801f0122003e0098515001d004e3a3801d007e01340fe80310081002e28a800b002a007c065400b8042145410c800b24b21d1c024400b801600040038011035e000400880390017145400082190802002a008c03d0165002628a8054800b004c00487470a2a000400380fd000a45943358b0f00de0332004c001000e03f4021800522e219ac587806f00e5001628a8001000e03f400680430012001402f802903950026000800701fa003402181cb0002001c07e804300060254000800701fa) (q (ReplayFast.packedGroup 2 0x2400780150002008428a803b00120234004805080070084000c0030026001400380010006012c009400180021d1c01240078026452400140058026000c8a485150002001c00280348007004c00080070006006439f80048007004c00180010016001c39f800d006d000e28a80130002000c03e80710022) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43455 : (runProg 6 (evenMask 217) (s43455,get4 s43455 0) p43455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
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
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h74 h88 h89 h98 h122 h123
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u114 := (R u122 (R u113 (R u98 Z2556 98) 113) 122)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s43455 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3324,Z6848,(R u65 Z24 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4916,Z7504,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1627 32),Z5339,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2389 112),Z6030,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z267,Z3566,Z6981,Z267⟩,⟨Z1077,Z5001,Z7829,Z1077⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5501,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2646,(R Z6186 u74 74),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z447 65),Z3820,(R Z7180 u74 74),(R u65 Z447 65)⟩,⟨(R u32 Z1215 32),Z5103,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2028,Z5704,Z2028,Z2028⟩,⟨(R (R Z2813 u51 51) u53 53),Z6373,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z651,Z4780,Z7312,Z651⟩,⟨Z1475,Z5224,Z1475,Z1475⟩,⟨(R u48 Z2259 48),Z5830,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3075 u58 58) u59 59),Z6652,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3397,Z6900,(R u65 Z127 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4935,Z7546,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1651 96),Z5377,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2431 112),Z6068,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z308,Z3645,(R Z7041 u74 74),Z308⟩,⟨Z1114,Z5020,Z1114,Z1114⟩,⟨Z1924,Z5543,Z1924,Z1924⟩,⟨(R Z2677 u114 114),Z6238,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3861,(R Z7202 u74 74),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1330 u25 25) u58 58),Z5140,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R u112 Z2073 112),Z5739,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2834,Z6422,Z2834,Z2834⟩⟩,⟨⟨Z671,Z4808,Z7338,Z671⟩,⟨(R u89 Z1509 89),Z5253,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2305,Z5862,Z2305,Z2305⟩,⟨Z3133,Z6734,Z3133,Z3133⟩⟩⟩,⟨⟨⟨Z173,Z3447,Z6920,Z173⟩,⟨Z990,Z4951,Z7600,Z990⟩,⟨Z1796,Z5410,Z1796,Z1796⟩,⟨(R u48 Z2467 48),Z6108,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z342,Z3675,Z7075,Z342⟩,⟨(R Z1143 u88 88),Z5050,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u98 Z1968 98),Z5573,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2749,Z6280,Z2749,Z2749⟩⟩,⟨⟨Z560,Z3883,(R Z7229 u74 74),Z560⟩,⟨(R u89 Z1389 89),Z5168,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2136,Z5774,Z2136,Z2136⟩,⟨(R Z2890 u88 88),Z6470,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z720 u74 74),Z4850,Z7416,(R Z720 u74 74)⟩,⟨(R u96 Z1546 96),Z5280,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2334,Z5907,Z2334,Z2334⟩,⟨(R Z3179 u58 58),Z6766,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3503,Z6952,(R u65 Z227 65)⟩,⟨Z1031,Z4977,Z7660,Z1031⟩,⟨(R Z1844 u34 34),Z5456,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u112 Z2485 112),Z6148,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z365,Z3756,Z7111,Z365⟩,⟨Z1186,Z5067,Z1186,Z1186⟩,⟨Z2009,Z5638,Z2009,Z2009⟩,⟨Z2776,Z6328,Z2776,Z2776⟩⟩,⟨⟨(R Z614 u74 74),Z4753,(R Z7268 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1426 32),Z5196,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2210 u59 59),Z5795,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u123 Z3032 123),Z6598,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z748,Z4894,Z7464,Z748⟩,⟨(R u32 Z1578 32),Z5308,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2351 48),Z5978,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u123 Z3250 123),Z6800,(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3333,Z6855,(R u2 (R u1 Z36 1) 2)⟩,⟨(R u2 Z895 2),Z4923,Z7511,(R u2 Z895 2)⟩,⟨(R u32 Z1633 32),Z5359,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2403 48),(R Z6036 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z282,Z3594,Z7008,Z282⟩,⟨Z1088,Z5006,Z1088,Z1088⟩,⟨Z1900,Z5506,Z1900,Z1900⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6203 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u2 Z470 2),Z3825,(R Z7184 u74 74),(R u2 Z470 2)⟩,⟨(R u32 Z1221 32),Z5110,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),Z5713,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2819,Z6378,Z2819,Z2819⟩⟩,⟨⟨Z656,Z4785,Z7316,Z656⟩,⟨Z1486,Z5229,Z1486,Z1486⟩,⟨(R u112 Z2273 112),Z5834,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u123 (R u122 Z3082 122) 123),Z6670,(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩⟩,⟨⟨⟨Z139,Z3427,(R Z6904 u74 74),Z139⟩,⟨Z969,Z4939,Z7553,Z969⟩,⟨(R u96 (R Z1658 u88 88) 96),Z5387,(R u96 (R Z1658 u88 88) 96),(R u96 (R Z1658 u88 88) 96)⟩,⟨(R u112 Z2435 112),Z6074,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3652,(R Z7047 u74 74),(R (R Z323 u3 3) u5 5)⟩,⟨Z1119,Z5028,Z1119,Z1119⟩,⟨(R Z1946 u34 34),Z5550,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2712 113),Z6246,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z539,Z3866,(R Z7208 u74 74),Z539⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5144,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨Z2084,Z5744,Z2084,Z2084⟩,⟨Z2838,Z6430,Z2838,Z2838⟩⟩,⟨⟨Z679,Z4815,Z7398,Z679⟩,⟨Z1516,Z5260,Z1516,Z1516⟩,⟨Z2311,Z5866,Z2311,Z2311⟩,⟨Z3146,(R Z6749 u74 74),Z3146,Z3146⟩⟩⟩,⟨⟨⟨Z184,Z3454,Z6931,Z184⟩,⟨Z996,Z4965,Z7611,Z996⟩,⟨Z1801,Z5415,Z1801,Z1801⟩,⟨(R u112 Z2473 112),Z6116,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z346,Z3703,Z7086,Z346⟩,⟨Z1148,Z5055,Z1148,Z1148⟩,⟨Z1983,Z5577,Z1983,Z1983⟩,⟨(R (R Z2756 u50 50) u53 53),Z6296,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z564,Z4734,(R Z7233 u74 74),Z564⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5178,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨(R (R Z2162 u34 34) u58 58),Z5778,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59),Z6478,(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59),(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59)⟩⟩,⟨⟨Z735,Z4858,Z7426,Z735⟩,⟨(R u96 Z1556 96),Z5286,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,Z5954,Z2339,Z2339⟩,⟨(R Z3184 u58 58),Z6780,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3517,Z6958,(R u65 Z237 65)⟩,⟨(R Z1040 u88 88),Z4982,Z7666,(R Z1040 u88 88)⟩,⟨(R u98 Z1848 98),Z5470,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2602 113),Z6156,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z375,Z3761,Z7146,Z375⟩,⟨Z1191,Z5071,Z1191,Z1191⟩,⟨Z2015,Z5658,Z2015,Z2015⟩,⟨(R Z2783 u114 114),Z6336,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z621,Z4759,(R Z7274 u74 74),Z621⟩,⟨(R u96 Z1440 96),Z5200,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u123 Z2229 123),Z5810,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u123 Z3043 123),Z6606,(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨Z770,Z4901,Z7470,Z770⟩,⟨(R u32 Z1582 32),Z5313,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2361 48),Z5994,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3264,Z6806,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3341,Z6870,(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R Z931 u81 81) u114 114),Z4927,Z7534,(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1640 32),Z5364,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2407 48),Z6044,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z289,Z3615,Z7018,Z289⟩,⟨(R Z1093 u81 81),Z5012,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1907,Z5532,Z1907,Z1907⟩,⟨Z2663,(R Z6212 u74 74),Z2663,Z2663⟩⟩,⟨⟨(R u2 Z474 2),Z3829,(R Z7190 u74 74),(R u2 Z474 2)⟩,⟨(R u89 Z1292 89),Z5116,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u48 Z2048 48),Z5723,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2823,Z6398,Z2823,Z2823⟩⟩,⟨⟨Z660,Z4795,Z7325,Z660⟩,⟨Z1490,Z5233,Z1490,Z1490⟩,⟨(R u112 Z2280 112),Z5849,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3109,Z6688,Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3433,(R Z6910 u74 74),(R u2 Z154 2)⟩,⟨Z979,Z4943,Z7563,Z979⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5394,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2457 48),Z6084,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z331,Z3661,Z7054,Z331⟩,⟨Z1127,Z5032,Z1127,Z1127⟩,⟨Z1954,Z5558,Z1954,Z1954⟩,⟨(R u113 Z2719 113),Z6262,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z546,Z3875,(R Z7214 u74 74),Z546⟩,⟨(R u122 Z1348 122),Z5149,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5749,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2843,Z6446,Z2843,Z2843⟩⟩,⟨⟨Z693,Z4820,Z7404,Z693⟩,⟨(R u32 Z1522 32),Z5264,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2315,Z5871,Z2315,Z2315⟩,⟨(R Z3153 u121 121),(R Z6755 u74 74),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3460,Z6938,(R Z188 u66 66)⟩,⟨Z1017,Z4969,Z7617,Z1017⟩,⟨(R Z1814 u97 97),Z5422,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2477 112),Z6124,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z350,Z3715,Z7091,Z350⟩,⟨Z1159,Z5059,Z1159,Z1159⟩,⟨Z1992,Z5582,Z1992,Z1992⟩,⟨Z2762,Z6304,Z2762,Z2762⟩⟩,⟨⟨Z574,Z4739,(R Z7258 u74 74),Z574⟩,⟨(R u123 Z1404 123),Z5186,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u122 (R u98 Z2176 98) 122),Z5783,(R u122 (R u98 Z2176 98) 122),(R u122 (R u98 Z2176 98) 122)⟩,⟨(R u122 Z2991 122),Z6572,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z739,Z4868,Z7433,Z739⟩,⟨(R u96 Z1560 96),Z5291,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2343,(R Z5962 u74 74),Z2343,Z2343⟩,⟨Z3208,Z6787,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z247,Z3524,Z6964,Z247⟩,⟨(R (R Z1063 u5 5) u17 17),Z4991,Z7771,(R (R Z1063 u5 5) u17 17)⟩,⟨(R u98 Z1856 98),Z5477,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u123 (R u113 Z2612 113) 123),(R Z6174 u74 74),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨Z380,Z3793,Z7154,Z380⟩,⟨(R Z1195 u88 88),Z5083,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2020,Z5679,Z2020,Z2020⟩,⟨Z2795,Z6352,Z2795,Z2795⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4768,(R Z7282 u74 74),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1450 96),Z5211,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u123 Z2235 123),Z5815,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u123 (R Z3047 u121 121) 123),Z6614,(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨Z774,Z4905,Z7492,Z774⟩,⟨(R u96 Z1602 96),Z5329,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2375 112),Z6002,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6814,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3392,Z6888,(R u65 Z117 65)⟩,⟨Z936,Z4931,Z7540,Z936⟩,⟨(R u96 Z1646 96),Z5372,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2411 48),Z6052,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z296 u66 66),Z3619,(R Z7037 u74 74),(R Z296 u66 66)⟩,⟨Z1100,Z5016,Z1100,Z1100⟩,⟨(R Z1919 u97 97),Z5538,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2673,(R Z6220 u74 74),Z2673,Z2673⟩⟩,⟨⟨Z518,Z3854,(R Z7196 u74 74),Z518⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z5133,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨(R u112 Z2064 112),Z5730,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2830,Z6414,Z2830,Z2830⟩⟩,⟨⟨Z667,Z4802,Z7331,Z667⟩,⟨(R u89 Z1503 89),Z5241,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2287 112),Z5856,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u57 Z3117 57),Z6717,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨Z158,Z3439,(R Z6916 u74 74),Z158⟩,⟨(R Z985 u81 81),Z4947,Z7574,(R Z985 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5405,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2462 48),Z6100,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z335,Z3668,Z7068,Z335⟩,⟨Z1138,Z5036,Z1138,Z1138⟩,⟨Z1959,Z5562,Z1959,Z1959⟩,⟨(R u113 Z2726 113),Z6272,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z551,Z3879,(R Z7220 u74 74),Z551⟩,⟨Z1377,Z5160,Z1377,Z1377⟩,⟨(R (R Z2130 u97 97) u121 121),Z5763,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2865,Z6462,Z2865,Z2865⟩⟩,⟨⟨Z705,Z4827,Z7410,Z705⟩,⟨(R u32 Z1532 32),Z5268,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2326,(R Z5887 u74 74),Z2326,Z2326⟩,⟨(R Z3157 u121 121),(R Z6759 u74 74),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3488,Z6946,(R Z193 u66 66)⟩,⟨Z1024,Z4973,Z7653,Z1024⟩,⟨Z1824,Z5429,Z1824,Z1824⟩,⟨(R u112 Z2481 112),Z6140,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z354,Z3733,Z7100,Z354⟩,⟨Z1165,Z5063,Z1165,Z1165⟩,⟨Z1997,Z5586,Z1997,Z1997⟩,⟨Z2769,Z6320,Z2769,Z2769⟩⟩,⟨⟨Z591,Z4746,(R Z7264 u74 74),Z591⟩,⟨(R u32 Z1418 32),Z5192,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2193,Z5788,Z2193,Z2193⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),Z6582,(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z743,Z4875,Z7460,Z743⟩,⟨(R u32 Z1574 32),Z5304,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2347,Z5970,Z2347,Z2347⟩,⟨Z3235,Z6794,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z261,Z3531,Z6974,Z261⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4995,Z7783,(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1869,Z5484,Z1869,Z1869⟩,⟨(R u123 (R u113 Z2616 113) 123),(R Z6179 u74 74),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨(R Z404 u88 88),Z3811,(R Z7174 u74 74),(R Z404 u88 88)⟩,⟨(R Z1199 u88 88),Z5093,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2024,Z5698,Z2024,Z2024⟩,⟨(R (R Z2808 u51 51) u53 53),Z6368,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z646,Z4775,Z7293,Z646⟩,⟨(R u96 Z1457 96),Z5220,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),Z5826,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u123 (R Z3051 u121 121) 123),Z6632,(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4911,Z7496,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1606 96),Z5335,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2385 112),Z6014,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6822,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3326,Z6849,(R u65 Z25 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4920,Z7505,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1628 32),Z5342,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2390 112),Z6032,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z276,Z3572,Z7001,Z276⟩,⟨Z1078,Z5002,Z1078,Z1078⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5502,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2647,(R Z6188 u74 74),Z2647,Z2647⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3821,(R Z7181 u74 74),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u32 Z1216 32),Z5104,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2029,Z5706,Z2029,Z2029⟩,⟨Z2815,Z6374,Z2815,Z2815⟩⟩,⟨⟨Z652,Z4782,Z7313,Z652⟩,⟨Z1476,Z5225,Z1476,Z1476⟩,⟨(R u48 Z2260 48),Z5831,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3077 u59 59),Z6656,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3399,(R Z6901 u74 74),(R u65 Z128 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4936,Z7547,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1653 96),Z5379,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),Z6070,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z309,Z3647,(R Z7044 u74 74),Z309⟩,⟨Z1115,Z5021,Z1115,Z1115⟩,⟨Z1927,Z5545,Z1927,Z1927⟩,⟨(R Z2678 u114 114),Z6240,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3862,(R Z7203 u74 74),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1332 u25 25) u58 58),Z5141,(R (R Z1332 u25 25) u58 58),(R (R Z1332 u25 25) u58 58)⟩,⟨(R u112 Z2074 112),Z5741,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2835,Z6424,Z2835,Z2835⟩⟩,⟨⟨Z676,Z4811,Z7339,Z676⟩,⟨(R u89 Z1510 89),Z5257,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2306,Z5863,Z2306,Z2306⟩,⟨Z3135,Z6735,Z3135,Z3135⟩⟩⟩,⟨⟨⟨Z174,Z3449,Z6924,Z174⟩,⟨Z991,Z4956,Z7601,Z991⟩,⟨Z1797,Z5412,Z1797,Z1797⟩,⟨(R u48 Z2468 48),Z6110,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z343,Z3677,Z7078,Z343⟩,⟨(R Z1144 u88 88),Z5051,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u98 Z1969 98),Z5574,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2750,Z6290,Z2750,Z2750⟩⟩,⟨⟨Z561,Z3884,(R Z7230 u74 74),Z561⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5171,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R Z2158 u34 34),Z5775,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z2891 u88 88),Z6472,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z721,Z4851,Z7419,Z721⟩,⟨(R u96 Z1547 96),Z5281,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2335,Z5934,Z2335,Z2335⟩,⟨(R Z3180 u58 58),Z6772,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3505,Z6953,(R u65 Z231 65)⟩,⟨(R Z1036 u88 88),Z4978,Z7661,(R Z1036 u88 88)⟩,⟨(R u98 Z1845 98),Z5459,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2487 112),Z6150,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z366,Z3758,Z7114,Z366⟩,⟨Z1187,Z5068,Z1187,Z1187⟩,⟨Z2010,Z5646,Z2010,Z2010⟩,⟨Z2780,Z6330,Z2780,Z2780⟩⟩,⟨⟨Z616,Z4754,(R Z7271 u74 74),Z616⟩,⟨(R u32 Z1430 32),Z5197,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2212 u59 59),Z5802,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u123 Z3034 123),Z6600,(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨Z749,Z4896,Z7467,Z749⟩,⟨(R u32 Z1579 32),Z5309,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2352 48),Z5980,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u123 Z3255 123),Z6801,(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3335,Z6856,(R u2 (R u1 Z37 1) 2)⟩,⟨(R (R Z905 u17 17) u50 50),Z4924,Z7531,(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1635 32),Z5360,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2404 48),Z6038,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z283,Z3595,Z7009,Z283⟩,⟨(R Z1089 u81 81),Z5007,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1901,Z5507,Z1901,Z1901⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6204 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z471,Z3826,(R Z7187 u74 74),Z471⟩,⟨(R u89 Z1281 89),Z5111,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2044 48),Z5714,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2820,Z6380,Z2820,Z2820⟩⟩,⟨⟨Z657,Z4789,Z7319,Z657⟩,⟨(R Z1487 u25 25),Z5230,(R Z1487 u25 25),(R Z1487 u25 25)⟩,⟨(R u112 Z2274 112),Z5836,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3105,Z6672,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z141,Z3428,(R Z6905 u74 74),Z141⟩,⟨Z970,Z4940,Z7556,Z970⟩,⟨(R u98 Z1749 98),Z5389,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2436 112),Z6076,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3656,(R Z7048 u74 74),(R (R Z326 u3 3) u5 5)⟩,⟨Z1120,Z5029,Z1120,Z1120⟩,⟨Z1948,Z5551,Z1948,Z1948⟩,⟨(R u113 Z2713 113),Z6248,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z541,Z3868,(R Z7209 u74 74),Z541⟩,⟨(R u89 Z1338 89),Z5145,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u57 Z2086 57),Z5745,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2839,Z6432,Z2839,Z2839⟩⟩,⟨⟨Z680,Z4816,Z7399,Z680⟩,⟨Z1519,Z5261,Z1519,Z1519⟩,⟨Z2312,Z5868,Z2312,Z2312⟩,⟨Z3147,(R Z6750 u74 74),Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z185,Z3455,Z6932,Z185⟩,⟨Z999,Z4966,Z7612,Z999⟩,⟨Z1809,Z5416,Z1809,Z1809⟩,⟨(R u112 Z2474 112),Z6118,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z347,Z3704,Z7087,Z347⟩,⟨Z1149,Z5056,Z1149,Z1149⟩,⟨Z1988,Z5579,Z1988,Z1988⟩,⟨(R (R Z2757 u50 50) u53 53),Z6298,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z565,Z4735,(R Z7234 u74 74),Z565⟩,⟨(R u89 Z1400 89),Z5183,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u98 Z2164 98),Z5779,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u122 Z2984 122),Z6480,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z736,Z4860,Z7427,Z736⟩,⟨(R u96 Z1557 96),Z5287,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2340,Z5956,Z2340,Z2340⟩,⟨(R u122 Z3189 122),Z6781,(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3519,Z6959,(R u65 Z238 65)⟩,⟨(R Z1041 u88 88),Z4983,Z7672,(R Z1041 u88 88)⟩,⟨Z1850,Z5472,Z1850,Z1850⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6166,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨Z377,Z3762,Z7147,Z377⟩,⟨Z1192,Z5072,Z1192,Z1192⟩,⟨Z2016,Z5668,Z2016,Z2016⟩,⟨(R Z2785 u114 114),Z6346,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z622,Z4760,(R Z7277 u74 74),Z622⟩,⟨(R u96 Z1444 96),Z5203,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u123 Z2231 123),Z5811,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u123 Z3044 123),Z6608,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z771,Z4902,Z7474,Z771⟩,⟨(R u96 Z1599 96),Z5322,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2362 48),Z5996,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6809,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3384,Z6874,(R u2 (R u1 Z43 1) 2)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4928,Z7535,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1642 32),Z5368,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2408 48),Z6046,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z293,Z3616,Z7021,Z293⟩,⟨(R Z1094 u81 81),Z5013,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1911,Z5533,Z1911,Z1911⟩,⟨Z2664,(R Z6214 u74 74),Z2664,Z2664⟩⟩,⟨⟨Z475,Z3830,(R Z7193 u74 74),Z475⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5122,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u48 Z2050 48),Z5724,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2827,Z6400,Z2827,Z2827⟩⟩,⟨⟨Z664,Z4798,Z7326,Z664⟩,⟨(R u89 Z1497 89),Z5234,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2281 112),Z5852,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u57 Z3111 57),Z6698,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u2 Z155 2),Z3434,(R Z6911 u74 74),(R u2 Z155 2)⟩,⟨Z981,Z4944,Z7569,Z981⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5395,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2458 48),Z6086,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z332,Z3663,Z7055,Z332⟩,⟨Z1128,Z5033,Z1128,Z1128⟩,⟨(R u98 Z1955 98),Z5559,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u113 Z2720 113),Z6264,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z547,Z3876,(R Z7215 u74 74),Z547⟩,⟨(R u122 Z1351 122),Z5152,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2110,Z5751,Z2110,Z2110⟩,⟨Z2844,Z6448,Z2844,Z2844⟩⟩,⟨⟨Z694,Z4821,Z7405,Z694⟩,⟨(R u32 Z1523 32),Z5265,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2316,Z5872,Z2316,Z2316⟩,⟨(R Z3154 u121 121),(R Z6756 u74 74),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3462,Z6939,(R Z189 u66 66)⟩,⟨Z1018,Z4970,Z7619,Z1018⟩,⟨(R Z1815 u97 97),Z5423,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2478 112),Z6134,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z351,Z3716,Z7094,Z351⟩,⟨Z1160,Z5060,Z1160,Z1160⟩,⟨Z1993,Z5583,Z1993,Z1993⟩,⟨Z2763,Z6314,Z2763,Z2763⟩⟩,⟨⟨Z579,Z4740,(R Z7259 u74 74),Z579⟩,⟨(R u123 Z1406 123),Z5188,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u122 (R u98 Z2179 98) 122),Z5784,(R u122 (R u98 Z2179 98) 122),(R u122 (R u98 Z2179 98) 122)⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),Z6576,(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z740,Z4870,Z7453,Z740⟩,⟨(R u96 Z1561 96),Z5293,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2344,(R Z5964 u74 74),Z2344,Z2344⟩,⟨Z3211,Z6789,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3525,Z6967,(R u2 Z258 2)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4992,Z7772,(R (R Z1064 u17 17) u53 53)⟩,⟨(R u98 Z1857 98),Z5478,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2613 113),(R Z6175 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z383,Z3799,Z7157,Z383⟩,⟨(R Z1196 u88 88),Z5087,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2021,Z5686,Z2021,Z2021⟩,⟨Z2796,Z6354,Z2796,Z2796⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4769,(R Z7283 u74 74),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1451 96),Z5213,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2237,Z5816,Z2237,Z2237⟩,⟨(R u123 (R Z3048 u121 121) 123),Z6616,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨Z775,Z4907,Z7493,Z775⟩,⟨(R u96 Z1603 96),Z5330,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2376 112),Z6004,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6817,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3393,Z6889,(R u65 Z118 65)⟩,⟨Z941,Z4932,Z7541,Z941⟩,⟨(R u96 Z1647 96),Z5374,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),Z6054,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3620,(R Z7038 u74 74),(R Z298 u66 66)⟩,⟨Z1101,Z5017,Z1101,Z1101⟩,⟨(R Z1920 u97 97),Z5539,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2674,(R Z6230 u74 74),Z2674,Z2674⟩⟩,⟨⟨Z519,Z3858,(R Z7197 u74 74),Z519⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),Z5137,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨(R u112 Z2067 112),Z5731,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2831,Z6416,Z2831,Z2831⟩⟩,⟨⟨Z668,Z4804,Z7335,Z668⟩,⟨(R u89 Z1504 89),Z5242,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2295,Z5857,Z2295,Z2295⟩,⟨(R u57 Z3118 57),Z6718,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨Z159,Z3443,Z6917,Z159⟩,⟨(R Z986 u81 81),Z4948,Z7577,(R Z986 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5406,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2463 48),(R Z6102 u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z336,Z3670,Z7069,Z336⟩,⟨Z1139,Z5042,Z1139,Z1139⟩,⟨Z1960,Z5563,Z1960,Z1960⟩,⟨Z2731,Z6274,Z2731,Z2731⟩⟩,⟨⟨Z555,Z3880,(R Z7222 u74 74),Z555⟩,⟨(R Z1381 u25 25),Z5163,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R (R Z2133 u97 97) u121 121),Z5764,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z2866,Z6464,Z2866,Z2866⟩⟩,⟨⟨Z706,Z4833,Z7411,Z706⟩,⟨(R u32 Z1533 32),Z5269,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2329,Z5895,Z2329,Z2329⟩,⟨Z3158,(R Z6760 u74 74),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3498,Z6947,(R u65 Z221 65)⟩,⟨Z1025,Z4974,Z7655,Z1025⟩,⟨Z1826,Z5430,Z1826,Z1826⟩,⟨(R u112 Z2482 112),Z6142,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z356,Z3735,Z7101,Z356⟩,⟨Z1166,Z5064,Z1166,Z1166⟩,⟨Z1998,Z5597,Z1998,Z1998⟩,⟨Z2770,Z6322,Z2770,Z2770⟩⟩,⟨⟨Z599,Z4750,(R Z7265 u74 74),Z599⟩,⟨(R u32 Z1419 32),Z5193,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2198,Z5791,Z2198,Z2198⟩,⟨(R u122 (R Z2998 u114 114) 122),Z6584,(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨Z745,Z4878,Z7461,Z745⟩,⟨(R u32 Z1575 32),Z5305,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2348,Z5972,Z2348,Z2348⟩,⟨(R Z3236 u59 59),Z6797,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨Z262,Z3533,Z6975,Z262⟩,⟨Z1070,Z4996,Z7787,Z1070⟩,⟨Z1871,Z5487,Z1871,Z1871⟩,⟨(R u113 Z2617 113),(R Z6180 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3816,(R Z7175 u74 74),(R Z405 u88 88)⟩,⟨(R u32 Z1203 32),Z5097,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2025,Z5699,Z2025,Z2025⟩,⟨(R (R Z2809 u51 51) u53 53),Z6370,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z647,Z4776,Z7307,Z647⟩,⟨(R u96 Z1458 96),Z5221,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),Z5827,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3052,Z6634,Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4912,Z7497,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1607 96),Z5336,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2386 112),Z6016,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3318,Z6823,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3328,Z6851,(R u65 Z28 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4921,Z7506,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1629 32),Z5353,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2401,(R Z6034 u74 74),Z2401,Z2401⟩⟩,⟨⟨Z277,Z3589,Z7002,Z277⟩,⟨Z1082,Z5003,Z1082,Z1082⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5503,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2648,(R Z6198 u74 74),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z450 65),Z3823,(R Z7182 u74 74),(R u65 Z450 65)⟩,⟨(R u32 Z1218 32),Z5106,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),Z5707,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2817,Z6375,Z2817,Z2817⟩⟩,⟨⟨Z653,Z4783,Z7314,Z653⟩,⟨Z1480,Z5226,Z1480,Z1480⟩,⟨(R u48 Z2261 48),Z5832,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3078 u58 58),Z6658,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3424,(R Z6902 u74 74),(R u65 Z129 65)⟩,⟨Z967,Z4937,Z7548,Z967⟩,⟨(R u96 Z1654 96),Z5380,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2433 112),Z6071,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z310,Z3649,(R Z7045 u74 74),Z310⟩,⟨Z1116,Z5024,Z1116,Z1116⟩,⟨Z1932,Z5547,Z1932,Z1932⟩,⟨(R Z2680 u114 114),Z6242,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3863,(R Z7206 u74 74),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1333 u58 58),Z5142,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2076 112),Z5742,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2836,Z6426,Z2836,Z2836⟩⟩,⟨⟨Z677,Z4812,Z7342,Z677⟩,⟨(R u89 Z1511 89),Z5258,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2308,Z5864,Z2308,Z2308⟩,⟨Z3139,Z6736,Z3139,Z3139⟩⟩⟩,⟨⟨⟨Z175,Z3451,Z6925,Z175⟩,⟨Z992,Z4958,Z7604,Z992⟩,⟨Z1798,Z5413,Z1798,Z1798⟩,⟨(R u48 Z2471 48),Z6112,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z344,Z3688,Z7082,Z344⟩,⟨(R Z1145 u88 88),Z5053,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1974,Z5575,Z1974,Z1974⟩,⟨Z2754,Z6292,Z2754,Z2754⟩⟩,⟨⟨Z562,Z3885,(R Z7231 u74 74),Z562⟩,⟨(R u123 Z1395 123),Z5173,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R Z2159 u58 58),Z5776,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z2892 u88 88),Z6474,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z723 u74 74),Z4854,Z7422,(R Z723 u74 74)⟩,⟨(R u96 Z1548 96),Z5283,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2336,Z5938,Z2336,Z2336⟩,⟨(R Z3181 u58 58),Z6773,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3506,Z6954,(R u65 Z232 65)⟩,⟨(R Z1037 u88 88),Z4979,Z7662,(R Z1037 u88 88)⟩,⟨(R u98 Z1846 98),Z5462,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2511 113),Z6152,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z372,Z3759,Z7117,Z372⟩,⟨Z1188,Z5069,Z1188,Z1188⟩,⟨Z2013,Z5649,Z2013,Z2013⟩,⟨(R Z2781 u114 114),Z6332,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R Z617 u74 74),Z4755,(R Z7272 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1431 32),Z5198,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u123 Z2223 123),Z5807,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u123 Z3035 123),Z6602,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z761,Z4897,Z7468,Z761⟩,⟨(R u32 Z1580 32),Z5310,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2359 48),Z5982,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3257,Z6802,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3337,Z6859,(R u2 (R u1 Z38 1) 2)⟩,⟨Z920,Z4925,Z7532,Z920⟩,⟨(R u32 Z1636 32),Z5362,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2405 48),Z6040,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z287,Z3613,Z7012,Z287⟩,⟨(R Z1090 u81 81),Z5008,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1905,Z5508,Z1905,Z1905⟩,⟨Z2659,(R Z6206 u74 74),Z2659,Z2659⟩⟩,⟨⟨Z472,Z3827,(R Z7188 u74 74),Z472⟩,⟨(R u89 Z1283 89),Z5113,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u48 Z2045 48),Z5720,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2821,Z6384,Z2821,Z2821⟩⟩,⟨⟨Z658,Z4793,Z7320,Z658⟩,⟨(R Z1488 u25 25),Z5231,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2275 112),Z5837,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 Z3106 57),Z6676,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3430,(R Z6908 u74 74),(R u2 Z152 2)⟩,⟨Z971,Z4941,Z7557,Z971⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5392,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2437 112),Z6078,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z329,Z3658,(R Z7049 u74 74),Z329⟩,⟨Z1121,Z5030,Z1121,Z1121⟩,⟨(R Z1950 u34 34),Z5555,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2714 113),Z6258,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z542,Z3873,(R Z7210 u74 74),Z542⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5146,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R u57 Z2089 57),Z5746,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2840,Z6434,Z2840,Z2840⟩⟩,⟨⟨Z689,Z4817,Z7402,Z689⟩,⟨(R u32 Z1520 32),Z5262,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2313,Z5869,Z2313,Z2313⟩,⟨Z3151,(R Z6751 u74 74),Z3151,Z3151⟩⟩⟩,⟨⟨⟨Z186,Z3456,Z6933,Z186⟩,⟨Z1005,Z4967,Z7613,Z1005⟩,⟨(R Z1812 u97 97),Z5417,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2475 112),Z6120,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z348,Z3708,Z7088,Z348⟩,⟨Z1151,Z5057,Z1151,Z1151⟩,⟨Z1989,Z5580,Z1989,Z1989⟩,⟨(R Z2758 u53 53),Z6300,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z567,Z4736,(R Z7237 u74 74),Z567⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5184,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨(R u98 Z2167 98),Z5781,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u122 Z2985 122),Z6492,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z737,Z4862,Z7428,Z737⟩,⟨(R u96 Z1558 96),Z5288,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2341,Z5958,Z2341,Z2341⟩,⟨(R u122 Z3190 122),Z6785,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3521,Z6962,(R u65 Z239 65)⟩,⟨Z1042,Z4985,Z7769,Z1042⟩,⟨Z1852,Z5473,Z1852,Z1852⟩,⟨(R u113 Z2604 113),Z6168,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z378,Z3763,Z7148,Z378⟩,⟨Z1193,Z5077,Z1193,Z1193⟩,⟨Z2018,Z5669,Z2018,Z2018⟩,⟨(R Z2786 u114 114),Z6348,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z628,Z4763,(R Z7278 u74 74),Z628⟩,⟨(R u96 Z1445 96),Z5204,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u123 Z2232 123),Z5813,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u123 Z3045 123),Z6610,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z772,Z4903,Z7475,Z772⟩,⟨(R u96 Z1600 96),Z5323,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2363 48),Z5998,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6810,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3385,(R Z6884 u74 74),(R u65 Z115 65)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4929,Z7538,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1643 96),Z5369,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2409 48),Z6048,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R Z294 u66 66),Z3617,Z7023,(R Z294 u66 66)⟩,⟨Z1095,Z5014,Z1095,Z1095⟩,⟨Z1912,Z5534,Z1912,Z1912⟩,⟨Z2671,(R Z6216 u74 74),Z2671,Z2671⟩⟩,⟨⟨(R u2 Z476 2),Z3831,(R Z7194 u74 74),(R u2 Z476 2)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5127,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u112 Z2058 112),Z5727,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2828,Z6402,Z2828,Z2828⟩⟩,⟨⟨Z665,Z4799,Z7327,Z665⟩,⟨(R u89 Z1499 89),Z5236,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2285 112),Z5853,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u57 Z3112 57),Z6700,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z3436,(R Z6912 u74 74),(R u2 Z156 2)⟩,⟨Z982,Z4945,Z7570,Z982⟩,⟨Z1765,Z5403,Z1765,Z1765⟩,⟨(R u48 Z2459 48),Z6088,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z333,Z3665,Z7056,Z333⟩,⟨Z1129,Z5034,Z1129,Z1129⟩,⟨(R u98 Z1956 98),Z5560,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u113 Z2724 113),Z6266,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z548,Z3877,(R Z7218 u74 74),Z548⟩,⟨Z1360,Z5156,Z1360,Z1360⟩,⟨Z2113,Z5752,Z2113,Z2113⟩,⟨Z2856,Z6458,Z2856,Z2856⟩⟩,⟨⟨Z695,Z4822,Z7406,Z695⟩,⟨(R u32 Z1530 32),Z5266,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2318,Z5879,Z2318,Z2318⟩,⟨Z3155,(R Z6757 u74 74),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3465,Z6942,(R Z190 u66 66)⟩,⟨Z1019,Z4971,Z7629,Z1019⟩,⟨(R Z1817 u97 97),Z5426,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2479 112),Z6136,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z352,Z3719,Z7098,Z352⟩,⟨Z1161,Z5061,Z1161,Z1161⟩,⟨Z1994,Z5584,Z1994,Z1994⟩,⟨Z2764,Z6316,Z2764,Z2764⟩⟩,⟨⟨Z588,Z4743,(R Z7260 u74 74),Z588⟩,⟨Z1413,Z5189,Z1413,Z1413⟩,⟨Z2189,Z5785,Z2189,Z2189⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),Z6578,(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z741,Z4871,Z7454,Z741⟩,⟨Z1572,Z5298,Z1572,Z1572⟩,⟨Z2345,Z5966,Z2345,Z2345⟩,⟨(R Z3233 u59 59),Z6792,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z3528,Z6970,(R u2 Z259 2)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4993,Z7775,(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u98 Z1859 98),Z5480,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2614 113),(R Z6176 u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z386,Z3800,Z7169,Z386⟩,⟨(R Z1197 u88 88),Z5088,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2022,Z5692,Z2022,Z2022⟩,⟨Z2797,Z6356,Z2797,Z2797⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4773,(R Z7286 u74 74),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1452 96),Z5217,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,Z5818,Z2242,Z2242⟩,⟨(R u123 (R Z3049 u121 121) 123),Z6628,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z777,Z4909,Z7494,Z777⟩,⟨(R u96 Z1604 96),Z5332,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2377 112),Z6008,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6820,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3394,Z6892,(R u65 Z125 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z4933,Z7542,(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1648 96),Z5375,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),Z6056,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3642,(R Z7039 u74 74),(R Z299 u66 66)⟩,⟨Z1102,Z5018,Z1102,Z1102⟩,⟨(R Z1922 u97 97),Z5540,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z2675 u114 114),(R Z6232 u74 74),(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z522,Z3859,(R Z7198 u74 74),Z522⟩,⟨Z1307,Z5138,Z1307,Z1307⟩,⟨(R u112 Z2070 112),Z5733,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2832,Z6418,Z2832,Z2832⟩⟩,⟨⟨Z669,Z4805,Z7336,Z669⟩,⟨(R u89 Z1505 89),Z5247,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2302,Z5859,Z2302,Z2302⟩,⟨Z3121,Z6727,Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z160,Z3445,Z6918,Z160⟩,⟨(R Z988 u81 81),Z4949,Z7598,(R Z988 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5408,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2465 48),(R Z6104 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z340,Z3671,Z7070,Z340⟩,⟨Z1140,Z5044,Z1140,Z1140⟩,⟨(R u98 Z1962 98),Z5564,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2734,Z6276,Z2734,Z2734⟩⟩,⟨⟨Z557,Z3881,(R Z7223 u74 74),Z557⟩,⟨(R (R Z1383 u25 25) u59 59),Z5164,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R (R Z2134 u97 97) u121 121),Z5765,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z2887,Z6466,Z2887,Z2887⟩⟩,⟨⟨(R Z718 u74 74),Z4840,Z7414,(R Z718 u74 74)⟩,⟨(R u32 Z1534 32),Z5272,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2330,Z5903,Z2330,Z2330⟩,⟨Z3166,(R Z6763 u74 74),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3500,Z6950,(R u65 Z225 65)⟩,⟨Z1029,Z4975,Z7656,Z1029⟩,⟨Z1828,Z5453,Z1828,Z1828⟩,⟨(R u112 Z2483 112),Z6144,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z359,Z3739,Z7103,Z359⟩,⟨Z1167,Z5065,Z1167,Z1167⟩,⟨Z2004,Z5603,Z2004,Z2004⟩,⟨Z2774,Z6324,Z2774,Z2774⟩⟩,⟨⟨(R Z612 u74 74),Z4751,(R Z7266 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1420 32),Z5194,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2202,Z5792,Z2202,Z2202⟩,⟨(R u123 Z3030 123),Z6586,(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨Z746,Z4879,Z7462,Z746⟩,⟨(R u32 Z1576 32),Z5306,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2349 48),Z5974,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u123 Z3248 123),Z6798,(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩⟩,⟨⟨⟨Z263,Z3534,Z6976,Z263⟩,⟨Z1071,Z4997,Z7799,Z1071⟩,⟨Z1873,Z5495,Z1873,Z1873⟩,⟨Z2628,(R Z6182 u74 74),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z443 65),Z3817,(R Z7176 u74 74),(R u65 Z443 65)⟩,⟨(R u32 Z1209 32),Z5100,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2026,Z5701,Z2026,Z2026⟩,⟨(R (R Z2810 u51 51) u53 53),Z6371,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z648,Z4778,Z7308,Z648⟩,⟨Z1466,Z5222,Z1466,Z1466⟩,⟨(R u48 Z2254 48),Z5828,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3073 u58 58) u59 59),Z6636,(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4913,Z7500,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1608 96),Z5337,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2387 112),Z6026,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3320,Z6825,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3331,Z6852,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z883,Z4922,Z7508,Z883⟩,⟨(R u32 Z1632 32),Z5358,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2402 48),(R Z6035 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z281,Z3591,Z7005,Z281⟩,⟨Z1083,Z5004,Z1083,Z1083⟩,⟨Z1899,Z5505,Z1899,Z1899⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6202 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3824,(R Z7183 u74 74),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1219 32),Z5107,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),Z5712,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2818,Z6376,Z2818,Z2818⟩⟩,⟨⟨Z654,Z4784,Z7315,Z654⟩,⟨Z1482,Z5227,Z1482,Z1482⟩,⟨(R u112 Z2269 112),Z5833,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u123 (R u122 Z3080 122) 123),Z6660,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3425,(R Z6903 u74 74),(R u65 Z130 65)⟩,⟨Z968,Z4938,Z7551,Z968⟩,⟨(R u96 Z1657 96),Z5381,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2434 112),Z6072,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z320,Z3651,(R Z7046 u74 74),Z320⟩,⟨Z1117,Z5027,Z1117,Z1117⟩,⟨Z1934,Z5548,Z1934,Z1934⟩,⟨(R u113 Z2708 113),Z6244,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3864,(R Z7207 u74 74),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1335 89),Z5143,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2083,Z5743,Z2083,Z2083⟩,⟨Z2837,Z6428,Z2837,Z2837⟩⟩,⟨⟨Z678,Z4814,Z7384,Z678⟩,⟨Z1512,Z5259,Z1512,Z1512⟩,⟨Z2310,Z5865,Z2310,Z2310⟩,⟨Z3140,(R Z6748 u74 74),Z3140,Z3140⟩⟩⟩,⟨⟨⟨Z177,Z3452,Z6926,Z177⟩,⟨Z993,Z4960,Z7605,Z993⟩,⟨Z1800,Z5414,Z1800,Z1800⟩,⟨(R u112 Z2472 112),Z6114,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z345,Z3701,Z7083,Z345⟩,⟨(R Z1147 u88 88),Z5054,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1977,Z5576,Z1977,Z1977⟩,⟨(R (R Z2755 u50 50) u53 53),Z6294,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z563,Z3886,(R Z7232 u74 74),Z563⟩,⟨(R u89 Z1397 89),Z5177,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R Z2161 u34 34) u58 58),Z5777,(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z6476,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z724,Z4857,Z7425,Z724⟩,⟨(R u96 Z1549 96),Z5284,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2338,Z5951,Z2338,Z2338⟩,⟨Z3182,Z6779,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3512,Z6955,(R u65 Z233 65)⟩,⟨(R Z1038 u88 88),Z4981,Z7663,(R Z1038 u88 88)⟩,⟨(R u98 Z1847 98),Z5463,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z6154,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩⟩,⟨⟨Z374,Z3760,Z7145,Z374⟩,⟨Z1190,Z5070,Z1190,Z1190⟩,⟨Z2014,Z5652,Z2014,Z2014⟩,⟨(R Z2782 u114 114),Z6334,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z618,Z4757,(R Z7273 u74 74),Z618⟩,⟨(R u32 Z1432 32),Z5199,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2228,Z5809,Z2228,Z2228⟩,⟨(R u123 Z3042 123),Z6604,(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨Z768,Z4900,Z7469,Z768⟩,⟨(R u32 Z1581 32),Z5312,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2360 48),Z5984,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3261,Z6805,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3339,Z6865,(R u2 (R u1 Z40 1) 2)⟩,⟨(R (R Z930 u66 66) u81 81),Z4926,Z7533,(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1638 32),Z5363,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2406 48),Z6042,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z288,Z3614,Z7015,Z288⟩,⟨(R Z1091 u81 81),Z5010,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1906,Z5524,Z1906,Z1906⟩,⟨Z2660,(R Z6208 u74 74),Z2660,Z2660⟩⟩,⟨⟨(R u2 Z473 2),Z3828,(R Z7189 u74 74),(R u2 Z473 2)⟩,⟨(R u89 Z1286 89),Z5114,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u48 Z2047 48),Z5721,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2822,Z6388,Z2822,Z2822⟩⟩,⟨⟨Z659,Z4794,Z7323,Z659⟩,⟨(R Z1489 u25 25),Z5232,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2279 112),Z5839,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3108,Z6686,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3432,(R Z6909 u74 74),(R u2 Z153 2)⟩,⟨Z972,Z4942,Z7560,Z972⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5393,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2456 48),Z6080,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z330,Z3660,(R Z7052 u74 74),Z330⟩,⟨Z1126,Z5031,Z1126,Z1126⟩,⟨(R u98 Z1951 98),Z5557,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2718 113),Z6260,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z545,Z3874,(R Z7211 u74 74),Z545⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5147,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R u57 Z2095 57),Z5747,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2841,Z6436,Z2841,Z2841⟩⟩,⟨⟨Z692,Z4818,Z7403,Z692⟩,⟨(R u32 Z1521 32),Z5263,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,Z5870,Z2314,Z2314⟩,⟨(R Z3152 u121 121),(R Z6752 u74 74),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩⟩,⟨⟨⟨Z187,Z3458,Z6934,Z187⟩,⟨Z1015,Z4968,Z7614,Z1015⟩,⟨(R Z1813 u97 97),Z5420,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2476 112),Z6122,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z349,Z3710,Z7090,Z349⟩,⟨Z1155,Z5058,Z1155,Z1155⟩,⟨Z1990,Z5581,Z1990,Z1990⟩,⟨(R (R Z2759 u50 50) u53 53),Z6302,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z569,Z4737,(R Z7257 u74 74),Z569⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5185,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨(R u122 (R u98 Z2170 98) 122),Z5782,(R u122 (R u98 Z2170 98) 122),(R u122 (R u98 Z2170 98) 122)⟩,⟨(R u122 Z2988 122),Z6570,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z738,Z4867,Z7430,Z738⟩,⟨(R u96 Z1559 96),Z5290,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2342,Z5960,Z2342,Z2342⟩,⟨(R u122 Z3191 122),Z6786,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩⟩,⟨⟨⟨Z244,Z3522,Z6963,Z244⟩,⟨Z1044,Z4986,Z7770,Z1044⟩,⟨Z1854,Z5476,Z1854,Z1854⟩,⟨(R u113 Z2605 113),(R Z6170 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z379,Z3764,Z7151,Z379⟩,⟨Z1194,Z5078,Z1194,Z1194⟩,⟨Z2019,Z5671,Z2019,Z2019⟩,⟨Z2787,Z6350,Z2787,Z2787⟩⟩,⟨⟨Z634,Z4767,(R Z7279 u74 74),Z634⟩,⟨(R u96 Z1446 96),Z5208,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2233,Z5814,Z2233,Z2233⟩,⟨(R u123 (R Z3046 u121 121) 123),Z6612,(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨Z773,Z4904,Z7489,Z773⟩,⟨(R u96 Z1601 96),Z5324,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2364 48),Z6000,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6811,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3388,Z6887,(R u65 Z116 65)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4930,Z7539,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1644 96),Z5370,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),Z6050,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R Z295 u66 66),Z3618,Z7033,(R Z295 u66 66)⟩,⟨Z1096,Z5015,Z1096,Z1096⟩,⟨(R Z1918 u97 97),Z5537,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2672,(R Z6218 u74 74),Z2672,Z2672⟩⟩,⟨⟨Z512,Z3833,(R Z7195 u74 74),Z512⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z5132,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨(R u112 Z2061 112),Z5728,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2829,Z6404,Z2829,Z2829⟩⟩,⟨⟨Z666,Z4800,Z7328,Z666⟩,⟨Z1501,Z5239,Z1501,Z1501⟩,⟨(R u112 Z2286 112),Z5855,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3115,(R Z6714 u74 74),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u2 Z157 2),Z3437,(R Z6913 u74 74),(R u2 Z157 2)⟩,⟨(R Z984 u81 81),Z4946,Z7571,(R Z984 u81 81)⟩,⟨Z1770,Z5404,Z1770,Z1770⟩,⟨(R u48 Z2461 48),Z6098,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z334,Z3666,Z7067,Z334⟩,⟨Z1131,Z5035,Z1131,Z1131⟩,⟨(R u98 Z1957 98),Z5561,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2725 113),Z6270,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z550,Z3878,(R Z7219 u74 74),Z550⟩,⟨Z1368,Z5157,Z1368,Z1368⟩,⟨Z2116,Z5760,Z2116,Z2116⟩,⟨Z2864,Z6460,Z2864,Z2864⟩⟩,⟨⟨Z697,Z4825,Z7407,Z697⟩,⟨(R u32 Z1531 32),Z5267,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2319,Z5883,Z2319,Z2319⟩,⟨(R Z3156 u121 121),(R Z6758 u74 74),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3467,Z6945,(R Z191 u66 66)⟩,⟨Z1023,Z4972,Z7652,Z1023⟩,⟨Z1818,Z5427,Z1818,Z1818⟩,⟨(R u112 Z2480 112),Z6138,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z353,Z3724,Z7099,Z353⟩,⟨Z1164,Z5062,Z1164,Z1164⟩,⟨Z1996,Z5585,Z1996,Z1996⟩,⟨Z2768,Z6318,Z2768,Z2768⟩⟩,⟨⟨Z590,Z4745,(R Z7261 u74 74),Z590⟩,⟨(R u32 Z1414 32),Z5191,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2191,Z5787,Z2191,Z2191⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),Z6580,(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z742,Z4874,Z7455,Z742⟩,⟨(R u32 Z1573 32),Z5303,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2346,Z5968,Z2346,Z2346⟩,⟨(R Z3234 u59 59),Z6793,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u2 Z260 2),Z3530,Z6973,(R u2 Z260 2)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4994,Z7781,(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u98 Z1860 98),Z5483,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u123 (R u113 Z2615 113) 123),(R Z6178 u74 74),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨(R Z403 u88 88),Z3810,(R Z7173 u74 74),(R Z403 u88 88)⟩,⟨(R Z1198 u88 88),Z5091,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2023,Z5697,Z2023,Z2023⟩,⟨Z2807,Z6366,Z2807,Z2807⟩⟩,⟨⟨Z645,Z4774,(R Z7289 u74 74),Z645⟩,⟨(R u96 Z1456 96),Z5218,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),Z5823,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u123 Z3050 123),Z6630,(R u123 Z3050 123),(R u123 Z3050 123)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4910,Z7495,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1605 96),Z5334,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2378 112),Z6012,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6821,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3395,Z6897,(R u65 Z126 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4934,Z7545,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1650 96),Z5376,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2430 112),Z6066,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z300,Z3644,(R Z7040 u74 74),Z300⟩,⟨Z1105,Z5019,Z1105,Z1105⟩,⟨(R Z1923 u97 97),Z5541,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2676 u114 114),Z6234,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z531,Z3860,(R Z7201 u74 74),Z531⟩,⟨(R Z1328 u25 25),Z5139,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u112 Z2071 112),Z5738,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2833,Z6420,Z2833,Z2833⟩⟩,⟨⟨Z670,Z4806,Z7337,Z670⟩,⟨Z1507,Z5250,Z1507,Z1507⟩,⟨Z2304,Z5861,Z2304,Z2304⟩,⟨(R u57 Z3124 57),(R Z6731 u74 74),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨Z161,Z3446,Z6919,Z161⟩,⟨Z989,Z4950,Z7599,Z989⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5409,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2466 48),Z6106,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z341,Z3672,Z7074,Z341⟩,⟨(R Z1142 u88 88),Z5046,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u98 Z1963 98),Z5565,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2748,Z6278,Z2748,Z2748⟩⟩,⟨⟨Z559,Z3882,(R Z7226 u74 74),Z559⟩,⟨(R u89 Z1388 89),Z5167,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R (R Z2135 u97 97) u121 121),Z5766,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R Z2888 u88 88),Z6468,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z719 u74 74),Z4848,Z7415,(R Z719 u74 74)⟩,⟨(R u32 Z1535 32),Z5277,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2332,Z5906,Z2332,Z2332⟩,⟨Z3167,Z6765,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3501,Z6951,(R u65 Z226 65)⟩,⟨Z1030,Z4976,Z7659,Z1030⟩,⟨Z1837,Z5455,Z1837,Z1837⟩,⟨(R u112 Z2484 112),Z6146,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z360,Z3741,Z7106,Z360⟩,⟨Z1185,Z5066,Z1185,Z1185⟩,⟨Z2007,Z5624,Z2007,Z2007⟩,⟨Z2775,Z6326,Z2775,Z2775⟩⟩,⟨⟨(R Z613 u74 74),Z4752,(R Z7267 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1425 32),Z5195,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2204,Z5794,Z2204,Z2204⟩,⟨(R u123 Z3031 123),Z6588,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z747,Z4884,Z7463,Z747⟩,⟨(R u32 Z1577 32),Z5307,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2350 48),Z5976,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u123 Z3249 123),Z6799,(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z3564,Z6978,(R u2 Z265 2)⟩,⟨Z1076,Z4999,Z7802,Z1076⟩,⟨(R (R Z1892 u33 33) u53 53),Z5499,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2645,(R Z6184 u74 74),Z2645,Z2645⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3818,(R Z7179 u74 74),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u32 Z1210 32),Z5101,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2027,Z5702,Z2027,Z2027⟩,⟨(R Z2811 u53 53),Z6372,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z650,Z4779,Z7311,Z650⟩,⟨Z1474,Z5223,Z1474,Z1474⟩,⟨(R u48 Z2255 48),Z5829,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3074 u58 58) u59 59),Z6640,(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4915,Z7503,(R u112 (R u96 Z813 96) 112)⟩,⟨Z1624,Z5338,Z1624,Z1624⟩,⟨(R u112 Z2388 112),Z6028,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3322,Z6828,Z3322,Z3322⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43455 ok43455)
