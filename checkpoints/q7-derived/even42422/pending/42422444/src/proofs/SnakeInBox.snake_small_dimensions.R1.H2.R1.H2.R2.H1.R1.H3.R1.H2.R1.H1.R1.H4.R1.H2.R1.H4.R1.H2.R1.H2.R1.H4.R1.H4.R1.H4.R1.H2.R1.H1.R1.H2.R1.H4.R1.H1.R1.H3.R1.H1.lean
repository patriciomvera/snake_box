import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s30830 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 7895918115857467949080) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538661834773) (lf 1062939682818326564) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948559) (lf 945853783786012686) (lf 16174948559) (lf 16174948559)) (node (lf 16577880275) (lf 9002812842170206535722) (lf 16577880275) (lf 16577880275))) (node (node (lf 47281013456919) (lf 7600977378459460927516) (lf 47281013456919) (lf 47281013456919)) (node (lf 34638576115755) (lf 1126015363751493665) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967038163) (lf 9224173758960495902740) (lf 14967038163) (lf 14967038163)) (node (lf 69277555056698) (lf 9003074065242245660740) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 1318945) (lf 8043681238323460374586) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 909824986230177800) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 1126010965704917014) (lf 8389369941) (lf 8389369941)) (lf 3440913)) (node (node (lf 97318390292621) (lf 111061479538702) (lf 97318390292621) (lf 97318390292621)) (node (lf 1053962173398221003) (lf 9395552268) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1099008066820014244) (lf 9076563786369625047076) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3539313))) (node (node (node (lf 112711552868493) (lf 8043618169236979400728) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973625493) (lf 129749620146209) (lf 101716973625493) (lf 101716973625493)) (node (lf 1089990970954121427) (lf 1108000964973576206) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104664576181) (lf 8707809052178392956970) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 50029859676187) (lf 8043555122140730982430) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001394393243) (lf 9395339272) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 9224317874148572020756) (lf 16711885015) (lf 16711885015)) (node (lf 9372081034554964132026) (lf 9224434997425697816650) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125906229502117) (lf 10804641800) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788214909369626001440) (lf 1098993765584617480) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 90170288537626) (lf 6376087639) (lf 6376087639)) (lf 3457321)) (node (node (lf 8707655931444491223180) (lf 882794047583322132) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 97865930522636) (lf 59928551661581) (lf 59928551661581)) (node (lf 68177238007884) (lf 9076707901557701165092) (lf 68177238007884) (lf 68177238007884)) (lf 3473791))) (node (node (node (lf 9346855575561) (lf 9150296715071022415900) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258007) (lf 1107978977626996778) (lf 65424633258007) (lf 65424633258007)) (node (lf 51132995510293) (lf 693635709025861652) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 9002893911361545863218) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 9150422816960100646942) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 1098959680723648520) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 67626341195803) (lf 882795691481792534) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067180221) (lf 135256305746036) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10920724719606218129416) (lf 135248588226568) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 46734412161093) (lf 1107962482066046988) (lf 46734412161093) (lf 46734412161093)) (node (lf 14966972575) (lf 9224173762259030786074) (lf 14966972575) (lf 14966972575)) (lf 3522881)) (node (node (lf 3288702993) (lf 111055640731670) (lf 3288702993) (lf 3288702993)) (node (lf 130306960629957) (lf 115458116829196) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590573) (lf 1098971775351734310) (lf 139104127590573) (lf 139104127590573)) (lf 8043483056850111528976))) (node (node (node (lf 28589181566997) (lf 8043564128240474112028) (lf 28589181566997) (lf 28589181566997)) (node (lf 8120639529) (lf 1126007669787672644) (lf 8120639529) (lf 8120639529)) (node (lf 9003002018649834406084) (lf 9932423188) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050661371592886) (lf 137450899849266) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8117414157133615939724) (lf 7379517376979811090472) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685058205) (lf 11006148616) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356763) (lf 1098971775351734294) (lf 138003676356763) (lf 138003676356763)) (lf 17114783935)) (node (node (lf 128654538801323) (lf 945832896219463692) (lf 128654538801323) (lf 128654538801323)) (node (lf 14362984648) (lf 1062926485121318924) (lf 14362984648) (lf 14362984648)) (node (lf 1810641) (lf 137449289236506) (lf 1810641) (lf 1810641)) (lf 3424599)) (node (node (lf 32439284441139) (lf 1157540563290570778) (lf 32439284441139) (lf 32439284441139)) (node (lf 14966972619) (lf 9932275726) (lf 14966972619) (lf 14966972619)) (node (lf 139654084542638) (lf 1062964968028782630) (lf 139654084542638) (lf 139654084542638)) (lf 8043600150440423374864)))) (node (node (node (node (lf 21991843299337) (lf 6715371531134182948888) (lf 21991843299337) (lf 21991843299337)) (node (lf 64324987412501) (lf 141298653020198) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432081) (lf 13153894414) (lf 14027432081) (lf 14027432081)) (node (lf 16309182643) (lf 107763548586026) (lf 16309182643) (lf 16309182643))) (node (node (lf 13745439023113) (lf 8043744272225569259548) (lf 13745439023113) (lf 13745439023113)) (node (lf 67624193450011) (lf 16375513121) (lf 67624193450011) (lf 67624193450011)) (node (lf 1777753) (lf 8707745989688981749780) (lf 1777753) (lf 1777753)) (node (lf 140204713140459) (lf 9224471022924181962820) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 270353) (lf 8043744288718243676218) (lf 270353) (lf 270353)) (node (lf 17114325175) (lf 945863679390810120) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 1108000964973576214) (lf 8389369885) (lf 8389369885)) (lf 3375385)) (node (node (lf 130303739125925) (lf 134151224066062) (lf 130303739125925) (lf 130303739125925)) (node (lf 128657491869899) (lf 1125976880844161036) (lf 128657491869899) (lf 128657491869899)) (node (lf 16846266603) (lf 97867541135396) (lf 16846266603) (lf 16846266603)) (lf 3506553))) (node (node (node (lf 112161729937549) (lf 6198817663272125448220) (lf 112161729937549) (lf 112161729937549)) (node (lf 6936804533563976614036) (lf 135250735710246) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 133055538446547) (lf 16509747214) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905641205973) (lf 135251339690026) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 49480036745243) (lf 6862999530218191224862) (lf 49480036745243) (lf 49480036745243)) (node (lf 105015911211163) (lf 114696) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 137448886583316) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084845) (lf 129756465823826) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 125356406538405) (lf 90170758299656) (lf 125356406538405) (lf 125356406538405)) (node (lf 1564833) (lf 16375513096) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 909811792090546202) (lf 6376054863) (lf 6376054863)) (lf 3457327)) (node (node (lf 1433647) (lf 945844442366623764) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 7453367388276404027404) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057873101) (lf 9224317882944665042980) (lf 132507057873101) (lf 132507057873101)) (lf 5829855753602429288464))) (node (node (node (lf 82209907429036952849072140) (lf 6862945485923151052828) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 104465954169010) (lf 945853789087875122) (lf 104465954169010) (lf 104465954169010)) (node (lf 119311307530437) (lf 6272631656766815633428) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800663) (lf 111062620389426) (lf 8523800663) (lf 8523800663))) (node (node (lf 51129237069837) (lf 7600977379558972555294) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107771) (lf 107756703105032) (lf 8389107771) (lf 8389107771)) (node (lf 67626072629275) (lf 1062939679260966934) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513899808129212) (lf 9224480052113669275756) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12349415588) (lf 738678858970333196) (lf 12349415588) (lf 12349415588)) (node (lf 5637767237) (lf 7453151215494289850380) (lf 5637767237) (lf 5637767237)) (node (lf 778329) (lf 9002893898167406329882) (lf 778329) (lf 778329)) (lf 3424585)) (node (node (lf 7583703057) (lf 134151224066070) (lf 7583703057) (lf 7583703057)) (node (lf 8707854109071898132676) (lf 9224317869750525509644) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167084) (lf 11945787430) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 7379409277394614468624))) (node (node (node (lf 117110136316053) (lf 8043600157037493141532) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639129) (lf 13557047370) (lf 12416639129) (lf 12416639129)) (node (lf 9003002017000365523092) (lf 6567806583544469602324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710259286072) (lf 111063828348996) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 34636696870935) (lf 9298140890235679752232) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091037) (lf 93461307244552) (lf 16980091037) (lf 16980091037)) (node (lf 138003407790235) (lf 11945787414) (lf 138003407790235) (lf 138003407790235)) (lf 1056889)) (node (node (lf 26941055131661) (lf 1098966829160628236) (lf 26941055131661) (lf 26941055131661)) (node (lf 1477229061658452036) (lf 84671790792716) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 1712289) (lf 11006165028) (lf 1712289) (lf 1712289)) (lf 3408225)) (node (node (lf 102816619602099) (lf 1062938033081122842) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465229) (lf 10334978062) (lf 5436465229) (lf 5436465229)) (node (lf 13577380161132188794928) (lf 15838576678) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 9298275985030361579536)))) (node (node (node (node (lf 1155085) (lf 6862963498122637312024) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 107762944606246) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 1126007667169984526) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 9224254835848416624682) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 84628054252200188107194376) (lf 9371927859933582409756) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67623924883483) (lf 17248993398) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973385289) (lf 111060607123476) (lf 5973385289) (lf 5973385289)) (node (lf 140204578857179) (lf 9002956974950468698186) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1319057) (lf 9371927876426256826426) (lf 1319057) (lf 1319057)) (node (lf 516157) (lf 1126007667169984520) (lf 516157) (lf 516157)) (node (lf 14832853149) (lf 16509747222) (lf 14832853149) (lf 14832853149)) (lf 3490073)) (node (node (lf 97318390243469) (lf 738678859507204116) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458688581) (lf 7748398199865981878284) (lf 51132458688581) (lf 51132458688581)) (node (lf 1925323) (lf 107763145932836) (lf 1925323) (lf 1925323)) (lf 3416479))) (node (node (node (lf 43432789811215) (lf 6715326497336932417564) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002857884217955877012) (lf 882798996258062378) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51132995625029) (lf 1126034055449444366) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664461493) (lf 9224434979833511772202) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 120409073885339) (lf 8043600158137004769310) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001260109995) (lf 738671705165299720) (lf 138001260109995) (lf 138001260109995)) (node (lf 1794139) (lf 9076897043945958047764) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 9003074072938827055186) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3691323431) (lf 107762944606216) (lf 3691323431) (lf 3691323431)) (node (lf 1548449) (lf 1108015258624950280) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 1107970178647638042) (lf 8523603999) (lf 8523603999)) (lf 3359035)) (node (node (lf 34637770743823) (lf 1107974028952256532) (lf 34637770743823) (lf 34637770743823)) (node (lf 130305886871749) (lf 9076680866765797359628) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 137449960325156) (lf 130307900154029) (lf 130307900154029)) (lf 7822104113566684741648))) (node (node (node (lf 96767761850508) (lf 6862963500321660567580) (lf 96767761850508) (lf 96767761850508)) (node (lf 135252682408119) (lf 1125997774183022642) (lf 135252682408119) (lf 135252682408119)) (node (lf 121510330785941) (lf 90169885884436) (lf 121510330785941) (lf 121510330785941)) (node (lf 140204444672215) (lf 9224281861844227407922) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 86322065875085) (lf 8043735266125826129950) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094009373) (lf 84664945688584) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439131) (lf 115454224154646) (lf 121510733439131) (lf 121510733439131)) (lf 115457138711704186634616894)) (node (node (lf 31888924573739) (lf 76974471299084) (lf 31888924573739) (lf 31888924573739)) (node (lf 116561924391109) (lf 9002677717688710758412) (lf 116561924391109) (lf 116561924391109)) (node (lf 1056857) (lf 8707773014585280905242) (lf 1056857) (lf 1056857)) (lf 3490125)) (node (node (lf 16174686383) (lf 84664945745946) (lf 16174686383) (lf 16174686383)) (node (lf 1695823) (lf 137448349712396) (lf 1695823) (lf 1695823)) (node (lf 17114734767) (lf 13153894438) (lf 17114734767) (lf 17114734767)) (lf 7527028265980833103888))) (node (node (node (lf 116560313385109) (lf 7822257242551085383708) (lf 116560313385109) (lf 116560313385109)) (node (lf 16711622837) (lf 1107996569813041226) (lf 16711622837) (lf 16711622837)) (node (lf 52232641470487) (lf 93468420816916) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153058410315055288) (lf 115461874925636) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 52231030431771) (lf 8043618180232095678508) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341883) (lf 129749620146184) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029609626) (lf 1062957271447273494) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105593)) (node (node (lf 33538124898317) (lf 88520618311694) (lf 33538124898317) (lf 33538124898317)) (node (lf 118761216090308) (lf 90169349013516) (lf 118761216090308) (lf 118761216090308)) (node (lf 1990891) (lf 1125990074983694372) (lf 1990891) (lf 1990891)) (lf 3514795)) (node (node (lf 1089973376620331187) (lf 90162503909409) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5436448841) (lf 115454224154638) (lf 5436448841) (lf 5436448841)) (node (lf 16175177905) (lf 1099008059235991590) (lf 16175177905) (lf 16175177905)) (lf 7526974227183351070744)))) (node (node (node (node (lf 42334217805837) (lf 9297942723055982067736) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915996995733) (lf 311329) (lf 103915996995733) (lf 103915996995733)) (node (lf 6040485971) (lf 1126010965704917006) (lf 6040485971) (lf 6040485971)) (node (lf 68177774944308) (lf 9002920928561263624234) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 972878685320454292) (lf 7895963155152276619294) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 103916399648923) (lf 738667307118723080) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973286937) (lf 115458653700116) (lf 5973286937) (lf 5973286937)) (node (lf 138004481663163) (lf 134153975529546) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 2953117733) (lf 93469293944874) (lf 2953117733) (lf 2953117733)) (node (lf 499769) (lf 1107996566926999560) (lf 499769) (lf 499769)) (node (lf 16980353229) (lf 1126034055449444374) (lf 16980353229) (lf 16980353229)) (lf 3473693)) (node (node (lf 130303739076749) (lf 141297176592404) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710733) (lf 9224137725765430362124) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 9224254832549881741348) (lf 15772246187) (lf 15772246187)) (lf 3539325))) (node (node (node (lf 42882966880271) (lf 7822131141761518780444) (lf 42882966880271) (lf 42882966880271)) (node (lf 31339772796951) (lf 11408850977) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327135158293) (lf 945837291111366676) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618382004) (lf 7453367409167124955186) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 981886983952629915) (lf 7822257243650597011486) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9224227824150620029098) (lf 909808493555515400) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 67626206978075) (lf 10334978070) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792886373586534460) (lf 9224480037820018114642) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 26940786663461) (lf 129753177489416) (lf 26940786663461) (lf 26940786663461)) (node (lf 1450145) (lf 945832893064790028) (lf 1450145) (lf 1450145)) (node (lf 14967070879) (lf 9002776804577094483994) (lf 14967070879) (lf 14967070879)) (lf 3408193)) (node (node (lf 104465417232554) (lf 10804838422) (lf 104465417232554) (lf 104465417232554)) (node (lf 130305886871693) (lf 8707773006888699510796) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091597) (lf 882798990016725030) (lf 139104396091597) (lf 139104396091597)) (lf 6420169578360718196752))) (node (node (node (lf 1220629) (lf 9297933718055750565916) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 13154394180) (lf 3825639465) (lf 3825639465)) (node (lf 119311307415701) (lf 765693303332323348) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204310192311) (lf 9224317890641246437426) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 103914386137229) (lf 9298140884738121613342) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107373) (lf 1107970178647539720) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356819) (lf 882798990016725014) (lf 138003676356819) (lf 138003676356819)) (lf 17114816735)) (node (node (lf 102816082665643) (lf 1157532865769537548) (lf 102816082665643) (lf 102816082665643)) (node (lf 14430101705) (lf 882782497342144524) (lf 14430101705) (lf 14430101705)) (node (lf 1827033) (lf 9076743924857162055706) (lf 1827033) (lf 1827033)) (lf 3391829)) (node (node (lf 11879653521) (lf 801729254693158938) (lf 11879653521) (lf 11879653521)) (node (lf 1504253957957607438) (lf 9076897039547911536652) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 17114456239) (lf 945866977925742630) (lf 17114456239) (lf 17114456239)) (lf 7600833256674315042832))) (node (node (node (lf 47830836387863) (lf 9150422815860589019164) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 1062964971585765458) (lf 1531963) (lf 1531963)) (node (lf 12618104422856315822102) (lf 7453286327881157722132) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 69827377979451) (lf 129755526299716) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 104464343359642) (lf 7896026217641687826484) (lf 104464343359642) (lf 104464343359642)) (node (lf 8523341871) (lf 945849385739436040) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 945866977925742614) (lf 6241869901) (lf 6241869901)) (lf 3514795)) (node (node (lf 59927477723149) (lf 10804838414) (lf 59927477723149) (lf 59927477723149)) (node (lf 6040420427) (lf 9224110704167666089996) (lf 6040420427) (lf 6040420427)) (node (lf 15906676901) (lf 7748398213060121411620) (lf 15906676901) (lf 15906676901)) (lf 3375473)) (node (node (lf 1482805) (lf 882795697723179044) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 882798990016725006) (lf 5436416017) (lf 5436416017)) (node (lf 16846332147) (lf 7231925411090868355114) (lf 16846332147) (lf 16846332147)) (lf 6641539518842936737816))))) (node (node (node (node (node (lf 40133852274697) (lf 8043492068447412797464) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325524299827) (lf 1107975676205760545) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448465) (lf 11945787406) (lf 14027448465) (lf 14027448465)) (node (lf 16577880243) (lf 9224173771055123808298) (lf 16577880243) (lf 16577880243))) (node (node (lf 47282624069655) (lf 8043699236229295472668) (lf 47282624069655) (lf 47282624069655)) (node (lf 34638576115739) (lf 1126015366369067090) (lf 34638576115739) (lf 34638576115739)) (node (lf 16577650899) (lf 7453367392674450538516) (lf 16577650899) (lf 16577650899)) (node (lf 68177976049722) (lf 9076861041537218084932) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 270367) (lf 8043699252721969889338) (lf 270367) (lf 270367)) (node (lf 17114325179) (lf 945853783786012680) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 14093533206) (lf 6241820701) (lf 6241820701)) (lf 3457297)) (node (node (lf 130304007577771) (lf 115459526115342) (lf 130304007577771) (lf 130304007577771)) (node (lf 119860593524939) (lf 1062926485121449996) (lf 119860593524939) (lf 119860593524939)) (node (lf 974887) (lf 9224137738959569895460) (lf 974887) (lf 974887)) (lf 3408249))) (node (node (node (lf 112711552966797) (lf 7822338305145354944536) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025301) (lf 129751030005798) (lf 134702591025301) (lf 134702591025301)) (node (lf 119861130461395) (lf 1126015363751493646) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104933028069) (lf 9002956957358282653738) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 50031738724379) (lf 6862972508620426952734) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276715) (lf 1107962482066030600) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564384921) (lf 129752305074196) (lf 14564384921) (lf 14564384921)) (node (lf 9298289549712696230074) (lf 9076897073632771997770) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 98967590600869) (lf 88520618311688) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564861) (lf 1108000964973576200) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 9224110711864247484442) (lf 6376087631) (lf 6376087631)) (lf 3391789)) (node (node (lf 8707709976289488486540) (lf 909808493555621908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59929625468941) (lf 9002812825677532119052) (lf 59929625468941) (lf 59929625468941)) (node (lf 68177238007852) (lf 9224281854147646013476) (lf 68177238007852) (lf 68177238007852)) (lf 3506559))) (node (node (node (lf 44531361882121) (lf 9297870667660967264284) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633159703) (lf 1125993376136511530) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 7231817312605183361044) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523817079) (lf 9076680887656518287410) (lf 8523817079) (lf 8523817079))) (node (node (lf 33537051025429) (lf 9297996769550045495326) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124085) (lf 1107966880112607240) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694859) (lf 909817289648668694) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345131228) (lf 137455329034356) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 101166882300068) (lf 88520081391628) (lf 101166882300068) (lf 101166882300068)) (node (lf 46184589230149) (lf 1125976880843964428) (lf 46184589230149) (lf 46184589230149)) (node (lf 17114587295) (lf 7453367395972985421850) (lf 17114587295) (lf 17114587295)) (lf 3547567)) (node (node (lf 7583703085) (lf 1318934) (lf 7583703085) (lf 7583703085)) (node (lf 121509793800333) (lf 8707809035685718540300) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307497500845) (lf 1125993373518610470) (lf 130307497500845) (lf 130307497500845)) (lf 6198817656675055681552))) (node (node (node (lf 46181367611413) (lf 6862999529118679597084) (lf 46181367611413) (lf 46181367611413)) (node (lf 8120639513) (lf 945866983227408458) (lf 8120639513) (lf 8120639513)) (node (lf 8117540287063797563540) (lf 1062930883167961108) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144050111280234678) (lf 9003074055346641010738) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8117414157133615890572) (lf 7600878305864728363048) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16980091061) (lf 1062939679260966920) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855819) (lf 1107978974740693014) (lf 138003407855819) (lf 138003407855819)) (lf 9445881521099733975230)) (node (node (lf 128655344107691) (lf 1157540562351046668) (lf 128655344107691) (lf 128655344107691)) (node (lf 1646665) (lf 1125976880844029964) (lf 1646665) (lf 1646665)) (node (lf 1810593) (lf 9076897047244492931098) (lf 1810593) (lf 1810593)) (lf 3539287)) (node (node (lf 3624304691) (lf 10335035418) (lf 3624304691) (lf 3624304691)) (node (lf 1695947) (lf 1098959680723648526) (lf 1695947) (lf 1695947)) (node (lf 139653681889454) (lf 1098993765584617510) (lf 139653681889454) (lf 139653681889454)) (lf 8043618164838932889616)))) (node (node (node (node (lf 39584029343753) (lf 7895963151853741735960) (lf 39584029343753) (lf 39584029343753)) (node (lf 64324987297813) (lf 97867339808806) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948553) (lf 1062957271447273486) (lf 16174948553) (lf 16174948553)) (node (lf 9224480056519836713138) (lf 8707746001783609655338) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759301653) (lf 8855419025868775440412) (lf 31337759301653) (lf 31337759301653)) (node (lf 32439015923739) (lf 16375881844) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973401685) (lf 9076680871163843870740) (lf 5973401685) (lf 5973401685)) (node (lf 139105067229371) (lf 9224480030123436720196) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1319071) (lf 8855419042361449857082) (lf 1319071) (lf 1319071)) (node (lf 12819226783) (lf 13153894408) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 1126015363751493654) (lf 14832853205) (lf 14832853205)) (lf 3408153)) (node (node (lf 103915460059277) (lf 135250735710222) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 6567806579146423091212) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 8707664933691781955620) (lf 15906726091) (lf 15906726091)) (lf 3539321))) (node (node (node (lf 112161730035853) (lf 6346391615862070296604) (lf 112161730035853) (lf 112161730035853)) (node (lf 9002857885867424759972) (lf 137449758998566) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 16778215438) (lf 1744981) (lf 1744981)) (node (lf 136905641205941) (lf 137450362978346) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 49481915793435) (lf 7896017198347805163550) (lf 49481915793435) (lf 49481915793435)) (node (lf 138001528610987) (lf 129749619949576) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885001) (lf 9003074038853966594068) (lf 16711885001) (lf 16711885001)) (node (lf 68727732084829) (lf 134154512400466) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 125356406571173) (lf 10804838408) (lf 125356406571173) (lf 125356406571173)) (node (lf 2105535) (lf 16509747208) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 945840589646381082) (lf 8523604055) (lf 8523604055)) (lf 3391797)) (node (node (lf 26941189349391) (lf 10805739540) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323595) (lf 7748515293456293724172) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057873069) (lf 129753378816036) (lf 132507057873069) (lf 132507057873069)) (lf 6198790635077291409424))) (node (node (node (lf 82209907429036952849072136) (lf 8043537106642709839900) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1107989974287311026) (lf 11945787425) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 134704738771155) (lf 6567779561946705330196) (lf 134704738771155) (lf 134704738771155)) (node (lf 567519531733008438) (lf 8707773027779420438578) (lf 567519531733008438) (lf 567519531733008438))) (node (node (lf 85837127663781805736280084) (lf 7822338308443889827870) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094074925) (lf 115454224023560) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608357357895706) (lf 1098968476816801814) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872510601273245884) (lf 9224480056511715786868) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12349472937) (lf 1157515273583230988) (lf 12349472937) (lf 12349472937)) (node (lf 117111747322053) (lf 7748299120674179547148) (lf 117111747322053) (lf 117111747322053)) (node (lf 778321) (lf 9076680874462378754074) (lf 778321) (lf 778321)) (lf 3457353)) (node (node (lf 11879702701) (lf 135247849332758) (lf 11879702701) (lf 11879702701)) (node (lf 8117504253868195217548) (lf 129751768203276) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855504637150434525356) (lf 1062947375842476070) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 7526983229984559317008))) (node (node (node (lf 117110136348821) (lf 7379535384781250838556) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622839) (lf 17248632906) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834291348) (lf 7231889370199221420052) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13872528070710125068344) (lf 9002920942854914785348) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 52228882915351) (lf 7527055302971760164908) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341815) (lf 97859890626568) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 909834881834975254) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056881)) (node (node (lf 59926672416811) (lf 1107962482066202636) (lf 59926672416811) (lf 59926672416811)) (node (lf 1477229061658451976) (lf 6272631652368769122316) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 9445732885817342951584) (lf 1062939679260983332) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3440993)) (node (node (lf 133602945179827) (lf 1098966830100152346) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436465225) (lf 90162503909390) (lf 5436465225) (lf 5436465225)) (node (lf 1657395039200477232) (lf 16375513126) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 5829873772398985314328)))) (node (node (node (node (lf 24740957921293) (lf 7527046284777389129752) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716973740181) (lf 111061479538726) (lf 101716973740181) (lf 101716973740181)) (node (lf 50033618231379) (lf 13556596750) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305913909) (lf 7748542331546732412970) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 119309428007061) (lf 6346436652957855711262) (lf 119309428007061) (lf 119309428007061)) (node (lf 94905178124558541550665770) (lf 16778535034) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901717) (lf 8707773011286746021908) (lf 8120901717) (lf 8120901717)) (node (lf 140204578857147) (lf 9076743951245441122378) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1351717) (lf 88520082333708) (lf 1351717) (lf 1351717)) (node (lf 516153) (lf 945866977925742600) (lf 516153) (lf 516153)) (node (lf 14832804045) (lf 16778215446) (lf 14832804045) (lf 14832804045)) (lf 3522841)) (node (node (lf 130304007577765) (lf 1157515274120101908) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710789) (lf 93467883945996) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925291) (lf 8707745998485074772004) (lf 1925291) (lf 1925291)) (lf 3441021))) (node (node (node (lf 43433863553039) (lf 6862900449926877265948) (lf 43433863553039) (lf 43433863553039)) (node (lf 9002857885867424645268) (lf 909820594022334506) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327672045651) (lf 1126035154961088526) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664330421) (lf 9076897056040585953322) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120409073901723) (lf 7379535385880762466334) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001260109979) (lf 81366410756104) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626206978131) (lf 9224470996535902896148) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672658419772) (lf 9076861049233799479378) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3691372583) (lf 111061479538696) (lf 3691372583) (lf 3691372583)) (node (lf 1515697) (lf 1108019656671526920) (lf 1515697) (lf 1515697)) (node (lf 14967070935) (lf 1125984577425555482) (lf 14967070935) (lf 14967070935)) (lf 3440955)) (node (node (lf 11142112670088899641358) (lf 1125988427461771284) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 112713566560397) (lf 9224254819355742208012) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091621) (lf 9224434976534976888868) (lf 139104396091621) (lf 139104396091621)) (lf 7895891089861657165840))) (node (node (node (lf 114359947894924) (lf 7527046286976412385308) (lf 114359947894924) (lf 114359947894924)) (node (lf 135252682399922) (lf 909834887673495620) (lf 135252682399922) (lf 135252682399922)) (node (lf 134704470319301) (lf 9002749779680795328532) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672183) (lf 115460666966066) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 103914386186389) (lf 8043744273325080887326) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107757) (lf 882790193923571720) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139083) (lf 311318) (lf 138003542139083) (lf 138003542139083)) (lf 14093889002893577273406)) (node (node (lf 3087368235) (lf 765700456734605324) (lf 3087368235) (lf 3087368235)) (node (lf 125358017413317) (lf 9224038646573628030988) (lf 125358017413317) (lf 125358017413317)) (node (lf 1056849) (lf 115459056353306) (lf 1056849) (lf 1056849)) (lf 3539277)) (node (node (lf 11879686313) (lf 88521021112346) (lf 11879686313) (lf 11879686313)) (node (lf 44535523139599) (lf 9003074034455920082956) (lf 44535523139599) (lf 44535523139599)) (node (lf 16174932143) (lf 1062957271447273510) (lf 16174932143) (lf 16174932143)) (lf 6420241635954756255760))) (node (node (node (lf 116560313417877) (lf 7896044218846057807900) (lf 116560313417877) (lf 116560313417877)) (node (lf 12416524441) (lf 1126010968322555978) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003799) (lf 9002776801278559600660) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058410180837560) (lf 8707809066472044118084) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 86441664369572614550798350) (lf 7600977387255553949740) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228309023) (lf 137447141064712) (lf 4228309023) (lf 4228309023)) (node (lf 9224362949183415074970) (lf 1098986069003108374) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2105585)) (node (node (lf 59926403964941) (lf 10804707342) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 8707601870102859120652) (lf 1663051) (lf 1663051)) (node (lf 16242262244) (lf 6567806592340562624548) (lf 16242262244) (lf 16242262244)) (lf 3539297)) (node (node (lf 133053122248883) (lf 90168610832420) (lf 133053122248883) (lf 133053122248883)) (node (lf 7583965261) (lf 311310) (lf 7583965261) (lf 7583965261)) (node (lf 16174948529) (lf 1108015258624950310) (lf 16174948529) (lf 16174948529)) (lf 7895909108658213191704)))) (node (node (node (node (lf 41783321034765) (lf 6715425574329711493144) (lf 41783321034765) (lf 41783321034765)) (node (lf 99517816152213) (lf 1318950) (lf 99517816152213) (lf 99517816152213)) (node (lf 6040502355) (lf 14093533198) (lf 6040502355) (lf 6040502355)) (node (lf 65978550091828) (lf 9076707904856236048426) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 118759605141657) (lf 8043537107742221467678) (lf 118759605141657) (lf 118759605141657)) (node (lf 138001394393267) (lf 76968364179464) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901657) (lf 8707809040083765051412) (lf 8120901657) (lf 8120901657)) (node (lf 9372081034555501134042) (lf 135253487173706) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 3489988645) (lf 111061479989322) (lf 3489988645) (lf 3489988645)) (node (lf 499761) (lf 1126010965704917000) (lf 499761) (lf 499761)) (node (lf 14832738461) (lf 1126035154961088534) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 130304812884109) (lf 765700457271476244) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 7231925394598193938444) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 7748542328248197529636) (lf 1941613) (lf 1941613)) (lf 3359103))) (node (node (node (lf 42884040622095) (lf 7895918118056491204636) (lf 42884040622095) (lf 42884040622095)) (node (lf 34638307680295) (lf 11409563690) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327403610181) (lf 9932292116) (lf 64327403610181) (lf 64327403610181)) (node (lf 9150688575524852891828) (lf 7748515314347014651954) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 119859250954395) (lf 7896044219945569435678) (lf 119859250954395) (lf 119859250954395)) (node (lf 9224227824150620029082) (lf 945837291111350280) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909905995) (lf 1125984577425457174) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067245805) (lf 134156257230956) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31338833174565) (lf 129751030005768) (lf 31338833174565) (lf 31338833174565)) (node (lf 2105521) (lf 9395355660) (lf 2105521) (lf 2105521)) (node (lf 14967038159) (lf 7231925402294775332890) (lf 14967038159) (lf 14967038159)) (lf 3440961)) (node (node (lf 3288719377) (lf 93469293232150) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323589) (lf 9002920912068589207564) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091565) (lf 945849385739436070) (lf 139104396091565) (lf 139104396091565)) (lf 6862891436130552741904))) (node (node (node (lf 29139004497941) (lf 6862972507520915324956) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639449) (lf 1062957275004371012) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771093) (lf 801722100888158228) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144050661371822294) (lf 129754318340146) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 121506572181645) (lf 9371927861033094037534) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685107357) (lf 1125984577425457160) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 909820588183601174) (lf 122610245066907) (lf 122610245066907)) (lf 17114816703)) (node (node (lf 129205167038635) (lf 909815644810723340) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695945) (lf 909804095509020684) (lf 1695945) (lf 1695945)) (node (lf 1827025) (lf 129752707727386) (lf 1827025) (lf 1827025)) (lf 3424597)) (node (node (lf 16174686377) (lf 882794047985975322) (lf 16174686377) (lf 16174686377)) (node (lf 14027448523) (lf 9224470992137856385036) (lf 14027448523) (lf 14027448523)) (node (lf 139654084772046) (lf 13556596774) (lf 139654084772046) (lf 139654084772046)) (lf 8043555114444149587984))) (node (node (node (lf 47832447000599) (lf 9297996768450533867548) (lf 47832447000599) (lf 47832447000599)) (node (lf 33539064487979) (lf 1098993768604794962) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564384979) (lf 7748434233061047418900) (lf 14564384979) (lf 14564384979)) (node (lf 68727731871803) (lf 134153572876356) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 122056529404058) (lf 7822257255745224917044) (lf 122056529404058) (lf 122056529404058)) (node (lf 8523341855) (lf 11408850952) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 13556596758) (lf 8389369947) (lf 8389369947)) (lf 3547567)) (node (node (lf 90673421238059478307651596) (lf 93469293232142) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6040436811) (lf 801717702841647116) (lf 6040436811) (lf 6040436811)) (node (lf 16443547845) (lf 93469494558756) (lf 16443547845) (lf 16443547845)) (lf 3457393)) (node (node (lf 31339638579237) (lf 909817295487451172) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965201) (lf 909820588183601166) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 7453286339975785627690) (lf 16443662547) (lf 16443662547)) (lf 6862900447727854010392))))) (node (node (node (node (node (lf 40134926016521) (lf 6346436649659320827928) (lf 40134926016521) (lf 40134926016521)) (node (lf 29140480991253) (lf 1125990077601628196) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432137) (lf 909834881834975246) (lf 14027432137) (lf 14027432137)) (node (lf 16846315731) (lf 7453367404769078444074) (lf 16846315731) (lf 16846315731))) (node (node (lf 47282624118807) (lf 8043708243428550230044) (lf 47282624118807) (lf 47282624118807)) (node (lf 67624193450035) (lf 1126015364221583442) (lf 67624193450035) (lf 67624193450035)) (node (lf 16577716439) (lf 7748515297854340235284) (lf 16577716439) (lf 16577716439)) (node (lf 69277487677498) (lf 9224434994127162933316) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 270365) (lf 8043708259921224646714) (lf 270365) (lf 270365)) (node (lf 12819292335) (lf 11945787400) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 1062964968028782614) (lf 8389369933) (lf 8389369933)) (lf 3490065)) (node (node (lf 103915460059301) (lf 1318926) (lf 103915460059301) (lf 103915460059301)) (node (lf 128656686547147) (lf 1098955282677284876) (lf 128656686547147) (lf 128656686547147)) (node (lf 24025940006) (lf 7231925407792333471780) (lf 24025940006) (lf 24025940006)) (lf 3424633))) (node (node (node (lf 94568470151309) (lf 7822347312344609701912) (lf 94568470151309) (lf 94568470151309)) (node (lf 103915996881045) (lf 134148203528225) (lf 103915996881045) (lf 103915996881045)) (node (lf 133055269994707) (lf 15838576654) (lf 133055269994707) (lf 133055269994707)) (node (lf 139104933028053) (lf 129753781469226) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 50031738740763) (lf 8043564129339985739806) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276699) (lf 107756703039496) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368585) (lf 134150351650836) (lf 14564368585) (lf 14564368585)) (node (lf 9372076526007534436538) (lf 9224471026222716846154) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1026919682631073957) (lf 10804707336) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1564857) (lf 1126015363751493640) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 765696601867206682) (lf 8523604059) (lf 8523604059)) (lf 3506477)) (node (node (lf 8707709974640019669132) (lf 909815645347594260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 9076599801972504543244) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 61579966644268) (lf 115459727441956) (lf 61579966644268) (lf 61579966644268)) (lf 3539327))) (node (node (node (lf 44533509398537) (lf 9371657643955939688476) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669491) (lf 882803394304573490) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632852) (lf 84672327663636) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 9224254840246463135794) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129237069845) (lf 9371783745845017919518) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124077) (lf 1125981278890524680) (lf 4094124077) (lf 4094124077)) (node (lf 50033349713947) (lf 945846087204503574) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513900345131196) (lf 137455463252086) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 101166882300068) (lf 725160913262510092) (lf 101166882300068) (lf 101166882300068)) (node (lf 5100863557) (lf 666609713215078412) (lf 5100863557) (lf 5100863557)) (node (lf 9371950412022486253726) (lf 7748515301152875118618) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3375433)) (node (node (lf 3288670225) (lf 2105366) (lf 3288670225) (lf 3288670225)) (node (lf 130305886822541) (lf 9002956940865608237068) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 882803388063301670) (lf 139104127393965) (lf 139104127393965)) (lf 6346391609265000529936))) (node (node (node (lf 46182978224149) (lf 8043591149838238384156) (lf 46182978224149) (lf 46182978224149)) (node (lf 12416639157) (lf 13556596769) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834406036) (lf 1098959680723795988) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2039929) (lf 9224471013028577312818) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 7896026211044618059816) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 1098968476816801800) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 1125993373518610454) (lf 120410684874907) (lf 120410684874907)) (lf 1056895)) (node (node (lf 128655344124075) (lf 10805673996) (lf 128655344124075) (lf 128655344124075)) (node (lf 44535120437257) (lf 693631310979350540) (lf 44535120437257) (lf 44535120437257)) (node (lf 1777873) (lf 882795691481808932) (lf 1777873) (lf 1777873)) (lf 3391835)) (node (node (lf 3892740147) (lf 10805788698) (lf 3892740147) (lf 3892740147)) (node (lf 14966972619) (lf 180238) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 1108000964973576230) (lf 1974385) (lf 1974385)) (lf 7527172381168909221904)))) (node (node (node (node (lf 39585103085577) (lf 8043537104443686584344) (lf 39585103085577) (lf 39585103085577)) (node (lf 93091568025198314593337364) (lf 97865192325158) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027399313) (lf 1098986069003108366) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 9002893906963499352106) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107210772) (lf 9150566931048665137180) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67623924949035) (lf 16375619700) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401673) (lf 9224254823753788719124) (lf 5973401673) (lf 5973401673)) (node (lf 139105067163867) (lf 115462277578826) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1319069) (lf 9150566947541339553850) (lf 1319069) (lf 1319069)) (node (lf 17114325167) (lf 1098986069003108360) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 15838576662) (lf 14832853197) (lf 14832853197)) (lf 3424537)) (node (node (lf 130304812884139) (lf 137449758998542) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535388921925) (lf 7231889365801174908940) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726059) (lf 7453367401470543560740) (lf 15906726059) (lf 15906726059)) (lf 3375485))) (node (node (node (lf 918828892453732493) (lf 6420178592157042720796) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 9002857885867424759956) (lf 801734202965245994) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972369477) (lf 1108015258624950286) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641074869) (lf 9003074050948594499626) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 49481915809819) (lf 8043591150937750011934) (lf 49481915809819) (lf 49481915809819)) (node (lf 138001528610971) (lf 135247849177096) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564270233) (lf 9076861015148939018260) (lf 14564270233) (lf 14564270233)) (node (lf 68727732084797) (lf 135254024044626) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 30239724216359) (lf 93469293232136) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548473) (lf 16778215432) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 10335076378) (lf 6376054815) (lf 6376054815)) (lf 3424565)) (node (node (lf 26941189316623) (lf 1062938032678469652) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 107761535320076) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639757) (lf 134151425392676) (lf 139104127639757) (lf 139104127639757)) (lf 6346364587667236257808))) (node (node (node (lf 82209907429036952849055752) (lf 9297915703657241051164) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1107989974287311026) (lf 11946696754) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 119311307530389) (lf 7231862348601457147924) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204444672243) (lf 9002920932959310135346) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 85837127663781805736280076) (lf 8043699237328807100446) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094074909) (lf 180232) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439179) (lf 93461307244566) (lf 121510733439179) (lf 121510733439179)) (lf 2089087)) (node (node (lf 101166882300068) (lf 76968364351500) (lf 101166882300068) (lf 101166882300068)) (node (lf 125907840344261) (lf 81373255860236) (lf 125907840344261) (lf 125907840344261)) (node (lf 761945) (lf 9224254827052323602458) (lf 761945) (lf 761945)) (lf 3391821)) (node (node (lf 11879702697) (lf 137449758998550) (lf 11879702697) (lf 11879702697)) (node (lf 8707854109071898132620) (lf 134149814779916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 1107983372787269670) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 8043492064049366286352))) (node (node (node (lf 98966516727957) (lf 7527109337371195686940) (lf 98966516727957) (lf 98966516727957)) (node (lf 12416622761) (lf 1062960573539254346) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 7453250299084138692628) (lf 1761367) (lf 1761367)) (node (lf 136905775554745) (lf 9076707919149887209540) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 34636696870927) (lf 7822230229749414133804) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341807) (lf 115454224154632) (lf 4228341807) (lf 4228341807)) (node (lf 8191345281055680184474) (lf 945863679390810134) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105599)) (node (node (lf 24741897609229) (lf 1107974028415385612) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399365) (lf 7231862344203410636812) (lf 14027399365) (lf 14027399365)) (node (lf 1925349) (lf 1098968476816818212) (lf 1925349) (lf 1925349)) (lf 3473761)) (node (node (lf 133603213615283) (lf 1107974029354909722) (lf 133603213615283) (lf 133603213615283)) (node (lf 7583965263) (lf 882795691481792526) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132188794928) (lf 16509747238) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 6198808653873847435288)))) (node (node (node (node (lf 42333143965709) (lf 7895981166252251250712) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702591025331) (lf 115454224154657) (lf 134702591025331) (lf 134702591025331)) (node (lf 49483795300435) (lf 1062960569982205966) (lf 49483795300435) (lf 49483795300435)) (node (lf 68727329169461) (lf 111062083518506) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101165808427156) (lf 6420223629252828135454) (lf 101165808427156) (lf 101165808427156)) (node (lf 94905178124558541550600218) (lf 17249026170) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385241) (lf 9002920916466635718676) (lf 5973385241) (lf 5973385241)) (node (lf 140204578660539) (lf 9224317903835385970762) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 29140078370853) (lf 10805583886) (lf 29140078370853) (lf 29140078370853)) (node (lf 516145) (lf 13556596744) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 1099008059235991574) (lf 16980353237) (lf 16980353237)) (lf 3391773)) (node (node (lf 130304007577741) (lf 81366410862612) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 9002776796880513089548) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 9002893903664964468772) (lf 16846250187) (lf 16846250187)) (lf 3473789))) (node (node (node (lf 43433863667727) (lf 7526983236581629083676) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 909820591874850858) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 81366410772500) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513108) (lf 9224471008630530801706) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 102265185861787) (lf 7527109338470707314718) (lf 102265185861787) (lf 102265185861787)) (node (lf 138001260044443) (lf 801722100888010760) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398278171) (lf 9224480003735157653524) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658288700) (lf 9224435001823744327762) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 29689901285415) (lf 115459526115336) (lf 29689901285415) (lf 29689901285415)) (node (lf 1515681) (lf 1126035154961088520) (lf 1515681) (lf 1515681)) (node (lf 14967070927) (lf 7231889373497756303386) (lf 14967070927) (lf 14967070927)) (lf 3522875)) (node (node (lf 11879702699) (lf 90170758299670) (lf 11879702699) (lf 11879702699)) (node (lf 130306960629963) (lf 7748542315054057996300) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057823949) (lf 9076897052742051069988) (lf 132507057823949) (lf 132507057823949)) (lf 8043465042451602014224))) (node (node (node (lf 936845490254913676) (lf 7822194192156302082076) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1515577) (lf 945863684692525124) (lf 1515577) (lf 1515577)) (node (lf 117112149942421) (lf 9076536755975767752724) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775308983) (lf 8707809056576439468082) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 103914386186381) (lf 8855419026968287068190) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107741) (lf 945840589646282760) (lf 8389107741) (lf 8389107741)) (node (lf 121510733373595) (lf 129749620146198) (lf 121510733373595) (lf 121510733373595)) (lf 14093889002893308837950)) (node (node (lf 3892674603) (lf 801729253753634828) (lf 3892674603) (lf 3892674603)) (node (lf 125358554284229) (lf 738667307118805004) (lf 125358554284229) (lf 125358554284229)) (node (lf 106390194915959185433296928) (lf 8707809043382299934746) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359055)) (node (node (lf 11879686289) (lf 84671052693530) (lf 11879686289) (lf 11879686289)) (node (lf 52232104534031) (lf 9076861010750892507148) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114685647) (lf 1098986069003108390) (lf 17114685647) (lf 17114685647)) (lf 6715389541134645952528))) (node (node (node (lf 954862087519273109) (lf 8043618171436002656284) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16711622825) (lf 14094180434) (lf 16711622825) (lf 16711622825)) (node (lf 12618104422856315822162) (lf 9224137730163476873236) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2056315) (lf 9076743947946906239044) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614550765582) (lf 9298077842039919706156) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341879) (lf 882798990016725000) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956382669815962) (lf 1107993268392067094) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3449251)) (node (node (lf 33538124849165) (lf 88521021014030) (lf 33538124849165) (lf 33538124849165)) (node (lf 50033081294923) (lf 9002749775282748817420) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443613413) (lf 7231889378995314442276) (lf 16443613413) (lf 16443613413)) (lf 3359079)) (node (node (lf 133053390684339) (lf 765702107411333156) (lf 133053390684339) (lf 133053390684339)) (node (lf 5436448785) (lf 134148203528206) (lf 5436448785) (lf 5436448785)) (node (lf 1153054011597390000) (lf 1126029657402867750) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 8043483061248158040088)))) (node (node (node (node (lf 41784394776589) (lf 7896017195049270280216) (lf 41784394776589) (lf 41784394776589)) (node (lf 134702322573477) (lf 1056806) (lf 134702322573477) (lf 134702322573477)) (node (lf 120410953392339) (lf 1062964968028782606) (lf 120410953392339) (lf 120410953392339)) (node (lf 68177573347380) (lf 9224281857446180896810) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 1269787) (lf 6862963501421172195358) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 882782497342062600) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384981) (lf 9002956945263654748180) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034555501134010) (lf 137452510462026) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 3490021413) (lf 137449759055994) (lf 3490021413) (lf 3490021413)) (node (lf 466993) (lf 14093533192) (lf 466993) (lf 466993)) (node (lf 16980353181) (lf 7453223280784909303834) (lf 16980353181) (lf 16980353181)) (lf 3490079)) (node (node (lf 6936768500368374268044) (lf 1157518572655034388) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59929625468997) (lf 7453286323483111211020) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930605) (lf 111061680865316) (lf 68727060930605) (lf 68727060930605)) (lf 3383707))) (node (node (node (lf 42884040736783) (lf 8043492070646436053020) (lf 42884040736783) (lf 42884040736783)) (node (lf 30239992635415) (lf 1062942981353209898) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972254741) (lf 1062930883167830036) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298262528114529304756) (lf 107764085456946) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 119859250970779) (lf 8043618172535514284062) (lf 119859250970779) (lf 119859250970779)) (node (lf 9224227824150619963546) (lf 9932275720) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909905947) (lf 90162503909398) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067245789) (lf 135255768875116) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 22542605918217) (lf 134151224066056) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445588753034933305504) (lf 1062926485121253388) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 7748434236359582302234) (lf 14967038111) (lf 14967038111)) (lf 3473729)) (node (node (lf 7583703087) (lf 97867339808790) (lf 7583703087) (lf 7583703087)) (node (lf 114912724033677) (lf 9076707888363561631756) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057627309) (lf 11408850982) (lf 132507057627309) (lf 132507057627309)) (lf 7600761199080276983824))) (node (node (node (lf 46731190542357) (lf 7527055294175667142684) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639541) (lf 1098986072023400516) (lf 8120639541) (lf 8120639541)) (node (lf 121510330671253) (lf 882786895388786708) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144050661371822262) (lf 134152364916786) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 8117288054694580748428) (lf 6715425583125804515368) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980091067) (lf 765702099425329160) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356811) (lf 945849385739436054) (lf 138003676356811) (lf 138003676356811)) (lf 140204578693311)) (node (node (lf 102266259734699) (lf 945832893064945676) (lf 102266259734699) (lf 102266259734699)) (node (lf 1761481) (lf 945832893064855564) (lf 1761481) (lf 1761481)) (node (lf 1826977) (lf 134150754304026) (lf 1826977) (lf 1826977)) (lf 3539285)) (node (node (lf 16174686353) (lf 909815645750247450) (lf 16174686353) (lf 16174686353)) (node (lf 14027448523) (lf 909808493555515406) (lf 14027448523) (lf 14027448523)) (node (lf 139654084772014) (lf 1126010965704917030) (lf 139654084772014) (lf 139654084772014)) (lf 7527055287578597376016))) (node (node (node (lf 47832447049751) (lf 9371783744745506291740) (lf 47832447049751) (lf 47832447049751)) (node (lf 33539064487963) (lf 1098993766457311314) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804250415315) (lf 97866467393556) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827243499579) (lf 135253084520516) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 999903581619609754) (lf 8043618184630142189620) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12819325111) (lf 1107978974740693000) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 1062960569982205974) (lf 6241869853) (lf 6241869853)) (lf 3375377)) (node (node (lf 90673421238059478307602444) (lf 97867339808782) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120410416455883) (lf 882782497342275596) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443547813) (lf 8707628904894762926116) (lf 16443547813) (lf 16443547813)) (lf 3482023)) (node (node (lf 64325255864371) (lf 945846092506480676) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027448525) (lf 945849385739436046) (lf 14027448525) (lf 14027448525)) (node (lf 16443662515) (lf 7748434245155675324458) (lf 16443662515) (lf 16443662515)) (lf 7526983234382605828120))))) (node (node (node (node (node (lf 40134926082057) (lf 6420223625954293252120) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987412517) (lf 93469293232166) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948557) (lf 945863679390810126) (lf 16174948557) (lf 16174948557)) (node (lf 16846315699) (lf 7748515309948968140842) (lf 16846315699) (lf 16846315699))) (node (node (lf 1253401) (lf 8043735265026314502172) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 15839010924) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108007568621101266) (lf 107762072190996) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204713140467) (lf 9076897070334237114436) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 270361) (lf 8043735281518988918842) (lf 270361) (lf 270361)) (node (lf 12819292319) (lf 1098976173398310920) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 1098993765584617494) (lf 6241755165) (lf 6241755165)) (lf 3522833)) (node (node (lf 95119232770189) (lf 129753177489422) (lf 95119232770189) (lf 95119232770189)) (node (lf 128657491853515) (lf 1107962482066243596) (lf 128657491853515) (lf 128657491853515)) (node (lf 1941739) (lf 7453286336677250744356) (lf 1941739) (lf 1941739)) (lf 3449251))) (node (node (node (lf 112160656195725) (lf 7896134288639582126104) (lf 112160656195725) (lf 112160656195725)) (node (lf 134702322458773) (lf 135247849373729) (lf 134702322458773) (lf 134702322458773)) (node (lf 133055538430163) (lf 16375513102) (lf 133055538430163) (lf 133055538430163)) (node (lf 139104933028021) (lf 134151828045866) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 31887850700827) (lf 6715425577628246376478) (lf 31887850700827) (lf 31887850700827)) (node (lf 138001528610995) (lf 115454223958024) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885013) (lf 135249863294996) (lf 16711885013) (lf 16711885013)) (node (lf 2072701) (lf 9224480033421971603530) (lf 2072701) (lf 2072701))) (node (node (lf 125355869667493) (lf 88521021014024) (lf 125355869667493) (lf 125355869667493)) (node (lf 1564849) (lf 15838576648) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 801725399423041562) (lf 6376087583) (lf 6376087583)) (lf 3522861)) (node (node (lf 8707709976289488437388) (lf 945837291111456788) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 9224173754562449391628) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68177036410924) (lf 9002956954059747770404) (lf 68177036410924) (lf 68177036410924)) (lf 5756068777307456864272))) (node (node (node (lf 82208726765350394861289480) (lf 6715371533333206204444) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135802505322675) (lf 909824992068845618) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762974726248130400518164) (lf 738671705299648532) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440148023) (lf 7748542335944778924082) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 33537051025421) (lf 8043681222930297585694) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094124061) (lf 2550317064) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694811) (lf 11006148630) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513900345000124) (lf 9076897092324469669996) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11812544676) (lf 725164211797442572) (lf 11812544676) (lf 11812544676)) (node (lf 5637734469) (lf 7231790286609372577804) (lf 5637734469) (lf 5637734469)) (node (lf 778333) (lf 107762474844186) (lf 778333) (lf 778333)) (lf 3408201)) (node (node (lf 7583703081) (lf 129753177489430) (lf 7583703081) (lf 7583703081)) (node (lf 130306960629901) (lf 9076743917160580661260) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368016167116) (lf 945853783786012710) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 6862900443329807499280))) (node (node (node (lf 46182978256917) (lf 6863008536317934354460) (lf 46182978256917) (lf 46182978256917)) (node (lf 12416639145) (lf 13557309514) (lf 12416639145) (lf 12416639145)) (node (lf 9002984002601856041108) (lf 1125981278890672148) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 113643749955258445950812216) (lf 7748542345840383574084) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 17044242358287) (lf 8043618178033072422952) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091053) (lf 1125990074983677960) (lf 16980091053) (lf 16980091053)) (node (lf 138003407855771) (lf 945853783786012694) (lf 138003407855771) (lf 138003407855771)) (lf 1056893)) (node (node (lf 1417261) (lf 1062938032141598732) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 7231817308207136849932) (lf 48933166948361) (lf 48933166948361)) (node (lf 1777825) (lf 945846087204519972) (lf 1777825) (lf 1777825)) (lf 3375457)) (node (node (lf 3892756531) (lf 1062934181702803482) (lf 3892756531) (lf 3892756531)) (node (lf 1827023) (lf 945840589646282766) (lf 1827023) (lf 1827023)) (node (lf 62129722499121) (lf 1126015363751493670) (lf 62129722499121) (lf 62129722499121)) (lf 7600977371862391160848)))) (node (node (node (node (lf 39585103151113) (lf 6641602569237720039448) (lf 39585103151113) (lf 39585103151113)) (node (lf 93091568025198314593222676) (lf 107756703236129) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948497) (lf 1107993268392067086) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867093) (lf 9076680883258471776298) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84628054252200188107210760) (lf 9298140883638609985564) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67623924949019) (lf 16510099574) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401625) (lf 7748542319452104507412) (lf 5973401625) (lf 5973401625)) (node (lf 139105067032763) (lf 8707809069770579001418) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1319065) (lf 9298140900131284402234) (lf 1319065) (lf 1319065)) (node (lf 17114325151) (lf 1107993268392067080) (lf 17114325151) (lf 17114325151)) (node (lf 16980353243) (lf 16375513110) (lf 16980353243) (lf 16980353243)) (lf 3473689)) (node (node (lf 130303739125901) (lf 725164212334313492) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162635) (lf 7453250294686092181516) (lf 59928820162635) (lf 59928820162635)) (node (lf 2056427) (lf 7748515306650433257508) (lf 2056427) (lf 2056427)) (lf 3391869))) (node (node (node (lf 25840603766799) (lf 6641539521041959993372) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002839869819446395028) (lf 801734200817762346) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610195) (lf 1108019656671526926) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664461525) (lf 9076861027243566923818) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 120407194837147) (lf 6863008537417445982238) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 81365337014280) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711884953) (lf 9224434967738883866644) (lf 16711884953) (lf 16711884953)) (node (lf 68727732019261) (lf 137453047332946) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3154452519) (lf 97867339808776) (lf 3154452519) (lf 3154452519)) (node (lf 1548465) (lf 1099008059235991560) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 1062934181702844442) (lf 6375989279) (lf 6375989279)) (lf 3473717)) (node (node (lf 25841409253391) (lf 1098966829697499156) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849541) (lf 9002893890470824935436) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127639725) (lf 135250937036836) (lf 139104127639725) (lf 139104127639725)) (lf 7526956208386795044880))) (node (node (node (lf 114910844559501) (lf 6641602571436743295004) (lf 114910844559501) (lf 114910844559501)) (node (lf 135252279746738) (lf 1107983375673507890) (lf 135252279746738) (lf 135252279746738)) (node (lf 121510330785989) (lf 7748371182666264117268) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775538359) (lf 9076707909254282559538) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 85837127663781805736230924) (lf 8043708244528061857822) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389107765) (lf 135247849242632) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139091) (lf 107756703236118) (lf 138003542139091) (lf 138003542139091)) (lf 14093889002893577470014)) (node (node (lf 1400875) (lf 88520081588236) (lf 1400875) (lf 1400875)) (node (lf 125908377215173) (lf 8707529812508821061644) (lf 125908377215173) (lf 125908377215173)) (node (lf 761937) (lf 111061009776666) (lf 761937) (lf 761937)) (lf 3457357)) (node (node (lf 11879702673) (lf 738678859909857306) (lf 11879702673) (lf 11879702673)) (node (lf 8707854109071898083468) (lf 135249326424076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114734799) (lf 945863679390810150) (lf 17114734799) (lf 17114734799)) (lf 6715371526736136437776))) (node (node (node (lf 116558702772373) (lf 7600896313666168111132) (lf 116558702772373) (lf 116558702772373)) (node (lf 12416622745) (lf 1098989370558283850) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587159) (lf 7748398204264028389396) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445854497302812229816) (lf 9224281871739832057924) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 52228882915343) (lf 7527109346167288709164) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341791) (lf 311304) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675162) (lf 13153894422) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105597)) (node (node (lf 59926403964965) (lf 1125988426924900364) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564270277) (lf 7453223273088327909388) (lf 14564270277) (lf 14564270277)) (node (lf 1990885) (lf 1107975676205776932) (lf 1990885) (lf 1990885)) (lf 3490145)) (node (node (lf 102266796671155) (lf 1125988427864424474) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436465169) (lf 11006148622) (lf 5436465169) (lf 5436465169)) (node (lf 16175177937) (lf 16778215462) (lf 16175177937) (lf 16175177937)) (lf 6862891440528599253016)))) (node (node (node (node (lf 42334217707533) (lf 8043555118842196099096) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915996995749) (lf 115459526115366) (lf 103915996995749) (lf 103915996995749)) (node (lf 5772050515) (lf 1098989367538040846) (lf 5772050515) (lf 5772050515)) (node (lf 68177774944340) (lf 8707773023381373927466) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 118757994471572) (lf 6715371534432717832222) (lf 118757994471572) (lf 118757994471572)) (node (lf 103916399648939) (lf 1099008062255956076) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901705) (lf 9224281845351552991252) (lf 8120901705) (lf 8120901705)) (node (lf 138005018534075) (lf 129755928952906) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 28590255439909) (lf 88520619204628) (lf 28590255439909) (lf 28590255439909)) (node (lf 1056831) (lf 1098989367538040840) (lf 1056831) (lf 1056831)) (node (lf 14832803997) (lf 1108019656671526934) (lf 14832803997) (lf 14832803997)) (lf 3440925)) (node (node (lf 103915460010125) (lf 88520618459156) (lf 103915460010125) (lf 103915460010125)) (node (lf 59929625469003) (lf 9076563773175485513740) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 9076680879959936892964) (lf 16846250155) (lf 16846250155)) (lf 3506557))) (node (node (node (lf 25290780835855) (lf 7600770212876601507868) (lf 25290780835855) (lf 25290780835855)) (node (lf 31339772796967) (lf 945849391041364010) (lf 31339772796967) (lf 31339772796967)) (node (lf 46734814781461) (lf 882786895388655636) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513076) (lf 9224480015829785559082) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 119857371906203) (lf 7600896314765679738910) (lf 119857371906203) (lf 119857371906203)) (node (lf 7010609527555859234970) (lf 882786895388639240) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398212635) (lf 945840589646282774) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672121417788) (lf 9224471030620763357266) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1384489) (lf 1318920) (lf 1384489) (lf 1384489)) (node (lf 2105529) (lf 909804095508955148) (lf 2105529) (lf 2105529)) (node (lf 17114587355) (lf 93468823470106) (lf 17114587355) (lf 17114587355)) (lf 3375425)) (node (node (lf 12819226795) (lf 90168610816022) (lf 12819226795) (lf 12819226795)) (node (lf 121509793849485) (lf 111060070252556) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057823917) (lf 9224480012531250675748) (lf 132507057823917) (lf 132507057823917)) (lf 5829873768000938803216))) (node (node (node (lf 114361021759633) (lf 8043555121041219354652) (lf 114361021759633) (lf 114361021759633)) (node (lf 3825655833) (lf 13154656324) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319253) (lf 9224110708565712601108) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204310421687) (lf 9002956961756329164850) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 121506572230797) (lf 9150566932148176764958) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107381) (lf 10334978056) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066955) (lf 801734195516096534) (lf 122610245066955) (lf 122610245066955)) (lf 17114816759)) (node (node (lf 3892690987) (lf 882794047046451212) (lf 3892690987) (lf 3892690987)) (node (lf 125358554316997) (lf 76968364261388) (lf 125358554316997) (lf 125358554316997)) (node (lf 1827037) (lf 9002956948562189631514) (lf 1827037) (lf 1827037)) (lf 3457359)) (node (node (lf 16174686381) (lf 765700457674129434) (lf 16174686381) (lf 16174686381)) (node (lf 12322848423588720623630) (lf 9224434963340837355532) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 17114685615) (lf 1107993268392067110) (lf 17114685615) (lf 17114685615)) (lf 6862963493724590800912))) (node (node (node (lf 30238650343447) (lf 8855274910680699322396) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 17248698450) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038939215151126) (lf 7231925398996240449556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979483) (lf 9224317900536851087428) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 122608365592731) (lf 8043618181331607306286) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228243487) (lf 909820588183601160) (lf 4228243487) (lf 4228243487)) (node (lf 6241869909) (lf 1126007667169984534) (lf 6241869909) (lf 6241869909)) (lf 3482023)) (node (node (lf 59926403915789) (lf 90170758299662) (lf 59926403915789) (lf 59926403915789)) (node (lf 5235114059) (lf 9076536751577721241612) (lf 5235114059) (lf 5235114059)) (node (lf 15906676933) (lf 7453250307880231714852) (lf 15906676933) (lf 15906676933)) (lf 3424615)) (node (node (lf 133053390700723) (lf 801730904430362660) (lf 133053390700723) (lf 133053390700723)) (node (lf 7583965257) (lf 801734195516096526) (lf 7583965257) (lf 7583965257)) (node (lf 16577896691) (lf 1126034055449444390) (lf 16577896691) (lf 16577896691)) (lf 6198817661073102192664)))) (node (node (node (node (lf 41784394874893) (lf 7379517368183718068248) (lf 41784394874893) (lf 41784394874893)) (node (lf 134702322573461) (lf 2105382) (lf 134702322573461) (lf 134702322573461)) (node (lf 133605361377491) (lf 1098993765584617486) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576213) (lf 115460130095146) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 32437673631771) (lf 7527046288075924013086) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001394393259) (lf 945832893064773640) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384969) (lf 9076743921558627172372) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034555501002938) (lf 9076861044835752968266) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 99517413531813) (lf 88520081375240) (lf 99517413531813) (lf 99517413531813)) (node (lf 1056825) (lf 1062964968028782600) (lf 1056825) (lf 1056825)) (node (lf 1826911) (lf 7748371185964799000602) (lf 1826911) (lf 1826911)) (lf 3424553)) (node (node (lf 8707709976289488486564) (lf 801729254290505748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132458639373) (lf 7748434228663000907788) (lf 51132458639373) (lf 51132458639373)) (node (lf 68726792233005) (lf 9002920925262728740900) (lf 68726792233005) (lf 68726792233005)) (lf 3408255))) (node (node (node (lf 1187857) (lf 8855148809891132719132) (lf 1187857) (lf 1187857)) (node (lf 65424633258023) (lf 1098971778372239402) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327672045637) (lf 1098959680723664916) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298276040562678857908) (lf 8707746006181656166450) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1286173) (lf 8855274911780210950174) (lf 1286173) (lf 1286173)) (node (lf 9224218816401005428890) (lf 1062930883167813640) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909840411) (lf 765702099425329174) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067180253) (lf 137454792163436) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 26940786647049) (lf 135247849332744) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 1098955282677088268) (lf 1613893) (lf 1613893)) (node (lf 17114587343) (lf 97866870046746) (lf 17114587343) (lf 17114587343)) (lf 3506497)) (node (node (lf 3288703017) (lf 107762944606230) (lf 3288703017) (lf 3288703017)) (node (lf 130306155323533) (lf 9224281840953506480140) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590605) (lf 1062942977795899430) (lf 139104127590605) (lf 139104127590605)) (lf 7822122127965194256400))) (node (node (node (lf 46732801155093) (lf 7600842270470639566876) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825541145) (lf 1107993271278157892) (lf 3825541145) (lf 3825541145)) (node (lf 134704470204565) (lf 945837291111497748) (lf 134704470204565) (lf 134704470204565)) (node (lf 1117028513516011702) (lf 135251876560946) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 8117414157133615939732) (lf 7822230227550390878248) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685058221) (lf 801730896981164040) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 11408850966) (lf 122610245001371) (lf 122610245001371)) (lf 17114783967)) (node (node (lf 1053944579064430763) (lf 945844441829752844) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1761487) (lf 9395421196) (lf 1761487) (lf 1761487)) (node (lf 1810649) (lf 135250265948186) (lf 1810649) (lf 1810649)) (lf 3359063)) (node (node (lf 1466419) (lf 945844442769276954) (lf 1466419) (lf 1466419)) (node (lf 1712335) (lf 945837291111350286) (lf 1712335) (lf 1712335)) (node (lf 131957100495022) (lf 14093533222) (lf 131957100495022) (lf 131957100495022)) (lf 7379517363785671557136))) (node (node (node (lf 29688827412503) (lf 8043681221830785957916) (lf 29688827412503) (lf 29688827412503)) (node (lf 67624059232283) (lf 1108000967859552338) (lf 67624059232283) (lf 67624059232283)) (node (lf 16577667287) (lf 9002812830075578630164) (lf 16577667287) (lf 16577667287)) (node (lf 69277555056730) (lf 137452107808836) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 122058542678175) (lf 8043618185729653817398) (lf 122058542678175) (lf 122058542678175)) (node (lf 12819325103) (lf 1125993373518610440) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 1098989367538040854) (lf 6241820749) (lf 6241820749)) (lf 3408145)) (node (node (lf 97318390292645) (lf 107762944606222) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314784459) (lf 945832893064986636) (lf 129207314784459) (lf 129207314784459)) (node (lf 15369543845) (lf 9002776810074652622884) (lf 15369543845) (lf 15369543845)) (lf 3506545)) (node (node (lf 33538661834789) (lf 11007172644) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448521) (lf 11408850958) (lf 14027448521) (lf 14027448521)) (node (lf 16846348531) (lf 97867943788586) (lf 16846348531) (lf 16846348531)) (lf 7822131139562495524888))))))
set_option maxRecDepth 524288 in
private def p30830 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23a35ac6e70d691ae637386b88d631b9c35846b78dce1ada2f4c6eb0bd11cd63a187348e4f1d0c393471d8ee21c723abc77d0ead1d3e3be874e8e531df4394476d8f0e1db23b0c7870ec11d6e3c3875a8e931e1c3a447658f221d923a6c7910e9916163ce87750b091db63bb85848aab1dcc2aa476b8eda15523b4c76b0aa91d9e3b485548e7f1d9c2aa43218e7e0c8239ec73d064103ce08180f28097042402540f5820603d2377c6ef1f713e8e3778fbc80ab044402a4f5785b23ed27a0c1091f4517b637585ec9e7f09b479f4f29880a3d5a512c26d1e51014e088805280a3044402840578222015a06fc10d01bd037608680dc81c3043407040ff821603fa04bc10f012d026608780988d971bbc36546738de219ca338c6f10ce119be378866e81f7042c07d40fd821603f2371c6ed0dc51b2637786c88d8f1bbc36346c58dde1b12361c6ef0d85283e0888fbe8ef70b947a0471f8482334a249c7870e3d0e3e4ca8bf3083612ec258816f03ce0a0413d82790356105c50e8a190352124c0f181fb040e08141c785a50ef60dda249cfd109261b34325499588e6334a3c2c6a70d450e3e1cb838e8bcb17941e885de871f0e2c1c78393132a1d0619085550f0a1d024caca0f144a1c1c4ca47378e6e0c827e9c3210e861d027e8c58f0d421a9c2d185e50bb93f3e2c6818f02c53f36020803a9f9713941c44fc991de1f5e42880150fad1f763ee87e7006a1f2a7e3c031006622927e2c21b00e53f0e073803c9f83041402e825f012118be00181c100263e2a30fc61f0c5e15ca02ac1d500a93efe20781dd00ad3ef617486c89f771014286856a8bd71bac2f54fb98c6614543634fb78dde09c4313866e81c704340714fb582b23d6a7d9c2d50d6d3ec62bb83529f5f161c2f14fad8b8a3dfa7d5c109002a141c0674fa9820a0b4400980ce8e0717ec22b842684c3098c24d85550e0602320a0c26102813b463008ed09f4f0ecc0134fa58492180c32d47058ee21c127d1c1c907f601227d0c16700553e6622f83549db715f476d4f838a123e0c35c89118f2e1c6e3b8871a912317dc2b9487d8af615ca422c911112221f4052884492233e6446280a112213e7e2be8575034d3e761a583ce9f3715d42e44f998146027c46d4f97852205527cac57f06ad3e4e2bf83549f23041c284805b1f051c863be87209efb041c7be473b8642023c39d870d8f0e1c327c7c4630c713e3639d83209f17041c048804d1f131c343c387009f0f1e24388c7710e213e162c385da9f070b540674f798c223de27c0c5550e071c343c3876a8def1bdc3814f739ee61d6a7bfc57706ad3df6048870b019d3dee2b88634952315f4094470788be3dea37dc6fb0e0d1dee1f68ef48e2b2a442c18a1e8e171c543c8870a8e971bdc3bd463f8efa1d2a31cc63f0ade18e27bdc57b06ad17b60e483fb0bd93de616786b88f1f1e443c74f778c1215ca7bac5fb0ae53dce3c387928e271bec3894f718c1207da7b7c607056607da7b6c2b301693dae044800e9ed3082c08e485989861062169c2d305920b1442c42d390a20b4c43d4f67864219a437a873a9e873d0c067476f8aaa1dbc2234f658aaa1b543cd87669ec7043416d82fd06793d8622f80709ebf15fc0944f5d8c0e07ca7adc1cb03453d6625284649e9b14d44c98f4c9e6f1bcc79b495992ae256419e4f578696144c1e545f58de617d27aac1cd0295264e285850d06ad26464c9899106793d4e0e9814a9ea306bc09a47398e720c827a7c19702553d361ff836f0ad536a66d483209e9731742c18c8a9e93180c0fa4f47849207d430182509e8b0a340f347858df61dca37ac6f50f093d0e2aa87150f221da2391c7910e453d06086851b004603823b7c7690eb31e443ac46f98df21dbc2aa459f85a6167a79fc1d31e7b047c0a6459f8a0a167c0be83a70e4a1d463b887509b531cdc3cdc79d0f35368e6d484c51b451cae3c8872a9e770a3c6fc4f398abe0dc279bc40b0be93cd62c485cc85570aac0b24f338b12172a798c57f0255252e4a5894906793cbe1e2819e8e5b1e1c3964f2d8bfe15ca795c5f91e353ca608f82df04553c862c48f20812b043c04a40f9821603e2793c34b06e126664cb899906792826085810f0fed281e5038a0906793c96036807309523c72791c21b00d926764cd899d06793c862bb85729e3f181c2b9409b821e12b404d4f1d821e026a78dc5970ae53c0e2ff8f029e3316642b94f1785aa3be278ac5930ae53c4e2cc83889e2316541c44f0f8c02120c2144f0d8c0e3c02783c5911e0d1cc63ce87309e1716441c44f098b323c1e1f183889e0b164c15881649e0715fc780c58f0ae53bfe36b86629dfb1b5c2c785da9df70e2c1bc46d58dca1b5277cc6e70a120c8406787391def1e4438a4ef58dd617ac190877b0efa1cf2779c6e70dd6168a778c455084d3bbe30084289ddb061c0124eeb8bfa180c5ec4ee98afa15ca773c6030ae53b9630181f28ebf1e743af47798ef21d563ce87549db7089c095433b8de61bbc376833b0656163c76d86070d3a0ac40dc85dc9dc706bc0ab4edb9dc617fc76d4ee38b062a42770c0e701593b7e30285729dbb03040554edb8de21bb419b832b0492197276cc0c100cd3b5e11f81e69dab081c0f24ed387260de2768c6f10dda120c32d4ecf82ee0e64766c0c1003d) (ReplayFast.packedGroup 6 0x43c03748018222042c08788270f6600c440050d38c121092868c2e30b721bbc7ca45c98b92172c17185190d8d433e29e80faa19b127429dc53b0581432e36b865aa193181c0fa50c787260dda862c26b0ce5409632a9024a187127420e84868e4709d433940cd8a121e3c77b87230d6e0334148817aa0d30ec483450c185ce171436444af895e09dc04c470b8e16023285fc4af0ce5188631082e30ae6163c36450bd89c60e1a85dc3c506a542e60b082ff02c542062868513084d413e015802703aa015a806c07300de09bc78e4fbf8b220edc1c2432b8656413a7ddc32b1f7d3d8e195900c89b30cac26c4f4d86563eea2b5c32b1e990cf61958f6285830cac2b542bf86560cf2118c2bf06460b02117c231065a08ba379c18302c10cae19586f30ae2420285bd0ab11b142d6050887a8de70cac37985910ae542ce3048428a16305cc0a950af85f61b4a856c6051e35429e2ff8f1aa0eb1e6c36948839106233404f89029f4b139c05b4ed191de214c04f889e952b429c42948a190562284051889c94ef165c15a816294d7022c3a04a1f8c1207d238ac29102ad0cae1958a1e8677225c472807910110cae53587151da20cac2368a77067641dc54a46f1847a078a376c14b024d19862ff8f00866f165c83a432b8de21bb419b832b1f4a1982855c90f013e223a379c56d0de61bb42ed856f0de20d7c32d8714a15302c401550a78142227a852c4c50831428e37a8768a1430d8c1a3509f886a0d1a84ec0d10055426e0fc8ef8a13322ec457807b0ff5231633b88c4a12f0ecc1c25095830e049a849c6410da142460b39006a11f082c08d508d831e0f2a845d07b028942262c390878bee41fa842c2b51f9d420e2c385728f431e842f450818de61bb41f185daa0ff15d42b9507d8b1a063c0b0507b8af215ca83cc78f0ecd41de261841aa0eb0ad40b2507386fa13aa838c2af02c941be0f4812a8f431d2c3d0474d8e9a0e9a836c5890c2541ae2c583b9070941a62c58384a0cf09ac33840dd81ba03841708070a0cb142c27850638c0e415a830c2e50345417e252849d06c141761b78354a0b718142738426938b27144e1833ca0b31e3c39c502387260d241bc842b2045415e10d81f4a0ab139c80850538a461e463c885eaa0a3074c0d1504f85be072c19e504d8d4a1a74287902692c7258c4af833c93c327844ef833ca09717e431986a2a09310d430e5047847e078a79bc57f1e6e076c1a99045880e17d2821c43518c941061cc839316f93fd630382171fe940fe094903d83f2078a81dc23503e136a66d486d2a073059c7f4503782ce049c095903584da052a79bc57f1e6e076c0eb8126a06710ac818c4b1083140be0b9801ca05b0e2c1ab502b8516079a814c3930691409e17186caa04b09ac33750238962109a129c24103cd093e1298325049d40861458ed6a03f12c477d416b8b0605ac6b4501d8962109c80dc42b06911796228842682d705ac1c9816f0bc905ae0b585831ba205bc0aa82790c0a163c7de8deb023a07e410381f51b9105ae0b59014a03318fc3b544d9899e13642b550178b06374280ac5831bbd404e2298424a02318142144fbf81a2179c05b806f00e60a84156810b1f7d403e15985e69a93163c7de4c439a9210e4621500d816e043406b856a8bcb163c2f2500b86ae402621584188d43098c3a0469f8d4215c434f5007827a0462802c71d0641400e258837aa0030e2c21583568c8b191430d4fff82de3f620b5c59b0b0605aa7fec4b106f13fee0d781529ff302240414ff78482078a7fac29b03e93fce10481e29fe3102402b4fef844a04aa7f6c6870ae53fae36c85da9fd309e40aa4fe787860d5a7f2c30701fd3f8e0fc81e49fc312c42f34fdf843e0e3a7eec3931fb710dc1a44fd982aa04747ebc2791e2d17960a983770b4a06a42f24fd585ce1b2a35ec5f90d7a1a8a7e8c04100393f0610381e29f7f09bc19e4fbd8bf221f27dcc20502393ed61458ee983ca05540fc8167025526562c786128e531be43d1471f843a0e3a0d9c1b30e521cf21c7c607056607d20b5c38f1ad2163c4ca86131bd605ac6e486070ae615fc6e8864b886a105a0b5c38f1ad2163c3098deb1bd226540b5864b1ef234b2325c417085610e421a8c611ba215fc7c9864b02a9199630a81e48c97059c0b9812b17020884068809b00dd05ae38f816a8c2717e477445e781a202ea0b5c38f1ad237a44ca816a84f70e641bb416b883612ec258841709ee09ec14082790b1e287450c867503c6184c32586cd0da61a9435087a30f4a17e43538deb03fa10bc7e986f902d6179c2d1461383f210ac33286131bd617e42be863a871f0e3c6f44fb38bc63e0e25886db87a20dea1c7c16f071e37244ca86db02a93de6262841a8db7181c2c7864104f2106c25884c50d4a34b436d8f6f03ea3d0e13282509e2f07e40fa438f871e37a277cc0d100e51e762f487918e961daa1c7c71f02de0e3c0a94787820a3d0a317c3f90c5d098608382608efb04147c14777820a3be23bac1051e2d1dce24a8fc08ee31b9c7d947438dd23de2335c6e90cd519a63748668819b041406640cb820a032a067c105019d1b4637286d08da71b9436946cf8dca1b3a023c109008d199e37486668d671b9c359404d82120132024c109009102460838090811b041c046408f820e)) (q (ReplayFast.packedGroup 6 0xcc42b183290cea1b2436a86e3062e19343298651008a11dc14782911006130404f90ab111221a403e81f08983042c2b183310cea1b2446c88b111a601ec0f8c9c7137a26ec35481f10b26461c4e444778216043c2b183310cea1b240888101021a15a419c88bd0fc6243c43a8821121223fc373850905aa123c296825705e617d448581c907f61d02022c6750aba0ca437186410ac60cc4364810b0202043c25c84c70982199c3f790b50dce011405087fb213222ec24787690ec211da022c6e702160444080810d10661eec433887300ee095c179848f08ee271c3b1875f0d5e1c4c39b873f008a023a333c10b021a199a18bc6d50ac60cc433a86c9021604348cd83170ccf0294051867b10850c5e33a855d06521b8c3208111021a21e418b86670ff602843dd83fb07de21dc2e7886e8ccf1fbc24d82630ac60cc433a86c9216a1b9c26084b902220404086856906721be43c485f50cce1ab43a0919d01421eec0e48876a33b044408587c7039222fa18bc563066219d436490b50fde157419486e30c82467418b48798216043446080a110f142d6085810d21694676088810d0ff6028417b87bb10b60fec2e888768ff7044408587c707f60fbc45f85cf116d1fbe085810d021e1fbc05087fa862f0c541898317098212e40858101021a15a419c849b0df21e243bf85f50cce1aa42f488bf014221da8cdc6750aba0ca436a86e30c82158c19886c90222042c08085690672043c2fa919f233a22f43f1890f1042243448586e705aa098c24d81c907f6466c37d87131fa603b407491a19e820304046519d8222042c080827f0512200c04f88d711b21f348ce88d4a33f0444080810d021e21d4447888d0f821fd4445827f051246763738263093607241fd8fd323371e2c3c086670d5217a28cbc88d013e235a851c09f0a122362401c10b021a043c401809f0fe91ca637482630936428c33446d58ac60cc433a86c90222042c0868569067221148c7918d0fc61b540e491988dab043443a8563066219d4364890f0a120b5408588bd0a620bec37281010ad20ce43948fd30f4a1b543209197233317d448551978202043c41081110fc6159c19a83fb0e82126c338890c8e53042c45e853105f6043c41081110fc61b942b383350202095c131825b11fe243447e919512160fec33891790c82195448386d51212122c39451958ad20ce42fa519380961bdc39e519180ee095c80280f4a31f042c086867d0cf242da8c6c10b021a19dc85ad0b51185462e088810d06620ce401381a6a31327744a3839913d1461e3158572a1df1b5c32e90ef1dfd314e0e581a6989b313462984371b29313621a84391899461614c81f4a3070a5c0fa518182da04628bfc26f00d212a404c517d8a2203828bdc599070945e6138862d0ce545de2548460a2eb05bc0aa51738bfe16243525171870e0ff41c4516f8b1217e435d86a2879b14341e6516d87320de2868c1990af244e41e285cb21a217328b5c5fb20f545a605181e4a1bb0abc10d81ef03ea15c42b7907102c604a40e58305030a43728b3c42b00e5459615790e0a2c707d413281f6a2c3081408e81e522bf059c13c8162a1cf16342bc9100a19b0bf409590e7152140461fe86052102181480890cd084d457621b8418a2b70a9c12381f6a2b341a429a8386a2af17e42ba8f1aa2ab15a42b183c9228d454e15a80b4909f05dc08c480f821a043c407805d109d454610e8a90a29f11cc20d49af886a26ba8a6c10d02160cc419490d4a29709e405a5149822204340125147822204340135145866a0cc419c832912c610dc4ab51438e1a3e32385c31106261c2c067514185aa1ad289fc5fd03e5238602e8346903f10ac0fc80748fbf044408788e1103e00043ef513d805e250a89dc60705361a7289cc1990255069605a851101c506860d0832f034944de199832d04ca04a40918579034544d60e483fb0bd53e26131849b011e3e240255133871a0e443b44f5584ce3d52898c2630ccd44be2a180fea25b131c20c41918322065c15f46ef85c61bba895c6bb0d393cb62ca8f2ca25310ac0375127881a015a892c3b9033200a2891c18702c503f6187854301f93ce62028f39079d42e60c390b8a24309ac15f50c18afa224285cc16102c642e487f45198a32430288fc5f50bb944760c38189079d0c0e186830302c9446e25584a71f2544662cc830505fa059288bc69f0d4a17e436551038afe166487c812b024e058c16b9102a183430436482dd85ba058a88ac3090dc544362cc910d0709444e2ed91118bc6443e0e885f4a21b15fc7ca838706a6129429a850b07fe0b02875c53321d5442e0c485790b9943fe0c3909521ee43fc0955109a0f21ad2880c16302c2049c09590f905ae440287fc2d721fd441e2c98160a20b0ad405d51038b3243840b0910185fe43fe0e682bea1fb146c07150fb8a2e038a87cc12b04da049a87bc187212a09b409550f58a260b02879c12705be04a2878c65d0cc643be2508672a1db164c0b150eb893e3d32833c58d0ae5193e13590670ce6193c83f429f853e058a625c437189543a61d7836f0581439e13390dea1cb14f407f50e38a82150c2f150e18b32058a86fc1d305b20afa86ec267057d436e2218346a1b3030449150d78216043415780b49e4704340878f22a1ab0ae405a4827821a) (ReplayFast.packedGroup 6 0x230c36586250c4e22e4454825b059a223c48445d7822204340a080a10f76465443b83fb02161abc42286e50bae149c3f780450ace0cd408083310ac61b4c3d187730d9242d427d86f9093621e439086728ee70cc42b1858f222d1c86306879f0f1e1e8c080810d09f61ad437c82cf092a218c31688708d5f04340a080a10ad20ce435785f510ed1abe086814101421fbc0228567066a1abc43c891710ce01dc4e686d70ce11abe088810d01421eec1fd81c90dd6149c3f7810109361e4408683310ac613ec43d86c90d120434198856309f613dc43d88710c3e1b2a2ebc111021a050405087bb0fde0114085831505f603b407482f705e6211442d88670ba2245c43b887907f63e2400088490d5e04d451585d70dae26ea0f8c2fb05ee21142e888f6828305042b4833903e24662388c9050ba623da2cec531215d07c60878141104207c4486849b04c61674086887502221f8c08588bd02020cc42b1833903920fec12f90ab0d921b2c2fc8711018a0b3416880c3018e23f44788f8b0c620004473811f1e36067a388c10f104204443f1810b117a03b407482f705e63e2447b88ff0e0300047aa88e6818b1c041fd81c90e820c8406280c90e0a1c447a080e701191c060e4870084bf072424d826305aa097c380c0f101de03ac19087050e22468212fc2d50a120fec0e4849b04c61d042aa80ed01d21bec7a080c104c107c62ce8141021e208408681110fc6042c45e80450ace1c840f8825f04ae096c47388ff11fa465448b890b108a0fec2988723021e20840868875021622f4080860d0c5a189c48390ab0a061254884459d828215a419c86eb233107c60a0878b0e4207c40878821021a21d408887e3021622f40228567066a040419087390e221e3c38088e700021dcc483859d0ce51c060a0878b0e4207c408887e3008a465438083fb12151e2e08588bd021a0bec1798845122e23fa390c10d028221d408588bd0662158c16682d511fa271c8554701821e20840868875021622f42b3810106421ce4388878f0e4616744838503092a01743a080eb01191b5638887050932223a2cec60d0c4a42ac28486b483e304443f181c9232a242a0a0c0450222042c080810d100607c404f82c70f9a05042a485510a9a1254247849b11a2234c46b84930982211431986510b3a3f4a328c5670216097c12d889b115a18b439146338ace0cd408587a50f321b44320866f0c1a189431944c18ace0cd432886708927042c08682eb05e222c448b88448283042c0f8809f02221f341638803008a0cd4080810d0662130444d8001038a097c3c588451392235437583fb0daa0bac458891711ae1c847c5804d00b2016c38088ad0dea124c33581410c1a044c119472184be0714000810b021a0cc419c8011002603044508091034e1c3c089872102811b5612f81c500020c8436a870510e52726088810b0f9a04042e785d1119e22941f78fc705da24548c9478b9006097c088810b013e1f340e28001058e040437282f10daa3f4c19080c10f4a1c14026854b0da5130608581f1013e04443e68803008a040408683310ac61e2c260831304ae098c12d88b111ae22b48ca88d507f6245c42289bd0c821954469852b0da21e8c37c90a3138f189c36549bd8ace0cd433849178ace0cd43298670898307c404f810b008a043426082ed05d60bc445288b1108a1abc2eb89171377157419a83290dc6092c30386a2922f1b5c54946af866a0cc42b183390d921b2c34486ae8ec7165c35144c183e2027c088810b0f9a13042cec1c90ec513060f8809f0f16042c16380450ace04047e98799098222b42ce88d70e46183431390a30c671ad446c459d83e2027c08584c1115a200c08887cd02021e2c1638f8d0e1a0c84382888f232a235438d87370e623f4c3ae87990662158c2ce86cb0c1a18cc46885031211130608081f1013e1e2c1638f8d0e1a200c02d84c10121242602e8fab068a111a2cec1f1058e027c022810b021a0cc419c90a311b21dc435a86110b3a183445688a1144a047c0ef819f029e0a4a447c00307f222360488873818201323c5c10b0dd61d8e8ca88d48983042c0f8809f0ad20ce426086eb0bea2352260c1f10216027c40181110f9a000c463805b03f20b1c2b38101021a15a4190871b1f56220c26087619e4e2342260cfab021a043c215850300ea3ea40678fd112e107c640183350222042c080810d0662158c19c810f107a1f0417781f1111e1b2c30684c10c4e18944328075110e0b0c12d805f092a245c36a884b232a222c0e48f8d0e5a083c089814c8dab00040e29143012113062b18331021a07c444786c90d9617e4085883d05de200c2b48339111a17d444584c10d121b5416188650c6215ca36ac10d02221f040e4849b04c61ba430681010d9f3f4c3c5866a8d5f184c0a244c1821a07c4447856306621b2436585f90b1e1a9223bc6430da107c6085810d107a0bbc40182c903e22234131810d02221f040808569067217d444581c907f63bd20f8c2c90dce042c086883d05de04443e08803008a159c19a81010ad20ce40f888450bea19c4339888b0c8218340e486cf0f3e1e943c78fd30d6a096c2808865062f18b444341f18d4e159c2ae8335065207c4371866f0b1e17e435141f18216043441e8803008a194c43480770dae2732022c55d021a))) (q (q (ReplayFast.packedGroup 6 0x4c4b4802d0b72223428486b8863f043c410831d10e6126c37480cf018604443f1810b117a1a24022859b020204340e081bb11e223dc3c885bd0ba2223448188450a121ae41fa853120f10c762b383350ce605f60228575115d03c606780c302221f8c0878821021622f434480450b360404086831f04ae098c12d886710e623f448b88450a6203c4313862d111a241c284849500ba1ae43be87970026005437c88f111060fec2de890a81e3043c410826310e6095c43385672189033e08788210ace1834067825704c6219c8628872819f011419885630c1a03c448786c70b12043c4108567019e016402e890708d611942bb8ede819f04443f180cf11e20704061810f10421a24080817d0aa2153424d8fa910e61c6c3c5832082fb04443f180cf11e2043c41086890ace042c08685690c5e24040be85070a06220c793890682fb04443f1810f1042033c478801303821834061810b117a1a242b381011f523df438b871b00021c34473808d0e4603a443986e9064103c608887e3019e23c400981c1021e208408588bd0d12142418e88730936098c07880590eea03a438540f1863a21cc30789070c2223f4087882104c603c408887e3019e23c400981c10c1a030c34480450b36159c19a83310ac608cc2358113069605f448086d50e490c763068567066a19ca078c60d0ace0cd4481882f02221f8c1fa80cf11e2004c0e0860d0186043c410810b117a1a242b383350662158c308860f0936098c47e890701e20164119846b02260cfc2cf40f18a121b9c3ba80f10f0d033e30680c302221f8c0878821021622f434480450ace0cd41988791111a1b9c284825f063a07140e488e7121619cc2de88731206184424d83f5002a23f408f823300b2033c3c3871701d61c34046425f8f22223408887e3021622f4022825f121616f448183f5002a1c6437b8049005e00c4388471982221f8c0228791111a097c48585bd120600542d585b70186043c4108567066a0cc42b187191f563e4402c805d11fa08b44838f7708c9097e37381110fc6043c410810b117a1a242b383350202097c417c67310e51e4606181110fc6043c41080450662158c2dd85af0b8a1b1c2e0890b1206005428387910e32033c02c882f00b623f2417c33506623c7c116479182221f8c1fd81c9008a166c166c74b0bd1030e344804506320c6c16880c7059a030c16a88f111fa243c2dd890b0f2204443f183fb021e20842b38f8b092a126c483917910e51e4647888fd02221f8c0878821066a0ce40008f3d11cd1d7635c83f520f11c4e2ae832911521b8a358c5b92319010e344882f0fde01148b7860d0b3604440858101021a043c3dd8833111e149c42286e50d621894313807510e2218c27b849504b6017c4d984c9098e2694222858b0f221d743ac89450e261d9c02180908d63042c086883305f6149c85a918d09f62314358482f808a45bc30686890b36042c08680a3014a223c422867d0a4a0bc4417884305921acc462d0750f1920be085810f021a1fac312862700ea20e441788c380be26ca45dc10b021a1a24022916f111e211441e82ef10061834080827f231e0a3c3128627110e219412d805f0e721cac106488b82160434445809f11a922be4de88a98bee420a447c55d0652422437148738d1221cc486488d8d12042c08690b690f7159c19a83310ac6016402e805b045a119447d4873821604348cb48678d12042c08688ff115e0284433483b8dae1a922dfc5890b7e3fb239ac7350f311e960e485e88f3b07241fd879c8d43126c35047a38aea420a3cfc58b0f230ee41c347738b1615ca344c10b021a02e44f2462182ce058a24cc111021a0e2c8c4802d1dda462a17ac26309363d9a0a0c1410cf619e446d4141918a22f2022c10b021a02e44f28567066a04440858101021a0cc42b1810f008a050417a80a501461fac3db9195107e1bac1fd84990c4221143b982f10d921b4c421879f0f3613ec164878f0e7e1ad424d860d0ce62102310c499021a050417a80a50222042c05187b7232a20fc1fd86eb02020cc42b18621226a1dfc37c84fb09ee210c41c86c90d961a2430f47218f1e1ada310c10d0216043c3f5848f093620ec2608840893304340a082f50146029408583310ac6126416482c3108620bc36585d78c62188224cc2f502820294051810b021a14944228523106e176441682ed021e1fac290883b0982210413181110f6e465441f83fb0392040477a42f58222042c2b483390bae1f1c3c88569067217d408585d7093205043f782f510f2126c086883309fa040439086f90efe22fc8ce85ea8eef1c4c37d888c8e43050408585d70d5f12fc29188b707c6299a17ac4990216175c0a0810d0f460bd435785210a4a22ec26088448933042c2eb856906721bac39042f58216175c086883302821fbc2b38335092a123c24c88b9117622cc2608845232a46743d286710ce645e432a8625115222bc85a82cf00b6096c17a87768f4b042c08887c7021a20cc2b48563002200547ce88b48f47042c08887c70ad20ce43c8c3fb0e411abe0a0810b021a175c41984fd020215a419c86f90ece15543cb8ef70eb21bec38986af0e4317d445f46af8282042c08685d7106613f408887c70fde01142b3833503921abc30686728d5f042c08887c7021a20cc19885632282) (ReplayFast.packedGroup 6 0x33e087810d008e1fd442580c510e6098c24d83310ac61b1c306866a818b043c08680470fea01142b3872322de189c3128865110e01d446140c38092030c086804710ea042c41e82ef02221f040228567066a04040258705018a033c439866f013e3edc8b78865123a0b0c19040cf821a044402387c10186012c382804910ea042c41e82ef021e1fd4022833502020ca437482631f120c8403b82c5058621a442b8865049a16bc2e081eb0ae503160868111008e1f04061804b0dfa1e6c3828875021620f4177810f0fea1a2432080c510e63e2403b807901d621a444486d10cb22112062c049021a011c43a810b107a0bbc0228101013e031419082c50586215c43285af0b8203343268572818b043402388750d12011408586eb0dca247444588450b121a1c2d98572813f043c08680470fea095c12d886910ca245c06640498186043402388750d12042c41e82ef02221f0444680c50a8e14142808883110e027c02488450d3e033c07a804b0dfa03c43cd909281eb043c08687f502221f04001887f068a0d2c53040f1818a027c086804710ea223416486e7021620f4177810f0fea01142cd8567066a040437f87050f1e0c8435982630c1a19bc43940cf808e0434085883d02221f040188885005e21843448049108a031404f80c310ea01142cd85d30b3a1e844454049821a042c023883d02221f040248885019e00bc2ec8860819f011c0868049110a2234062810b0a8e21d416486e7018620f4177810f0fea04443e08101232221a448b887304c61cf419086f70e3a012c07a800300f221fc1ac888880930434023888d018a1404443810b0d121414441854710ea0b2437380c3107a0bbc08787f502221f040808031232221a448b887304c61cf437b875700960124001801110fe3ca41b983d6813f2234085810d008e20f408887c110ea1a24022855d065219d433c86ab013e211444286e30062161c8438988818b04340238875111a0b2437380c3021620f4177810f0fea04443e086890202031433c8845013e2214018852f23221a84434891710e5027e33a855d0652042c0868689111a011c43a8679108a1b8c32080450ace0cd404f85d5210e19cc8cf40c5821a011c43a82c90dce030c085883d05de043c3fa8689008a166c2b3833502021adc3c687970f321e6c7e9825704c6096c434887310ca245c42285310da21be43208495062e19ba061c10d008e21d4085883d05de043c3fa81110f821a24022859b0ace04042a9854f07ea0fec1f78883111622142de85a90b722234169809f0d6e1e647e9825704c621a43278872813f1a24085810d0cf202462e78844808f1a24022859b0222042c0618803013e1f3406780f1018a0c4c14482ed092621cc24d81f1111a428c3b887930f2a1e6438686f7028202443bb808f01820fbc7e1804682831a24061809f021604443e68803019e03c406282ed114a0bac0a088b083e31a240618803013e033c07880c5092621cc24d810b021a0bc442282ed114a0bac458828702221f3416380450b3604042e8888b07f607c445085c5119a0054283824b0efe1c143a886f900920e941ea85d9119d092e088810b0bda1f320f8c3fb002605ec3928705009a05060008f55113503c6088810b0d12030c04f87cd008a043437586e7111623642dc85bb119a00b400a8912819f044408586890186027c3e681bb0392229444585d10222042c34480c3013e1f340e4888b008a04340e088a10b7a233400a85bb214622342db85ab058e200c2cd833506621a7c0a0877112de1e5c7e781990e36290c7d58f91051615cc02c88ad14a217f411940c582161a24061809f058e200c080810d0662158c06285490a9a123c24a849b11a6234443984c10ca221147e986330cea463c31286c6818b042c34480c3013e200c022859b021a031412b826304b622c443988ad122e2114066888d2146463c3b8878d0f36033c29588d30caa26f2067c6d10c8226f2066c0450ace0cc42b18fb70c4e45cc36340c58222042c34480c3013e1f3416388030ace040408685690e7a3f4c39c83210e9e1d2c3cc8ef70daa231c06280cd019e1d0428385030ec2220a067c6890186027c08581110f9a0b1c022859b0a8e17a444580cf111a1adc0a085cf0ba23f1c46740cf8222042c34480c3013e1f3440180450b3604342dd85b9114223340098fa911c20e9a066c10101860b1c39c80c50e7a1d2c37b811102161a2404f87cd008a166c08680490026005445088830b7a1e9444540c58222042c34480c3013e1f3416380450b3604341fa83fb1106222c2dc85bd111a228400980cc81871a2402283350222042c080810d0652043c45e88210fc6030c078831d10e61ba424d81f10aea45bc389884505f614c4062890b0b0e033c48285d311ee421c2b981bb005e17f48c8824b10cd033e0808689021622f408887e3021e208418e88730dd2126c07880c3021a01140f8857522de1c4c42282fb018a242c29880cf0b360fbc018825f038223c42dd888d0a121be43cb86b884bf1cf43a086f7019201220f8c10f10420c74439849b0dd203c406181110fc6042c45e8689020207c448581c907f6031407680e905ee0bcc7c488f70e02219a0f8c10b117a1a2408681f1063a21cc37480f1019e030c08887e3008a166c080810d063e3f4c12f879911e2)) (q (ReplayFast.packedGroup 6 0x126c08887b70dd201142cd810105921adc7e987970392070437c883f11420fd42de88348097010c34480470002028c085810f021a02943f58263093604443db86e9008a166c080867d0a4a0bc4025884309f60b2435b87970f321be47e983f507f6070441a883f0b7a2282025c00105e2011c292867d00861a24051810b021e043405287eb04c604443db86e9008a040402584f9106a16e42e2883f114207241628da88097011434480470002028c052804905e2149433e80430216043c08687eb09361ba4080873f0f3611da024c10d0222042c3db83f507f620d42dc883e8003010c37480470d1201142cd81110216040408687ef0936098c024860d0aea45bc00080a109fa1f1c38988450a4a012c00183f9019e017437c831b03821e5c35c88a10b7642d2025c047021604343448045009215d48b7800101421c4c422852502221f1c27e860d00861fbc24d86e9020201341fa86f90f12012a026c0470d120004050810b021a0114024857522de1c4c42284fd0c1a010c02687ee80bb042c08887c7020222fc8ce83fb0199013608588b51166126c2b38569068a01341b8878306961d6445c805d088d013624d804b8c8644c2000c10d02221eec34480470fde012c000809f1091012e085810d0d120114024857522de1c4c42280471066149c08887bb0c1a010c3f7826309361ba42cd81010096013443b80910636070442885bd0b7621b43ae90b48123043408087ef02221eec08588330a4e013443b82fb018a0fd407a86b110d901360e483fb0189012e0868689008a01248b7804709f213dc25b84b910da29cc1d8834914c1012608680470d12012405087ef012213e427b88710186011434480470092028408681110f76013443b83fb0392010c3f782630936166c02580e7011e0b3438740c3821a030c436404b822204343dd83fb0392012c382877f0bd9030e088810d0f76159c2b480031e4e21aa048c111021a011c344804901421eec02688770a4e010c3f7849b0dd2030c022404d822204340238689009202843dd852700861fbc131849b0dd201142cd810b020205f4048884901e215543b586f90df61d3c3cb81bb10a20704026886d0b72050485a82d30cee1d0442282f70ba2216a0ddc17d021a166c19a83390b7642d43a18f3d10c50136088810d0f76159c2b481c1002e01341d38003067e0dc4435414182fa166c08685bd0b720b4c35b90b481e3011c34480490142043408887bb00861fbc13186e9008a042c1fa83ef10da21bc2de88510b9e070442282fb01e203d2048c0450d12011c050817d022204343dd852700861fbc131849b0dd2042c080814107ea0fbc436886f0b7242d40dd8677012106ee050810d02221eec08087ef0a4e05f40a083f510da16e485a85bd05a600040e2859b01ea1adc07487930e1a023a0bec10d09f613e485a85b910d9050600081c5018b03142aa86fb009503d6088810d0f76166c080854f07ea21b42de85b905a642d47e987990d6d012608581110f8e1a24022810d009246740e081bb1142228c2de88b507ea174407a4049808e042c086883309fa04443e380430d121fbc13186e9008a166c0808049108a03c407a83f507f60fbc45a88bf116e16f42dc85d3114242d445182d10d6e0be482c40f58d12011c085810d108a03c4292883309fa010c3f7849b0dd201142cd85670aba0cd408083310ac60ca408786f90f2e1dc485a86c70b1245cc35286070c0a21ec130824d090e4262078c3310ac619d4363918c819f000c1fc80cd8eee1552024c0470216043441984fd00861a243f7849b0dd20114024810b02221f1c08080c3117e173c3fd85d1116e1cfc451875500660f62061c59b02021e72024c10b0d121abc0234043808e1a242b383350216010c05080a3118219cc0218689008e028c050810b02fa2302021c0470d12159c19a8049008619ca024c10b021a21e40528840808f011c0618048818b039c0778f81011d030e08681110f820714425809f866a0ce40a5404982160434023883d021e1fd408887c110ea1a2419a83390092030c073802f0062218444285d9013e0c6416282c310ae219406688730936031404780011e7a212a062c10d008e030c085883d02221f040178861006222142ec88750d12211407880ef05de41d4384409f8216043434480470092030c41e81110f8200bc4308031110a176442286e501e203bc073887505de043c3fa8567066a040406280cf10e6027c39b8f8d0f361c34368808f0c8212543378625110d033e24d82630e750316078810d008e042c41e81110f82030c34480ef009221d4177810f0fea011419a81010672000442580c510e61ba413187371f1a1e6c37a80cf0b121b4c07a884481e30434023810b107a1a24024887505de043c3fa804502020cc42b180f081870124086804710ea1a24085883d05de043c3fa804502020cc42b180c301e319d413f86c70c1a15d438988450dca22ec439849b04c61b3a061c10d008e21d408787f502221f040618001109603c416282c310ae3cfc43240f1821e043402387f5009204443e080c30002212c062887304c61ba443a810b107a0bbc022833502020ce47c686f5019e162407880f58d0e422a078c0450b1204340238875021620f4177810f0fea1a2419a8101065221148b986a50a62181c8c8824d10d1) (ReplayFast.packedGroup 6 0x37aa3bfcdab0afa3aea39ac73505291df674b85791b391d6e3ad84448eef328c2ba8ca48eeb3a5c2ba8e988ee305cc0aa47619d5615f46d2475d9cb615d472e475982da04723abcbad0af62f323aaceab0af639c23a9c3a102ee007a3a8c16d1ed11d3e1058ed88e970e841a4474385ca058a39ec26b04911cee2bf8b708e530e841a24713886e1c4a393c437086a32aa392c437086a3292391c1d70be91c7621b843516a11ae635c85790afe39e238dc349071640c41c3471997de15fc60447179af615fc7044713886a31ca388c14b02451c3e043807e8e17118403a470989d20e22382c20502351c063c2861c8dff39ec37ec5751cf11bee7088d4d0516391237cc2650cbd1bde65286eb8af6321a36ac6a920911b4e21a83488da30a340aa46cf8ada444a35ccd910aee36aa359c20900c91ac62218eb08d5f0ac40b146ab886a4292350c43908311a260e782be8d0f15b436b91111df919f62fa85de8cf30e2c1a446778c461a72337c56f2305037e01280290a36037a1e3c3c7058119ae29a90648ccf160c61443138cce0c4a260c4c11835199e5f781f917e6046c32ec13d15511966068806e8cab0c8416083db0709194623088268c9b15bc2b682a303ee0c140b24643852e0b7c0b1463387120e14299850d09dd0f861f083208c5f00947f8802a8c5b0b7c0cf462784e219ca312c26f09463c72308c0bf01550ede17082df076e0cbc17082df00ae0092307c6a90d05151e0c785468a9315bc2a445ed855e058a2f5c3050655036e1e380db005517a614581548baf0e4c25045d38792413a2e8c16702390ede015840900490c861d683b6862b0c54190453b871245c429d45cf8ac2159423545bf8dae1a6a2d9c56f0ada176c2d9869a8b7723e44538079103503ee29c80fa8b5f15bc2b685590dbe198c327865a8b5316a44558077103916b62b685f10bb516ae13480988b5301f403d87f88aa310942a884288b3f0c2c07f459d821e04340364553839e015a2a8c50b08d5153e28786c28a9b02d4278419b8336065415f454b82ce09e487045498dae19722a3c0bf005514c61588fce8a5712a403645278a16144c1c3431386261496614858317e5141e262837a8a0b081c82344fd8a6e176a27cc08700e10f761ee83ad070913d60388087001d13ce1588a1e84af138c12b901107110c4e2b7831317de13cc27a842b091e306a27ac4f31826306c241856f068e0d8c1b083d1200610a2279c4c117e6304c6138be5092a300c20c84c3098a30ac1c78be8898310d461344b98496024489081f0894313141bc4495840e1bc2234c2af03e9119e234855f08cd124e03981f31e92091419e448f8906109223bc2b50d49111e146917487f70a2c76a43f587c60e12048c18b01210ede1db82c087af13bc00043a7840e0a3c0f243a5839e0092190cbdf0886307a18fd05f08c10c7678e809b0637128c1b0431783a206e2189c33f06250c5621a843717c50c4e1f1906b0b010c461b082fb87160bd61b1834485e706040da816085df041c17a42ed8bae409a169c1070e510b462be90cc859b0bfc87f429f86da43a2144c5fb2025011616c8044850f099c89b427f87624562021c49b008509862849140829315ec7cc414782920ccc0a3425f8312439a12dc5332185095e2ca90bc849717fc77f41f18bfe432a0e4c2af017907163049056837b14243b841bb8b320e1a024c579009105f62bc913882f70c3c897414189561c8a07ac277217d03c62509024819f15dc85d40cd8b320592062c57f06a5030e28e8fa2814712c4236842881430b9c28a86c88123165c14f405d864e0ccc124404d89ea155c279404b839606e2024c199024d011e0de85ea808b1a640ad82b88087098c334400182160434022859b0d12011c00080a3014a012c42280910092151c2a58523106e010c42182c90d6e1e543a5810d0222042c3db85cf0f4a20fa021c10b021a1a240258845008e000405280a3008a024402484bf0a96151c021810f0fd6098c08887b70dd2166c080804d0b121a1c2df8573106a1704450802d002e256c1d290e10ea6254c143805c809b0cc42b1804c81230cc42b186750cce013644786c68093042c08686890096211402180470002028c08780a50fd6126c08887b70dd201142cd8101009a0c44176882d0142012442186b70f2e1be41fd85d1107d012602280430dd21a24023800101460294085810f021a1fac24d804d0622012c42280a101861c9c143831502221edc2cd810100921dac3a580c5106a033404888a0819b005c0bd40c58092166c085810d01890286085810d0662158c27d84f909ee210c41a88390b5a16fc30f86c6809b042c08686890086011c00080a3021e02943f5849b02221edc37480450b3601343c080a111420b140e080c30a9e13ec27c8843106a03162dc85e9107d030e3cc859b0216040408685550d6e012442140a1821a044408587b7020202842aa83f507f620d42de883e8143042c08680a0809b010c34480470002028c085810f021a02943f5826302221edc374804502020174450804d014313ec27c88430b8a20d2026c689021a042c0238001014a040402186e9014604443db810f0fd6098c02e88a1093601142cd804d108602462dd879d107d017616281c11fa501360218689008e0004051810b021e043405287eb04c6)))) (q (q (q (ReplayFast.packedGroup 6 0x7ca12cc2590e6d271e3018f1485a317f410e81f305a207d24dec5fb084a15ec48549bb87ce3faa201c0270806413a032c08900c914ee0f890c50495127624e853a8b7f163c2df49b38a16127429982c09217242c1aa491d81a2009a48bc4c30cfd244e15c890d860202da485c35721d6109a484c06b0055241e1aa8353093a43d247fc5e3060a0922416c435105923f62638ee091f308d409a48d382da3fea460c1f9152122161138a908e3710d438d4125835e3fec09a8167026e049243bc1f90de11f1e2be8e268f430344317472b847a1caa1c1c3ff07051e762ba88f884af165412b46fd8af61bf2357c5970d5d011e1f6804684ff162c13f43dd8b220f72311d05f063601ba295c0d10a563be21f0c62309be0f823c9c3e30e590c6e256831a8f0f11b41b183608e730f8c2c8872d87120e14258838b083611b4480472b8de206bc09a81151ff51c3e3d083608d37034405a465584de08aa31ec4b10179188e1f084d50ca916be04184f903c5083e0da82be838f071c10744c18f0e1a721d3c5f90b1241fa141c3a10f3a2c52107c283074e1304107828b118238a2260c20f05160a3c13c84c11b8617fc85284351b82175c2c786d7225636fa260c20f05160a3c37890a503f210ac21a85d71c56389c4108e250bfe18f21d3c283074e083c14788c1214a10d42eb8ec51d82455c75e43a78506429421a85d7041e0a3c13c83a70bfe165c2608f1a874f3b0c45a8ebe85070a0c4608e9a85070a0c609888508220e9a260c5ff013a104436b86a50d3a12c4287841b09da11b42ad83e70b5e1a1a1d3c09d1bb63a7411e883f0bfe165c78d888704f211b436b81f104961a9434e826b0a1e188c339855909d90a0e6ed88411c2909f635d869a841f13143e38f78838f071c10788c11bd9083e0e38841118238a4460823d0a4a039c43b88d30de210ac65381f90e1e01c20e3c3a7038e09f414188fb121615f4107428384fa22c4141439d9ad615d46b64283898209f60e38f2d0b222244107c8ff1211071e1d381c7041e23ec486420f874e071c4208f2d17fe221471541c791fa08f441f86f110ee234c13c828f050609f421a90e1019a1dfc478816703523bcc09a8259041e1cac39687390f26071c1ce48fd9e5a3c642fb890689fb10d489643a7874e13f445888fb8ada15bc1f186d71dfa178c0e881b9064a0c1417f90f10cef19dc2a448b18ada0f8c36b917b1dfa178c20385b5221d13f61d384c1121a22c46e1828b07f623ec2ba87a51be91306208809d0ada0f8c78988fd22f6130428684fd0aea13bc20386df0d9d240e05f8902874f3cb41d348b1898e0a3c458490d908238ac420888517fd0e9e46d8907121a244c1fd83a71b85244e484890d9082389c1d38e2a920f21dc260c9071d86104444284c092172fac4428d70921337dc4428bf48c4309e4310811c89f307e427c4907886a21da47fc43511fd21ae0d4886a920b3c742af80e0920707e4039490185ea0d8247fc3e3083212c478548fda0623c4a47dc83f1bed1cce35d8f348e1b1c3439948f98b2e1aec0c785cc8ff707e408e469187121a442ed47f98b2a1fea384c5950e111cc607387f8852b1cc414a4107820a041c03148f7893a197a478c103020e01fa340c6e50dce1a02476c4c31da523860fc806691b7164444848d78bee3c5227ec37d09fa13ba46ac5870b99234e21b887786920e2c43b841891a3066476d48cf843a04aa466c1d900ad231e261915c918b10341b8480f901e23b2461c28f107d23062398241083602140528252917f11cc20b48bd871212c48ae463d8d7618f245dc4351c651a2e34585cc91730e545c148b789da000245ac58d210d22ce1c38001076a0b02458c7c7083522be1ca8378915b1a9c2e644798ebe11e2455c13303cd229e1468ee287af0ca42b1833105760f5a452c4c51bb9228e1ca8b609143130c36d488f8b063a8a446c2911dc5222e2c78ede911308f41208de4910f039c0424885898e21fa441c431085a1d0243fc28f1dc121ee0c28fee870715842ad840509de0e0a43cc2bb000121de25881ba90eb06bc81f81370269035e06b904e90e707e40324857811201043d8484b9096215a438c5831c9d21be21a874a90db061c095486b8b2e0592434c4c906f1219e2c18eac90cb0e847e846378c760286050863690c7165478f4861932a3b1242dc5970c25215e2c990b890a342e4425c18722911f8e2ca87e29093059c53b484584f2079a1cec5a50b460e7435a484385ae08b2420c28b107f08f40f3483d835e3f0a1e3c36308560d1a1dfc3bf078d20e610584431db120ce0b78152905f378c2ba8de0905b110c63748219c4a15d4713481d984a15d461344218856120c210479f89d21e7a3c3c50f09d90b1e1638786903712142d74803898a45723fdc4e9070d1afe2b7856d0dae16cc34d83e707be1afc16047f9810e02023f7c5b50bbd18c6318869c8fd70b9c34e47e387c2137426986548f8f02b403e81e687c30e241f083868f8306e42ef47bb860a06e23d2c16f0bd11e86236841a8f3b05dc7e8479b990e15dc651479987261e5e22183488dff1bfc2bd85771d751e562ac80fe8f233a642bd8e688eff1dfc2bc85751b591e36663857d1a1d1e163c28d208f170a340ab47899b3a15f474c47858afa35723c1cd0d0aea343a3c0cde90aea) (ReplayFast.packedGroup 6 0x44401283cd09620cc43648f8f1e46159c095821d03d21f4c20e8357106e25643968a3314de29cc4ad8a5302e61aa41d088f492b30cd41988339065245b44a289690f32256241bca6d135a2a5c4b38a5b0fb30e543cb47d38aa2197c0a083528f7b29bc4d2879714a51ee6088810b0f7a1f643dc80190f8a00d43e947b98222042c08687b9006a1eda3ecc10b021a005c018801510551ef63de8015106d1ef6088810d0fb200643de4f8f8c063e3a7d4c55d021604342b18a2a8a9b19842a64f9d8bfe26d27c7c6010bfe3e3a527ca47134a08245374a2b89d602da4b9c93301122692492c97312423fe44b848a1847a090c527485f8566139c00048378216043442f802f106d1cb6396892506620ce451581a31142273c8aa8f918afe3c32492c8a1139e1c2c302858f124928ae45089cf0e5a28ac3858bdf8c0a26d2515c72d114226e44e7c55d0662158c19489ce91431cb419883391f22228451581a31f3218245ef4a2b8ace1574088810b021a15a40138f63203e2602450cf910e5a159c2ae811102160434198856906720ca40258f9d142622840d18027203e3d8a450c3290aba15e42c38f991e1a3b9c30486e31456285c4508fae9f3b3e44547872d0ace1574088810b021a0cc42b483390c063e640d180271ec60e2c2588f9d06f228ca7cec1671ff53e662c3907a9f23299c194804b0e5a15a419c8f8f0b1e3e4433086d70af2447a7c8ca1b151f160c5474f8f8aba0cc42b18329057213ac000470b8aba0cc42b183290e152f7e2ae810b021a158c05b84eb1f5226d2533c10b021a0cc41948fa521a9273e15e84f1000126e630389b58b1241ea492c72d06620ce483d8573034615fc8aa454d8aba042c08683310ac60ca415c854d000122de4c4844312e11cb639683390662451c0ce48b38aba042c0868563016e02d415a84ea8e5b00140b3838b06620ce40cf819d078a294c7d58a308e170adc45b45b1866a0cc419c83290b61047e06080a6800b299c459837d023e166419f85690ac644740b3838b000a1c2c4938fcb0e7224d2385c70b0b32401c4e98fcb0e5a285a385c599139e3f2c39c89fc800b0ce419a814309621c2c4928977136a3b840738279068a05940d480370006001450449258222042c0878345200e04644bc89b9000a001c07387a88e170274258855d12522484492870b1dc224bc13c811d03f22f7a385c11d03f208143854a67823e0cfc503c5690ac642341e448b39e12047a385c59d124516fe2ff85be8b8b159c0868563021e17f40f686090e1516c64c18fd112c5107e113859c823f0cc419c81210346170c0ce8335029604a419f85670ad20dc42b183cb0b62171408f8a0707120cd4198907b06c2107c7ce88b30459281e085810d06620ca41be8001016e41ec0f682b69167159c2ae83611dce121a08fc339066206740d1833f023e4544836916b0ace1574085810d066215a42b18329057222cc4ccc0b509dd047e2b383350ac6047c448859d22d619c47c7412194ce0cfc0cc91551f32059c1c5810b021a0cc4194899902420e24000899d1f4a0adc1af90b2933b00042b3855d02160cc42b483291f21048619f819922aa059c198832909ca138c15e899d0c12287c0908572933b0cfc8aa84e309ca12c419a833106720ca44ce8a3d140e28b44eb8a43051e160c3078a41218228fa4cec99d0bd21b444f7499d93b23e5c5284999867e3e744ce8999142e3fec4c149999fb60cd41988339065225c47fd8998933b0cd41988339065228dc7ed899c9f3b159c0868563021e1674037822708c13e662b3855d02160cc42b4832906fe16547cc4a679f3a0cc419c819f0772299a7cec33f0ad2158c1b983c90796063c2d885c31f393eae1bc81551f4712c413c80009f3b15cc1b98f9d0aba042c08683310ac60ca47d18fa90c0a0ae42a64fa98aba042c086856309da13ac34b80b49f47159c2ae810b066215a419480011ec60ada7cec5670aba042c19885690ac60ca4303860909d63e660008f919ec60af27c6cf8b1fce41741604f8b88b211741604f8984ea3d4a7c0d11b0282189c7af40978952025a251c3950691026625180989efb42041e74f678d8a1b2c26785151bb93d0e25384249e8309bc4e444a3894612a42124f3d845a08a42fd857d0c691d9614d90c889971d9c3b284ca9e6b073c2f04f298af2049a344c3050d113c9e2bf81268a3b14743654f1f898a02a2782c18702b93bfe0e990609def07a46ee806b017517262c385f10b9117ae13286af0bd63c1277ac6bb0b1245bc34e85370a1613b2337c56d0c8619ba76fc245042607ca719c42b00e137de03680710a2e03826f1c5fd03e9368e3048ff9046a07cc6a6c1f900c916ee2d485ba9a87142c29b82c0841f45a420c41b7836e083a691cd231a6734cc26284c71cdd34ce73b84c91ccd348e6a68d450986350a68fcd331a46347c2618d1c9a67368c26484c71b3534a62b781f4914b22946f38d2b09923762452c8a5098e130c69448a5914a34ca6eec609084d1276293849c9bab16348854dc18b3205826d4c211048a2722639cf711e86287a3a1c74301692fd65f18dcf1baa10e462e4be397c6410c62f4be3888610dc6f14bdf943e432451284ef0a1a45ea512ca1f219201324e6c0b5060e07da10bc185042e058c2b6812a84b30b0c12c49c98c12)) (q (ReplayFast.packedGroup 6 0x15742b184f113861f9c1ca89dd1302039c47980a70c1210a4060801908da26944438f23046a27ec3fd81f28fcf0cd4198833906521f9c44f89dd13de278448ac4c306f1227e44f88f3938623cc5318881150523ce4e18ee111fa1314539489f930212844c147e78aba158c27887e691031324770482b8076022c3568fa921ae28cc07983950fce12c404586ad0076435c51988af01e51f9e80d8ddc85f31574198856306523fb2079c08b113a00ec51890d701e606ec2588171a1ae1f42079c9db14c2294c26487d08117022c17c808b01e6294c01d8a61029e270c0b88f8f0c12297c52a852f8986453a0b8c08b113a05c217bc1110216043444f882b002a1f120b8c15502da05cc4fc8f9914b500d601a815681e7022c44e897f02ae06a41f189548117227401d89490d5a25a44c0814f139e1cb41ca815501163edc3f3408b872a02740ab8915138604440858101021e05b40b4817112ee3c8c4b880f300261ebc04587ca81e7270c0858101021a043c41a87f101170bdc29780f3011640123f3c111021a1f9c4798013110125a6356814f0e5a252444e8157035206bc3dc83d114260e541bb4955929e1ee24a4c6ad1291253e0b381549293053c088810d0e5a00b44b2492793b629841488a30915b039c054489d84f20004085810d016a15742b184f10d5b16441fa41b380021574085810d0ac6266201dc10b021a00ec8a5803b13861ab40d988b1148e20fc50941b3836600ec45983e322f521fe086810f0832207c0f24811938629242cc825303ca29fc0fc88110b3a26a2408c209040a29ec86089fc8d5b00ec43f83730d5a20441c9889d228e079c4aa489d8366451c4e183350662158c19c832912aa259c120896d116a1b1c4b48a8f1daa252a43fc03b0d5a0e54408c9c506f11ab601d89c3148a2844471868584f220fa01dc32906620aec0d9855d0ac6000427880cd035245ec1e889c3007627647e1897c87af0cc419c8f9e80770ca419882bb036615742b1800109e245ec01d83d7228e25ba1ebc0010962451c4e1894710fe250a01dc32906620aec2ae8563000213c406681a907a20f5c4ba803b0082249a1ebc9c303520f447e183d7051e26321ebc9c3107e25e217cd14712ad06ce19883290572042c08680b5113a0f5c1988329057206cc8a3896912de254c4a3828d000212c476a860f1292259c2bc8fb4836722741eb89c306620ca415c8001096206cc4f58a3f05163b844c441b393860cc419482b9000212c440889c3000212c47f7883f13a63b844c689c3000220fc25886831f2e3b8437386ad02d21a144e1810102ae3d1417c82390365227619883290572000425889c314a228b447189d905221dce770897c87af0f5c19883290572042c08680b5022204343b9889d115a009c4a948ad915a251c4df89da91df009c4ab48ad82220434456802712dd22b64e18111021a3e5c0b3802d1e8a08f44a7489d948a26fc4aa477386620ca415c800109621dcc5288a2d13b20a4476e899f1f2e107c0b689f68ee7000425889c30ee6204652189d7051e3b844bd4773939e00042588fef1022276c4f787730d4e1a0a3b9c0110bf60cc419c889d033a068c2be8772913b22744f485750b161732408cfef139e000425888ef140a29847e488110d06162c4564fc982ce3e5a502c9cf1fde23bc008833106723fc42c58a0522d60672502cfef000212c4088810d0b9a1a9c3418a0502da3f22502d16b14093fc600084b100220cc419c81a3113a17a40b68a011dba3b6c4d648ef80220cc419c85750afa068c408889d140205b42f4489d874205cc47748119386042c0878a5b02e6079c44e807710213fbe145828d13dd3fb6277800103760af27f3c5fb1e3126fe4df91469f6f0f441bb4dd58b123ef2467c57d119d2a3e088810d0ad2158c77683cb1ba9295e086810f2251286e085810d1f6e02da42ac01710a927162588958937f00148a4412182220434776812091c7042c08680b4916313944ac47e586c63e4a3e7d031016d1abe50d86af06ba1f3a357c3350d5e0ca412485670ce62a3c3efc5ff0cbd1f464ed897f1dc226fa3e7c937066a0ca435787d106620ce44c287cf13891abe2cb855d066a158c19490d70c0e0ac435780011e1a27fc12888b10dae13b434e84f30b820bb23e7c09f149a0cd419482490fba286c088810b047a1f7c44b87cf0062238a3e8c09f022204342b485631dda3fac49b87d107160f3c2bf812702ce26147e889648fa30314088810f12ca295c4c28a8700820e843f28fe70fa13fae0c48f288fbf0cd4088810b0652043c0ef823d0492202444b87cf00f2000c47283590fbd3f9e00387ae9453090451449ff8c0e0ac40fb48eb85623dc2464c945008225c242ec9fd1e4626a23eeca1b027a27fa3dcc111021604343dc87dd119223ac009885c919300bc01988c89f8f12c41bc837b07a21ee27dbc4e509d20f5a090d1490242451a54bc3310652138c54b80009f57081476c4f2d8e5a00b254bca67056d2566085810d016d23d6086810f08aa01ba41bc2070a991c2e19a83310b3a10742bf822a879b0f348538f2d0e151f4e20d84b1108a0002364c589210d194621b89aa8a9b04f408d441d8ace158c32843d7a29a0f362ae83d6843b1cb40938f8f1f321534330810b0aba158c08689cf016e13ac05a85690e5a) (ReplayFast.packedGroup 6 0x421c52e40158006255c00a803ba292281c396402f8822159c0868563021e167403781f908c2079410f8a44802b255c085810d002a000413c80b70fa10056001837d06fe0ee4088810d0ad20ce400a8eed146245240b38153035219f200ac9f9022204345088025212224c2001c111021a000c47789c3000600ec00a87f913b625fc073808b06620ce41948011005e12c400081bb04f2067415b8f23023e2682017c00303822914001897f007600543fc89db13861f441458a3122f60f4401741c1800625fc01d80150ff2276c0458167014e1f44060827913423c8c86487fb13f1022e001803b002a1fe44ed89c30116039c4bf4015800625fc00181c113b6005401d89c301ce022c39682b10002270c00181c113b6039c045872d02ce005401d855d0ac613b427981f9228e255c05380c113423c8c08e89f88117000c088810d005a022c4ab41c18076005403ac10b021a3db200ac03b00ea1cb4075800300ea25fc0b3914712ae00540bccfd1126100564e18003007601d4396897f13b6039c2cb8a53228e255c2ae81110216158c1cc8a5b014e005401b803903520f441ba87cd09da177c30285b71e35029e05389c280eb000c8a38957148a0444085810d06620ca404581791462070403a89db056e0a2c3eb8ed080eb000c529914712ae070404581791462291401d89c305ee29740798a5b073201d403b80790fa6299c52a42f78006291401d8567021a158c087860d05ee01b44d0846b0412203a17bc60d066a0cc4116841d09ce3fa400041c18006022c0bc8a3100760cd4198816d02e627e452d857901e604ac1168bdf083905e6001803b138629dc4bf80e713b504061cc8fd081d3159c1988563021e118c230821f1bed000e001803b0b2a0fd2017cee11f8609e44354003800600bc415803b01d603a401783350222042c086833106720ca4396802d128a04044b191450f9d0406086803b02163e92074c02f007603ac396889f02220434016803b066a042c198833906523e9405a841d04f23b6c079894b22ea259a017c03b0216043408080e9000627741ca8179005d040601781790e5a00bc001803b021604341ca83a113ba29b40798fa5083900be001803b0cea270c2b381010ac600bc1ca83a107360e7c48d89dd134a29b4075872d011603cc2358a6f20b6110c531841722ba14b423784ca81d7042c08680e99f4a22ca045c0eb05ed01d6086810f01161fc2017c003007601d4017898f01d2269439683ef133500be01d800300ea1e5c0e0872d005e03cc51f83ef0f7900be39682f9146629b40b98153205e00bc17b42f98e5a0be451e83ef86ee0de41e884b10f7200040d483d784f2055a17cc72d06720ca413d83d103721ee20e0c9c30076000c3cb8567066a042c198856306720ca408780e913d617e40e0800104f20ac44ec825313da0be44f08463086e105c411807911950be6210834883833ff44ee40e9821604348a94075821604344ba897122a62604396807512f5022e088810f1026004c3d740758f2e26241bc80f30962261c00081731fd1000e01d808b01d2000c0e0839500ea0be44b8879710b6262217cc3951386042c08680e701d620d417b80c1031226b42eb89a90c0a408a0e0c9c3134a260406080a781ce029c7d188ac80eb01d44bb897113023b3c1a480c1130e22dc00f816701e501d64e1810b021a039c07588351fa24362001c08b00060e540bc40038076022c07480031386159c0868563021e29bc4c080e701d60bdc0bc83a114da06244fd811d03f2081c03a8a4709e611820bcca57069103ae088810b021a03ac41a80130f9503ae088810b021a006400b87b68007270c001898101ce03ac0798edb05ee29b40bb89fa81d7004420f81670bf2270c04e810d06620ce408781a713f604740fc807508ae298c77a81c70562291a001c011072a000c0b383d7215a270c04e855d0ac613b40008279056203ac0e384c50ee503ae2d8893480070e542fc810d021e03cc76d8349068a10ac03a81f9000628042eb902313f9000e4e181110216043c08e8177130e039c49c87fd00061f2a074c08b0076042c086872d05f203cc0748edb01d628cc51e89f5072a05dc54a837881d73b6c085810d01d60e5445784b1098a2a54381816d13f903ae086810f14da27ec3a5881f0eb103a6396810d01d203ac4d28a6d01820e840b9885281d70274085810d06620ca41ca88af09622a54000816d02e60adc4678a0081d31cb44e1810b0202043408789191466266c51e839501821d2c429883500361fc421e844106ee07040bc80eb01d20fbc53542f98e5a022c2b3856305f211ac39985670ac611ac088810d134a29bc3de80c1088621543df4733813a0cc41948395115e12c42628001056e37744d4879714f50be6413808b0076159c2b1842b08c21d2c30282f906920e545198a6f02da0fec7ec8a4685f30d241ca89fb136a29b2079c5750e65022e8a389648077227407987e7128e00ec4df808a82432604264898c8117270c4b7895b0992252201dc2f90076022c07987e7128e02744e18121037612c444e89499dc2250a17cc9bf01e5048617c8111021a0cc41948953057a00b40908a1f02ce1fec4fa49478fce022c01d894721ae451c4a949478fce20ac079489f822204347968952905726fc4a347e78d5a20ac01d889d01e6))) (q (q (ReplayFast.packedGroup 6 0x1f8483789908383050c016800311ea1cb48a48945134a25c419c8329029900b63968003028623d44e1802d130225cc5198171038245244ad41c1821e000c0888933138623d44b980410f661eb4241825b02da27ec3f2800a82e3001c2b3855d0222042c0868569021e3d8c3fa87b5102e004c4ad402d9386000c00381430ace157408583310ad20ca401680011ec60ae46ee86090856114c6d1893d125a247c3a88379073224a47cc8938805b270c39681710112050c3968111021a0ce4194837906f60e2c1e8802d03720704088810d021e1fcc3d988151002004c4a141c18aba15a419c832909061b8c7d781798bea17820b8c111021a0ce4194892106f20e2c016891f029b06e47e341438aba158c275812192b2001a04fc41b130500be0fc8f30800f001c0018331005e0ca400082b70576165c7de86ae800f0ca40038335005e093408780030aba043419885630672027c09084f109da23d43028fbd0ae608b42bf814d023e293407488471012237402d89aa81d3270c4508a28814f029c0744121813e04842ae8567000e138c2438142828b0d4c1be83608287000c2b4833907c60d8483483850bea0d3434885728243027c19480070aba1b8c1f185db000615a419c90690be9027e2c8855d0ac6163c278402f800e000c04f802f066a0ca42bf8251024100be001809f0afe00bc2b983350672050c376402f813e181c30481b303da00ba0a1c3310652056c15e88630e5904862ae856300023dc427688630365027e00385670aba0cd419c809f090e050c090811f014f029c4e141218aba159c243833506720ca4128814301d2047e3ee893681d3270c085810f0675029e053807d00f62822053c9c30216043c40580771131027e00383310652029c04f82bd18e5027e2c98609000623d419a8331013e21f4119409f800e0cd4194809e814f000c47a8007066a0cc419480e91bba114c05340e98c12000c47a80070ace0cd419884e301d215b434c868d144a08cc22986710c6903a600188f5000e0cd419883291f7a029e119809f84a22722003c007013e159c0018483051214ea04fc007000615a404f86610dae15dc1f186ce813f001c2ae856309da022e00183310ac619842df857b0aee1b2a01cc4a120024292017c003066a0ce40a58f5e800f00e401783310652001c00089c70579001e01780390aba158c00384f08073000c088810d01163e9c04f88f50072259204fc08b0aba0cc42b18329036613bc78482bc811715742b184f1011600bc24190b2811715742b184f1000209e44e780030aee022c4ee89ef13be126448a408b800615dc2bd88f3131a261c4c481210c1d00e600183350afe0ce40a283310ac615dc2bd86cb021a2a2c5438a9313ca24dc4d586a90fba0304426402f866a0ca41248003005e159c2bd86730662152443c802f0006159c19a857b0ce615bc19482490cbe15742b18549090613ba017c55d0662158c19483cd0c0200e478c90a7005d00e61e686010ae6164433089ce805f13c443c4015800623d445940078b223b9a002c74d0ecd000e0018015000a45242b1856900060f3c017810b021a001c01c88b11eda06cc04f8567021e022c2e285730aea1184037408b802a00bc001800711620e2c1a4865114e900e601c8003005e027c053837d002a0e2c086810f01d2022c45e83492252267a045c08b013e029c25889c3229e158c2b48003079e00541c5915d1362421c4d7834881d3042c086802f000e02d413c8a1b11622042053c959000d027e01780030ad2158c2ca858b0b320dfc4ce83ce8117042c0868007016a09e405b84b110fd001e4e189e5005e2614001808b0772259407385670222042c2b4810f06e224dc02087c90f52001c04f87c28117000c00a80050ad2158c8a483ce807702240304039937e0052017c003002a158c2b489bf0795005600a84b10216043405b80030ad2158c017803b079500be01783d1002a12c4000833106523c4c78882bc805f158c2b48003005e0f2c1e7858b12ae0054258810b021a00e405b897f13b6005425880010006270c19885690ac60ca47e180a7035203044d08f23056e44740b040398072271400a403992fe27e4017895713860cc408789db014e039c06080391342004c08e81f91bed00be00a84b1000209e4088810d2292059c0aa8a311dda27e449890071421005600a8a5501d222c4045802f12ae04440868eed13f200bc4ab80e92292059c00a8a551162276c3e8811d04f207e40008a1f09c629141478a6081d3000c1c5837914a5022e3e88279124e138c000402f802a29542b18569000600441e5802f01d2022c08f90e104f205c2045c01514aa158c2b4800300220f2c45884e30116000208fc5630ad2000c00883cb002a295445889270fa103a600a8a55116229140748a31152e3fbc3e840e9802a295445890e1011709e43e8402f8ac615a4001801107960f3c0b385c3005e2914074818913f2022c7f38a5c81d322c44ed8a31152e3e5c530408b840e0472017c5630ad2000c00883cb079e170c2c58f76802b25fc001838b005e059c0bc8014805f00544bf85630ad2000c00883cb079e162c208802f13b61f4405382790182058c4d08a31051629140748826805f00544e185630ad2000c00883cb079e162c085810d016a106c20c827908e600bc52f89a10872) (ReplayFast.packedGroup 6 0x129c47b45ab894e07c204cc099095216ac7a0468d86460cbc0dc4689874205cc2d3466b83ea19ac0fb46838afe04ac09381f9026e01947b5842b0fc919f63008427084a133423e807484ef17f42bd863b029201c413b809a8ce307340dc8325029519ae13280cd21c2446407445f38dae163c77e91130be64112328c1b7066d1916139814a8c6b43e40db91068c630ec4676462b80820e648174625808240ba2fac393114517ae05b807b0175171606885e700f602da2e0c5df061a176a2d8d01b084916762e0869c8ad70cbc199822a89cb13a488242538ade13941298428891f1154247456988ae416a06ec0dd00dd159e312806e84a715bc2b684e504a6109a201c0d10805158e2b7856d03d218c22a4cf5d0c5615222aec1f522c603a2234c6071ede092423443ed839e449a1ecc6d70b1e1772023c3ed008e1de41ec42a7854e1a9418481f689db0aec11882ff02c10b7636282e705b90c3618686e289c710d420b8787068d06866298337034113662fd8457084906f6082850920f206f225cc1dd1e6901f62b68f7a80f70c0407f40798a26101403a40158812005203bc07b00ee202c03e880880ef01dc03c88e480f722643fb807b112d127633981470296074c76d449985ae0bfc02d446f8c06420a231c1e508321854341445382360d1c0fc8e3288830e140418386849b114c12644219b1204f46e443df87be01d220fc16d02a510766268d8f1b4e110c62740cb9222032a1fac82d1c0e10e463543ef8e2638321f0cc95040a39321e6c3cd040a082c72e43cd994a081c63e43cb99121c9c64d43bf9c7e0e5472543898a42104c245875b0ed106762e381d703390df670b83951c150d2e19783330459025613780948677115415f433989ce3dbc77b838e866b19147f94331818222b2195c5390a7a42ca194c2af03ed0c8614e874285f30be456f8ae504122ac217cc2f9160e082c55a42f9840e081456042f796522b841038b0485a317fc2c7883a859b1094335842885830cb41368df6857f0afc212400180020b4215fc00112150a7e0008688836f00040db425f8002241a12dc0011f15095e0008f8c84a7000424e424d800226f2124c0010bd508760008d4283b700041f041c180020efa0d9c0010d7d066e00087e28327000412b419180020c820b8c00109710536000819a828b000486e414380020642090c00104bd047e00090de82230004880410f80020b32086c0012205042e000910c81d7000414f40e980020caa053c00109b1027e0008f4c810700042b5407580020b0202dc001057d015621a8418806b0004016838507120d2c4d98360805b0ea41c24019876215dc834835b06a5005601080548027064c0ed8f26800f0d8c1aa40038af62242000c00109620482000c00108da270c016807900f600d40018111066a042c08683390652001c39681b902963c9c012811f0f86225441488930026250c0198018800f001c19a810b021a0ca486b82491062001c00a90d70006270c19a810b0662043c4598289038208b402d85ba805b00b401a872d06720ca40dc810f0006044419a810d0672052c0128f27023e1fb43d58805100e2824009913c806b00b4001856906720ca41f1859120d206e433e402d805a16640038003021a04447d390d708da0cd4085856906720ca405b80b50492052c053811f0afe3fac09385f51eae0cd4194824900060ce40a580a7023e15fc0a2835b0bbd00b600390d7000611b419a8331065200544598249051208b400183350672052c0538f5f023d00661bd895a800300b400380011162000c08681111f4e270c04f803501d2006402080891436001c4e18111021604341988339021e3db40d9841b146e26a442e806d1e4605b40f4819d0faa01dc3e24035800e22c4001810d02223e9c19a833106720ca420d89628033001c458809f0082044408780070f6a13a420d8007116206cc13c810d021e04443d38003146e253c3d68173003229e41d887ae805b001c00088b1021a270c08790d701d200d40168083011201d481e806c8107020c4e1403588362922016c007000222c44e1841b047a285a000c007000203ac0164001805a00d400080750e5a0444086810f00da01bc01281f90856105451b895f02861d6442e41438006043c086806f08be01b40fc89c3066a0cc4385822b1492078c120821d14fd01d620d89a88003001c00189c311ea4154273885f090600044cf89b104f2094a01ac02d00ea016400389c3006a24944be841b0482260c4c5808b8906415201ac9c3000e00d44968a2d1ff2106c1208a371482139c04540358e5a00d413c9149028500d602c80070222042c0a684e702e200d41bd815700661f320b8c9c312e605c20a6c9c301d2022404080350836298a01ac03506f5050e396800706720ca400084e70836298c0a6895e81d3106c49a4075805a01d4003402d9386000c0a188f5005a001c0e088e304f2435c0748a4704a607945388a4f09060a22074c00721ae270c1bd83d101d224bc41f892a81d3270c0448ff901d225f4505880109062282074c9c3047a03a44bc84831001070600388e304f2435c4e1899f107e265a016c10f00060444003814311ea270c2b3855d066a042c198856906720ca4396802d134a266c49181c100023d8c15c8945119245b43e687db0f6a26b403b816d0aee)) (q (ReplayFast.packedGroup 6 0x1e0e3c18bf120422f9a3c1c78319a222b469547838de2408465b47658eca2baa3c0c4b103f21e0420d8cdd1bfa22240f147818436218c10f85808ecf0f8c28d83b307160d841b185f30ecd1dfe09e8d908ecf0d143324765958e2bb40e38ad08ccb405c73e451b87c6038418e8709006a3c4426980dc863b09bc18e4117827a045a1c0cb75086a2db2070c3e301c20cb401a831d00e100d61f1905f0b2200d2070c3e30b22038482f803583263c4401a83850a4e13742308665090e0e9c2f940e187c61c242c8807100e60c6c0cd80e122fa146c1c0473b87c614dc78547399eb6068c0eb85de8deb0e4c2d34509843e378a082c1050a124422374cd871a3a366c0e38cc28d6f354467e8e4b038e3a3a357c527094a01d2051c56f110e028c770411782de045a343c56f03ea07dc6398265064608ca035c06b21f519ae357805a8cd3081c08d4617847a16ba2d9c6070b1e1a8a1c3cf6705c61d9213bc21f04ed0c6610c918484a71d745e58577175a0c645e0843504a62edc1c390a516d10e1e5e58577175a094c5db831917821d7421a83871742106425884c30e022f4218cc47d179615dc5d6825306320e1c5d0856f1e1e120c5c0842515422cec40d80f1027a41942ae880717250e1e18c875d040e078c08d81311701094e30b8b5f04a6166c334425396762d7c5c085b30e722f0419f856f0ada094c5b48ee109620e1c8b88f7c8cd315b42b7875d06322a845c09007027a12540b38583211e2e848708161179e2d3414b81b50d0d185e5c08b930b062f3c30b88fb17a1185e2b68b3b035e1c545b4879304a62f022d9c2790ade19ac5d08b5f0b662f04129819316d20a3c5e845b38e7208f43ab8bad1f821cea23ecbcf0b062e02053c0f10dae3bf423e85b30bde029a18cc56f0ada2f2c83d8b7084bb1b9c1c691330ece1bd43c786170cd20c6412e86b70c39185e30d8617059e1ada373c6e70dd2185a3aec81d0efe1fec3c0813d10121d743c18821100f06bc402c56f100e055a3c1c7830f0220143fd48098efe1e043fd8783103a1cac4028820900f09e478b811a900b1dfc09e856f0ada401c08d816703f2058c0b08279035220fc3ae88f903e5200605f88ac8ffb05b480347fb965215d45934151835e05422aec56f0ada19342ae47f78ade408a3fac18b21d903a613780e884db099c13689c880a7102402947f38ade09a413781f28fe315f47ba445788aa115c2c0468785463b7c02d453b8af61a1c2b2853a8fdb181c0fb86a303ea0b8c132805a8fcf0d8c3afc3d106c10206073808901011476073889a85d30ba428e44758ebe11d23f2c39909411cf6168824b03e20ab439e47e3898a1a82107c20f00cd1f862c18d968fbb05dc08e47db898a3b823ebc57f22fe0254110809b06a9159e2b380728fab133403a4735874e0fba10ec4a5043919ee33d87350d6d073e0e581cf01bd1f4e14681e48f5b07d408f8ee489330c9c24c42638c1a098a377c4e70f5919961f186648607061418140998c12026224ec275093905c617981708927180c24942d58dde3cc2065c2d501950a9e30382a684ef117c13b47a7854a273234cc7a70d311f462c789ba842f0a5c10b46998a1a1a6203cc4a500f10bce2c982f28ddf15fc7bf86ef11a91f3e69f823d1a591f360bb90068f970e6448a47c9868213fc80c836884c3098457047c58516055a3d5c5831655100620085e28d6b082c35a42ef8dd20bba131c7510872110c71d404384c6010a39fcc1518160e5459e4261964e05bc57d40cb84c21424065423f9a1208fc6734295852a1cda15bc2ff0d1a0ada280c20503c511e623c873e89ef138403a449b957a1eac628438989ee0e22222c50d0a6601d20dec6e70379023628084448087010c24d8f8701191f0e24183608c87164c13281e90c8606dc0b247bf91d60924279455d855e41c42ae81628acf159c21243ff89ce416c1c782b30b1e412a13fc577076241a413f835706a60ffc12d410f8af23f3c087907c8f7b06dc0b047bb872a1b4a3dcc603055e19aa1f2c55b0b220f923dbc0d10049114e007808708a51ed635d8f9a8f67180484147ad856a0cdc3d680bc8f5f007c1a480bf22cd1eb618590e48f5704f463047a98f5230fc67984371a0d1ea63d48c39088633b23d4c439086a30da3d3c5590abe41ca372c6e51ec90f961f291128ef30c1c02d4773827a2bea3adcbed027a2a921facd791afe10d46ba43ef87ea0fbc711475198f631fc21a8c768e9b313c64e820718f51d0e5c78bb902de2dba2a4c3a900e90f6e2a4866081e307c4844908301e2092a13ec5f90b1209f2016c3db0059193e1138edb110a3e2431d40f18ade15b40788f430c9d113e10c87648853034403644278852109c240844f00e91cce2bf821b023e07ca332c59106c201e41c245bf8d4e163c2ff86d70b7e1a7425882790cca1062380c56f0ada0e3c15981f90e0114f629e807a8e5b15bc2124727820a040c78f47138752096a385c40307090f7e1f383de8e07087c89f41d18b1e3bf42f181d10f751bce10d8f488ddb0bf418380b48933126418580b48b97161c2bc83b90332449450785ca8d9f130c02a46bf8c02120c2a846b5840a395c21b8e40888b1ad47b984448d5f163437946998a6a0ff403a430382fe0c0c02d46478c8e186a08fc2fd025604a4133811e8d23) (q (ReplayFast.packedGroup 6 0xbec20284df0d5e0f3c03a83830f4615d484484ab0bfa03ec12785f10b7a16e406e863906460c9481a8127045201bc05f80af19de10545d6440780f211b435841eb80f2104401883e30b2207ac1e5c633006b0f8c2c882fb20d20e1401a83af076907ae2588311029e01e420883e30b22137c26a838507060ed418f83ab00de02bc1f1807908220ed418f8591029e0e0c03780bf00e20c4401883cb06ba3ce4203857303d6133479f84458b9240d20f5c265088a07ac47f44078b360e2c2da8253080e177a266c38b175a101c3f78cef0716101c20a85bd0bbd105620a8076888b195c88a4415826e049c6c8816d003d101e0a78671003e059c0b68f291b210f2e1f1870f00f10ed61f18591005a03ac03a836108fe0ec40c943ab896239ec3508c8687070c6c78e8075064a0ccc20387c0863b01cc18e806e862316443c9807885f701e4208803107c616441b083831e160e14286834d09dd01e61f180791e15027e5f38d3d114e34aa040cd051d6a378472a80e11c4101e604083e30b220e14286838b00f2027c0188d031d5e2c746ef8c1b1d520bec70f803509de0c440c987b91ca50c4660d838b047a079c13c90e1019a059c2cf8fd1016a008c5e042fb81c2160c0d788331dc6394c7568da504f23b9c37987610f2e32620c9c03107c6164407d8407032502061f18591070a01e419f83ab069a020417d847f06210d362ac853306e20d8217dc079013e0bd64338dde81f700c41f185910bbe176c39d830c81bb1b8c0dc85e2813f0f8c2c883850716027c2b282f501f5027e1f18f0b09ae16441c28031069a027c20387c30b8101e61f1859100f2037417d8cee869b135c3ea40fb87c616441b0847b1e1611141c240dd9a0601e603c80dd0d5a0ec47384081876a020206ec34d003216441f18fcb20d600c4785838509ae133407d83ab0cfa01d423d831b06c2434c21280dd0956093c2b785fb09a6178c2ed85f10b7a16e420a81b9024208bc1e54415a1a60c8c192841489a7434c127830d0dc6177c19183250b7a16e420acf3d02560f2e2dd83cd1b210d361f1859120be3c2c1c2852709ae02061d5807480f301e404042fb805a3c2c1c284d7099a03ac03a847b06c101e61f18591070a00c41f1859105f60d842028f0b09ae01e433e81938326444a17dc03107c61644241848108f63c2c22284070b81090e37d824305220a3469d42439e7634d2040c3e31e161ab401883e30b22143404084df1ce200b4075807522260d8423f8193861a1b8c2ef832720890386146883e81031ab42868053806213bc01ac53707c900c61f185910e1203840c98f11070a12c417d8081006200d40298243163d014e83583b1175632146a28331180d00d63188d048063020417d83e30b220e141c5819301c200c46828c39074e1e5c683403181020bec1f18f110962064c070870900622a9c56a8b1f15760cc48358a9e8063038404082fb07c63c4426984dd032616441c283cb00ea0c6c258870901f600d4121906b074e014c64c8089183600c42218bc50662355a121c5f31aaa30747598c9b1bc2039c121807f811201fa040c51b01020f8c2c888bc80631ffc41280310f61020628d841507c61c24070819305f63c4426984dd0b220e141e58075063612c401a808120d60e9c1d88053069a1a84606434d869a2b4c621885716cd0d36198914f04a619845d84081882a0bec1f18f110b220e1425885f30102453c741408187c616441c28f1109a613740c983cb00ea17cc28d8415096200d482e834d06c211b48a780808a370f8c78884d309ba064c2c88385079601d401a869520ba0d3428d83608d2b1a540708c868d2b038420a82fb07c63c442c883850962453c34a85f319591a5607083e30b220e141c583a70e4a0d2220ac3e301c20bec2c88385082a30f41d383b1187e1c6c61b441587c61c2465c83e303260bec78884d309ba16441c283cb00ea0e2c25880351fb6105400c8d49212e41742bf8b611a2a332421c874e882b33c41d386a119e50bee1f18f1109ba064c2c883850716166c17d85f3082a11b41b0836301d61a543b388bd202d1d9e1a28e708d2b0d1473e441587c616441c28f110326166c2f982fb09621c2434a841b0ecd02061c5870901022b64556833115460ecc7ed8b0e8103020420a84370872303c6a48c2e8103020420a84370872352c6a48d628ecf2c8c6ac8c2101023422358c4b108351a561f18f110962106c0c9901485f7166c1f18f1109ba16441c280e105f6146c1b080eb0be63d2a28dc3e31e22134c26e81930b220e141e5807501c211b423f84b10836317c2c18c9e85f70f8c78884d309ba064c2c88385079601d407082fb06c211fc243cca70b0631821e5c565080e101477e848706c1066e1e5819b1ce610e4740419b886e1ac2070c3e30b2203841c241178b062f62070c3e30a3641ac1f1870901c20c7428d803500de1dec2c88117064a0ccc0cd81b9062741142ef419b87c63c441ee859121c21a54889411787c61c24070831d0a3600d4037877b076e16443b387bd0a36066c23f846d07c61c24070831d006a01bc05f8f110962064c1d98117083639d42c18dce822f064c25887810836045c6108d59115a342208bc1f90f061e3c10d8863043e0c4c08b88ad0b0634aa08bcacb19a2341408b8cc48f1f339c69e88ad1801) (ReplayFast.packedGroup 6 0x6743a78c1682a30fc43a584b5097a1314258802d06fa10f43a7864b0dce268c24687690e920a6c0fc90c904f20ac40a88c6c887b325476c81f9219209e415881511c310df61c5802d033a324c76c81f91bc609e4158837d02a305b40a8419d8b1245bc2ba86bb033a03ca0dac4371921060e2c482b1030606d40af43158562432214dc54d06d5067614d82b103390a4e10285b080c31a940308293166e2ce43558fdd167e0e9c59e42938962027476e8279144a07e408e8ed902ee10dc047c315074e3072030c607096219d48ae806104922e42030c4b1013a0cc40608edd015209e40768a2503f2153408e811b1db201840ba813b087a023c38682928d4b181c352824918dd1a963528b490d56175c361cb51074e2d3a352c4b1115e181c1248c6c8b2b0e547ed44e5847a221a011c7f909ca008c53b453f89d21c242ca860705661b0c29f86a48d873dbc1598fe5017900f60d7803c80f310ac20980788d6320cc72d46ad8c0e456a310c2070c423b5234ac1f90a991a2e8038aa68cfb081408e8ed902ee110c754866f874e3aaa31dc63b0239195e5a5874d0fba326a31dc1f90f5d18e62c18ec08c6706bc41946318dae0742314c4371f55184635d82328be705b40aa811d04f207e48644295858a0a522f8c16d1fb1179610580648bb7130c1bd45c98eda1da22e0c1671fa1133e26785e48a2b0f44863433d867a3c92257c2f300b512962a58424891334b404ac4a51a9e12242e084111a42172402680951a7e34840a38ad7095e164c00188371ab902566b084c30c06146c6ad8d611a42051c56b813d012a357435086a9188a23a436286c30a2a030c10c80728b9335246ae85c91a7e081c2a68ad68b9317fc7908d5b15ae153480381f902de3d241588d36895f08c46908ad71ac234dc69f813d09860a344734097878a3dfa04acad70c0615ec13b8cb9188a022440684af012a025c31d45c1891212946908d53049a357456b85bb106e34fa2ddc24d0906124c2a4c24d0906180478784250892419429b83588927180c1e590d2891312242498d211ac234fc65c87cf1e8a2b5c69b85930b71124e6a385490912124c6b08d4f0d9e3572249c549094a12246a78d610a22356c81487cb085610dc5b48c450e06087c284824709260cbc17982bc8a9315246a9455385e619bc326805a8a93122416684a4869b081c2d842cd8906180478782cd084a0d3483244899a8e12242528d210aa615242cb8d3f19722b5c2dcc83f22be401a2a9cd371ab605bc7fd8be8891312942a98d4f0b1217fc2b986c913c635740d9c4350b3619d4320834900aa0e4425884bb0366122412e45b587261b4a2d8c11b0262078a2a9c5531aa5029e2ff80a68b2307e47a44553894a17fc24180f1111617fc24184250b02152e31481f08a9317fc124c24913fd134e26989fe8a7705bc8034533827a423a278c60906a21154778908121a6120427845278aee419a28dc577210514662c18d5e893f15dc1e2849e8a2317f43d144ef84f213760b3815e89af1694023c523008d12962528d5e899b0e4c26644d38c0e0926158824903e913361a48379085612c46ee44a58b0634b224fc589031e1a2c7e7447f8b0e434223ac42b0b5d11062bf85f708be193a213c6030e661bca20ac32d1e49101e10d811f9392047c50f43e38afa21421e7c5770a750f2e36b81f1094e0d621dac2d705710ebe0708acc806b180401a43838312058a16ac18905a90d6632d90c50cc50876300865b043a3bba1a8c3af07061154240835106ae0db41ac856f084e01d4288831c875f11543968356869b156c1a643ab894a127c86943858aae156423241bb84121f4a041d17b010606ea1c1c44906de0d4218dc56d06a50c462bf909485f72c540448c9085bf1434289842284bf10242a9424f86960b7c0d1422988ea1d120f5cf3121f2210a0c9ccff162e022464a40fb9d3a3a5c3548e9881d70ef406240dd8ac21594232836d06a901e6308807280df0ebc2a4405383123cc201ac4830b6100c6300833a805b00b403c83e31e1612c41b1870e805b0f8c2c8838507160d1403c841100620f8c2c8802d07963c1a016c07907c6164478583850962137c26a83b5006a00b41e784050e1d00b62c8802d07c63c2c26f84d5070a0ed470483e30b220e1478584df00a600d426a83b500de37441f18591070a0e2c5858c09175a38f47e8854b107d02be0578b0a80df0f8c2c883850f7245942de80fa80a70f8c78584d50b220e1426f83b519dd00d61f1859103b6417c18d865907ba41ac0188079005a3c2c26f84d5070a0ed4889819302f611fc1b084ab20d60f742c891130dc23c2c2588385190e1a847048e7b0a320bcc19085f70c721be402d402d80f20f8c2c8802d20d6425c7858385006a076c26f905f06361964029806f032611fc1b083630756430458580af1ed6321a057c77f1ba101be1f1859103b63c2c26f838520d60e2c1f1819308fe2402029c035005a0f8c2c881db20be0c6c32c83850716425c03c805308fe0d841b18cef187610dc1a14053806a00b41f185911e16137c1c2906b032500d61f1802d1e163efc83580790822014a016c3e31e160f8c2c881eb00de00b42bd80350a66097c0758384806b264c1f1859106c200d422084df076901be0f58311029e00c41f185910d5a0e2c286840706c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d670f81af0f8a394a047c02d000e018404e85311c3e06bc303858902ae09e42c190831d5a1b5c168881b098101860168061011e304c0ba84d3184a1974250811b18060e4c1038c091a92309a0bac175184a2ffc3d28c0282eb30943038fff17fd023e0308175011e30241d386ab184d05d60ba8061805a0184124859709a60a6c262872703060cfc0ce850707a60f542508397054e188420d9161214a122c3b78fbd15190a9e5828ce9200e457c770419d9f7a06720c1c727098a165c15385d70a0e38f452c83d307aa12848b0862108360e5c0c142a79cf20674355875d1e550a6e26985971c92188474c8fbd1cd2071c67d4249805a083c124833f05360a9c319850707a60f5425083970ee6046c39384c51bfe28ec382841b040e060a14dc4c5053618cc28383d11e1a106c2368583079e38a214dce25035e3c34402813d164d0926016820f04920a6c153ce25035e1f1472d424984920a6e2eb86331c11092673c8f0d0d561d72107ce150c663a5a0c1d0a509161dba079c28b1dc50186003802d01e60f147bf842b214a15dc0648f0d041e3754030849f0a3503ce01680070b12060c2628727053603cc1248fcf04f202ac0568ee101de0e9c8528f790a06122c15386211dae39ec5468479071a1282153c2a71c7903ce26281af06f21f147fd838b02ce38f407982a78d56397214dc02d030616242cd86070a6209240d785730eba201435580ae84930e9c70486ab1c4d060e0c1820f1c2a3f3c13c8e491daa3b5c74c88b51d35083e72483fb074e3a62106c207074e38620c1c5311c2a06bc73483a71d32138c1e88fc319f501866fd8e1b0a0a3862003c061000e3aa45e087cd163901860038061167605d43f28c2482eb00b46094061800e0184016818302ea35245e68ba1106e2a820bac1750fca06d66a4819d9cb63aec24a8d0c82eb352474b8177023a05d474c41838c0e060c78682530c662e4c15881f503f2153455041838c0e060c46987e51c4a0ac40fa81f90a9a2c9a0c1ce9702ee18cc08e8e1503f20c5208bd04d03e9001e00380610192219a060c13d1639001e0308007019211f2003c061000e023e0648666800f018401680c90182023c1d380070c72141410381058a9a2caa003c577214a10ac582813d0082001c00640c1819215dc7868dd5018103262ff8f20818321c444785051d35023e3038f2080c300b4030808f01822eac73987cd161103065d68e690fca39e2047c0611ce2166c030808f04a60e9c7868661175e2e6c2828bb0811f01846048061005a023c1d38e7b1c7a1254677408f9cd2234c2c48607074e39ec3f18c87089e03047044061805a0184047810501922ce44ae8bb512c22f0c1c98349068a10ac1b1849106f20ddc25f84b707a20f4c3b5863f05360d840fc8b5d08da1cc403840c9805a032459b85d71679032606486ab0bae094c5e985f91e0103265dc86330192134c5c741058b36162408b8105173e0e9c5e283fb0c422e4208bc02d176e166c12983a70d56198408b40c9973a071c5ad408f80c2023c0648183033a0e5402c8675069208340da820f02ee1bd430a87dc841f395424a8d04836b06d4758420d80b219d43068ea9036b0e541a2849102ee1bd408e82cf011906760ce8c1d02ee1a2a0cec60711a6092471087cd15f1060e1ca84a081930e5425080c9074e3aac729820702a3153458e40c98b12113c60d88d30c0e387c060c2b113fe07d413281f9036e137408e408f805a3a34030802d011e042404e86b70cea03041a4834707360e7c1d38151019205d61038e4882a339340e38cfe818310d41d3888f0bfe0302084c1770e961d4c08e80c78856240a047c02d00c2031c20c802d018e1d2c74b84b5005a031c1a4839b068e1d2c30386750b12023c06481f921920ac42f98e148193192c246811d053641240ba87210e8d031e0ef8059085a10d406481770f9a0e843948753109e047400e80c702760fe4106836b0c7e1cba064c6071d2e03062cd8589011f1dd42b9406182a201840478b4b173e08142a68a9e811f00b433a808f072a0d241a284910182166c13d8ecf02ee1d4c32b83791de60fac29189a70dea0324063860d22110306016808f115e00b4047839506920d1425f84b70306030441c801b02120fe40ce83a70cfa39520cec49114fa1ad43b5863f0535060e64d8c7b074e1d342d8408f9c8e19f4647406182a200b40ef8607033a023c5a58b39020a166c1c986330f2e2e445e282b103ea01842cb86bd05da1d8a082c2531e19023e0a8819d115e0e541a48345092219d425884bf011e09ec0bb86f50ea63bcc1f5811d059e1854082408f872a32640608ecd003605b40478041163e162439a82a70562060c3f6419d805a2ed464780c110723a443a983a71d1d05460168151033a06d435585d7115e457436141b5836a0efc1d3820f02ee0e847668c90877f10641bec437086a3252107cc930c52392a0cec19d0d56175c3ae8f0c836b45745a4419d805a304c0168151083210dc21a8c95074e134c649863318d9054601684c502a206745a48b9d086e0814107419d896a12f426281b506920d1c3a583f1033a0efc1d3837c877f1d3c32586e7134631e424681c70a0a11e21becc9507c23b620cecc931f560efa0a8c4c5005a2edc26284b1005a06d41a483470e960e2c0a8873f17ba) (ReplayFast.packedGroup 6 0x37bc5f9837308f612042418cd307b212242c3835f047201d42f78f85061a177a11cc4d107fe37720d8ccd317e622046f741ab9b92108c5f58d71197a27cc4f8828d02ae3d140d881ab047209040aa81e50596161439b44239b92334c6f7828d1e8a09040aa8ed51bda05bc6f590891bd1107e03a84d108460ffe28b85ea87b30a4444043978ab6174a08bc607022d088e111809a820b0414244433781120022185c3cd02350bb65e582e784a6420a167c2b509110a563a88263086e395a0f0c2050a9906d6215909a82771bc466c4131872a40744574105851622ac3e2408d99de0bb46434007800e023408285250b1e000c613849517c9001e0468105000e077c39585830c66344406481b4800f0234082802d000e122409885970c420b3c7de8b288263001c33a8a391a92389c1038fc1023a046c11b813914760a52046c08d02620784082875b154a160c6078661200e046c0b782070dfd04c609881e1005a001c2448105011a04ec173830b18350b9e2c1820d1672022c5a0413183c200b40038489020a02342d8829303f22f840988b3b041b107c097918083c30234016800709122ffc53b81670367401c554413b85262f82074c2b503660cda046c1e1005a001c244820d020a023409d82b5066e29dc1cb816701d206cc7dc8c8481d329dc19b82b50b2e0b3c0749161156d04ee704808d805a001c244820d020a19d409d82e707b2165c53b9085072e059c75483930c4204741a28349040a07fc248808d0de90f6614982e70b62081c6388e1f0ad2389a173c5b103f2081409882e6827719d470a82b5066e2994534813b03663242098c0d107963be413c842b03ce0d24098838b1f42046209dc2050e0a047409d813905290c2e06884e720aa3e9429e85e681d3179c34d83cb09620c2c20c80e90856196214ac1e303ca08ec14a43cb9df240cc2f3420d820a0454082820d07b20814016800709120f2c08e83ff02ce29dc5c943cb87963822200c0e50c790ffe02c8395023a0d240b38177085610dc53b905b0e6a38821ecc105041a00b4003848907b2234c5db43d9840a04744248e148797174453b420d820a045410641e1820a04560d78ffb02ae16c408a81e1026908360168007091208345c98a7702ce401c55043978dde4152106c397020a00b400384890cea08341e583d90b2e29dc310816707c239e41d38e7a87c30e5431d43d9805a001c2448105041a38240168489072a0d24215905b1c3e0e541a484351c4a0e9c71343cb873205dc2d3811d003e081c065420d841a0b3c58a420d95ee04f4427854d041a385a1cbcb4d005a001c24488d305cf2af463882cfa12229da0d9c5e703661a6a135c6d704a106ce270859e834f1a6c2708fe4820b04140d981a71805072e2c786d71f660b420d3c105036600b40038489034e394c30284e720b6060c6ff8597056a1d8c05d861f05d1069e08281b31cb600b472480070912060c6ff8597056a0cdc53b81cb02ea17fc36b825d1a921a7471e82e71fba40a40d3865118fa10ac1118ef8836706cc016800709120acc7b7846918262ffc612816b03a230a20d9c02d000e12241c782b30c0e06cc0d788331e1a163c3ae860d209a160c36b8ebc836700b4003848908d23dbc10782b30b0607447144105820a00b400384890366394c045817483670b3c082826b149617fc28d8e3d074e39740d99082859f05d4082c26b005a001c2448f6f056611a408281d18dae0b447c181d0820b001c0168489071e07e42c1810484d700b4724802d000e122401e82b30c0e166c7468f0d0a361dd473484350b063a6c81882d084bb163c2ff86d70fd6092204ec39104b900f627383ff071e3dbc15983390b66099411986c1070d001e01e80070c0a00b4135809d18260b3c604848f0a490b3e30290230b060b3c3338483067b0f2c21242cf874e13642418c2c813b04f404e8be10e0a300a04ec09d0b060dac614426b807a2aa2125c483092500f601e83d9000e181420085830b1e15cc2a682070eba166c22b842508da120c2728d1083e33a6c1678e98814f0f7c3e1403d800e0f6401e80a70496153480381f902ce07c40ba424b8c0a05d46ff848301e2060a053c13d07c23c342a681f91eba287c11a8279026a028c0d78cde807b00b40038397160a3c343df8afb007a3fec2c183d104c2029c59541f18b2e120c0f8824b04d6017419e816287c31a5427943d987b2001c1f08401027a18142c785730e0a046c10386f720461dda200c58301e6181457d8b2b0b2e120c2b983eb884a152c1e543e187b2001c01683e1027a0fac3028c7d211e3974445824d0eba408c71e43eb813a0dac786854d03f23d7450f823504f2028c05243e1960a001c04e802d0f560dae78686050b76120c252836a87b3001c0168397077f2c5409e870519210e5e58a813d023607e47248f5d09e608d47a88e1486d7181424186bf0b56109218ac58f0dae10041ec42ed840a1bc2167c48309b102962c18d10807b06bc01e8157014a0dea155c605099d0a9e11e884504910a6e0db82ab00b5092636b85ff0b1e0b4434e850f0d9506762c18e2882eb160c72f408f8716402a030c5831d35001e00380611835001e0308007011e05d42cb8e53163a16e46814183835e1ac2047c4d31d5218cc70f400780c2001c04781751f9e09e47298ed50cdd)) (q (ReplayFast.packedGroup 6 0xb3478783510a1612c407884d90512112c28883df036233bc7698d0c83631f0c1b18609096e02bc0d88fff1cf106c66358f6b15e903c603b808d06e600c40788cef06e601dc0468031059a3c3c24190d30a1610ac304803509460e2c1c981b101ab0b2c06a846a83630b9c5b040f186e601dc0468031007a12dc0784031859a120c0d88031097903c624190d306e60b3421580af161639ec07885e5190d03c6304848321a60d44211844d0ce6197c11a8f511c11023604682aa8147383c8118e2e811b01dc01e80a30306182428d8583011a3af43198e28811b160c30485930ae6023405240a3807a060c01e807701e218240519083014a023403b8609210600f471481af165604f4402408d86e618241a88489011a08d40fb827911023b12051cebd099a39f2046c60906a2122411c80a280ef01dc046824d0bf61e8c0e4ce3d2046396a046c1c900ee120c12684d90bf600f43d1808d1b22408c6d5408d811a408c2d8820519450aae333803c839301dc2fd87a3007a09340d2c5831d7a408c73e4077834a120c30080770f6610942158373059a146c0e48d891c7a2c141a4842109460e2c185843d0806034484e80270f86092e0ca91268393069403b859b007a1ecc0e484830c0210942158f0f096212d435c41c9869a1d720d5c1750079060e2c18dae80ef01dc1b981830c02072478a8ce91a263434663844719bd060e03b8141814a00f207ac3d307aa1d0203bc1a50c02120c01e8373039215cc0c18235047a197c33180f502f617543e184ab0282189c03b85a908420bda0c1c1a50c020dcc0e48f15007a06ac6018dff030636220d5c1a50c020dcc0e48f15007a06ac0de41c9836216020decbff1e8a30aa0d5c60106e6078c0d581b11e2a0cec1e68d7b1e8a36c20d8c60109063c3c21282cd09a211241a780a6835718042c08f150356408c712872b1b5506ae73c8d911cfe111c70441a5807a160c6d78e5f165620dc760413185be0f2420283fd06c103c62c1803c815b04c4129408b855e05140e48217034900f60d88373035600f4033c48321a6022c2c78f0d06d6092c078861308ad00f60d881ab007a18240338f211ba1019e0d5803d03623c343df8dd11bda37a46de857f02d500f60d881ab007a0aac78686750c122fcc6698c611a5a039c8118de90eba26d41d384430f2e436c6b48687071a082c13c861b0c3a019c0568497097e06f201ec609007a26d41c342ab836206ac15583390c120dcc81183ab067a11b423d848107be01d40d881ab0b1e18245f98cd31bd2221c2f782350bbe23ac0fb81a907ae36f219ed0d3067a11341ef40d58b9e1a4482782450162035411981f48597120c26c840305961f0a25ed0b321a60f1c285844907bd0f1e30490b321a60d8428584db20be01d41b68550875712247cc8d2e867b434c1e38360859b152416641ab87560cf40d543fb885635320d5c1b10c1206ac6698c611ba22bbc2bf82bf0112047c2158872875706c43049023036218240d58f991bd10cf619e81b1035637442bf8406867b06c430481ab080e15e4260403384f60e648588033205d070e126821c8363070c0d883fb132a120c300833c843b120c1d5848306f60de41e8838b0f863e547c0836d043906c60e1860109060fec6e481b11a5a3c3c21284b10a16136c1bd83d11f321f0c82f8de900ea408c1b68dd0888b15fc44541c383860fec6e48ded0c0a11146e8857f0676334c63082411fe6127e4ca8dea888b181481189b51bd1070e6e481c307f50fde146815503ca00be0b3802e8387070c6f68dd1099e37bc669857f04823fdc7a28ff303f236f4630812b025211540bf864500e1070e6f681c30bf615f481190831bd1070e6f78a1d143237ac2228de90d5240a41c986f50b4210fc21d834506ee0de41fb81c320a506c66f7828f036111166f584450692127c3cb842b08da318466982410b5d11162bc8395170205f4024819908890fee0d584bd090618141fd84dd1aca093419e44dd8906181481180f11ad50fee6e481ab097a0dcc04584890c0a0fec6f5824d074e3744260d0231bd10fee1fd8dbd0b2e188225ec4c11ad237246f68dd1097a133e1268dea898306ac3028d691b9237b42609023074e37a2260cdeb097b081c7fb8cd2896f18042418f0f084a12c421584b586f60f44252d0a10f850e1e38f84e705660e1c2d9449f86ee1f9c1a24499851a3ba224ac39510d1124e05f806283d715fc0f543ff89f619ea1f8c3f107fd0a5619f82948107020c1a941cf865e073a248c6030f59123e1928498858309cc160443d8b36094a170c5890f6901ae170806a8847180c76f40078226001a1ffc4910f910d7e2be864e81e3180407841ab87fe0d7c0d58dbd1b9235a42c9824d0c4237aa1ffc35f035637246de8d691ba2164c3108deb0bf61e8c2b987f71bd10f661208500875712c4777435f83560dcc3048dbd075612241af8dd109e2164c2a4824d0ae606c413c868686bf18240d88279204604c41af43ab8c120d421afcb811f9e37a21a8c593061b15742b9423984f207d432181f6835706ac6b482390c12146c1268de91bd605bc7b48c6106a2407c7784239835637bc5f983731ba213346f4823921a610ac251834917020e2c66983d9091242cc258851105961b6c1b042cb8c120eac462891d0aa108e60d584cd1bd2) (ReplayFast.packedGroup 6 0x934709431b82de3da2042c473010a10048a7430785c6184217dc20900c90bde21c86b2841f083c6cb42e98bfa0c32173c3c5019e063c83e83ed00510b7e84e90390bcd0b36215838b1efd0b2e22f8f7e85570ba436282191e4907ee1d980d108063e9c8279097081a0c6a0dec1b70cd5047e122811e81af0f0c06b4077837a01dc12681fb1656001c41b8ec11d8a15ec0ffc859098610ac816837883f7160c0decded049a334c0de821d18c106f61ec8cd2822b078c323841680ef093415580770526160c0de813d022a130c09e885906f20d042298ca6822b001c6198d1b022a08f41658e36837b001c59a893f12822ab456784c3114e08f40f1841b06f620fc57e859303f607fc23883d3050a06f442c8139110501de155800703be160c5878cf5027a08f403b82cb8b2606f2155c24d15de37441558c61040a10dc15fc06519a50aae6f6821d19a50936018813f1b4906f609a81a9037904fe09f8031047e164c121824d106e0bd40018eaa849b00c4738813f047e001c757824306e6030408d883705ea07e41028eab193222d475487cd072640a45e0886908563be4244424180620bd209fc0311b4a09b4018824d047e20dc2c1813f04823ab209fc26d027e09360188aed049a03845654289874e2fd212cc3330f4104fe13681df00620a240b78ef302aa401c08c811d051a0a0450a813f04b2379c0b5858485133784003808084db00c470f424d95da001c592424380622c72120d0891d5508fe0188dde84732edc4698c12843b09042398475082d05061138140842b130c457420f886e31520f8c39d0afa15e46f841e78b0636da0e4c889047e33420e2d0151bc9070e66780071981069682088b8823f08540f940ad805a3812053c0a7040a02b207ec1670d0503e622185e4806300b4018408d81fa03e4183866280ef383c6eb8e4301c23a2a018c1c300ee00c408f808d03ce3a6a08fc1a5088a01da052cc6d0412386204ccfd700c901de0188cfb00ee047c0188099014a18241a882cd00c102960188e490062069408f80770132164c3f880610c02120c2128e69038a029435f905f094e196c2ec868502c902963008483084a10ac78784d1089a0f7c252409980ee047c0d2803103e218247cc81c9090636a478782cd21a60004052854f01321afc1e384a70cb638542ec81af01f60bec40c41f180ee047c0188e491c2a038474e4077823e00c403b8060839300c403041a5805a00c46ce81c3006206940f381c90c1207c41a88ddb1c2a06bc74d8b15027a083c40287b283e30b3474d41e78062160c6ed41c9800e376a0d2c031005a069472441c5805a0b320e1c031182506f608c84ef03cd069601680311b3a00b401881a50b062c5409e854d0e0a081c0f88c90835700b474e41a5805a047e0188dda81e3160c6d040eb86da03aa058c1d90c5d02b61048d6c814f311c1038c64811b0b3424186011e1e109426884db0892107c1b680a680cf160c762403d919a012201ac0d105e6061c3174031806200d45f2403186e600c401e80ad00ce0232056c373006200f4058811e807b047c03b803d023e00c43008f990386072201ec03d0062047c056823d006a06f2056c60101e2408c056411f807a199c01ac03500ee047a092c1291ea604aa08fc031006a0236445857f0c0a3e640d2803c806b00d40188373011a02c62418da91e1e000425882cd014a1b6c1e340a584360714051c0b11e4902360188035007a02342c180a30afe39f2051c0a50b06049430480a3057e329c08f83fb1655028e3048f150b063e6405181af1ff6055c0b38279024e07dc09b88f8824b101c304821b038a07cc17e8251065a09b43f98123024a0af42148286824b086c1a881871bed023601a8031007a160c3048f9920463af201ac08d19d20494300808d006200f40d5857d049a3c5401a8cf7114e33620d5c125011a00d4018821d19dd00d630080311f3200d41c98d0c828304c40394125811a050206ac5831d790236046812501aa093471e40d58062035410e808d1c7a049601880d5011a00f407881ab0afa093411e86f103f2049470441ab8062035410e803101aa18047cc803d011a03c4241883f0de209e412181f91e1e1094258837b07a21f0c82f83710d7e0d64205817b016a1a6c06981310ada1ce42ef8671024504c60948eff025503c63008f991e2a164c2bf8f0f096220fc13c912306f239e41cc8bac81ab00c401e8175047a035409885790de207e4078413181aa04c42b7857f034904c637881f9047a03c6092819c81ab20fc13c85930706160c75e85930b0620fc13c912302c6059c23e81011655023625b808c815b18047cc8483067e0dcc78a8593059a3c3c212813108560d241ca82532246061c854408d835600f4018808d015a3e6481185831c5e038476440ad807a08f437881f90b0615bc01e8031024a38a2046c593107e09e4891808d0ade408c056408d8de207e441f8279047a05940d48135026e04a2018c031007a001c0c180779116181424183ea806301dc046848306e60354078803105123022018c031181103c625b808c81ab01dc046848301e2035414485111b2200d40d8c3931b55035603b808d06e603c40188d9106e601dc04680310c12120c86982cd1e1e142c215803509460e2c1c980d505ce2dca078c0770c12023424190d306e6))) (q (q (ReplayFast.packedGroup 6 0x3cc6bd41d19b0a175c6c540f19af606bc07884b102ae09e408fc2d1030503c67fd816706f20e2c84e83708187024403e81df03060f6c31883d1084a0dea047cd751afa3f74624407d887a0244078811f006200b403e8d1f091203c40488511011e0744896888d0185023e048857b011d01f6078809100fa047e0e1811f10b2079c45380c283cf312c6c2411f83a2160c8448db680fb03c4048851100fa047c0e884c304960de208fc57b03fe360c5bc8ae70c5636ca03ec0910a2203c40e181d1098601f408f841b10b2457410784731981047e2c18c5480fb03c404885110386074426185fd0bb6216483b837907a210ac236838b06c2105403e80c39aea10dc624407d8bfa047c7fd8ee302ce09e4014802b03ee283c893829f0186177c25c865300f907466cc8db31fba315a0e1c57b011e130c6d8408f811e0de2078c02d012200c407884891a3e12841c5870703860a6c15387e0838707442c182dd1b6d03c604881c301e20a6c3f082a70986079a153c8af16aa453c5bb429ba112111c12583790986360c6d9862b16f1092e1b883831ae903c604880f103a20b9c0b3909d0f420e2c193832f06f20ae47f041d18c820b746d841c3805a0244383838b083e0de2078c5090e06087c13c827701ce3b8c6c18d75042a2daa073c0d1085209a479240cf819e0f14068802704964272048c2a701ce00b40488d8d0062070c26985970dd20ad453b817101e1070e073802d0122367c1538d8d086a07442c18da10832105c0e184b108da1cf424441d181ce00b40488d9f054e363421a8f0d078e070e6bb8435213e0d8c20b8cc308da1d7c41e4091854e039c01881d10122107420b802d214a122453b82b50b2e19d40b887e105f60ec2048c0e7054e0744048802d0536122426290a50a0e10ac1c083d1115e0c7440081c28537165c15a8a77059a05c62ff86d70cc2167412e409181ce00b415381d101d21224262809105e60a6c19290a50a0e106c21583d108da0d8418e817106c602fc1d8909f115a070a145c5891dcd074615380e7005a19d401881d105b60a2c20e90a50912106420b84b108da1cf43f082e305f740a420c84bb082e427c1a4848d0b06280c04e42e38b0636d216dc2a705b50a2e01681d1054e00c417182fb0912131420d828b0763332c2398db485f703441e1862f02ce0b9e7fd8cbf1b0208746b942e381ce00b40e882a7006219841718489051636542eb875c85171314852842b07ea10d41458d8485c7198406883c30c5e0b8c2db85c307610b8e1f6825c83a3039c2c782a7005a00c430382fb03a21074852848905660e3c8b1823305c644ec36b82cd8b060b320e8c2fb054e039c01681d109120b9c2508d95072a2dd20e8c18301ce3dbc15981d085f736b40738f0d054e00c417d841d005a42941e3c48920621c0217dc0e7054e00b40d3848905cf0b9c2c186ab1b2d0b9e2278f0d0dae1ab4211805b0b02100c2d641a79ede0acc0d3900e854f10f415380e705ce31446d68d89198e2b8421c82fa85cf060c303851b0b1e00b436b81170912131422542a781ce0a9c01681830cc20b3c1bd841b07a211b41e742a7854e039c0c18b711af603247fd81731b550a9e07383c70122134c1738183198e0a9c6c443c7878e060c073802d09120cfc33084210e2e331c4208d8888431b5c2ff842321e218c4201c3d10a0d0f1e073818301a2163c06486d7078e045e159811685b72dc46c887bb1b59039e21e80e705b636c21aac421138d0b7626183730bb6106c1e883d507a621641bc842b091613fc18e80bf01a212244568727136e11e216dcd910d9e36b2166cb771b2e1eec6da40e7887a114c21e837301ce36c420f8b710f960b346d540e7806210f4201837305b6164c16e81831b62107c6d68dab198e1aa41aa8489009a230c0738d8911b2180c046d0cf01190d561aa830d2012088a201c40308a70dcc20f844b98a21a846d644038806060c6d88d7b16e2331c0d780e11b12180c28d90b11b55100e1b98db11af606bc38a848901a22164215831d07ce100c34c85c486e30e0c1b84449878211741ab444795ba2a640198ae285b7163416d444582ae09e42c89048887b00b46ce44258b1e000c36b83730962131413e82d109120acc6c290c71b150d5614e87f4859f12c426282cf05a1020e041871306a90f9636f83e485b715dc1e28fcf031e0d5c01585cd0a2e0b6c363430d8c060c3214dc597053510862118552883f36c42618d9c882b0edc8c24085856602147b7440b964e144459444078a7203fa202c03909111006440811b007209e40fc8d28810b08d4042428b851602ac48181e481cb039469c43fd9c36422470c43fb8cc22caa1f6c2a1033d0fae6fe84351c010f7e6ff816f1cb50dd60ec87b681cb38340e38ce0806f12c40208fcd006e0dd4072801b017e02e21ecc90d0bcd088e32c86551df1052622f81491df2088c32c43d789d61584286904e859b2164166837881df131c077912c878f0f0c3d0819f0c5a10521e1c3330ad63c92077c079083503b607780ed11050ec62018efc867b09e419e43ab8bfe43ba1cec04100190e1e1d887f887070e541c98b7286e32db40198d9286d713a438480b70a8217aa1a7c42b00e601c405f808700360d04005434d872a1eba19ec1f90795034e06980ba85970f14165433b9bfa) (ReplayFast.packedGroup 6 0x1bc2125c0611cd23e74330857d036508e60a18126840f160c0168e6c83673a5c74c886f176d020e3468249056e0bfc068804b074a06e2005c0310016001c041807c833b15fc085c66102e9020e005857f0106042c2cb88510b060bd403087ab08fa149401c8d5f14ee04840b3810101a904fe22c905c8217002c2bf810b01d6095c063858f07ce043636c91128217002c041857f0216149423e80610f56163c0d78fcd1ff618ac1e8816701aa049c87c86710296004c2ef410b81060672063c57f078a066402490f91e66004c0a540839e06002a03cc097078a0664484817c803b06dc2f140198cb21f5c77c400b806201e4089800b0032048475480790afe0074089800b0219007603c801906e6048400e806080f300b400c8079010615ec060c8d700c1020e03c8e8d00fa01e474c8083012b3924103854d1629020e03c808300fa00640308c130b260d54301830d176e149c6a78cfb1d2e131c89687dd018e22b2041ce9d00f3006403e80790af609dc46b824a80f301f403c810b00f200640418577138e0bd2041c01900fa03040418ea9109e2f02041c35505e901e603c80190b2601f40418b290c422c12041c07d00f2020c261813d0a9a176c20d81f907a211b442c836108560d8c27a40839cc220dc761407980fa006404187ab00fa006403384c3012a122485280390a9a106c2b781f900f207d204ac593055e42440b140838b260d54301830d0a4e12240418b2d164e1f2c5504083898a1534852841b03f23d2403cc27900f100be1aa8e46803300bc0418019012a04fc03e80830366161c00181750c1a01dc2c183fc836704fc04a807d03662bea09fc13f0032020a09fc09500fa08e409f424b80ee05d211cc07d010608e416585770b0e22441254239812a01f404182cd04720a7c2bb81fe853f0a7c730883716590b3604182cd012e10ac0678d4f225a3a72166c577019e101214fcbdb11a630c204ac083012a15dc237819c812b020c04a857706e611bc03040958106025403e857708de092e106847c812b020c067857708de1224292888d00cd020e0178082808f011c1bc4083805a020c04a820f04960bec7128e2b0f962e4a125c083012a01f410782fb15f606cc2bd8149080906ce2a68e27040e37fa04ac08300fa025409fce8d021704fc7294095810601f4085857b012a05bc086cebf03fe3a5a085c09502de0f7c13088371d7502568038b2d075e2c12041c0831c4a020c13b858305f62ffc04a8e288107042c0418ea8821701f40418ebf1d2e2c9c612813d014706bc40281fe810701f40b780830b06401c595408380fa020c0b790071629020e03e816f00fa09dc04a81b2805f00b4041802f0216387c2bf80a282170b342bf810b01c207fc724410b99d2229c5f24083805e15fc213808305ea028e0ff8e1480bb086c02e40838afe086c09581671ebe0494133806f9fd207ba017c06f1c5639846158d13047a3fec01781e280df109c03340438986118a005c00b00fa0144016804280bb1ccc0fa40439836010c6158525182601743e58b3a8087306c2cd80431856304c6018bff184e130c146860e8017002c03e824b0afe160c7148f1500a2182c2bf814504363d7c43682c10249014676d88850146074c32240438afe086c0958f5f024a074c1338273064a0cb40d181ef08520af200ec5930afe21ec085810d07ca0ea4041806f0d5e1c8c2568071044206dc18185dc801701f422084270c8215fc2cd829f063e21ec02e86c5005a3a6407d857f00b2392458a8bb70082010c0b3817f003a168c028838b07e60e8c062835706c63e041b6825b00161fa428f82d2863f092c17dc02d1c290b8e0168dfa853f01f4220829f05c60b9c755805d0afe109c32080590d52394c5e08b1d07323f44020816700850bce3e58bcc85cf15fc0ff405d8afe109c84a80eb10a221b412b90350ae21564242805d093a197a171c57f10f62cb44258bd107323f440b38634853f01f41258e2b1c3e01f42cd84410afe1f2c14f8b92808704ac09381f9026e1bc430c804300110b760db85930c6a059416dc17f0552016a168c57f1095092e12582d100c300b403042d18496109c0d588a7054d0aae0168e8c854f00b4724424b835e092c15381750f16019a153c24b05560a9c166ce530593038468142a78556229c15342ab85562cb43158bd0855711042bf859b053d0a9e2bf81ff1cc10a7e07582570ab20f9c24286df06b215c4889429b8afe3ed2125c1af0afe086c095816702a505c62c78170841f00c419d41a5867e06920e4c1df0391037601880dc83cf00c418f41d185920ffa06bc56101ad01de0898076827f044c09f40a3844e3d8204ac07d0846180c0e88e2b1c3e389c3548cdf15f6130c1b9813d0a9a051c155840103f223a404a80a303e90746319807d80fa2fba0e1c5fd036315ec78a411f8b8a03c62ab839680fb00c46d2807d1ad1030e215831c812315dc224408f886e44b203ec02d1b3a01f404880c3074e35240168183059e023a061c07d0122030c016860d0b0636843c488d6818702440e1802d018642240c140c3883e023e1bc81b11b2101f60168d9d012201f41d385f91a92163c2b980c3011e06bc0ab827901e212c408f40f1835e055c13c837b07a2060c2c785f90dae18c433b40c38186024403e83a71a9200b4078848903a2)) (q (ReplayFast.packedGroup 6 0x12a4230850b0a260b2c0cb909c813f020470f80830af2385412582df1c55020607082850102030c17a8083043605f406182b7013e160c76588ed1d8d027e06186cf0106019a040c2031ca60a1416682b104060c7c070829f010602040cc817d009243e404f80d1059642743db80db0d320764275805b0a6e123c7d7409f859a080c7da8d5281030a7c0418fb5013e0b2c2588ed301010ac610182cd063e0ac47234203863e0b34070828504061b3c19d817d03f21f4c72e433b83fa23b47314203863e0b3419d82031c990cee1428435063e038414f8083225a353c81882ca863f0c7c0418eae863f0b3414280e101060c7c19d8ec3033243e4024829f0d56358406887b703b2015402d84b107b10cee16680e1050a0c7c0418ec30b060a7c04186ab023f015425882cb023e2b6a18fc0831d4a020c7288435183206bc7fd83490f8a059c1c5909d1a9d0b3670f82cd050a38543678e2685bf130c02a8ed31c590b4e25882ca859b020c71542cb81a2244c2f3429f844a3d3a142c29f0b06092c070800b050a086c061812b02ce055413c829103de039c6a54285853e092c00584991c790386041800b01c20a1416582cd04ee0b4c5e08bd1098601545e642d38af20b4c75490b1035e306a169c91501063b0c2da8ebe859b2edc2bc808302261df407d86888597002c07082c91ce2002c5d680830226002c73f87cb0d710b260058e68850b382470f8e1504ee1b4c3e340e181c2030c23e82c9050a038410d812b02ce0e5410d87ae8593038415bc0c300c10a1607080c3056d0386041804301c20a147328e571c9a08545d1428581c2010c7298083086a39243dd8859174d06b66fd83eb09462e2a070c043010603840d6828503fa3ada142c08305920a145ed88a7167d0a160418395122a30c41428d188593020c7528203914e305a0d6c04301c2020c0d68203050307f45e44203808603840d682cb010603d20fec28d1e8a04cc0ab40f585920e546858c23150a2a041a486f1107e3fec1bb843f087607f4101828102d203d2165c0831d2a0ac6146883f19f106b60418435035a1eec42c8b6316860a1611e8874835b020c0d68bbf114e2cda0d6c43506920e6c1cf8fb50b06192c20c909f0dce148424681ad047a3d1447884ca835b270423c40e18106038451c81ad1722384c57c8bfd00820e541a4834f10ee33720d6c083035a1eec3678b98835b10d470e8b8f146a2bdc1a4839b073e192c20c909f08da14841b1848d0aaa0d8466d8bfb07a21bc441f8fcd03fa080c14281ad1fa5038671a8e231c3208545ca40438086002c71e40438106002c0218e891c1a229c60640438496020c00580431cee0384676404380160a7c1468043114e301214fc00b010639fa125c00b1c11074e4828f248347074c0d1832d0295020e018808320c60ac413c824b1c3e3b8c60d40838496020c729424b84960a7c1589062853f00b412585970106002c14f856f0afa38f40ba8e491cba015435586d7096211dc69f429f8106042a125c08304960a7c01680010c0e26d410d81f3071e418c13c82ab059614646ad8d4f0a2a18c2165c157035e309c3558c128557389c69b86ab05f50a7e08585790afa097672d8e5d005a10d48148e488497020c005824b1c7a086c831838f04f2351c2628cef1dc23022125c00b005a39a2061c21b0921020e06182f50106165c0618f9d2182340c41f827904ba058a041c0c304960bd40058e7103be3e7414f86610ada15f475486d701060e4c7db85e2853f387c7ce8ea9183600cc5e0424b81860aaa072c02d1ccd030e12580c30242039414f858310b63af41c981cb0f550a7e07285970226429c14f912301d209e416581c7098a01543c642cb907e32e214fcf9d022609dc1bc8349053e104c215861684ef0e4c1ca8252839701641a48345085610d41b283791a1e2a3454483890c2d039615b85970226002c072912304f220fc67740e5961617fc78d8c090d722eb43f283991a8e21247e840c3849619d413b81cb01ca030c0be83a703f21bc41658583159d0b2e0be81f90de2166c2c18d17086a427c325834908320d9c29089cb0139030e07280c30596160c2da82cc8187030c07286750b06047c16689951d8d0b3681490c70bae10ac1e8831d01a226546b142cb8b062cc2072c0c300163e741668b2701ca0b2a166cf9d0c8219d408f82cb0eba1982165c1132052431c2eb842b07a20c7406887850cc1047e21a909f0d56192c814834908320d9c290838b0962027416f89e681cb3e741b980550d5612c408f8ad681870394061817d03f2160c3788ce281cb3e74061c3730016039406880f10b8a12c41bd841907a2030a072c99501ca1aac69b411f81a2047a0e5c1cb049609dc16582cd0af2166c33a85831f6a0e9c1698b33185e2f646b181af1dc622bc18ac279006d0b4e21a909f0c96128c1a484190a4212344b5809c859b160c4ca82cd17aa16d45ec42cd894610d45998c2f0c563b1a165c583172e265445d84a283973e741258277022619842be829f107e09e4124868d03950a7e2fa86d30f1909de1258277053e0ade0058664853f077c0058f9d19de38242c789950dae020c11e85dd062a40ac50787230f6e351a13bc00b0cca002c08986610e2e2eb438c86b90c562c2a125c02d0016092c0058e6919f6071c6a7883f067a) (q (ReplayFast.packedGroup 6 0x38600e800901c205146408c770d9e31fa0a2c01d0012022c0a28e651c8a098c25141458012085401a8e4081c300740048e571caa38ec131902881172e7c5d38ba30d9e2e6a041c009003a01c6045834b049e020a004c07113720022045c57f011501c6016807081173cc47af8125065a4142038c00909a600040048031022605142b6858300e238a438b8e1f0dae045c155407180123fd403880610492304c13c8ee280e305142bf856d006200740bf807101c60bd2038c1450ada0024018801d011601c465286d70d56045c6224071803a00c4004808b1fea01c440180e080e30024038838e82ff00247fa80310cca39c436b824919de045c13c8c090fb6351a0b4cb2f1fba2c32038c21100e10516786800880e309240f483aa80130004004802d024201c2083c4392259038e06a8fdd00fd01c60048031003a037c038808b0e4a06cc42c814481c331147ee8d5a81173aa464c8e8d0f323aaa038c01d0062002406f808b01c6164c0838d231cfe01c407041078afe3b9c28c803900c1038e73882f50afe271a045c01d01be022c0af80e30b26167c83840e38aae14e4071813a81c3320c3508e6a81bf061c10b80df0ada157432681610246073c08340df842e061c42890f7212a15c407080df03b2016c1518f05060a07da0aec2af0652458c3bc413b855e02ea004c02d001103ee7a381ee81330d4c7ac83568013026470a800100110266000801d0132002409d837d01f632547528c17035e055c89682791a9e457425880bb0326124a07dc0990276002407d41539ff61e5c0b3838b005604ac05f88e081f701846098603035e3e6407d84448277054c004c099003a002409d815d1966160c65886031f3223b4655415d8276007421a85830d9e32d43018f99205232ba09dc43710b2019c3018fdd1f323afa004c09900120074643813b1cf505562638d4e82a70024734414589462f4209dc0351cfd0266018801d193200240188e8d013200c4755803105ea180c7cc812f8f323aa204cc0311ce100260048e15013200242bf80fd83fe38aa04cc26d00130004004407f8b06329a004c009013200746488061162a3a6467d84390afe01fa04cc00905ce0074654800905ce019c5968ec31a26180c21c809901f901fe6a68490801300c4121801d1a0632642c1833f01121a0c0b38153025e04cc00780091ff201fc24683f90a5a08a41b440fd81fa0552096c99309d5047e87d90fd06ad041e108805a81c31574157821721ee0ca4782815d060a016a063c0c708fd0286221861c810740d4793405f98d63834104813a80871984751403589861a8200bc3a11fb500368ae8437082e1484083828d1e8a003425981e502aa1a0411d823706ca0d9c10081690e81003614681e5051a3d140ab8155025a003c006805f002e0d0a00ec0310086051400e856d0086020c005811303ea00d435c8e711cfe2eb401687cb1cd100d60418043003a15b40fa8579006a306c7548eaf163a2f04016804107423a343a58869069e047c6a94035803a15e42be825d003a020c021856d03ea15e42be802d036609dc0e58349086a2ca200ec01d001639c4021884b003a010c43d81210c6a059c7548b1d183621945e0401d8016007471e80431096020c0058035005a010c43d80a102420732050c6f103f205fa01ac0430106002c0908035005a0b2473f80719cf21f2c5d6401d8086212c0218121014201c4021802d10f606140e9822703f2020c07085930c6a0c0c00e83d10a0e176c6a040e19c96394436a8e4c8143010c4258071008621ec0c281d3044e07e4041802d0142164c78a80e1036e182c37085e307a2141c37885db197502866a786f103ca0a3c6804071808600d40908583010600b403882271db602840b38285069a2f3a142ce9f177a0e843d74071806a048443d828505ba18d41108167025209cc1a68071179610ac8144285824206ca0fac1872246020401a84ec839b33c46758cf70f962d620a2c21b024605140e6856f03ea07cc14b8df704d2074a0e6c21b0246051443d817f830a074a0aec17f024e07340ae412390da061c2b6856f024605847aa81f281df0a3c7f180ee83a7074c6fb418584420b04094415f830a0a74876411f8ada088411281b702ca0b6c0b040e1836e164c15d805b02fe057a021c02d0085028611388851db615f40504081865e0cb4112811e8087010c00080e11ca6002c041804301c239c41428edb010206642be829f1d523a341c98fb506f20b4c6a942859c3e03860218edb01020664041800b01c239247308e3d11da396a070c58301c2020c76d816703fa3fec61540e19db6066411388850afa020c71480a18bee04941af82750141020602188851db615f404082f50bee420c0d140818102010c76d8167044e15f4005828501c2130c15888af03fa2e82158c665175a17dc8b690831cf1038604180e117a10a160408083001638245c9824b842a38aa070cffb069a020c0058c10810338540218edb02ce020c72486d11d39010e04180e1010215bc021821b03e607d417e809f057a0cbc196811f832e1c4204fc21b01a210a43f98f248087027c04180431ca6030e0fe8eae8087027c04180810af20384005824b0086160c06186cf03fa3972061cec30d56047c6b082250185092e04f80830407392406dce9d114e304a061cef90852) (ReplayFast.packedGroup 6 0x760048488802f130c0aa400d8b1e1b5c08b400980120dcc0308009001a15f446d4009801200dc006857d003a22a403f4009806e00746488043001a15f44258009006e00342be801d02fe0074638800d003a01fc654805f002d010e01b801d194600c4006857d003a010c0bf8c990f9632a2021c01d16990026004801d18fa00de0218037001a15f40604043801200dc006857d05f605141014037806e048402980430b0600340fe90891c51014e00683a70afa22a40334043801a15f400488a902e900de021800d0afa212c01b858300a62bec714808319bd014e2c1800d00e207f40298861010700342be823d1ff21bc423681f91522049400b827504ce1f7a038c00d0afa2cac1fd8017165a017e0fc87d280a726546894043806e00c40298043001a15f42c1847d01aa0bd479587cb1d89010e01b800d0086014e006805303f215f409581a30251014e3788d0d16be03d466f4037801a00c42be80091ca6042c72d8fdd006e38f2021c57d11ad005e2fb857d025604943368636801b00b40188017001a0074021810f05a232646438c9119461c948144043802e003400e80530086017c0908c9280bf04840188173169d010e029801d002e002400680431945014e00e801700a6017c0388b4919060df43a54071802e00746528c870f762d3202fc053002e00742bf817f192232a43e58b4c80a7007400b80311931010e0c4857900a6038c7934017805a005c0388e98802f00c4006801700be043c02180831fba3aea041c1130ec2212a021c00d00be043c00b814f0012020c221808b04123f74021408ba052396a041c00d00be043c00b8031025d017e0068121002e017c21b84a3067e00c40418bca80bf005c018800d0226017c5e28b210ec20e542c98c1f0b82044202fc00900be082437887d916b9017e3ec8b9e802f0034004801d002e017c73d800d002e0074004805f033638f202fc1870afe3cc40f590f70fea08b200bc031002e3aac73d800d0afe017c853863880bf00340908ec305e63aea00bc00d02420284104808b0872017c0cd8583001a15fc85383fb08fa3af43f281e503c610640998d5f04f2005a02fc0a1011600d402f40a18062061400480c31c79022e01880091ca608240048e530de2340a021d0a503c6079420c823b03a21872006c02d00863854021801d18e20034004801d0356022c02180311c1202940508fdd1c4902967168fdd1c4502863cc8e208117010c70a80430b0615fc04586611c51022e02180310afe03f470f4043803a160c0458c9102260284021807180e208243788cfa8143036c038408b8116003401880a501420074643817f02d215e41c98ca28143054c0048583003a064c0ce80a1035715e40be804901c7011c81a40a181c63f7475d85bf041202820cece7b033708243788cee832739c47568eab088640a47ce8ea882a7002471e801d001231f40858e530af23f7472d40a5806200740c280a5030a07f473f8c2b1d863abc7ee844302a615e475f41858012007463e8e611ca6038601a8e5c811715fc04580e1028b198403040e1801200740a280e118f105160048e491d3206ec74e408b80620514045417f8cc201fa0a2c57f001200740238133206e3fea099c6610a49030e004819c8117002400e808b18fa02965f088a71951022e045857f018602940ff8ec3041210e40328d12814b2ca401a8b2c811700242bf8036808f0ccc1a58124801b002400e80471bfe003405286f119b50036023800d0b06022c7ce8e2881170074023803118e2387c71580351c4d011e00680470b06022c7ce8e9a811715e4045807081c3325c4538bdc811712640d5407180123922023c00d0af2011c7ce80710b06007431c8ca704121bc468840718012042a023c031003a011c03880e103fa022c0998cb30f763232099c1fd0b2a00c47448b1104121a8460881e51a4606bc18a408b803a2d4c5ed82090de22d8a038c047006200740388ca903fe3262038c1fd1d86017e10486f11a25011e0048031003a011c045805f18fe31dc3dd8c7a80bf0024018808b028a395c3ec8e3a808f002401880379cc207fc7294017826600da006c00d1c2a0034004801d006237fc03883ef1726128c02f400d8b060034004801d022600c400b8071176e05fc0238c9082ff1df43308e9e808f044c2c18043008e082407ad0b10266078a021c7890085011e004801d1c7a0a543a5401780620034004801d00e2005c07a804702e732240cd84a2808f05cc7fd817307320ddc2d28047216105a66438c990da6329207ac01d16962d1c5a7871d2051005e2c1801d01ea05fc00b819b094639e200bc017216204cc0f1820902d22c820bfc009003a38f414a84a281eb020c129866117a9020e5e08fdd1759005e1cc8173216209ec31284d706f100360418009003a00c400683ef002e03d40528e1d1c32384c70b86d51c0903d607a8419098631d47188fdd1c2103d670384a31721005e0d68df8801b007400b80f502fe06140c988a7001a2f720c9cea51cde21bc750400d803a05fc0c2828d107e33ac0068b17041207920c2cb49177e06ec5dd417f9d223a540dd8c8e81eb005c00e80e103fa03d40bf84a3086e10d4659417f9d0a05cc7fd8c1081eb2d4c5eb8fdd1765038614081fd1d6e03d473b4017801200740708b9d1c8e31e471c80171c95))))) (q (q (q (ReplayFast.packedGroup 6 0x3c200cc57f053e01cc00c855909c2179c15680c3085208840a1805b06ea08e200cc0d100f2096c00c4079877a009c20680c480e707ec011804f0afe0a7c16580790062053c09682b90ab614d429b832705fe05e2011c07300f6034405b84b10016008c6ed8efb01a201ec05b802300e6024c22e80310d360ad4275855b209d01ee039802300620344074814f00f6156c04d8eed119a0c4204dc023006201cc074814f00f6150414e817b0126117c027809b04b208ac0738428813700c401180e9029e056c066409380e6013c32c8ef904de024c04d80e702923e4c0c582228127196477c826f0d360a7415484ae80e7008c01880d10126063c07480728127008c06887b7213a027c04983c904be41f2049c55f0a264032011c0d10046179c05b8f130602150407f40238b32137c01180b30b3e0592011c69b0552166419084d5004600c407d8dc10302016c38581fb03b61a64049865908b6079a07dc69b02b21edc12f909c819b05642f1409f8f6e102484e4069857202d2027c03101a2013c157813b028a1a6c29c859f0199013e02781df01a201a404f80fb0426086410f81711bb6054c02987a71c0a384c70c805b086a19e40ab417182aa01a207dc06901f605562c583b90e1503ee02781551bb5027e005827f1bb501a604f806906460cb410c829901f5027e027809f03be00b46ed80531aee385c7028e13000e055470e81f9043e1b5470c41339df245dc21440e781a218bc78e83270f2901a6027809f01a2002c6ed83b302e5013e04f80e706e604cc0a2804f071e053c14c8069033e1e82034c373026601a4067815282bb009479780268267039c027842901a218244e483190f4e09a402d40e7809e0ccc0688f2480d3039c027c37301a2084c10c813300d21e9c027805a80d3181c0f6814e809f0c9c099837301a2013c2ac80ff0ab2157c7b68a2a809f013c034814d81a24032099c04f00d203443048566809f086410980d10cb20534304844d0f4e016c0ab804f03820cac26d80b6809f086410980d1029a18243d3805b02ae19642288455085604cc0fc8373013e0f24027802502ce04746b290291ad5053632c837302ba051410c8213013e034422e851302a642740ab87a7029a067a0aec6590856087c0ae8461019e05c20b9c02b02ae067a0b8c09f00fa04cc1b98145034e053c13c81711b7645d46f0417182d245d442c8dc282d300146df415d82661964068856508b2413c1c581691ba104ce1b980d1001600c40a2813302a60c643d381550426016c0ab838b02ba05a680d865882bb0dcc01880d102aa01a4051900d0abe156427585ea82af034401381d521390556005815301cf039c0f941538c0e17f40a781ed054a3be421484a908c2155c2b0850b01fe3d8a0a7c0d10bce1a6c29c84eb0abe142c806414581a211a4157813b0d3614e4275850b0a1a196477c909d04de08640c0815d00b615c42479070826700c400581df00a6381c04f8d75000e38442618af5027a046c0da841881030204165412f8b26441c0b1829d036d021611183b71df100de4c984f6800b00146f9800d8062378466a914f0a5e13146fa80851a5d00160188de11446288401b8deb001a04cc6fa84c3025e21642ed9077122a10cc21783e90a520012099c0311bc2335401b8deb0c06053c099843918c6108c2f88b83034e0eac31884031a5d04ce0188de1083242942588d2f071e17c40fc8af1170601948078c62801b00dc6f580311bc210d43678df5026600346974133806242946f04037806237840a781331ba605146fa84c310b210ac21b8c63043e14243818247115e00dc5c14145806237840a78f0d0dae0f6c318856307a20e3c2838d2e826700c46f0857b03fe3c346fa4131817e0c72097c6a118c6053c0088419083610ac21a8dd3025e35ac0b687591fb21854301867f0c9237ca097c57f043604c47e240c381863c72091c02d1bb5045e0188be32051037e06f821b024504462fe8fd8821710dc1a3409f81a2086c04f8129085204ac1398143054a1bb40f740b58176101c05a40fd9bb20e4c6f040f780122bb205cc0f7017103d60688ef9085212a4230855709aa17aa071c57b0bfa420a04cc0d70131036e0fe805281ab082408a4047824a011c116814b21e5030e13782730251020e041816302ca06340db40c186fa44b2052c17102c5028e003804281432c440058ac481173f548138f3081070a5c15181bc80ff2e0c8448b8480e703c41eb85c480e300c41268dd880ab09c432f405380a605d40218053041a2e8402a804300a600b42a681f9200e05bc03880070012300c7308e5b1dc62234844827909120f2c1e640718062394a02acb0500a7010c03f807300e200b42c1800700a63a6c03384c3200e05bc06a851100aa3b02029c07300e204f4016860300a6304c0d788051ffe11bc74b40538c06001c041860318563ffc3678053184901fe021807100620bd460d8603010501ce0388073027a00b42c1800700fe19942928e9b0146019a03fc0710c0601fc041c1af027a15340ab81f904f240ec09a407f9812146c29d8c2480e700c417a8e710c06401c28d816f1d5101c63d5824300e2001c301802d162a2cb43678fff081501c63d58603029e0024585851b04c23f6202fcac900162aba029c511184d010e004807c806f3be403980d90579) (ReplayFast.packedGroup 6 0x229c029406b8012376a034c3930139018e08180ec80b70dcc16740578bfa37aa027c4390bc9012e0b390f9025d01261f08dda8043071c669401f9ba201f4010818717e6059c0c4802d1bb6069400f80491fa22d147ee8b8280932a6c2ca8ab2803f376c0d28059009224540258af11536169c00f87bb0195012e7e88b8080930694250402180fa00840168ddb00923b6c6f58435024206941a440499bb6012c0248a77009e0e5448a8c671fba04846fa404f968a231c5c4404b898a22bc4018b448093376c0188b65188222bc3ec849f1149008603e8031021e037c0168ddb00421d9457880151fba2aca010c07d01be00b46ed810f0042372c1c984a10091008603e810f0062334c0e3802d1bb601241c583931a5e00540108c62809324546968a771bdd00fe2c980a48077391c1028c8e805704f47b540299aca00ac6b2860700762df42f880288077359401d802b9b8a00ac03b403b9aca077c2988db9202e009c6eb402b9f3a35946e283a7015e19a46f5402989a636e2010c029005600fc05f8337004200ec09b88c117e9004e26184c515e6004c5684047806209346e34027808e044c01883731bbe37246f4860308de146c3ae85f11ba22e0435580270911011e6e486031ffd009e02780310a2201145fa8026808b00c40224027804e00c46ef802d1bb621646f740458aee0f1404c403d80ee10445f184370a22316a01bc02701463724009c0130b12166c01b803d0bfe3e7484385731bd6094c0168ddb00e21eec6e8403d805a00dc00983a71bb637ac6e8803105ea1eec23e40378f3e376c01b80770062004c00a802705120e9c0228071007a334a022c015035500f645f8d6e806f004c00a802700620a242c48f9d210e051c1178467014e237c24d802599a601945774013804a009c6e48013004a0e1c6ed80c900ed004e009807c804b0324003818300272f7c01e8091024215dc2c4813f004a01d4022801321c60c5c3e84013808a00f404880250aee04fc03a8047054200dc02d80130fa100de023803d012200942bb813f00ea00dc87c8049018a16f43e8404986b60d7479086930a89011e01e80250aee04fc01b80bc808b00f404880250aee04fc03a8037002a0c9419382ad0dba02e4092814b0d3e01ac7d68126807b009c2bb899501ba011c87c803d06ae41741e085bd0fa201d201ec027018e15dc4ca8047065a047c1929083070a17ac34b80b4804f181c79084690566077c01e9063004e014c0038d7a804f00f41599063002a0e3c0fc8469009200f400a853f1bb6011413b8026808b00f419c82b320c600547ef8deb08d20e3c0fc8589008a01266b28db90eb22df2022c4690a7e376c1c781f90c0e0acc1bc84b10d461a9c8248d6716fe41242f88dba807b162401e8579071e3dbc132857504660c1c89d832304d500f67b785890566181c1c7826513720c1c34e830905160942013c607210500962bb836d07760d4a011cddb072a03f40878b7e80430224031401996fe2df43678b88802b00f400a80210032027c84e87b70046013c022850d00ea14e434d83b5064e015a00ac019002a013c29580250cb2116c013402580921a6c00c80250a55012601080190a56008c02783b5064e1e82022c0210046013c2f382d70595008600c809f0042138400a804f008a096c0a48084808b006484e8015004213a404f850d09c201d4295804f07920e9c013c56b0f41008606880b7007a179c15680190042009c00a802300324274067803d013e013c12d845f0a8615042b581b9208a178201ec019013e1edc214852b00ae0ccc78e402181a202dc00c8021004f1964012c26f01cd00862f382ad0542034405b8019013e42743db8015009e144c010805b0456077422d82e100ea0f242a087088043096400cc023009e006419180210bce0ab41654021802a008c00c8323064e067c01085390a6a14dc34d82ff004a16f42f040258042156c01e40218042157c285814c8043008400a802300320c8c193819f004a0ab42c4869b061e033c01385f92255009e1928323002a00c4027822b0265008600a802300320c8c1938155033d0066011804f01a202d416c82b906d60114010838b002a013c06880b505b2008c15c80a30096376c1bc84b1016e17ac2a0802702ba075c00c402781a2013c0188023016a0b6415c80a3008a0e2c6ed8379096217ac2ac8557016e150c01383c9032a09f42308fba808b009c01ec0d1209d009e0188015009e034405a82d900460ae405185610ab615942f584b1008a1a3c2748ddb06f20e2c0138157081e10340cf85c71f6240342ba8460804b008c018804f09d60b2a00cc58f0bbd00560118031009e03440248015004a009c0cb82cb003214342ad83ad09d500660688015004e006401281990046013c0248197059614341e480d1002a009c011804f009200940cb82cb09be064401886990c45005600a80730092013c01180810a1a102400c803d0791005606880730046013c02480151db6006401880f5044a0b2c1bf86990b9601a4193848f062501ce02480230062013c84e8157032e0b2c02b85610ab60f7427540498032034403980790abe159482785eb09d20f240cc804901621eda03cc073003200c4068900d0bd6142c2308227110a10a41398f2480e7006401880d10aae156427080b70a824034384846111a2)) (q (ReplayFast.packedGroup 6 0x39a201fce8b061a3912007c0190066001c011800f098639fa007c0330032008c02d841906f6106c21583d108da0c741b080bf06c6018401f813d0a9a13e4007403f8012016402f8a9d115a00fa030c0231616014609e805080b7008c604405186f60e7420d83d10f0d00be00c80330012014400a802f005a122402d84c5094242942838393071a10ac1e8831d017e036405480ab04f23f3c13c80190b26058c0b28167036e401c08c811d04aa2aac49d81390586018a02dc051002a0064004802d091200bc019800700b6018472881c71a0101860778e4880b700641aa8060805f01440198019000e160c02d802d0062005400c800909123a4c74a8cf9118600ba02dc01500660064003858300120dcc126848900b60d540188c211d723424440886904f20e4c7e78eb280b700c46008e5919ce2204434827907263f3c72a4051806200cc00c80070b060024028802d0b26016c5e38bc9176a09345cf89c7061a09dc434848880b700c402882f5006200b47468031003200241268e530062164c01680190066001c0048423061a122445784c90102042475a405180660064016805100b602540168bb7005a3a6400c802d182600cc03088d705061d7202dc0510b26006401980070b0601bc02d8099042a30aa04cc4a308560e540198019000e22bc261837707a20c7405f801b00822cb202dc00700b62f342fb8bd111da0bb2037c019000e1eec31086cf174d016e03b8ba480a3164c01680190b06014418682e908fa3a6c3dd8ec080a3164c01680330032001c2c180090912016c0288c1280b700642c184c50d56128445782771dd63c52028ce9d09fa01447518bbb00b63b9a028c50904f23a7447e8cfa8067010c00c4023805a00cc03e800b00a2006419f857f004602cc10d8f31024a059c143806e8047002c6ed80510032008c23e8dbd1b920fdc14d8def00bb2bbc696803717e618ac6f440238afe002c6ed805d0cc2008a019c033001600b46ed8077003236f4028847d00ba37b46e4800b005a376c669914f0be2130c3038dee806701440058b81001600646de802d00ba002c6ed8099006637a204cc00b019215dc0114033801600cc5f9405d8062002c00c805901620bd402e8d670afe109c33080991b8d01760168ddb0226027a028c0310016006402c8051005a376c03e805d01620bd404fc24d004d0176005801500a201740168ddb098a2fcc852850708560f4418e80bf115a334a045c0191b790176016848880a300c400580511bd6031c2bf8015003236f4075802d04ae155c1f3808b016e37bc02688a507ee027c10d805d1ebe15c479b86710bbd027e00c8231013e243c3548dca816f163c08640b38166382205ac0b704da02d46388fdf1c56130c00a88af172502de13680b518e200547048b930f76389a05ac2fb0062387c05a80b68173131425090a50a0e22b4770838d072210b41ea82c6816f007470484a10d560e4c71385111c4902d663880b3801636f2058c03118de002c6dd401d803a3492052c0011bd5027e14682911a4d02760298d26813700dc04cc4991bdd024e0298dc4810b36340038e6e80ff1d0c0b681771c2d016e084875c807f005424440398726069400a8c62803f021454d4019805a376c11f8bf30032374401c8cd300fe37ac00f8def09861aa48a781ff06f6106420d856f07a20f4c1ea8433085e11b4307891706c21b34178836f0dca0d64513401f847e01fc669802d1bb62fcc00f807d09a6024c02d803f04f20ad47708488812701dc6e4407f847e00646e8802d1bb601d62bd81ff007b35246f740399bd200646e88577047e00b46ed801f0072122401b802383fe37ba00cc02d1bb6007c03e823f00ea006421b8fdb10b2128c1c58def0b2e134c8b08aeb16f6372c66980f90f3a37aa00cccd3004600b46ed823f00321aac6f584c500ea2fcc0e38ee1229e09e42848dcd116a372a011c02d1bb608fc00c84a107161314457807517e630d46318b450a8e22b200cc075003e01f40168ddb047e122400c8c63006e37bc36788591bd622d401e401980ea0cfc0168ddb047e00c400a802319a6453c4578b83170e00dc00c807e80eb007c0168ddb047e0e4c7ee84a118c2122400a8379004708fc00f802d1bb612c42618def14ee0ad40698074803f008c0188113003e377a011c2d117e615fc0118031005a376c0498c5f15da2dfc43d81210c6a37840b38100812702642bf80931bde0b440168ddb17e62e041cc8aef005a376c7e8803902ce29dc6964099824237a2049c57f009700b40ff8dda80470164018802d0b26024c04c8dd10046012c1f18bf50691012e049803116fe00b404c8dd11bb61f646f5857d1e2a024c018802d01323744011804b0bf2021a025c093006200b404c8dd1004637bc02580f68133024c018857f10962dfc57680991bde012c018802d1bb60e2c1cc82d51bc1012e5f9803110962dfc0168ddb10d23f440258d2a813300c4049857f1e2a352485386071bd6371c10481c903c5024e02c8113003e15fc4258f15005a376c0ff80391bde352485386071bd61a842588091056a057c08f80ba812310e469380d51a6102265c080151a59021e3cb8dea810b0054559406d825604a409b800f010e01b4172817d1bed020e39580528103164c041407b8062039203cc0f300a501d601b81a080e7) (ReplayFast.packedGroup 6 0x160168005005e009c0378005005e376c0118def003a1b3c0124005801e0044012801f000a37ac00c80290d423162014c0051bd60cfc0128029087200e2008c0051bd6009400880191b7e003c014843918c50016008801901c636fc6ed8011000900a66ed8011000a00946ed81130052011485284888053009400f8deb00521a845a24039885600a4008801d001e318c04b8b44805f00c46ed80231bde00940088059118e374c017851117e900be42c8dda8053022c014802d1bb6004400c8168805300b46ed816d004a14446f58f690f76003c62e857708de121a00fcddb02261314261801f0911009601880251b9e00c40088de10aee11bc17a4025806200446f080251bd617f44179082804b00c40078c5f19a203e45764023847e008c0898373004a018c013c011001e318a012c43706e60044089915d098a122401b838f03f22bc40328cd48047004408980291ba500760078c5c8023008c012816f0022009c007801d18b9009e00880250046004c0494011805a00bc6ed8039004a0044013402f806200bc0088dc68073048c0178025022601dc6e6816b1bde130c8a78cd2805f00940b7800f003a3f643018486804b00640118db9003200b46ed8ccd15d200c400c8dbb001e316402780751bd5008e0188019004636ec0168ddb001e3f7462c4023801e3184011816f063604446f5402380263722010c00f18b5007e01b8dee803b04747ec820b00ad006e2c18018802b393c2698ea68007004c004807d00260a4c0098007001e32a4018801300060054004824d001e077c00d8077067e036c00e85930b62007c17c85b90f51007e84488ed194500760078c708037004c00a8007001e0024126885919510056021802d0526003c64840038062004c00481df001e000c126807d005a00ec2a68b128007000c01680130012003c1df8d9c8007004c0218007001e000c59681e11951000e00a8013008601dc0ef8009001e006c24d80db18e2164c001830a8037010c10284c303fe1a84378857b1a1d005600980430012003c64380af0e09004e0088dd1006200540098def005a376c4638dde802b003c6304013801e31840168ddb002a006c8148de9005a376c0ef8013003600747ce83a7006e37ac3558090803b006c009802d00c6376c00a902915e235ac10282be803700446e84015802600440078dd1086e3182009c0310022003c0ef802d1bb6011c6e78013132a2f8a009c03103be00b46ed80470022373c00a8de51f3a004a00ac031001e317c0ef802d1bb6011c4ca8deb04120cd2009c0fd06910046009807d001e004c0168ddb00e200440538deb00ee190408e811b03c60794162849b037e0bac21c861b05de0bda009c57f022600543308def002600c43308def0032012c6dd4015806200446f5801504120bd421c8024802b15fc007801918b20fdc6f78661090d004601e80110af60fdc016804b00e1004e1fb807c802315ec6a48def024600c400c81ff1b75003e009800f0022083402140118026002403e8011005a004c00780530012006c00a81048037001c06d8b42802300b4009800f00a600240d787c509120054041800700e62d8a007c02d005e003c0118059002202d417d401180260024017800f041e006c00e80a300222bdc10a8afe8023002403e80110b06007c0048837200e0ff403f401f8146092a00ec00905c635cc00382151c05006e00780130012083c017805900360b8c5178b8b002a00745fb80b919ad006e00780130012006c24480151725006e00780130012083c01781c7014603bc6724013801e36f4016802f0026006c0b68048803700c4017805100b2006c00f8dc7141a02745f981230172334a00fc01b005e004c089802d09120084038401b802a2e02009c123002601440178059047e006c01c8015003e2dec4a8894d17e60ddc1a2834900822d5a01cc051047e006c01c84a1013900e60178051047e006c01c802f09420ddc1a2834919a62fcc4ea89d100830f541e98367086208742e4403980621d9200dc051002601f401780590036005401c8b7b04ee026a00dc02f0726014403e8013047e006c693805b1a5e07e41138579093237ac6f784351f3a0454698401b872608fc3558deb03e2089c76d816700362a6c4688af080370e4c85285e9068201b46e540138026006c5f940138062014403e802d1bb60044017800f15d62bb425187bb115e10ac6f580130afa050200dc02d1bb60104017839506ee128c1e8842b0262006a028c05100fa00b46ed805f005e01e430385fd1bde01ee3678dea80f300b46ed805f005e01440078fff02d2018c6f786cf00df14446f540639bb600dc1d384890d5637aa030c60305e9017e091803100a2359c0ef802705e901460188ddf000237ac017843500a200b48528dda80a30144044405b96ca05f46974051824600c40008deb043600bc028857909221eec17a4051806200046f5802f0f7637843b882790de60bd2017c02f00463742017c023001e002401780ad005a02140398c04805f003c0178053016500be011800f005e016c0518e1115ea130c028801501de34d2028c0091aea2e340288bf880b7016c1b980230012005424480a301b601e4608405b8012008c02c80db00fa001c05087fd176500be0188dcf1c0e0024029824d00f5003e0188023005e39c40168023001e))) (q (q (ReplayFast.packedGroup 5 0x8e019801c8037005c001801b1cbd007e00b8e608037006c00e4017802a007400c800903be134c00b8593005a007c00785830046122418682e9007e081c64580351d0d008e018801f005a007400b84d3002a34cc011841b08da009430189c70aa6091402a81f2804b005c00a8664804700c4016801d0032134c00a80171a66160c0078023181e2ec467a83311915008e018802d003a007c00780170032002400a84d31a66106403e89c700461ea40128c0519220cc45d4402580620054016801d0032002403e800f003e005c4e3802309a634cc20d846d0a0e0f441b08363004a1f945a386a1175d009600e89c70032003c004807d002e0054585802b0f35008e30686eb0dfa1e447678756803f00c400b80151612007400c800900fa003c2c18c851cea271c2998754802f00c400e8019001201f40e18593003e002c01684d30046122402680250c063b9c0468027002e00a4004814718762f8424d851c8053007400c800900fa0054083879116522a246878a8d0942429420d813d1ed611c41f84027965a344c761804f1951009600484890b06002c6538067020e3b02011c0190b06070c2c9800b061a17b40b38ca70032160c004807d1ed2401c599401f803a007c01880190016326200fc01f0062007478a8019001201f400a87550416054200fc03100c1005600e8015003e090c00c84d30012003c2c1802d00460094244855d004e271c4638b34804f271c561402589421314355839322ba2b0455f88b51585008e016800f00320024269802309122c6c0478ab88047157401680190b06271c58c401f802a0074001803100320024016807d1602008c5814015803a0064004807d0006005400f8023002a0a9a011c003001e31f400c8007118e398200ac5930032002403e813d005a005424485ed02ce046200ac0190b06003c004807d027a008c01681df003e401c2a6816703f205840d48135046a44fc00a86ab214a10dc65840158032160c00780c10029008e01980190c0604f42a6811903f2059c7729183048a1ef200fc02d0062007c0018e52803f00c400c800f0482180c00f8033027a001c004854d03f2271c1a88ee5091209142a98023211e2f14427875c804700c46478ca1092a2d2a00fc03105ea00c42fe80190066001c45a8ea906a23a34757839310d2354a00ecdbd0086007c00e8005001631c200fc0311c3e0074002800705f638ac26181ff0d4215ec713401d84da007c011800f000600b400e8c688047007c0078c6a803f38241368437000a001c001801f1c062164171401f84da00b400ec2fb067e02d44638005000e38aa002c013000a3722008c0131b95) (ReplayFast.packedGroup 3 0x440018fdd18b500460048010801b003c018801b003200246f7801d0e3e2fd463080091bde1c7c6f5915d20521e5c08584bb15e22884006836700d1007600480a50c1a1aac08b8d2e803700244dc8dee803300246f7802d00620024007800318be371c30389b501fa00240008086802b01f400a8017805a01aa00ac009002a003c463800318b6000403d40158062002e0048dde800f000c0038017002a38f2003c003003a006c01380310046007400c8017000e002c581813d18f6423c72b4007803a00640118007004a000c014801d0032002c00b801f01c231f2014c01d0036009e2fb81b0804b00b400180171c91)) (q (ReplayFast.packedGroup 2 0x34b402e8b810112035c2324015806200240e24011801237bc173806a801f0034004838b0afe003c0018f0d1b91003e018800900d60bd448a8dee801b003403e80091ba1003603e801700fa002400a8def001e003400c8009006e004400980208023002421b8013214a349a007c07d002a003400c800f0012) (q (ReplayFast.packedGroup 1 0x24330804b1bdd002e018800b00f9000603e802d0012003c0008dc90012004a007c007006200340358009001e03147ca836f002a00447c88dc90536) (ReplayFast.packedGroup 0 0x1800100a6001a000c0050002003403e857f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30830 : (runProg 6 (evenMask 217) (s30830,get4 s30830 0) p30830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 53] [63] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 58] [15] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6663 := (m.poolC false [51, 57] [63] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h52 h57 h67 h99 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u83 := (R u99 (R u67 (R u65 Z130 65) 67) 99)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u182 := (R Z3810 u194 194)
  have u186 := (R Z3842 u194 194)
  have u187 := (R Z3852 u196 196)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s30830 := ⟨⟨⟨⟨⟨⟨Z158,Z4931,Z158,Z158⟩,⟨Z1313,Z6382,Z1313,Z1313⟩,⟨(R u112 Z2064 112),(R Z7121 u71 71),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2933 113),Z7640,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5157,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1477,Z6649,Z1477,Z1477⟩,⟨(R u99 Z2226 99),Z7247,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7760,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z777,Z5712,Z777,Z777⟩,⟨(R u96 Z1601 96),(R Z6831 u68 68),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),(R Z7376 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3394⟩,⟨⟨Z1124,(R Z6138 u71 71),Z1124,Z1124⟩,⟨(R Z1918 u97 97),(R (R (R Z6965 u52 52) u83 83) u116 116),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2574 u116 116),Z7510,(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3832⟩⟩,⟨⟨⟨Z289,Z5007,Z289,Z289⟩,⟨Z1347,(R Z6429 u83 83),Z1347,Z1347⟩,⟨(R Z2130 u97 97),(R Z7156 u71 71),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2979,Z7668,Z2979,Z2979⟩⟩,⟨⟨Z622,Z5217,Z622,Z622⟩,⟨Z1502,(R (R (R Z6725 u52 52) u68 68) u116 116),Z1502,Z1502⟩,⟨(R u112 Z2274 112),Z7277,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3155,Z7811,Z3155,Z3155⟩⟩,⟨⟨Z927,(R (R Z5958 u68 68) u71 71),Z927,Z927⟩,⟨(R u32 Z1642 32),(R Z6866 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),(R (R Z7405 u52 52) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3512⟩,⟨⟨Z1144,Z6194,Z1144,Z1144⟩,⟨Z1943,(R (R Z6986 u52 52) u116 116),Z1943,Z1943⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7544,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z3884⟩⟩,⟨⟨⟨Z354,Z5070,Z354,Z354⟩,⟨Z1376,Z6486,Z1376,Z1376⟩,⟨Z2154,(R Z7189 u83 83),Z2154,Z2154⟩,⟨Z2999,Z7694,Z2999,Z2999⟩⟩,⟨⟨Z676,Z5265,Z676,Z676⟩,⟨Z1518,(R Z6761 u68 68),Z1518,Z1518⟩,⟨Z2311,(R Z7310 u75 75),Z2311,Z2311⟩,⟨Z3193,(R (R Z7840 u52 52) u116 116),Z3193,Z3193⟩⟩,⟨⟨(R Z1015 u52 52),(R Z6023 u68 68),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1723,(R Z6899 u71 71),Z1723,Z1723⟩,⟨(R u112 Z2436 112),Z7443,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3619⟩,⟨⟨(R u32 Z1215 32),(R Z6261 u75 75),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1967,(R (R Z7016 u52 52) u116 116),Z1967,Z1967⟩,⟨Z2778,(R Z7575 u83 83),Z2778,Z2778⟩,Z4763⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5110,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1431 32),Z6566,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2183,(R (R (R Z7221 u52 52) u83 83) u116 116),Z2183,Z2183⟩,⟨(R Z3050 u115 115),(R (R Z7722 u52 52) u116 116),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z721,Z5353,Z721,Z721⟩,⟨(R u96 Z1557 96),(R (R (R Z6800 u52 52) u68 68) u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2337,(R Z7340 u75 75),Z2337,Z2337⟩,(R u119 Z3255 119)⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z6075,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),(R Z6927 u75 75),(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u112 Z2478 112),(R (R Z7478 u52 52) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3719⟩,⟨⟨Z1255,Z6324,Z1255,Z1255⟩,⟨(R u99 Z2014 99),(R (R (R Z7047 u52 52) u71 71) u116 116),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7613 u83 83),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z4844⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z4940,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1317,(R Z6404 u83 83),Z1317,Z1317⟩,⟨(R u112 Z2071 112),(R (R (R Z7131 u52 52) u71 71) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2939 113),(R (R Z7646 u52 52) u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z567,Z5178,Z567,Z567⟩,⟨Z1482,(R (R Z6661 u52 52) u116 116),Z1482,Z1482⟩,⟨Z2242,Z7252,Z2242,Z2242⟩,⟨Z3133,Z7767,Z3133,Z3133⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5738,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1605 96),(R Z6841 u68 68),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),(R Z7381 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3432⟩,⟨⟨Z1128,(R Z6158 u71 71),Z1128,Z1128⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6970 u83 83),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2712 113),(R (R Z7516 u52 52) u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5057,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1354,(R Z6442 u83 83),Z1354,Z1354⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R (R Z7161 u52 52) u71 71) u116 116),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2986,(R (R Z7676 u52 52) u116 116),Z2986,Z2986⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5236,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1506,(R (R (R (R Z6742 u52 52) u68 68) u71 71) u116 116),Z1506,Z1506⟩,⟨(R u112 Z2281 112),(R (R Z7282 u52 52) u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3163,(R (R Z7818 u52 52) u116 116),Z3163,Z3163⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z5974 u68 68),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1646 96),(R (R (R Z6871 u52 52) u68 68) u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),(R Z7415 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3540⟩,⟨⟨Z1148,Z6206,Z1148,Z1148⟩,⟨Z1951,Z6993,Z1951,Z1951⟩,⟨Z2763,Z7551,Z2763,Z2763⟩,Z4734⟩⟩,⟨⟨⟨Z377,Z5077,Z377,Z377⟩,⟨(R (R Z1407 u75 75) u83 83),Z6506,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨Z2164,Z7203,Z2164,Z2164⟩,⟨(R u51 Z3016 51),(R (R Z7706 u52 52) u116 116),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z680,Z5277,Z680,Z680⟩,⟨(R u32 Z1523 32),(R (R Z6769 u68 68) u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2315,(R Z7315 u75 75),Z2315,Z2315⟩,⟨Z3208,Z7848,Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u83 83) u116 116),Z6046,(R (R (R Z1039 u68 68) u83 83) u116 116),(R (R (R Z1039 u68 68) u83 83) u116 116)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6909,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2457 48),Z7450,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3654⟩,⟨⟨(R u32 Z1221 32),(R Z6282 u75 75),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1971,Z7021,Z1971,Z1971⟩,⟨Z2782,(R (R (R Z7582 u52 52) u83 83) u116 116),Z2782,Z2782⟩,Z4774⟩⟩,⟨⟨⟨Z501,Z5133,Z501,Z501⟩,⟨(R u96 Z1445 96),(R (R Z6607 u52 52) u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2187,Z7227,Z2187,Z2187⟩,⟨(R Z3077 u52 52),(R (R Z7742 u52 52) u116 116),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z736,Z5410,Z736,Z736⟩,⟨(R u96 Z1561 96),(R (R Z6806 u68 68) u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2341,(R (R (R Z7347 u52 52) u75 75) u116 116),Z2341,Z2341⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z1098,Z6090,Z1098,Z1098⟩,⟨(R (R Z1839 u35 35) u52 52),(R (R Z6940 u52 52) u116 116),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u112 Z2485 112),(R (R (R Z7495 u52 52) u83 83) u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3759⟩,⟨⟨Z1281,Z6330,Z1281,Z1281⟩,⟨(R u48 Z2032 48),(R (R (R Z7076 u52 52) u71 71) u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2864 u55 55),(R (R (R Z7618 u52 52) u83 83) u116 116),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4901⟩⟩⟩,⟨⟨⟨⟨Z247,Z4955,Z247,Z247⟩,⟨Z1335,(R Z6410 u83 83),Z1335,Z1335⟩,⟨Z2083,(R Z7136 u71 71),Z2083,Z2083⟩,⟨Z2959,Z7651,Z2959,Z2959⟩⟩,⟨⟨Z591,Z5186,Z591,Z591⟩,⟨Z1486,(R (R Z6668 u52 52) u116 116),Z1486,Z1486⟩,⟨(R u48 Z2253 48),(R (R Z7266 u52 52) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3143,Z7800,Z3143,Z3143⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5746,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1627 32),(R Z6847 u68 68),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2378 112),(R (R (R Z7386 u52 52) u75 75) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3437⟩,⟨⟨Z1133,Z6178,Z1133,Z1133⟩,⟨Z1929,Z6975,Z1929,Z1929⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z7525 u52 52) u116 116),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3875⟩⟩,⟨⟨⟨Z309,Z5061,Z309,Z309⟩,⟨Z1358,Z6454,Z1358,Z1358⟩,⟨Z2141,(R Z7171 u71 71),Z2141,Z2141⟩,⟨Z2990,Z7681,Z2990,Z2990⟩⟩,⟨⟨Z654,Z5253,Z654,Z654⟩,⟨Z1510,(R Z6750 u68 68),Z1510,Z1510⟩,⟨Z2295,Z7290,Z2295,Z2295⟩,⟨Z3179,Z7824,Z3179,Z3179⟩⟩,⟨⟨(R u51 Z945 51),(R Z5990 u68 68),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u96 Z1650 96),(R Z6876 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),(R Z7421 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3589⟩,⟨⟨Z1162,Z6226,Z1162,Z1162⟩,⟨Z1956,Z6999,Z1956,Z1956⟩,⟨Z2770,(R (R Z7556 u52 52) u116 116),Z2770,Z2770⟩,Z4744⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z5091,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨(R (R Z1411 u75 75) u83 83),Z6530,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2169,(R (R Z7209 u52 52) u116 116),Z2169,Z2169⟩,⟨Z3031,Z7711,Z3031,Z3031⟩⟩,⟨⟨Z702,Z5293,Z702,Z702⟩,⟨(R u32 Z1533 32),(R (R Z6780 u68 68) u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2328,(R (R Z7325 u75 75) u83 83),Z2328,Z2328⟩,Z3234⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),(R Z6051 u83 83),(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6914,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2466 48),Z7463,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3677⟩,⟨⟨(R u96 Z1236 96),(R Z6297 u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1977,(R (R Z7026 u52 52) u116 116),Z1977,Z1977⟩,⟨(R u119 Z2822 119),(R (R (R Z7591 u52 52) u83 83) u116 116),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z4790⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z5141,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1452 96),Z6622,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2202,(R (R Z7232 u52 52) u116 116),Z2202,Z2202⟩,⟨(R Z3103 u116 116),(R (R Z7748 u52 52) u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z740,Z5459,Z740,Z740⟩,⟨(R u32 Z1576 32),(R (R Z6813 u68 68) u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2345,(R Z7357 u75 75),Z2345,Z2345⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z1103,(R Z6102 u71 71),Z1103,Z1103⟩,⟨(R (R Z1870 u68 68) u116 116),(R (R Z6953 u52 52) u116 116),(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨(R u113 Z2515 113),(R Z7500 u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3763⟩,⟨⟨(R Z1302 u81 81),(R Z6349 u83 83),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2041 48),(R (R Z7100 u71 71) u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2870 119),(R Z7624 u83 83),(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z4912⟩⟩⟩,⟨⟨⟨⟨Z267,Z4977,Z267,Z267⟩,⟨Z1339,(R (R (R Z6425 u52 52) u83 83) u116 116),Z1339,Z1339⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7151 u71 71),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7664,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z614 u75 75),Z5202,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1498,(R Z6717 u68 68),Z1498,Z1498⟩,⟨(R u48 Z2260 48),(R (R Z7272 u52 52) u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3151,(R (R Z7805 u52 52) u116 116),Z3151,Z3151⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5907,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1632 32),(R Z6861 u68 68),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2388 112),(R Z7396 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3455⟩,⟨⟨Z1140,(R Z6184 u83 83),Z1140,Z1140⟩,⟨Z1934,Z6981,Z1934,Z1934⟩,⟨(R u113 Z2726 113),Z7530,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3879⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5066,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1363,(R (R Z6469 u52 52) u116 116),Z1363,Z1363⟩,⟨Z2146,(R Z7181 u75 75),Z2146,Z2146⟩,⟨Z2995,Z7689,Z2995,Z2995⟩⟩,⟨⟨(R Z668 u69 69),Z5261,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1514,(R Z6756 u68 68),Z1514,Z1514⟩,⟨Z2305,(R (R (R Z7301 u52 52) u75 75) u116 116),Z2305,Z2305⟩,⟨Z3184,Z7832,Z3184,Z3184⟩⟩,⟨⟨Z990,(R Z6010 u68 68),Z990,Z990⟩,⟨(R u96 Z1655 96),(R Z6894 u71 71),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2431 112),Z7431,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3615⟩,⟨⟨(R (R Z1195 u71 71) u83 83),(R (R Z6242 u75 75) u83 83),(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,⟨Z1960,Z7011,Z1960,Z1960⟩,⟨Z2774,(R Z7568 u83 83),Z2774,Z2774⟩,Z4754⟩⟩,⟨⟨⟨Z459,Z5100,Z459,Z459⟩,⟨(R u32 Z1424 32),(R (R Z6547 u52 52) u116 116),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2177,(R Z7215 u83 83),Z2177,Z2177⟩,⟨Z3044,Z7717,Z3044,Z3044⟩⟩,⟨⟨Z714,Z5305,Z714,Z714⟩,⟨(R u96 Z1547 96),(R Z6791 u68 68),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2333,(R Z7333 u75 75),Z2333,Z2333⟩,(R u119 Z3251 119)⟩,⟨⟨Z1070,Z6064,Z1070,Z1070⟩,⟨(R u99 Z1796 99),(R Z6922 u75 75),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2473 112),Z7472,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3708⟩,⟨⟨(R u96 Z1244 96),Z6306,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2002 u35 35) u55 55),Z7034,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨(R u119 Z2833 119),(R Z7605 u83 83),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z4805⟩⟩,⟨⟨⟨Z519,Z5145,Z519,Z519⟩,⟨Z1466,Z6634,Z1466,Z1466⟩,⟨(R Z2214 u35 35),Z7240,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3109,(R (R Z7754 u52 52) u116 116),Z3109,Z3109⟩⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z5592,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨(R u32 Z1581 32),(R Z6822 u68 68),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),(R Z7370 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3337⟩,⟨⟨Z1115,(R (R Z6118 u71 71) u83 83),Z1115,Z1115⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6958,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2555 113),Z7505,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3826⟩,⟨⟨Z1307,Z6362,Z1307,Z1307⟩,⟨(R u48 Z2048 48),(R Z7108 u71 71),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2924 113),Z7633,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4924⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4932,Z159,Z159⟩,⟨Z1314,Z6393,Z1314,Z1314⟩,⟨(R u112 Z2065 112),(R (R (R Z7122 u52 52) u71 71) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2934 113),Z7642,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5160,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1478,Z6650,Z1478,Z1478⟩,⟨(R u99 Z2229 99),Z7249,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7761,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5720,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1602 96),(R Z6832 u68 68),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z7377 u52 52) u75 75) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3395⟩,⟨⟨Z1125,(R Z6142 u71 71),Z1125,Z1125⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6966 u83 83),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7511,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3859⟩⟩,⟨⟨⟨Z293,Z5022,Z293,Z293⟩,⟨Z1349,(R Z6431 u83 83),Z1349,Z1349⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7157 u71 71),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2983,Z7670,Z2983,Z2983⟩⟩,⟨⟨Z628,Z5224,Z628,Z628⟩,⟨Z1503,(R Z6729 u68 68),Z1503,Z1503⟩,⟨(R u112 Z2275 112),(R (R Z7278 u52 52) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3156,Z7815,Z3156,Z3156⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z5962 u68 68),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1643 96),(R Z6867 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),Z7410,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3528⟩,⟨⟨Z1145,Z6201,Z1145,Z1145⟩,⟨Z1944,Z6989,Z1944,Z1944⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7545,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z3885⟩⟩,⟨⟨⟨Z366,Z5071,Z366,Z366⟩,⟨Z1380,Z6490,Z1380,Z1380⟩,⟨Z2156,Z7192,Z2156,Z2156⟩,⟨(R u51 Z3004 51),Z7695,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z677,Z5266,Z677,Z677⟩,⟨(R u32 Z1520 32),(R Z6762 u68 68),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2312,(R Z7312 u75 75),Z2312,Z2312⟩,⟨Z3205,(R (R Z7841 u52 52) u116 116),Z3205,Z3205⟩⟩,⟨⟨(R (R Z1036 u68 68) u83 83),(R Z6030 u71 71),(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),(R Z6900 u71 71),(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u112 Z2437 112),Z7445,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3620⟩,⟨⟨(R u32 Z1216 32),(R (R (R Z6270 u52 52) u75 75) u116 116),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1968,Z7017,Z1968,Z1968⟩,⟨Z2779,(R Z7577 u83 83),Z2779,Z2779⟩,Z4768⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5116,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1432 32),Z6602,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2184,(R Z7222 u83 83),Z2184,Z2184⟩,⟨(R Z3051 u115 115),Z7724,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z723,Z5355,Z723,Z723⟩,⟨(R u96 Z1558 96),(R Z6801 u68 68),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2338,(R Z7341 u75 75),Z2338,Z2338⟩,Z3260⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z6076,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1818,(R Z6931 u75 75),Z1818,Z1818⟩,⟨(R u112 Z2480 112),Z7486,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3724⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R Z6325 u52 52) u116 116),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u119 (R u99 Z2015 99) 119),(R Z7050 u71 71),(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7615 u83 83),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z4854⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z4946,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1327,(R Z6406 u83 83),Z1327,Z1327⟩,⟨(R u112 Z2073 112),(R Z7132 u71 71),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2942,Z7647,Z2942,Z2942⟩⟩,⟨⟨Z568,Z5183,Z568,Z568⟩,⟨Z1483,(R (R Z6662 u52 52) u116 116),Z1483,Z1483⟩,⟨(R u48 Z2243 48),Z7255,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3138,Z7768,Z3138,Z3138⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5743,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1606 96),(R (R (R Z6842 u52 52) u68 68) u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),(R Z7382 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3433⟩,⟨⟨Z1129,(R Z6162 u71 71),Z1129,Z1129⟩,⟨Z1924,Z6971,Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z7517,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5058,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1355,(R Z6446 u83 83),Z1355,Z1355⟩,⟨Z2136,(R (R (R Z7162 u52 52) u71 71) u116 116),Z2136,Z2136⟩,⟨Z2987,(R (R Z7677 u52 52) u116 116),Z2987,Z2987⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5241,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1507,(R (R Z6743 u68 68) u71 71),Z1507,Z1507⟩,⟨(R u112 Z2285 112),Z7284,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3164,(R (R Z7820 u52 52) u116 116),Z3164,Z3164⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R (R Z5978 u68 68) u83 83),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1647 96),(R (R (R Z6872 u52 52) u68 68) u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),(R Z7416 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3564⟩,⟨⟨Z1151,(R (R Z6210 u52 52) u116 116),Z1151,Z1151⟩,⟨Z1953,Z6994,Z1953,Z1953⟩,⟨Z2764,(R (R Z7552 u52 52) u116 116),Z2764,Z2764⟩,Z4735⟩⟩,⟨⟨⟨Z378,Z5083,Z378,Z378⟩,⟨(R Z1408 u83 83),(R (R Z6509 u52 52) u116 116),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2165,Z7204,Z2165,Z2165⟩,⟨(R (R Z3022 u57 57) u187 187),Z7707,(R (R Z3022 u57 57) u187 187),(R (R Z3022 u57 57) u187 187)⟩⟩,⟨⟨Z694,Z5278,Z694,Z694⟩,⟨(R u32 Z1530 32),(R (R Z6772 u68 68) u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2319,(R Z7317 u75 75),Z2319,Z2319⟩,⟨Z3210,Z7852,Z3210,Z3210⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u83 83) u116 116),Z6048,(R (R (R Z1040 u68 68) u83 83) u116 116),(R (R (R Z1040 u68 68) u83 83) u116 116)⟩,⟨Z1749,Z6910,Z1749,Z1749⟩,⟨(R u48 Z2458 48),Z7451,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3656⟩,⟨⟨(R u96 Z1229 96),(R Z6285 u75 75),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1972,(R (R Z7022 u52 52) u116 116),Z1972,Z1972⟩,⟨Z2783,(R Z7583 u83 83),Z2783,Z2783⟩,Z4775⟩⟩,⟨⟨⟨Z504,Z5138,Z504,Z504⟩,⟨(R u96 Z1446 96),(R (R Z6608 u52 52) u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2188,Z7228,Z2188,Z2188⟩,⟨(R Z3078 u52 52),Z7745,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z737,Z5422,Z737,Z737⟩,⟨(R u32 Z1573 32),(R (R Z6807 u68 68) u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2342,(R Z7354 u75 75),Z2342,Z2342⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z1099,Z6093,Z1099,Z1099⟩,⟨(R (R Z1843 u35 35) u52 52),Z6947,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u112 Z2487 112),(R Z7496 u83 83),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3760⟩,⟨⟨Z1284,Z6338,Z1284,Z1284⟩,⟨(R u48 Z2035 48),(R (R Z7082 u71 71) u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2865 u52 52) u55 55),(R (R (R Z7620 u52 52) u83 83) u116 116),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z4904⟩⟩⟩,⟨⟨⟨⟨Z261,Z4957,Z261,Z261⟩,⟨Z1336,(R Z6418 u83 83),Z1336,Z1336⟩,⟨Z2084,(R (R (R Z7146 u52 52) u71 71) u116 116),Z2084,Z2084⟩,⟨Z2962,Z7660,Z2962,Z2962⟩⟩,⟨⟨Z607,Z5193,Z607,Z607⟩,⟨Z1488,(R (R Z6670 u52 52) u116 116),Z1488,Z1488⟩,⟨(R u48 Z2254 48),Z7267,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3144,Z7801,Z3144,Z3144⟩⟩,⟨⟨Z883,Z5879,Z883,Z883⟩,⟨(R u32 Z1628 32),(R Z6856 u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2385 112),(R (R (R Z7387 u52 52) u75 75) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3439⟩,⟨⟨Z1134,Z6180,Z1134,Z1134⟩,⟨Z1930,(R (R Z6976 u52 52) u116 116),Z1930,Z1930⟩,⟨(R u119 (R u113 Z2720 113) 119),Z7526,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3876⟩⟩,⟨⟨⟨Z310,Z5062,Z310,Z310⟩,⟨Z1359,Z6462,Z1359,Z1359⟩,⟨Z2142,(R Z7172 u71 71),Z2142,Z2142⟩,⟨Z2991,Z7685,Z2991,Z2991⟩⟩,⟨⟨Z660,Z5258,Z660,Z660⟩,⟨Z1511,(R (R Z6751 u68 68) u83 83),Z1511,Z1511⟩,⟨Z2301,Z7291,Z2301,Z2301⟩,⟨Z3180,Z7825,Z3180,Z3180⟩⟩,⟨⟨(R u51 Z954 51),(R Z5998 u68 68),(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u96 Z1652 96),(R Z6881 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),(R Z7422 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3593⟩,⟨⟨(R Z1173 u55 55),Z6230,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1957,Z7000,Z1957,Z1957⟩,⟨Z2771,Z7560,Z2771,Z2771⟩,Z4745⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),Z5093,(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨(R (R Z1412 u75 75) u83 83),Z6538,(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,⟨Z2170,Z7212,Z2170,Z2170⟩,⟨Z3032,(R (R Z7712 u52 52) u116 116),Z3032,Z3032⟩⟩,⟨⟨Z703,Z5298,Z703,Z703⟩,⟨(R u32 Z1534 32),(R Z6783 u68 68),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2329,(R (R (R (R Z7326 u52 52) u75 75) u83 83) u116 116),Z2329,Z2329⟩,(R Z3235 u55 55)⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6054,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6916,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2468 48),(R (R Z7468 u52 52) u116 116),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3679⟩,⟨⟨(R u96 Z1238 96),(R Z6298 u83 83),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1981,Z7028,Z1981,Z1981⟩,⟨(R u119 Z2823 119),(R Z7592 u83 83),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z4799⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z5142,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1456 96),Z6626,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2205,Z7235,Z2205,Z2205⟩,⟨(R Z3104 u116 116),Z7749,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z748,Z5473,Z748,Z748⟩,⟨(R u32 Z1578 32),(R (R Z6817 u68 68) u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2346,(R Z7359 u75 75),Z2346,Z2346⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z1105,(R (R Z6106 u71 71) u75 75),Z1105,Z1105⟩,⟨Z1871,Z6954,Z1871,Z1871⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7501,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3764⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z6351 u83 83),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2044 48),(R (R (R (R Z7101 u52 52) u71 71) u83 83) u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2876 119),(R Z7625 u83 83),(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z4915⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4979,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1341,(R (R (R Z6426 u52 52) u83 83) u116 116),Z1341,Z1341⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R Z7152 u52 52) u71 71) u116 116),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7665,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5203,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨Z1499,(R (R Z6718 u68 68) u83 83),Z1499,Z1499⟩,⟨(R u48 Z2261 48),Z7273,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3152,(R (R Z7806 u52 52) u116 116),Z3152,Z3152⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5923,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1633 32),(R Z6862 u68 68),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2389 112),(R Z7397 u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3456⟩,⟨⟨Z1141,Z6186,Z1141,Z1141⟩,⟨Z1937,Z6982,Z1937,Z1937⟩,⟨Z2734,Z7539,Z2734,Z2734⟩,Z3880⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5067,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1371,(R (R Z6471 u52 52) u116 116),Z1371,Z1371⟩,⟨Z2150,(R (R (R Z7182 u52 52) u75 75) u116 116),Z2150,Z2150⟩,⟨Z2996,Z7690,Z2996,Z2996⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5262,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1515,(R Z6757 u68 68),Z1515,Z1515⟩,⟨Z2306,(R Z7306 u75 75),Z2306,Z2306⟩,⟨Z3189,(R (R Z7834 u52 52) u116 116),Z3189,Z3189⟩⟩,⟨⟨Z991,(R Z6011 u68 68),Z991,Z991⟩,⟨(R u96 Z1656 96),(R (R (R Z6895 u52 52) u71 71) u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2432 112),Z7434,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3616⟩,⟨⟨(R u32 Z1209 32),(R Z6246 u75 75),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1962,Z7013,Z1962,Z1962⟩,⟨Z2775,(R Z7571 u83 83),Z2775,Z2775⟩,Z4757⟩⟩,⟨⟨⟨Z471,Z5104,Z471,Z471⟩,⟨(R u32 Z1425 32),Z6550,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2178,(R Z7216 u83 83),Z2178,Z2178⟩,⟨(R Z3046 u115 115),(R (R Z7718 u52 52) u116 116),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z715,Z5306,Z715,Z715⟩,⟨(R u96 Z1548 96),(R Z6792 u68 68),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2334,(R Z7335 u75 75),Z2334,Z2334⟩,(R u119 Z3252 119)⟩,⟨⟨Z1077,Z6070,Z1077,Z1077⟩,⟨(R u99 (R u67 Z1798 67) 99),(R Z6924 u75 75),(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,⟨(R u112 Z2474 112),(R (R Z7474 u52 52) u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3710⟩,⟨⟨(R u96 Z1245 96),Z6310,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u99 Z2004 99),Z7035,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R (R Z7606 u52 52) u83 83) u116 116),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z4808⟩⟩,⟨⟨⟨Z522,Z5146,Z522,Z522⟩,⟨Z1471,Z6642,Z1471,Z1471⟩,⟨(R u99 Z2217 99),Z7241,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3115,(R (R Z7756 u52 52) u116 116),Z3115,Z3115⟩⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z5601,(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨(R u32 Z1582 32),(R (R (R Z6823 u52 52) u68 68) u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),(R (R (R Z7371 u52 52) u75 75) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3339⟩,⟨⟨Z1119,(R Z6122 u71 71),Z1119,Z1119⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6960 u83 83),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2556 113),(R (R Z7506 u52 52) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3829⟩,⟨⟨Z1309,Z6370,Z1309,Z1309⟩,⟨(R u48 Z2050 48),(R Z7110 u71 71),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2927 113),Z7635,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4926⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z4937,Z160,Z160⟩,⟨Z1315,Z6398,Z1315,Z1315⟩,⟨(R u112 Z2067 112),(R Z7129 u71 71),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2936 113),Z7644,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5167,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1479,Z6651,Z1479,Z1479⟩,⟨(R u99 Z2232 99),Z7250,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7762,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5727,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1603 96),(R (R (R Z6833 u52 52) u68 68) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),(R Z7378 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3397⟩,⟨⟨Z1126,(R (R (R Z6146 u52 52) u71 71) u116 116),Z1126,Z1126⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6968 u83 83),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R (R (R u51 (R Z2600 u35 35) 51) u52 52) u55 55),Z7512,(R (R (R u51 (R Z2600 u35 35) 51) u52 52) u55 55),(R (R (R u51 (R Z2600 u35 35) 51) u52 52) u55 55)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5029,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1350,(R Z6437 u83 83),Z1350,Z1350⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R (R Z7158 u52 52) u71 71) u116 116),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2984,(R (R Z7673 u52 52) u116 116),Z2984,Z2984⟩⟩,⟨⟨Z634,Z5230,Z634,Z634⟩,⟨Z1504,(R (R Z6738 u68 68) u71 71),Z1504,Z1504⟩,⟨(R u112 Z2279 112),(R (R Z7280 u52 52) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3157,Z7816,Z3157,Z3157⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z5966 u68 68) u75 75),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1644 96),(R Z6868 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),(R Z7411 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3533⟩,⟨⟨Z1146,Z6202,Z1146,Z1146⟩,⟨Z1948,Z6990,Z1948,Z1948⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R Z7546 u52 52) u116 116),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z3886⟩⟩,⟨⟨⟨Z372,Z5072,Z372,Z372⟩,⟨Z1390,Z6494,Z1390,Z1390⟩,⟨Z2159,(R (R Z7196 u52 52) u116 116),Z2159,Z2159⟩,⟨(R u51 Z3008 51),Z7696,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z678,Z5267,Z678,Z678⟩,⟨(R u32 Z1521 32),(R Z6763 u68 68),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2313,(R Z7313 u75 75),Z2313,Z2313⟩,⟨Z3206,(R (R Z7842 u52 52) u116 116),Z3206,Z3206⟩⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z6034,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6904 u83 83),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2453,Z7446,Z2453,Z2453⟩,Z3652⟩,⟨⟨(R u32 Z1218 32),(R (R (R Z6272 u52 52) u75 75) u116 116),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1969,Z7019,Z1969,Z1969⟩,⟨Z2780,(R Z7578 u83 83),Z2780,Z2780⟩,Z4769⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5122,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1440 96),(R (R Z6605 u52 52) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2185,(R Z7224 u83 83),Z2185,Z2185⟩,⟨Z3052,Z7731,Z3052,Z3052⟩⟩,⟨⟨Z724,Z5357,Z724,Z724⟩,⟨(R u96 Z1559 96),(R Z6803 u68 68),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2339,(R Z7342 u75 75),Z2339,Z2339⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R (R Z6078 u52 52) u116 116),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1831,(R Z6933 u83 83),Z1831,Z1831⟩,⟨(R u112 Z2481 112),(R Z7491 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3735⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R Z6326 u52 52) u116 116),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u119 Z2017 119),(R (R (R (R Z7062 u52 52) u71 71) u75 75) u116 116),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2840,(R Z7616 u83 83),Z2840,Z2840⟩,Z4859⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4947,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1330,(R Z6407 u83 83),Z1330,Z1330⟩,⟨(R u112 Z2074 112),(R Z7134 u71 71),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2946,Z7649,Z2946,Z2946⟩⟩,⟨⟨Z588,Z5184,Z588,Z588⟩,⟨Z1484,(R (R Z6663 u52 52) u116 116),Z1484,Z1484⟩,⟨(R u48 Z2247 48),Z7256,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3139,(R (R Z7797 u52 52) u116 116),Z3139,Z3139⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5744,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1607 96),(R Z6845 u68 68),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z7383 u52 52) u75 75) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3434⟩,⟨⟨Z1130,(R Z6166 u71 71),Z1130,Z1130⟩,⟨Z1925,Z6972,Z1925,Z1925⟩,⟨(R u113 Z2714 113),Z7523,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3873⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5059,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1356,Z6450,Z1356,Z1356⟩,⟨Z2138,(R Z7165 u71 71),Z2138,Z2138⟩,⟨Z2988,Z7679,Z2988,Z2988⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5242,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1508,(R (R Z6746 u68 68) u71 71),Z1508,Z1508⟩,⟨(R u112 Z2286 112),Z7285,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3165,(R (R Z7821 u52 52) u116 116),Z3165,Z3165⟩⟩,⟨⟨Z941,(R Z5982 u68 68),Z941,Z941⟩,⟨(R u96 Z1648 96),(R (R (R Z6873 u52 52) u68 68) u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z7417 u52 52) u83 83) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3566⟩,⟨⟨Z1154,Z6214,Z1154,Z1154⟩,⟨Z1954,(R (R Z6995 u52 52) u116 116),Z1954,Z1954⟩,⟨Z2768,(R (R Z7554 u52 52) u116 116),Z2768,Z2768⟩,Z4736⟩⟩,⟨⟨⟨Z379,Z5086,Z379,Z379⟩,⟨(R Z1409 u75 75),(R (R Z6510 u52 52) u116 116),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2166,Z7205,Z2166,Z2166⟩,⟨Z3026,Z7709,Z3026,Z3026⟩⟩,⟨⟨Z695,Z5280,Z695,Z695⟩,⟨(R u32 Z1531 32),(R (R (R (R Z6773 u52 52) u68 68) u75 75) u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2326,(R (R Z7320 u75 75) u83 83),Z2326,Z2326⟩,Z3211⟩,⟨⟨(R (R Z1041 u68 68) u116 116),(R Z6049 u83 83),(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨Z1750,(R (R Z6911 u52 52) u116 116),Z1750,Z1750⟩,⟨(R u48 Z2461 48),Z7452,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3672⟩,⟨⟨(R u96 Z1232 96),(R Z6290 u75 75),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1974,(R (R Z7024 u52 52) u116 116),Z1974,Z1974⟩,⟨Z2785,(R Z7586 u83 83),Z2785,Z2785⟩,Z4779⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z5139,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1450 96),Z6610,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,Z7230,Z2189,Z2189⟩,⟨Z3082,Z7746,Z3082,Z3082⟩⟩,⟨⟨Z738,Z5436,Z738,Z738⟩,⟨(R u32 Z1574 32),(R (R Z6811 u68 68) u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2343,(R Z7355 u75 75),Z2343,Z2343⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z1101,Z6094,Z1101,Z1101⟩,⟨(R u99 Z1845 99),Z6949,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2507 113),(R Z7498 u83 83),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3761⟩,⟨⟨Z1287,Z6342,Z1287,Z1287⟩,⟨(R u48 Z2038 48),(R Z7085 u71 71),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2866 u52 52),(R (R (R Z7621 u52 52) u83 83) u116 116),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4905⟩⟩⟩,⟨⟨⟨⟨Z262,Z4960,Z262,Z262⟩,⟨Z1337,(R Z6421 u83 83),Z1337,Z1337⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7147 u71 71),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2965,(R (R Z7661 u52 52) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z5194,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨Z1490,(R (R Z6672 u52 52) u116 116),Z1490,Z1490⟩,⟨(R u48 Z2255 48),Z7269,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3147,Z7802,Z3147,Z3147⟩⟩,⟨⟨Z894,(R Z5883 u71 71),Z894,Z894⟩,⟨(R u32 Z1629 32),(R (R (R Z6857 u52 52) u68 68) u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),(R Z7389 u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3452⟩,⟨⟨Z1137,(R Z6181 u83 83),Z1137,Z1137⟩,⟨Z1931,Z6979,Z1931,Z1931⟩,⟨(R u113 Z2724 113),Z7528,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3877⟩⟩,⟨⟨⟨Z320,Z5064,Z320,Z320⟩,⟨Z1360,Z6463,Z1360,Z1360⟩,⟨Z2144,(R (R Z7175 u75 75) u83 83),Z2144,Z2144⟩,⟨Z2993,Z7686,Z2993,Z2993⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5259,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1512,(R Z6753 u68 68),Z1512,Z1512⟩,⟨Z2302,Z7292,Z2302,Z2302⟩,⟨Z3181,Z7826,Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),(R Z6002 u68 68),(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R u96 Z1653 96),(R Z6883 u68 68),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),Z7424,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3596⟩,⟨⟨(R u119 Z1178 119),(R Z6238 u75 75),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1958,Z7009,Z1958,Z1958⟩,⟨Z2772,Z7564,Z2772,Z2772⟩,Z4746⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5095,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1413,Z6542,Z1413,Z1413⟩,⟨Z2171,Z7213,Z2171,Z2171⟩,⟨Z3035,Z7713,Z3035,Z3035⟩⟩,⟨⟨Z705,Z5303,Z705,Z705⟩,⟨(R u32 Z1535 32),(R Z6786 u68 68),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2330,(R (R Z7327 u75 75) u83 83),Z2330,Z2330⟩,(R Z3236 u55 55)⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6058,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6918 u75 75),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2471 48),Z7469,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3680⟩,⟨⟨(R u96 Z1241 96),(R Z6299 u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1992,Z7029,Z1992,Z1992⟩,⟨(R u119 Z2827 119),(R Z7594 u83 83),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z4801⟩⟩,⟨⟨⟨(R Z511 u66 66),Z5143,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1457 96),(R (R Z6630 u52 52) u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2210 u35 35),Z7237,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3105,Z7752,Z3105,Z3105⟩⟩,⟨⟨Z749,Z5479,Z749,Z749⟩,⟨(R u32 Z1579 32),(R Z6819 u68 68),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2347,(R Z7360 u75 75),Z2347,Z2347⟩,Z3333⟩,⟨⟨Z1112,(R Z6110 u71 71),Z1112,Z1112⟩,⟨Z1873,Z6956,Z1873,Z1873⟩,⟨(R u113 Z2553 113),Z7502,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3784⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z6354,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2045 48),(R (R Z7104 u71 71) u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2892 u116 116),(R Z7626 u83 83),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z4916⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4985,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1342,(R (R (R Z6427 u52 52) u83 83) u116 116),Z1342,Z1342⟩,⟨Z2110,(R Z7153 u71 71),Z2110,Z2110⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7666,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z618,Z5211,Z618,Z618⟩,⟨Z1500,(R Z6721 u68 68),Z1500,Z1500⟩,⟨(R u112 Z2269 112),Z7275,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3153,(R (R Z7807 u52 52) u116 116),Z3153,Z3153⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5951,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1636 32),(R (R (R Z6863 u52 52) u68 68) u116 116),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2390 112),Z7403,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3465⟩,⟨⟨Z1142,Z6188,Z1142,Z1142⟩,⟨Z1941,Z6984,Z1941,Z1941⟩,⟨Z2749,(R (R Z7540 u52 52) u116 116),Z2749,Z2749⟩,Z3881⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5068,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1374,Z6474,Z1374,Z1374⟩,⟨Z2151,(R Z7183 u75 75),Z2151,Z2151⟩,⟨Z2997,(R (R Z7691 u52 52) u116 116),Z2997,Z2997⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5263,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1516,(R (R (R Z6758 u52 52) u68 68) u116 116),Z1516,Z1516⟩,⟨Z2308,(R (R Z7307 u75 75) u83 83),Z2308,Z2308⟩,⟨Z3190,(R (R Z7835 u52 52) u116 116),Z3190,Z3190⟩⟩,⟨⟨Z992,(R Z6018 u68 68),Z992,Z992⟩,⟨(R u96 Z1658 96),(R Z6896 u71 71),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),Z7437,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3617⟩,⟨⟨(R u32 Z1210 32),(R Z6250 u75 75),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1963,Z7014,Z1963,Z1963⟩,⟨Z2776,(R (R (R Z7572 u52 52) u83 83) u116 116),Z2776,Z2776⟩,Z4760⟩⟩,⟨⟨⟨Z472,Z5106,Z472,Z472⟩,⟨(R u32 Z1426 32),Z6558,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2180,(R Z7217 u83 83),Z2180,Z2180⟩,⟨(R Z3047 u115 115),(R (R Z7720 u52 52) u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z719,Z5340,Z719,Z719⟩,⟨(R u96 Z1549 96),(R Z6794 u68 68),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2335,(R Z7336 u75 75),Z2335,Z2335⟩,Z3253⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z6073,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u99 (R u67 Z1800 67) 99),(R Z6925 u75 75),(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,⟨(R u112 Z2476 112),(R (R Z7476 u52 52) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3715⟩,⟨⟨(R u96 Z1247 96),Z6318,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2006 119),(R Z7045 u71 71),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z7611 u83 83),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z4817⟩⟩,⟨⟨⟨Z531,Z5147,Z531,Z531⟩,⟨Z1472,Z6643,Z1472,Z1472⟩,⟨Z2218,(R (R Z7242 u52 52) u116 116),Z2218,Z2218⟩,⟨Z3121,(R (R Z7757 u52 52) u116 116),Z3121,Z3121⟩⟩,⟨⟨(R Z774 u71 71),Z5603,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u96 Z1599 96),(R Z6827 u68 68),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),(R Z7372 u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3392⟩,⟨⟨Z1121,(R Z6126 u71 71),Z1121,Z1121⟩,⟨Z1899,(R Z6961 u83 83),Z1899,Z1899⟩,⟨(R u113 Z2557 113),Z7507,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3830⟩,⟨⟨Z1311,Z6374,Z1311,Z1311⟩,⟨(R u112 Z2058 112),(R Z7111 u71 71),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2928 113),Z7636,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4928⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z4938,Z161,Z161⟩,⟨Z1316,(R Z6402 u83 83),Z1316,Z1316⟩,⟨(R u112 Z2070 112),(R Z7130 u71 71),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2937 113),Z7645,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z565,Z5173,Z565,Z565⟩,⟨Z1480,(R (R Z6654 u52 52) u116 116),Z1480,Z1480⟩,⟨(R Z2238 u75 75),(R (R Z7251 u52 52) u116 116),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3132,Z7766,Z3132,Z3132⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5733,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1604 96),(R Z6836 u68 68),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),(R Z7380 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3399⟩,⟨⟨Z1127,(R Z6150 u71 71),Z1127,Z1127⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6969 u83 83),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7514,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5030,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1353,(R Z6441 u83 83),Z1353,Z1353⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R (R Z7160 u52 52) u71 71) u116 116),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2985,(R (R Z7675 u52 52) u116 116),Z2985,Z2985⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5235,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1505,(R (R Z6741 u68 68) u71 71),Z1505,Z1505⟩,⟨(R u112 Z2280 112),(R (R Z7281 u52 52) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3158,Z7817,Z3158,Z3158⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z5970 u68 68),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1645 96),(R (R (R Z6869 u52 52) u68 68) u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),(R Z7412 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3534⟩,⟨⟨Z1147,Z6205,Z1147,Z1147⟩,⟨Z1950,Z6991,Z1950,Z1950⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7549,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z4733⟩⟩,⟨⟨⟨Z374,Z5076,Z374,Z374⟩,⟨Z1399,Z6502,Z1399,Z1399⟩,⟨Z2162,(R Z7202 u83 83),Z2162,Z2162⟩,⟨Z3009,Z7705,Z3009,Z3009⟩⟩,⟨⟨Z679,Z5272,Z679,Z679⟩,⟨(R u32 Z1522 32),(R (R (R Z6766 u68 68) u75 75) u83 83),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2314,(R (R (R Z7314 u52 52) u75 75) u116 116),Z2314,Z2314⟩,⟨Z3207,Z7846,Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u83 83) u116 116),Z6042,(R (R (R Z1038 u68 68) u83 83) u116 116),(R (R (R Z1038 u68 68) u83 83) u116 116)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6907,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2456 48),(R (R Z7447 u52 52) u116 116),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3653⟩,⟨⟨(R u32 Z1219 32),(R Z6274 u75 75),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1970,Z7020,Z1970,Z1970⟩,⟨Z2781,(R Z7581 u83 83),Z2781,Z2781⟩,Z4773⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5127,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1444 96),(R (R Z6606 u52 52) u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2186,(R Z7226 u83 83),Z2186,Z2186⟩,⟨Z3075,Z7741,Z3075,Z3075⟩⟩,⟨⟨Z735,Z5368,Z735,Z735⟩,⟨(R u96 Z1560 96),(R Z6805 u68 68),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2340,(R Z7346 u75 75),Z2340,Z2340⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z1095,Z6082,Z1095,Z1095⟩,⟨Z1833,Z6936,Z1833,Z1833⟩,⟨(R u112 Z2483 112),(R Z7494 u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3758⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6329,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u119 (R u99 Z2020 99) 119),(R Z7075 u71 71),(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,⟨Z2856,(R Z7617 u83 83),Z2856,Z2856⟩,Z4868⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4953,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1333,(R Z6409 u83 83),Z1333,Z1333⟩,⟨(R u112 Z2076 112),(R Z7135 u71 71),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2958,Z7650,Z2958,Z2958⟩⟩,⟨⟨Z590,Z5185,Z590,Z590⟩,⟨Z1485,(R (R Z6666 u52 52) u116 116),Z1485,Z1485⟩,⟨(R u48 Z2249 48),Z7265,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3141,Z7798,Z3141,Z3141⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5745,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1608 96),(R Z6846 u68 68),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2377 112),(R (R (R Z7385 u52 52) u75 75) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3436⟩,⟨⟨Z1131,Z6174,Z1131,Z1131⟩,⟨Z1927,Z6974,Z1927,Z1927⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7524,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3874⟩⟩,⟨⟨⟨Z308,Z5060,Z308,Z308⟩,⟨Z1357,Z6451,Z1357,Z1357⟩,⟨Z2139,(R Z7170 u71 71),Z2139,Z2139⟩,⟨Z2989,Z7680,Z2989,Z2989⟩⟩,⟨⟨Z648,Z5247,Z648,Z648⟩,⟨Z1509,(R (R Z6748 u68 68) u75 75),Z1509,Z1509⟩,⟨(R u112 Z2287 112),Z7286,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3167,(R (R Z7822 u52 52) u116 116),Z3167,Z3167⟩⟩,⟨⟨(R u51 Z943 51),(R Z5986 u68 68),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u96 Z1649 96),(R Z6875 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),(R Z7418 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3568⟩,⟨⟨Z1160,Z6222,Z1160,Z1160⟩,⟨Z1955,Z6998,Z1955,Z1955⟩,⟨Z2769,(R (R Z7555 u52 52) u116 116),Z2769,Z2769⟩,Z4742⟩⟩,⟨⟨⟨Z395,Z5089,Z395,Z395⟩,⟨(R (R Z1410 u75 75) u83 83),Z6526,(R (R Z1410 u75 75) u83 83),(R (R Z1410 u75 75) u83 83)⟩,⟨Z2167,Z7208,Z2167,Z2167⟩,⟨Z3029,Z7710,Z3029,Z3029⟩⟩,⟨⟨Z697,Z5287,Z697,Z697⟩,⟨(R u32 Z1532 32),(R (R Z6777 u68 68) u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2327,(R (R Z7322 u75 75) u83 83),Z2327,Z2327⟩,(R Z3233 u55 55)⟩,⟨⟨Z1042,(R Z6050 u83 83),Z1042,Z1042⟩,⟨Z1752,Z6912,Z1752,Z1752⟩,⟨(R u48 Z2462 48),(R (R Z7462 u52 52) u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3675⟩,⟨⟨(R u96 Z1235 96),Z6294,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1976,(R (R Z7025 u52 52) u116 116),Z1976,Z1976⟩,⟨(R u119 Z2821 119),(R Z7590 u83 83),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z4787⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),Z5140,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1451 96),Z6618,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2193,Z7231,Z2193,Z2193⟩,⟨Z3101,Z7747,Z3101,Z3101⟩⟩,⟨⟨Z739,Z5455,Z739,Z739⟩,⟨(R u32 Z1575 32),(R (R (R (R Z6812 u52 52) u68 68) u83 83) u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2344,(R (R (R Z7356 u52 52) u75 75) u116 116),Z2344,Z2344⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z1102,Z6098,Z1102,Z1102⟩,⟨(R u99 Z1846 99),Z6951,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2508 113),(R Z7499 u83 83),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3762⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z6346,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2039 48),(R (R (R Z7089 u52 52) u71 71) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2869 119),(R (R (R Z7622 u52 52) u83 83) u116 116),(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z4910⟩⟩⟩,⟨⟨⟨⟨Z263,Z4961,Z263,Z263⟩,⟨Z1338,(R Z6422 u83 83),Z1338,Z1338⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7149 u71 71),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7662,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z5196,(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨Z1497,Z6678,Z1497,Z1497⟩,⟨(R u48 Z2259 48),Z7271,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3150,(R (R Z7803 u52 52) u116 116),Z3150,Z3150⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5887,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1631 32),(R Z6860 u68 68),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2387 112),(R Z7395 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3454⟩,⟨⟨Z1138,(R Z6182 u83 83),Z1138,Z1138⟩,⟨Z1932,Z6980,Z1932,Z1932⟩,⟨(R u113 Z2725 113),Z7529,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3878⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5065,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1362,Z6466,Z1362,Z1362⟩,⟨Z2145,(R Z7178 u75 75),Z2145,Z2145⟩,⟨Z2994,Z7687,Z2994,Z2994⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5260,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1513,(R Z6754 u68 68),Z1513,Z1513⟩,⟨Z2304,(R Z7300 u75 75),Z2304,Z2304⟩,⟨Z3182,Z7831,Z3182,Z3182⟩⟩,⟨⟨Z989,(R (R (R Z6006 u52 52) u68 68) u116 116),Z989,Z989⟩,⟨(R u96 Z1654 96),(R Z6893 u71 71),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2430 112),(R (R Z7428 u52 52) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3614⟩,⟨⟨(R u119 Z1189 119),(R Z6239 u75 75),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1959,(R (R Z7010 u52 52) u116 116),Z1959,Z1959⟩,⟨Z2773,Z7566,Z2773,Z2773⟩,Z4751⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z5097,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u32 Z1419 32),(R (R Z6546 u52 52) u116 116),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2172,Z7214,Z2172,Z2172⟩,⟨Z3038,Z7715,Z3038,Z3038⟩⟩,⟨⟨Z706,Z5304,Z706,Z706⟩,⟨(R u96 Z1546 96),(R (R (R Z6787 u52 52) u68 68) u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2332,(R Z7332 u75 75),Z2332,Z2332⟩,(R u119 Z3248 119)⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6062,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6919 u75 75) u83 83),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2472 112),Z7471,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3684⟩,⟨⟨(R u96 Z1242 96),Z6302,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z1999 u35 35),Z7030,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u119 Z2828 119),(R Z7595 u83 83),(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z4802⟩⟩,⟨⟨⟨Z518,Z5144,Z518,Z518⟩,⟨(R u96 Z1458 96),(R (R Z6632 u52 52) u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2212,Z7238,Z2212,Z2212⟩,⟨Z3108,Z7753,Z3108,Z3108⟩⟩,⟨⟨Z766,Z5537,Z766,Z766⟩,⟨(R u32 Z1580 32),(R Z6821 u68 68),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2349 48),(R Z7361 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3335⟩,⟨⟨Z1114,(R Z6114 u71 71),Z1114,Z1114⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6957,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2554 113),Z7504,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3787⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z6358,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2047 48),(R Z7107 u71 71),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2921 113),(R Z7631 u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4921⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4992,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1343,(R (R (R Z6428 u52 52) u83 83) u116 116),Z1343,Z1343⟩,⟨Z2121,(R Z7155 u71 71),Z2121,Z2121⟩,⟨Z2978,(R (R Z7667 u52 52) u116 116),Z2978,Z2978⟩⟩,⟨⟨Z621,Z5213,Z621,Z621⟩,⟨Z1501,(R Z6724 u68 68),Z1501,Z1501⟩,⟨(R u112 Z2273 112),Z7276,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3154,Z7810,Z3154,Z3154⟩⟩,⟨⟨Z920,(R Z5954 u68 68),Z920,Z920⟩,⟨(R u32 Z1638 32),(R Z6864 u68 68),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2401,Z7404,Z2401,Z2401⟩,Z3510⟩,⟨⟨Z1143,Z6190,Z1143,Z1143⟩,⟨Z1942,Z6985,Z1942,Z1942⟩,⟨Z2754,Z7543,Z2754,Z2754⟩,Z3882⟩⟩,⟨⟨⟨Z353,Z5069,Z353,Z353⟩,⟨Z1375,Z6482,Z1375,Z1375⟩,⟨Z2153,(R Z7185 u75 75),Z2153,Z2153⟩,⟨Z2998,Z7692,Z2998,Z2998⟩⟩,⟨⟨Z671,Z5264,Z671,Z671⟩,⟨Z1517,(R Z6759 u68 68),Z1517,Z1517⟩,⟨Z2310,(R Z7308 u75 75),Z2310,Z2310⟩,⟨Z3192,(R (R Z7836 u52 52) u116 116),Z3192,Z3192⟩⟩,⟨⟨Z1001,(R Z6021 u68 68),Z1001,Z1001⟩,⟨Z1712,(R Z6898 u71 71),Z1712,Z1712⟩,⟨(R u112 Z2435 112),(R (R Z7438 u52 52) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3618⟩,⟨⟨(R u32 Z1212 32),(R Z6254 u75 75),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1966,Z7015,Z1966,Z1966⟩,⟨Z2777,(R Z7573 u83 83),Z2777,Z2777⟩,Z4761⟩⟩,⟨⟨⟨Z475,Z5107,Z475,Z475⟩,⟨(R u32 Z1430 32),Z6562,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2182,(R Z7220 u83 83),Z2182,Z2182⟩,⟨(R Z3049 u115 115),(R (R Z7721 u52 52) u116 116),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z720,Z5345,Z720,Z720⟩,⟨(R u96 Z1556 96),(R Z6795 u68 68),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2336,(R (R (R Z7337 u52 52) u75 75) u116 116),Z2336,Z2336⟩,(R u119 Z3254 119)⟩,⟨⟨(R Z1090 u81 81),Z6074,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u99 (R u67 Z1809 67) 99),(R (R (R Z6926 u52 52) u75 75) u116 116),(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,⟨(R u112 Z2477 112),(R (R Z7477 u52 52) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3716⟩,⟨⟨Z1254,Z6322,Z1254,Z1254⟩,⟨(R u119 (R u99 Z2009 99) 119),(R Z7046 u71 71),(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R (R Z7612 u52 52) u83 83) u116 116),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z4839⟩⟩,⟨⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5152,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1476,Z6646,Z1476,Z1476⟩,⟨(R u99 Z2223 99),Z7245,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R Z7758 u52 52) u116 116),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z5658,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R u96 Z1600 96),(R Z6828 u68 68),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2359 48),(R Z7374 u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3393⟩,⟨⟨Z1122,(R Z6130 u71 71),Z1122,Z1122⟩,⟨Z1905,(R Z6964 u83 83),Z1905,Z1905⟩,⟨(R u113 Z2558 113),Z7509,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3831⟩,⟨⟨Z1312,(R (R Z6378 u52 52) u116 116),Z1312,Z1312⟩,⟨(R u112 Z2061 112),(R (R (R Z7112 u52 52) u71 71) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2930 113),(R (R Z7637 u52 52) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4930⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30830 ok30830)
