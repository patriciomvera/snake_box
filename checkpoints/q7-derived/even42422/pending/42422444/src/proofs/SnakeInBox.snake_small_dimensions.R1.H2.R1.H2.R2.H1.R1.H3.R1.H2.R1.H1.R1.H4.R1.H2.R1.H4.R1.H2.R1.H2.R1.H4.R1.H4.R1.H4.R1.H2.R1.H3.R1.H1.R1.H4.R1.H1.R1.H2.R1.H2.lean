import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s27266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7600896311467144855576) (lf 57349) (lf 57349)) (node (lf 57728185999399) (lf 90168610816026) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436465229) (lf 8781596013080202592270) (lf 5436465229) (lf 5436465229)) (lf 1144052310303523002)) (node (node (lf 122891) (lf 7600815249972386922526) (lf 122891) (lf 122891)) (node (lf 11879702673) (lf 9224002615577585745928) (lf 11879702673) (lf 11879702673)) (node (lf 8191327264458147414166) (lf 9076870022348193775636) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375389)) (node (node (lf 46732801155093) (lf 7896044225443127574568) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416524441) (lf 74774576168968) (lf 12416524441) (lf 12416524441)) (node (lf 17114587355) (lf 115455700910106) (lf 17114587355) (lf 17114587355)) (lf 3514795)) (node (node (lf 10404369013426501148682) (lf 891801246032773128) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1450145) (lf 8781541968785162420236) (lf 1450145) (lf 1450145)) (node (lf 140203907735727) (lf 1107994367903711282) (lf 140203907735727) (lf 140203907735727)) (lf 7895909108658213191704))) (node (node (node (lf 1543577607) (lf 9298086838244058185752) (lf 1543577607) (lf 1543577607)) (node (lf 828759099802157192) (lf 90170758856740) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 50033618231379) (lf 675621311321653268) (lf 50033618231379) (lf 50033618231379)) (lf 9445881518900173848766)) (node (node (lf 112711552868493) (lf 8043591150937750011934) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987412517) (lf 666607514997129224) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711885013) (lf 747680008495218710) (lf 16711885013) (lf 16711885013)) (lf 3457325)) (node (node (lf 117110136348821) (lf 7600869301964008489006) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074925) (lf 6124985642184786214924) (lf 4094074925) (lf 4094074925)) (node (lf 2105567) (lf 945846087204618276) (lf 2105567) (lf 2105567)) (lf 3449251)) (node (node (lf 86441664369572614550798350) (lf 747686058225090572) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 113812943986823) (lf 6051198666989325418510) (lf 113812943986823) (lf 113812943986823)) (node (lf 137455464243410) (lf 1107994367903989830) (lf 137455464243410) (lf 137455464243410)) (lf 9297870665461944008728))) (node (node (node (lf 11208417415) (lf 9150296715071022415900) (lf 11208417415) (lf 11208417415)) (node (lf 11611185293) (lf 10805477426) (lf 11611185293) (lf 11611185293)) (node (lf 12544308438262509879316) (lf 738671706104954900) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3285391)) (node (node (lf 87420906365067) (lf 8043699237328807100446) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339772698647) (lf 747672307484540936) (lf 31339772698647) (lf 31339772698647)) (node (lf 137453853442267) (lf 9076743922658138800150) (lf 137453853442267) (lf 137453853442267)) (lf 3440961)) (node (node (lf 10256777044239291965446) (lf 8043708256622689763380) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564735) (lf 9076473701182937939980) (lf 1564735) (lf 1564735)) (node (lf 958501) (lf 9224317882944665042980) (lf 958501) (lf 958501)) (lf 7895891089861657165840)) (node (node (lf 29139809902597) (lf 88520215904270) (lf 29139809902597) (lf 29139809902597)) (node (lf 972891882211819656) (lf 945833992576516110) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140204310323415) (lf 135247850012776) (lf 140204310323415) (lf 140204310323415)) (lf 9371702677753190219800))) (node (node (node (lf 79791760605864921497911300) (lf 8043618171436002656284) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403519221927) (lf 137449758998632) (lf 131403519221927) (lf 131403519221927)) (node (lf 65426780905495) (lf 81371645493268) (lf 65426780905495) (lf 65426780905495)) (lf 3293455)) (node (node (lf 97316511015049) (lf 9150368779262130241576) (lf 97316511015049) (lf 97316511015049)) (node (lf 1107986675685179542) (lf 9224119709167897591816) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832804045) (lf 1107975676205760538) (lf 14832804045) (lf 14832804045)) (lf 3162451)) (node (node (lf 7969714099905612644488) (lf 9150566947541339553850) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17114325167) (lf 9076536751577721241612) (lf 17114325167) (lf 17114325167)) (node (lf 16980517037) (lf 891803993469665318) (lf 16980517037) (lf 16980517037)) (lf 7379481334988652527632)) (node (node (lf 1324087979945549830) (lf 891801246838079508) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 7449731143) (lf 7748380186566983991310) (lf 7449731143) (lf 7449731143)) (lf 1153058410315055288) (lf 6715425574329711493144)))) (node (node (node (node (lf 1138823) (lf 7822320290746845429784) (lf 1138823) (lf 1138823)) (node (lf 97318121824421) (lf 108862456250394) (lf 97318121824421) (lf 97318121824421)) (node (lf 7583965201) (lf 1071934784022577166) (lf 7583965201) (lf 7583965201)) (lf 1153060609606779068)) (node (node (lf 1171595) (lf 9150341752166807830558) (lf 1171595) (lf 1171595)) (node (lf 16174686381) (lf 6124958618387998687240) (lf 16174686381) (lf 16174686381)) (node (lf 9076798001593970114710) (lf 738672804676976662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490077)) (node (node (lf 46732801122309) (lf 8043681228427855724584) (lf 46732801122309) (lf 46732801122309)) (node (lf 33539064487963) (lf 1125974681821544456) (lf 33539064487963) (lf 33539064487963)) (node (lf 14967038111) (lf 130849669234714) (lf 14967038111) (lf 14967038111)) (lf 3285391)) (node (node (lf 85837127537679366701088780) (lf 88519813791752) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1671368) (lf 945832894541742092) (lf 1671368) (lf 1671368)) (node (lf 1144046262788341966) (lf 1108000964973576242) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 6420178589958019465240))) (node (node (node (lf 2617368583) (lf 8855401009271242670104) (lf 2617368583) (lf 2617368583)) (node (lf 102266259734666) (lf 1107975679092113444) (lf 102266259734666) (lf 102266259734666)) (node (lf 185823505596499) (lf 8781325800401094754324) (lf 185823505596499) (lf 185823505596499)) (lf 1056889)) (node (node (lf 918828891648401546) (lf 8855256897381701435422) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93091568025198314593222676) (lf 666607519426314248) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16711884953) (lf 891795194289471510) (lf 16711884953) (lf 16711884953)) (lf 3195187)) (node (node (lf 954862087519248530) (lf 7822320302841473335342) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8389107757) (lf 666609717644263436) (lf 8389107757) (lf 8389107757)) (node (lf 2105565) (lf 1107975676205875236) (lf 2105565) (lf 2105565)) (lf 3244411)) (node (node (lf 999887088878010510) (lf 945844441829752844) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 963883583378350214) (lf 666610817961197582) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 8121131061) (lf 1126008766682005574) (lf 8121131061) (lf 8121131061)) (lf 6641584554839210524696))) (node (node (node (lf 1122313) (lf 7379454319987958022172) (lf 1122313) (lf 1122313)) (node (lf 1417357) (lf 1071965573770756166) (lf 1417357) (lf 1417357)) (node (lf 121510330785941) (lf 8781388850795878055956) (lf 121510330785941) (lf 121510330785941)) (lf 3350935)) (node (node (lf 6420178585566483398790) (lf 8855401012569777553438) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424633258007) (lf 7748371176069194350600) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241869909) (lf 1125982378402840598) (lf 6241869909) (lf 6241869909)) (lf 3260743)) (node (node (lf 6715326495144419672198) (lf 9150485880549023481910) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228309039) (lf 891789696731136012) (lf 4228309039) (lf 4228309039)) (node (lf 16577781959) (lf 1125990074984235044) (lf 16577781959) (lf 16577781959)) (lf 7600761199080276983824)) (node (node (lf 10773132750418941878276) (lf 1071945231530573838) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 181424653697034) (lf 1107963581577773070) (lf 181424653697034) (lf 181424653697034)) (node (lf 9372063017957968363734) (lf 9224480053213180903534) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 7895981166252251250712))) (node (node (node (lf 110512261177481) (lf 8043699236229295472668) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819226767) (lf 137449758998644) (lf 12819226767) (lf 12819226767)) (node (lf 119311441748167) (lf 891794097059708948) (lf 119311441748167) (lf 119311441748167)) (lf 3211543)) (node (node (lf 7674638256168252850316) (lf 7822230227550390878248) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655861) (lf 1071931485487251464) (lf 3825655861) (lf 3825655861)) (node (lf 14832738461) (lf 91266444738586) (lf 14832738461) (lf 14832738461)) (lf 3293523)) (node (node (lf 17044376608779) (lf 9371873840927309676616) (lf 17044376608779) (lf 17044376608779)) (node (lf 96718788214909369626001440) (lf 8781397853597086302220) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16913399980) (lf 9076743931454231822374) (lf 16913399980) (lf 16913399980)) (lf 7379517363785671557136)) (node (node (lf 100616656707719) (lf 1107974028952256532) (lf 100616656707719) (lf 100616656707719)) (node (lf 61028197523471) (lf 9076545759876487626766) (lf 61028197523471) (lf 61028197523471)) (lf 69827377979451) (lf 8043591147639215128600)))) (node (node (node (node (lf 872488965) (lf 9150485864056349065240) (lf 872488965) (lf 872488965)) (node (lf 101716168335497) (lf 10805477402) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027448465) (lf 1071934784425279502) (lf 14027448465) (lf 14027448465)) (lf 115457138711704186097745982)) (node (node (lf 42333143965709) (lf 7600842271570151194654) (lf 42333143965709) (lf 42333143965709)) (node (lf 32439284441139) (lf 639585920856735752) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901719) (lf 7305649325995941199894) (lf 8120901719) (lf 8120901719)) (lf 3227943)) (node (node (lf 99516071190675) (lf 9371846801737359360040) (lf 99516071190675) (lf 99516071190675)) (node (lf 11585104751533025091610) (lf 6124958620587021942796) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9371950412022486253726) (lf 7305658340891777351716) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3482023)) (node (node (lf 846764701413179532) (lf 666609719321985036) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 47834058006599) (lf 1071933684510949388) (lf 47834058006599) (lf 47834058006599)) (node (lf 1144045712428351662) (lf 137447141605426) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 7379409281792660979736))) (node (node (node (lf 4765048839) (lf 6198817663272125448220) (lf 4765048839) (lf 4765048839)) (node (lf 12483674250) (lf 91270270484518) (lf 12483674250) (lf 12483674250)) (node (lf 1089990970954121427) (lf 747678904554307604) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 2105593)) (node (node (lf 17043571204103) (lf 9297996769550045495326) (lf 17043571204103) (lf 17043571204103)) (node (lf 103366442524836) (lf 6124994647185017716744) (lf 103366442524836) (lf 103366442524836)) (node (lf 8255135827) (lf 82471157121046) (lf 8255135827) (lf 8255135827)) (lf 3326259)) (node (node (lf 30238650343447) (lf 8043708253324154880046) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107357) (lf 9224038646573628030988) (lf 12685107357) (lf 12685107357)) (node (lf 1777825) (lf 8781541981979301953572) (lf 1777825) (lf 1777825)) (lf 3441021)) (node (node (lf 270367) (lf 88520082227212) (lf 270367) (lf 270367)) (node (lf 1646665) (lf 7305586271203111387150) (lf 1646665) (lf 1646665)) (node (lf 7852433461) (lf 1126015363751673938) (lf 7852433461) (lf 7852433461)) (lf 7527028270378879615000))) (node (node (node (lf 40133315338245) (lf 6715425576528734748700) (lf 40133315338245) (lf 40133315338245)) (node (lf 11611185293) (lf 115459526393938) (lf 11611185293) (lf 11611185293)) (node (lf 990910679573217428) (lf 7305658332095684329492) (lf 990910679573217428) (lf 990910679573217428)) (lf 3514795)) (node (node (lf 7600842271574581174406) (lf 9371927861033094037534) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 101717107859607) (lf 9076536749378697986056) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 1125982378402938902) (lf 6241820701) (lf 6241820701)) (lf 3195211)) (node (node (lf 7896026205551489900678) (lf 8855401025763917086774) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819325111) (lf 1107962482066145292) (lf 12819325111) (lf 12819325111)) (node (lf 8121098345) (lf 1107975676206415908) (lf 8121098345) (lf 8121098345)) (lf 7526983229984559317008)) (node (node (lf 12080971941) (lf 81372517711892) (lf 12080971941) (lf 12080971941)) (node (lf 1495245659191222284) (lf 7305649321597894688782) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 9372063017957162926262) (lf 7379481339386699038744))) (node (node (node (lf 900812294115631238) (lf 9371927859933582409756) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 131404458746023) (lf 6051162634893771505672) (lf 131404458746023) (lf 131404458746023)) (node (lf 122609976631447) (lf 945837292588253204) (lf 122609976631447) (lf 122609976631447)) (lf 3326231)) (node (node (lf 14161191059) (lf 7600878305864728363048) (lf 14161191059) (lf 14161191059)) (node (lf 8120639513) (lf 891787499989942280) (lf 8120639513) (lf 8120639513)) (node (lf 8523604059) (lf 6979731482) (lf 8523604059) (lf 8523604059)) (lf 3359063)) (node (node (lf 50031738724379) (lf 725156514947497992) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564833) (lf 891789696731332620) (lf 1564833) (lf 1564833)) (node (lf 1957999) (lf 1125991174495862822) (lf 1957999) (lf 1957999)) (lf 8043708236831480463376)) (node (node (lf 819750800968704134) (lf 88520752775190) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 122609439662223) (lf 78072305303566) (lf 122609439662223) (lf 122609439662223)) (lf 1702428837122097210) (lf 7822239225953552613400)))) (node (node (node (node (lf 2483134469) (lf 7822347312344609701912) (lf 2483134469) (lf 2483134469)) (node (lf 828759099802173604) (lf 747687708901818404) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16174948553) (lf 1125977980356427790) (lf 16174948553) (lf 16174948553)) (lf 140204578824415)) (node (node (lf 112709673787531) (lf 6862999530218191224862) (lf 112709673787531) (lf 112709673787531)) (node (lf 168229171806259) (lf 9224011622776840503304) (lf 168229171806259) (lf 168229171806259)) (node (lf 14564384969) (lf 738672810045767702) (lf 14564384969) (lf 14564384969)) (lf 3506473)) (node (node (lf 117110136283283) (lf 8043744278822639026216) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548349) (lf 9076437672385918910476) (lf 1548349) (lf 1548349)) (node (lf 106390194915959185433296928) (lf 747687705881919524) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3309943)) (node (node (lf 1302559) (lf 76974471200780) (lf 1302559) (lf 1302559)) (node (lf 1468220762355195910) (lf 9076870017950147264524) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1153054011731607728) (lf 945864780378947654) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 7895918115857467949080))) (node (node (node (lf 13355786375) (lf 7526983236581629083676) (lf 13355786375) (lf 13355786375)) (node (lf 11879686309) (lf 108862456250418) (lf 11879686309) (lf 11879686309)) (node (lf 1089990970954113170) (lf 81371645296660) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 3219847)) (node (node (lf 43433863667727) (lf 7822320294045380313118) (lf 43433863667727) (lf 43433863667727)) (node (lf 846777897163456660) (lf 675614718681071624) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 138003542139091) (lf 891795197376643094) (lf 138003542139091) (lf 138003542139091)) (lf 3506491)) (node (node (lf 47832447049751) (lf 7896026217641687826484) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091061) (lf 7305586270103599759372) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 945846088681275428) (lf 1990887) (lf 1990887)) (lf 3383707)) (node (node (lf 1319069) (lf 725162012908371982) (lf 1319069) (lf 1319069)) (node (lf 14564270279) (lf 738668406630465550) (lf 14564270279) (lf 14564270279)) (node (lf 66528440148023) (lf 1126015363751772242) (lf 66528440148023) (lf 66528440148023)) (lf 8043537104443686584344))) (node (node (node (lf 22541666230281) (lf 8043591149838238384156) (lf 22541666230281) (lf 22541666230281)) (node (lf 11142328850567662002214) (lf 17247928424) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 65426781003847) (lf 891794094777843732) (lf 65426781003847) (lf 65426781003847)) (lf 3326217)) (node (node (lf 26939175854089) (lf 6715398561528040243240) (lf 26939175854089) (lf 26939175854089)) (node (lf 135801968320663) (lf 747672311913824264) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853205) (lf 945846087204503578) (lf 14832853205) (lf 14832853205)) (lf 3342667)) (node (node (lf 84626873552489231146975240) (lf 8043699252721969889338) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12819292335) (lf 7748371178268217606156) (lf 12819292335) (lf 12819292335)) (node (lf 66528037642281) (lf 91266444836902) (lf 66528037642281) (lf 66528037642281)) (lf 6715371526736136437776)) (node (node (lf 30239321546759) (lf 738671711406555156) (lf 30239321546759) (lf 30239321546759)) (node (lf 14832738445) (lf 738668411999256590) (lf 14832738445) (lf 14832738445)) (lf 113643749955258445950812216) (lf 8043564126041450856472))) (node (node (node (lf 1006739467) (lf 6715371534432717832222) (lf 1006739467) (lf 1006739467)) (node (lf 7583703081) (lf 630578721601978376) (lf 7583703081) (lf 7583703081)) (node (lf 135804653068487) (lf 81371645935636) (lf 135804653068487) (lf 135804653068487)) (lf 3244315)) (node (node (lf 29139004497941) (lf 9150404808059149271080) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622839) (lf 945830695518486536) (lf 16711622839) (lf 16711622839)) (node (lf 8523604047) (lf 108858631045146) (lf 8523604047) (lf 8523604047)) (lf 3408225)) (node (node (lf 50031738707979) (lf 88519813054472) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548449) (lf 76973598982156) (lf 1548449) (lf 1548449)) (node (lf 1648379043718479918) (lf 945864778902454322) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 6641530511643681980440)) (node (node (lf 1035927981531652230) (lf 88520753217558) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1071971074416623758) (lf 891790798524825614) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 139105067032763) (lf 9150404799263056248856))))) (node (node (node (node (node (lf 90117) (lf 7896044216647034552344) (lf 90117) (lf 90117)) (node (lf 57727112241161) (lf 141298250317850) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436448841) (lf 945833994858676238) (lf 5436448841) (lf 5436448841)) (lf 2072701)) (node (node (lf 221195) (lf 7822176178857304195102) (lf 221195) (lf 221195)) (node (lf 16174686383) (lf 5460875831733246869512) (lf 16174686383) (lf 16174686383)) (node (lf 9076798002144061571222) (lf 9224443974938138624020) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391773)) (node (node (lf 29139004465157) (lf 8043618178033072422952) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711622825) (lf 1107960283043528712) (lf 16711622825) (lf 16711622825)) (node (lf 14967070879) (lf 130849266532378) (lf 14967070879) (lf 14967070879)) (lf 3211631)) (node (node (lf 1286173) (lf 945844441561317384) (lf 1286173) (lf 1286173)) (node (lf 9445588753034933305504) (lf 891789699818504204) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 132507191861423) (lf 115455700910130) (lf 132507191861423) (lf 132507191861423)) (lf 8043483061248158040088))) (node (node (node (lf 2617319431) (lf 9371873814539030609944) (lf 2617319431) (lf 2617319431)) (node (lf 12550791341) (lf 141298250874916) (lf 12550791341) (lf 12550791341)) (node (lf 1522266157846528083) (lf 7305586274501646270484) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 2105473)) (node (node (lf 112711552966797) (lf 7379517371482252951582) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987412501) (lf 7748299118475156291592) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564368537) (lf 8781397859094644441110) (lf 14564368537) (lf 14564368537)) (lf 3506477)) (node (node (lf 810733705035423890) (lf 7600878309163263246382) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4094074909) (lf 666609714020384780) (lf 4094074909) (lf 4094074909)) (node (lf 1826977) (lf 90166933209124) (lf 1826977) (lf 1826977)) (lf 3187075)) (node (node (lf 105014031999119) (lf 88520081686540) (lf 105014031999119) (lf 105014031999119)) (node (lf 127008023060679) (lf 666610813532012558) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389599349) (lf 1126008766681907270) (lf 8389599349) (lf 8389599349)) (lf 9371657641756916432920))) (node (node (node (lf 13355901063) (lf 9297870667660967264284) (lf 13355901063) (lf 13355901063)) (node (lf 1417381) (lf 135250735710258) (lf 1417381) (lf 1417381)) (node (lf 12544308438262711230484) (lf 7305649324896429572116) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3293443)) (node (node (lf 96216999387271) (lf 7896134291938117009438) (lf 96216999387271) (lf 96216999387271)) (node (lf 34638307680279) (lf 6125057697579801018376) (lf 34638307680279) (lf 34638307680279)) (node (lf 137453719216338) (lf 1071939182069088278) (lf 137453719216338) (lf 137453719216338)) (lf 3506497)) (node (node (lf 87421443301523) (lf 7379535399074901999670) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228341815) (lf 738667307118837772) (lf 4228341815) (lf 4228341815)) (node (lf 16577847527) (lf 1071946878650482724) (lf 16577847527) (lf 16577847527)) (lf 5829873768000938803216)) (node (node (lf 3557105701) (lf 891801246435426318) (lf 3557105701) (lf 3557105701)) (node (lf 6107553803) (lf 78072305106958) (lf 6107553803) (lf 6107553803)) (node (lf 140204310323383) (lf 137447141703784) (lf 140204310323383) (lf 140204310323383)) (lf 6420241640352802766872))) (node (node (node (lf 79791760605869319544422404) (lf 9150422815860589019164) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12819226791) (lf 130852689182830) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151174) (lf 1107966880112853012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3457297)) (node (node (lf 114908697059465) (lf 6715425583125804515368) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651826838) (lf 891787497708077064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353237) (lf 1125990074983677978) (lf 16980353237) (lf 16980353237)) (lf 3195219)) (node (node (lf 7969822190145161576596) (lf 9298140900131284402234) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325151) (lf 9224110704167666089996) (lf 17114325151) (lf 17114325151)) (node (lf 16174915757) (lf 945847188192903206) (lf 16174915757) (lf 16174915757)) (lf 7600842263873569800208)) (node (node (lf 1324087980348203014) (lf 945844442366623764) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 5302181903) (lf 747675610448707598) (lf 5302181903) (lf 5302181903)) (lf 140754200232120) (lf 7379508360984463310872)))) (node (node (node (node (lf 1204359) (lf 7896107267041817853976) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 115459526115354) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027448525) (lf 78073111052302) (lf 14027448525) (lf 14027448525)) (lf 2089087)) (node (node (lf 15944059559941) (lf 7379472335485979164702) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879653521) (lf 639585917232857096) (lf 11879653521) (lf 11879653521)) (node (lf 1777753) (lf 1107967979624284182) (lf 1777753) (lf 1777753)) (lf 3490079)) (node (node (lf 10182981059645284720644) (lf 8855337967672552390696) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 67623924949019) (lf 5460875833932270125068) (lf 67623924949019) (lf 67623924949019)) (node (lf 17114587343) (lf 1108016358136594458) (lf 17114587343) (lf 17114587343)) (lf 3309935)) (node (node (lf 85837127663781805736230924) (lf 1107974028146950152) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1736904) (lf 945832895347048460) (lf 1736904) (lf 1736904)) (node (lf 1144046262788341934) (lf 130849266532402) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 6641539518842936737816))) (node (node (node (lf 4764852231) (lf 9150548914451132366872) (lf 4764852231) (lf 4764852231)) (node (lf 12483674284) (lf 91270270042150) (lf 12483674284) (lf 12483674284)) (node (lf 120410953392339) (lf 675621315750838292) (lf 120410953392339) (lf 120410953392339)) (lf 1056881)) (node (node (lf 918828892453707914) (lf 9150404802561591132190) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101716973625493) (lf 9076464691784659927048) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 945838390623223830) (lf 1794139) (lf 1794139)) (lf 3227955)) (node (node (lf 954862087519273109) (lf 7896107279136445759534) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8389107741) (lf 8781316788803793485836) (lf 8389107741) (lf 8389107741)) (node (lf 1810593) (lf 1125990074983792676) (lf 1810593) (lf 1810593)) (lf 3277179)) (node (node (lf 999903581619609750) (lf 1157540562351046668) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1035941177416278150) (lf 9224038647673139658766) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66528305913909) (lf 1071972167417921618) (lf 66528305913909) (lf 66528305913909)) (lf 6715371531134182948888))) (node (node (node (lf 13745036271623) (lf 7600815248872875294748) (lf 13745036271623) (lf 13745036271623)) (node (lf 11879686309) (lf 108862456627270) (lf 11879686309) (lf 11879686309)) (node (lf 14295916693) (lf 738671710534139924) (lf 14295916693) (lf 14295916693)) (lf 3416479)) (node (node (lf 7600770206283894702214) (lf 9371909846634584522782) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638307581975) (lf 738665112659066888) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869853) (lf 1071939182471790614) (lf 6241869853) (lf 6241869853)) (lf 3293511)) (node (node (lf 7895918115861830975622) (lf 7896134305132256542774) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341879) (lf 76972793479180) (lf 8523341879) (lf 8523341879)) (node (lf 16577781927) (lf 1071946879053185060) (lf 16577781927) (lf 16577781927)) (lf 8043483056850111528976)) (node (node (lf 99517413531813) (lf 88520216444942) (lf 99517413531813) (lf 99517413531813)) (node (lf 181425459003402) (lf 1125977980355690510) (lf 181425459003402) (lf 181425459003402)) (node (lf 9372063017957968363702) (lf 1126035154961088628) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 6641611576436974796824))) (node (node (node (lf 110512261243017) (lf 8043735265026314502172) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040583343) (lf 5239505895649074839560) (lf 16040583343) (lf 16040583343)) (node (lf 135804250415303) (lf 8781541973183208931348) (lf 135804250415303) (lf 135804250415303)) (lf 3227927)) (node (node (lf 7674638256168252850312) (lf 7896017203845363302440) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825655833) (lf 74774575726600) (lf 3825655833) (lf 3825655833)) (node (lf 16980353181) (lf 91267250044954) (lf 16980353181) (lf 16980353181)) (lf 3342675)) (node (node (lf 32437673631771) (lf 9150539933640156676168) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564861) (lf 747674511742386188) (lf 1564861) (lf 1564861)) (node (lf 16107798700) (lf 1071947978162110502) (lf 16107798700) (lf 16107798700)) (lf 7896026197850478526480)) (node (node (lf 127005875314855) (lf 88520752578582) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405666967751) (lf 9224119712466432475150) (lf 131405666967751) (lf 131405666967751)) (lf 68727731871803) (lf 6863008534118911098904)))) (node (node (node (node (lf 1409359877) (lf 9298059816646293913624) (lf 1409359877) (lf 1409359877)) (node (lf 97318121808009) (lf 17247928346) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027432137) (lf 9076870019049658892302) (lf 14027432137) (lf 14027432137)) (lf 115457138711701987074490430)) (node (node (lf 42333143932933) (lf 7895990176750040891422) (lf 42333143932933) (lf 42333143932933)) (node (lf 1378133375436881971) (lf 8781289765007005958152) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8120901717) (lf 7748371183765775745046) (lf 8120901717) (lf 8120901717)) (lf 3260711)) (node (node (lf 117108257235091) (lf 7822347321140702724136) (lf 117108257235091) (lf 117108257235091)) (node (lf 16845873339) (lf 639588116256112652) (lf 16845873339) (lf 16845873339)) (node (lf 778333) (lf 7748380198661611896868) (lf 778333) (lf 778333)) (lf 3211639)) (node (node (lf 990879889489035404) (lf 1157506477490077708) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 47834057990151) (lf 76973599424524) (lf 47834057990151) (lf 47834057990151)) (node (lf 1974385) (lf 130849669234738) (lf 1974385) (lf 1974385)) (lf 7526983234382605828120))) (node (node (node (lf 9597689991) (lf 6641539521041959993372) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 1071947981584711718) (lf 1417261) (lf 1417261)) (node (lf 981902380739747986) (lf 81367216111636) (lf 981902380739747986) (lf 981902380739747986)) (lf 2105585)) (node (node (lf 25840603766799) (lf 9371783745845017919518) (lf 25840603766799) (lf 25840603766799)) (node (lf 103366442524820) (lf 675614714251886600) (lf 103366442524820) (lf 103366442524820)) (node (lf 6107586587) (lf 1107967979624480790) (lf 6107586587) (lf 6107586587)) (lf 3391797)) (node (node (lf 47830836387863) (lf 8855364992568851546158) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091067) (lf 6051207673089068548108) (lf 16980091067) (lf 16980091067)) (node (lf 2105553) (lf 891802893958037540) (lf 2105553) (lf 2105553)) (lf 3473789)) (node (node (lf 270361) (lf 141296640360460) (lf 270361) (lf 270361)) (node (lf 57729259986953) (lf 675618016410648590) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023543) (lf 1071972167820623954) (lf 2023543) (lf 2023543)) (lf 7600815246673852039192))) (node (node (node (lf 22541666164741) (lf 6862999529118679597084) (lf 22541666164741) (lf 22541666164741)) (node (lf 1433647) (lf 1108000967859552338) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 747678908983590932) (lf 1761367) (lf 1761367)) (lf 3383707)) (node (node (lf 7600842271574514024582) (lf 7379472340983537303592) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 135802102669479) (lf 9224110701968642834440) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369933) (lf 747687700647411738) (lf 8389369933) (lf 8389369933)) (lf 3244363)) (node (node (lf 7896026205551422750854) (lf 9150548930943806783542) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819325103) (lf 6125057699778824273932) (lf 12819325103) (lf 12819325103)) (node (lf 7584161865) (lf 1125990074984333348) (lf 7584161865) (lf 7584161865)) (lf 7600770206279531741200)) (node (node (lf 12081004709) (lf 141297176494100) (lf 12081004709) (lf 12081004709)) (node (lf 1712333) (lf 7748371179367729233934) (lf 1712333) (lf 1712333)) (lf 9372058511608756486326) (lf 7600842268271616311320))) (node (node (node (lf 900812294652502150) (lf 6346436652957855711262) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403384938639) (lf 6124949611188743929864) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116164807) (lf 945837293393559572) (lf 135804116164807) (lf 135804116164807)) (lf 3408153)) (node (node (lf 14161207443) (lf 7822239234749645635624) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 891787500795248648) (lf 12416639157) (lf 12416639157)) (node (lf 6376087583) (lf 7785037850) (lf 6376087583) (lf 6376087583)) (lf 3424599)) (node (node (lf 32437673615371) (lf 725157614459142152) (lf 32437673615371) (lf 32437673615371)) (node (lf 2105535) (lf 945832893065084940) (lf 2105535) (lf 2105535)) (node (lf 69826572574799) (lf 1071947978564812838) (lf 69826572574799) (lf 69826572574799)) (lf 5829873772398985314328)) (node (node (lf 1035927981531660455) (lf 891801246972297238) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 131405532684431) (lf 78073110609934) (lf 131405532684431) (lf 131405532684431)) (lf 1702429936633724986) (lf 7896026202248525037592)))) (node (node (node (node (lf 2483200005) (lf 7896134288639582126104) (lf 2483200005) (lf 2483200005)) (node (lf 792726454291169416) (lf 90170758414372) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027399313) (lf 9224480000436622770190) (lf 14027399313) (lf 14027399313)) (lf 140204578824383)) (node (node (lf 95118293049483) (lf 7379508364282998194206) (lf 95118293049483) (lf 95118293049483)) (node (lf 1482805) (lf 5534689829625983565832) (lf 1482805) (lf 1482805)) (node (lf 16711885015) (lf 9076536757075279380502) (lf 16711885015) (lf 16711885015)) (lf 3375405)) (node (node (lf 99516339658901) (lf 9150548923247225389096) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094124085) (lf 5534689831825006821388) (lf 4094124085) (lf 4094124085)) (node (lf 1827037) (lf 9076545771971115532324) (lf 1827037) (lf 1827037)) (lf 3342711)) (node (node (lf 17044242358287) (lf 141296639623180) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468220762757849094) (lf 1107962482066882572) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16846348531) (lf 945864781184254022) (lf 16846348531) (lf 16846348531)) (lf 8043492068447412797464))) (node (node (node (lf 10134610055) (lf 7600770212876601507868) (lf 10134610055) (lf 10134610055)) (node (lf 11879686285) (lf 115459526115378) (lf 11879686285) (lf 11879686285)) (node (lf 1744981) (lf 1107966880112656404) (lf 1744981) (lf 1744981)) (lf 3227907)) (node (node (lf 81605370651179753903570950) (lf 7896107270340352737310) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1499191) (lf 9076473698983914684424) (lf 1499191) (lf 1499191)) (node (lf 138003676356819) (lf 9076689879462610255894) (lf 138003676356819) (lf 138003676356819)) (lf 3350935)) (node (node (lf 10256632915856673923078) (lf 8043618184630142189620) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12684992669) (lf 7748308127873434304524) (lf 12684992669) (lf 12684992669)) (node (lf 1982694) (lf 8781596025174830497828) (lf 1982694) (lf 1982694)) (lf 3473791)) (node (node (lf 1319065) (lf 88520215707662) (lf 1319065) (lf 1319065)) (node (lf 13490512009) (lf 747675606019424270) (lf 13490512009) (lf 13490512009)) (node (lf 69826975031351) (lf 130849669234792) (lf 69826975031351) (lf 69826975031351)) (lf 8855193843688383250456))) (node (node (node (lf 40133852274697) (lf 9150395794262824747036) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702695) (lf 135247849914401) (lf 11879702695) (lf 11879702695)) (node (lf 47834326425623) (lf 945837291111596052) (lf 47834326425623) (lf 47834326425623)) (lf 3244301)) (node (node (lf 44531361898505) (lf 7379481348182792060968) (lf 44531361898505) (lf 44531361898505)) (node (lf 855785096552431766) (lf 8781397851398063046664) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832853197) (lf 90166933094426) (lf 14832853197) (lf 14832853197)) (lf 3391821)) (node (node (lf 84628054252200188107194376) (lf 9298077849736501100602) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292319) (lf 738667311682322444) (lf 12819292319) (lf 12819292319)) (node (lf 62129453998121) (lf 91267250143270) (lf 62129453998121) (lf 62129453998121)) (lf 7379454313390888255504)) (node (node (lf 10846928735012546469894) (lf 1157515274120101908) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1679501) (lf 9076536752677232869390) (lf 1679501) (lf 1679501)) (lf 140754200477912) (lf 9150368770466037219352))) (node (node (node (lf 1812045835) (lf 6862945487022662680606) (lf 1812045835) (lf 1812045835)) (node (lf 7583703057) (lf 8781280757807751200776) (lf 7583703057) (lf 7583703057)) (node (lf 122609976533143) (lf 1107966880113295380) (lf 122609976533143) (lf 122609976533143)) (lf 3277083)) (node (node (lf 46731190542357) (lf 7379535391378320605224) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622761) (lf 8781596009781667708936) (lf 12416622761) (lf 12416622761)) (node (lf 8523603999) (lf 1071965570347876378) (lf 8523603999) (lf 8523603999)) (lf 3440993)) (node (node (lf 10404224882845128286218) (lf 738678858701897736) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1515697) (lf 1107962482066341900) (lf 1515697) (lf 1515697)) (node (lf 1648386740299874350) (lf 108858631045170) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 6715317487938654404632)) (node (node (lf 1384489) (lf 141297311350806) (lf 1384489) (lf 1384489)) (node (lf 1071978771065200782) (lf 891790799330131982) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 140204578857147) (lf 9297978751853001097240))))) (node (node (node (node (node (lf 90119) (lf 8043618169236979400728) (lf 90119) (lf 90119)) (node (lf 57727112224777) (lf 91270269943834) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965261) (lf 9076743918260092289038) (lf 7583965261) (lf 7583965261)) (lf 114852675792889672658288700)) (node (node (lf 9597722763) (lf 7895963155152276619294) (lf 9597722763) (lf 9597722763)) (node (lf 11879686313) (lf 5534662808028219293704) (lf 11879686313) (lf 11879686313)) (node (lf 9076770979996205891734) (lf 1107966880113393684) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3440925)) (node (node (lf 46731190509573) (lf 7822320299542938452008) (lf 46731190509573) (lf 46731190509573)) (node (lf 16711622809) (lf 1125974681821446152) (lf 16711622809) (lf 16711622809)) (node (lf 14967038159) (lf 7785480218) (lf 14967038159) (lf 14967038159)) (lf 3244399)) (node (node (lf 15944730714125) (lf 88519813693448) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295867593) (lf 9076689873965052117004) (lf 14295867593) (lf 14295867593)) (node (lf 140203773452463) (lf 1071972167417741362) (lf 140203773452463) (lf 140203773452463)) (lf 6198817661073102192664))) (node (node (node (lf 4764803079) (lf 7896161310237346398232) (lf 4764803079) (lf 4764803079)) (node (lf 12550774923) (lf 90170758955044) (lf 12550774923) (lf 12550774923)) (node (lf 185823237144659) (lf 7748308132271480815636) (lf 185823237144659) (lf 185823237144659)) (lf 1056895)) (node (node (lf 774704907479523466) (lf 7600878300367170224158) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 64324987297813) (lf 666607518621007880) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711885001) (lf 747680009300525078) (lf 16711885001) (lf 16711885001)) (lf 3359023)) (node (node (lf 954848893111279762) (lf 7896026214343152943150) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8389107765) (lf 7305577262904345001996) (lf 8389107765) (lf 8389107765)) (node (lf 1810649) (lf 1071946878650040356) (lf 1810649) (lf 1810649)) (lf 3195259)) (node (node (lf 122606218043535) (lf 76974471397388) (lf 122606218043535) (lf 122606218043535)) (node (lf 127007083520135) (lf 7748299121773691174926) (lf 127007083520135) (lf 127007083520135)) (node (lf 68727597867093) (lf 1071965570750857286) (lf 68727597867093) (lf 68727597867093)) (lf 6346436649659320827928))) (node (node (node (lf 13356032135) (lf 9371657643955939688476) (lf 13356032135) (lf 13356032135)) (node (lf 12684992653) (lf 945864784204152902) (lf 12684992653) (lf 12684992653)) (node (lf 14564368595) (lf 7748371182666264117268) (lf 14564368595) (lf 14564368595)) (lf 3318163)) (node (node (lf 113810124955787) (lf 8043708244528061857822) (lf 113810124955787) (lf 113810124955787)) (node (lf 30239992635415) (lf 738665109035188232) (lf 30239992635415) (lf 30239992635415)) (node (lf 137453853434066) (lf 82471157563414) (lf 137453853434066) (lf 137453853434066)) (lf 3211591)) (node (node (lf 118208171532435) (lf 7822320307239519846454) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228341791) (lf 747674506507796492) (lf 4228341791) (lf 4228341791)) (node (lf 16040911047) (lf 90167738957860) (lf 16040911047) (lf 16040911047)) (lf 6198808649475800924176)) (node (node (lf 2751766533) (lf 945844441963970574) (lf 2751766533) (lf 2751766533)) (node (lf 181425459019852) (lf 1071934784021938190) (lf 181425459019852) (lf 181425459019852)) (node (lf 140204310192311) (lf 1126035154961088616) (lf 140204310192311) (lf 140204310192311)) (lf 7379472332187444281368))) (node (node (node (lf 110510650499207) (lf 9297996768450533867548) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745419407) (lf 1108016361022341230) (lf 11745419407) (lf 11745419407)) (node (lf 103367511432038939215151126) (lf 1125981278890770452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178773)) (node (node (lf 114908697043081) (lf 7379508369780556333096) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107989974220062870) (lf 945830694041829384) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832803997) (lf 891803990382395418) (lf 14832803997) (lf 14832803997)) (lf 3227987)) (node (node (lf 7969822190145161576584) (lf 9371927876426256826426) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9371806279240076607646) (lf 7305658327697637818380) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980222125) (lf 8781596026274342125606) (lf 16980222125) (lf 16980222125)) (lf 8043564121643404345360)) (node (node (lf 100617059377319) (lf 88520618999828) (lf 100617059377319) (lf 100617059377319)) (node (lf 7449862223) (lf 8781397854696597929998) (lf 7449862223) (lf 7449862223)) (lf 2056315) (lf 7600869289869380583448)))) (node (node (node (node (lf 1204363) (lf 8043681219631762702360) (lf 1204363) (lf 1204363)) (node (lf 92919941079177) (lf 10805379098) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027448521) (lf 1107963581578412046) (lf 14027448521) (lf 14027448521)) (lf 69827243729007)) (node (node (lf 42332338626565) (lf 6715398556030482104350) (lf 42332338626565) (lf 42332338626565)) (node (lf 16174686377) (lf 7305550239107557474312) (lf 16174686377) (lf 16174686377)) (node (lf 5973401685) (lf 6125057705276382412822) (lf 5973401685) (lf 5973401685)) (lf 3309861)) (node (node (lf 10182981059645553156100) (lf 9150485872852442087464) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11585104751533025091634) (lf 639588114645499916) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14966972575) (lf 135247850012698) (lf 14966972575) (lf 14966972575)) (lf 3342703)) (node (node (lf 103914386137229) (lf 725157614727577612) (lf 103914386137229) (lf 103914386137229)) (node (lf 1736908) (lf 9076743917160580661260) (lf 1736908) (lf 1736908)) (node (lf 1080995317645164718) (lf 7785480242) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 6715326495137909162008))) (node (node (node (lf 2617434119) (lf 9371909843336049639448) (lf 2617434119) (lf 2617434119)) (node (lf 11678351498) (lf 891803996489564198) (lf 11678351498) (lf 11678351498)) (node (lf 118211795902611) (lf 9076473705580984451092) (lf 118211795902611) (lf 118211795902611)) (lf 2105599)) (node (node (lf 918828892453732493) (lf 9371765731446508404766) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 103915996881045) (lf 9224038644374604775432) (lf 103915996881045) (lf 103915996881045)) (node (lf 6241869851) (lf 82470351814678) (lf 6241869851) (lf 6241869851)) (lf 3277107)) (node (node (lf 1237015) (lf 8043681231726390607918) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 666609718449569804) (lf 12685107381) (lf 12685107381)) (node (lf 1777873) (lf 7748524313849688014884) (lf 1777873) (lf 1777873)) (lf 3309947)) (node (node (lf 999903581619609742) (lf 88520082128908) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1035945575462789254) (lf 6051207674188580175886) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8389566517) (lf 115456506396754) (lf 8389566517) (lf 8389566517)) (lf 6862945483724127797272))) (node (node (node (lf 13745036271621) (lf 8043537106642709839900) (lf 13745036271621) (lf 13745036271621)) (node (lf 103915460010125) (lf 1107994370789785670) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564368533) (lf 9076536755975767752724) (lf 14564368533) (lf 14564368533)) (lf 3449251)) (node (node (lf 7600842263877932630150) (lf 9150566932148176764958) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65425170161687) (lf 8781388844198808289288) (lf 65425170161687) (lf 65425170161687)) (node (lf 6241820749) (lf 9076870023447705403414) (lf 6241820749) (lf 6241820749)) (lf 3342663)) (node (node (lf 7896026205551489900690) (lf 8043708257722201391158) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8523341871) (lf 1071933684510310412) (lf 8523341871) (lf 8523341871)) (node (lf 15503777959) (lf 9076870031144286797860) (lf 15503777959) (lf 15503777959)) (lf 6715326490739862650896)) (node (node (lf 98967590600869) (lf 1107974028549603342) (lf 98967590600869) (lf 98967590600869)) (node (lf 181425459019786) (lf 6125057700878335901710) (lf 181425459019786) (lf 181425459019786)) (lf 9372063017957968232630) (lf 6715398552731947221016))) (node (node (node (lf 756688309946753158) (lf 9150566931048665137180) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 16040452239) (lf 5460866824533992112136) (lf 16040452239) (lf 16040452239)) (node (lf 122609976631495) (lf 891794097865015316) (lf 122609976631495) (lf 122609976631495)) (lf 3277079)) (node (node (lf 7674638256168252833928) (lf 8043591156435308150824) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639543) (lf 1107960283043086344) (lf 8120639543) (lf 8120639543)) (node (lf 1826911) (lf 1107976775717404698) (lf 1826911) (lf 1826911)) (lf 3391829)) (node (node (lf 50029859676187) (lf 9150548940839411433544) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564857) (lf 9076545758776975998988) (lf 1564857) (lf 1564857)) (node (lf 16913105068) (lf 91267250585638) (lf 16913105068) (lf 16913105068)) (lf 8043618164838932889616)) (node (node (lf 127004935774343) (lf 738678859641421846) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912858267791) (lf 891790796242960398) (lf 114912858267791) (lf 114912858267791)) (lf 69827243499579) (lf 7379517368183718068248)))) (node (node (node (node (lf 2483101701) (lf 9371846792941266337816) (lf 2483101701) (lf 2483101701)) (node (lf 101716168319113) (lf 135250735710234) (lf 101716168319113) (lf 101716168319113)) (node (lf 16174948557) (lf 9224443971639603740686) (lf 16174948557) (lf 16174948557)) (lf 140204578889967)) (node (node (lf 81000834017453136196747268) (lf 8043564129339985739806) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 168228903354419) (lf 639585921662042120) (lf 168228903354419) (lf 168228903354419)) (node (lf 8120901657) (lf 738672809240461334) (lf 8120901657) (lf 8120901657)) (lf 3309863)) (node (node (lf 99516339626131) (lf 9150512894450206359592) (lf 99516339626131) (lf 99516339626131)) (node (lf 16845889723) (lf 639588119879991308) (lf 16845889723) (lf 16845889723)) (node (lf 761945) (lf 747687705076613156) (lf 761945) (lf 761945)) (lf 3252619)) (node (node (lf 990895282853224596) (lf 725162012774154252) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1468220762757857351) (lf 1107962482066784268) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 13577380161131920359472) (lf 1108016358136594482) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 7600770210677578252312))) (node (node (node (lf 10134560903) (lf 6715326497336932417564) (lf 10134560903) (lf 10134560903)) (node (lf 11068316686594672459788) (lf 91270270582822) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1089988771796639890) (lf 81370839990292) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3162371)) (node (node (lf 43432789811215) (lf 7527172388865490616350) (lf 43432789811215) (lf 43432789811215)) (node (lf 101167217803412) (lf 675614717875765256) (lf 101167217803412) (lf 101167217803412)) (node (lf 67626072694811) (lf 1125982378402398230) (lf 67626072694811) (lf 67626072694811)) (lf 3424565)) (node (node (lf 47832447000599) (lf 9371873826633658515502) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 6124994649384040972300) (lf 12685058221) (lf 12685058221)) (node (lf 1712289) (lf 9076689887159191650340) (lf 1712289) (lf 1712289)) (lf 3506557)) (node (node (lf 270353) (lf 1107974028415385612) (lf 270353) (lf 270353)) (node (lf 12101532535098593320968) (lf 675618017215954958) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 69827109511255) (lf 9076870056433054236754) (lf 69827109511255) (lf 69827109511255)) (lf 7822176175558769311768))) (node (node (node (lf 40133852209157) (lf 7600869292068403839004) (lf 40133852209157) (lf 40133852209157)) (node (lf 34637770711055) (lf 130852689133672) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106587159) (lf 8781397857995132813332) (lf 48934106587159) (lf 48934106587159)) (lf 3178761)) (node (node (lf 1187857) (lf 7600833269868454576168) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 7305658325498614562824) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241755165) (lf 90163309215770) (lf 6241755165) (lf 6241755165)) (lf 3260747)) (node (node (lf 1253401) (lf 9371909859828724056118) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 738667308058443788) (lf 12819325087) (lf 12819325087)) (node (lf 7584161833) (lf 9224480012531250675748) (lf 7584161833) (lf 7584161833)) (lf 7895918111459421437968)) (node (node (lf 1368103) (lf 738671705165406228) (lf 1368103) (lf 1368103)) (node (lf 14027432077) (lf 738668411193950222) (lf 14027432077) (lf 14027432077)) (lf 66528440393833) (lf 7822203197156533583896))) (node (node (node (lf 900812294652559497) (lf 6420223629252828135454) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 131404458745999) (lf 630578717978099720) (lf 131404458745999) (lf 131404458745999)) (node (lf 118211661586583) (lf 9224317874148572020756) (lf 118211661586583) (lf 118211661586583)) (lf 3424537)) (node (node (lf 115458788458643) (lf 7896026211044618059816) (lf 115458788458643) (lf 115458788458643)) (node (lf 12416639145) (lf 9076689871766028861448) (lf 12416639145) (lf 12416639145)) (node (lf 6376054863) (lf 135247849472026) (lf 6376054863) (lf 6376054863)) (lf 3318163)) (node (node (lf 50029859659787) (lf 725160912994074632) (lf 50029859659787) (lf 50029859659787)) (node (lf 1548473) (lf 76972793675788) (lf 1548473) (lf 1548473)) (node (lf 69826572574767) (lf 1107976775718043686) (lf 69826572574767) (lf 69826572574767)) (lf 6198808653873847435288)) (node (node (lf 1035923583082487942) (lf 945844442500841494) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1071978771065200838) (lf 1107963581577969678) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 140204713140411) (lf 8043600154838469885976)))) (node (node (node (node (lf 1105927) (lf 8043708241229526974488) (lf 1105927) (lf 1105927)) (node (lf 828755251310133384) (lf 891802896977936420) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16174948497) (lf 6051207677487115059220) (lf 16174948497) (lf 16174948497)) (lf 9445881521099733975230)) (node (node (lf 112710479093899) (lf 7822230222052832739358) (lf 112710479093899) (lf 112710479093899)) (node (lf 33538661834773) (lf 6051198663690790535176) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564384921) (lf 9224110709665224228886) (lf 14564384921) (lf 14564384921)) (lf 3391789)) (node (node (lf 117108525703317) (lf 7822230229749414133804) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094124077) (lf 666609712409772044) (lf 4094124077) (lf 4094124077)) (node (lf 1827033) (lf 9224119724561060380708) (lf 1827033) (lf 1827033)) (lf 3408249)) (node (node (lf 34636696838159) (lf 738678858970333196) (lf 34636696838159) (lf 34636696838159)) (node (lf 118211393167559) (lf 1125976880844800012) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577880275) (lf 1071965570348154950) (lf 16577880275) (lf 16577880275)) (lf 8855148807692109463576))) (node (node (node (lf 11208351879) (lf 7895918118056491204636) (lf 11208351879) (lf 11208351879)) (node (lf 1450157) (lf 10805379122) (lf 1450157) (lf 1450157)) (node (lf 64327135158293) (lf 1125981278890573844) (lf 64327135158293) (lf 64327135158293)) (lf 3252619)) (node (node (lf 81605370723237347941498886) (lf 9150485867354883948574) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339772796967) (lf 9224047651573859532808) (lf 31339772796967) (lf 31339772796967)) (node (lf 122060556427474) (lf 945838392099880982) (lf 122060556427474) (lf 122060556427474)) (lf 3375425)) (node (node (lf 10256777031044749778950) (lf 7822320306140008218676) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16980091053) (lf 675616916899020812) (lf 16980091053) (lf 16980091053)) (node (lf 958569) (lf 945846089486581796) (lf 958569) (lf 958569)) (lf 5829855753602429288464)) (node (node (lf 1319057) (lf 738678859104550926) (lf 1319057) (lf 1319057)) (node (lf 14027399305) (lf 78068681228302) (lf 14027399305) (lf 14027399305)) (node (lf 1684412239320891446) (lf 1108016358136594536) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 9150341748868272947224))) (node (node (node (lf 40134926016521) (lf 7600878299267658596380) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702671) (lf 135250735710312) (lf 11879702671) (lf 11879702671)) (node (lf 65426781003799) (lf 81370840186900) (lf 65426781003799) (lf 65426781003799)) (lf 3211535)) (node (node (lf 82209907429036952849055752) (lf 7600842277067709333544) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1107989974287311014) (lf 747672312719130632) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16980353243) (lf 1071946878649925658) (lf 16980353243) (lf 16980353243)) (lf 3457357)) (node (node (lf 84122774184073) (lf 8043708259921224646714) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325175) (lf 8781388846397831544844) (lf 17114325175) (lf 17114325175)) (node (lf 66527500509225) (lf 891803992664358950) (lf 66527500509225) (lf 66527500509225)) (lf 7600815242275805528080)) (node (node (lf 1324087980348211239) (lf 747686058761961492) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1695823) (lf 9224110705267177717774) (lf 1695823) (lf 1695823)) (lf 140754200477880) (lf 9297942723055982067736))) (node (node (node (lf 106507) (lf 7379454321087469649950) (lf 106507) (lf 106507)) (node (lf 11879702701) (lf 630578722407284744) (lf 11879702701) (lf 11879702701)) (node (lf 135804116066455) (lf 1125981278891212820) (lf 135804116066455) (lf 135804116066455)) (lf 3293467)) (node (node (lf 29138736029701) (lf 7600896320263237877800) (lf 29138736029701) (lf 29138736029701)) (node (lf 12416622745) (lf 945830696323792904) (lf 12416622745) (lf 12416622745)) (node (lf 14967070935) (lf 108859436351514) (lf 14967070935) (lf 14967070935)) (lf 3473761)) (node (node (lf 10404368998033204142090) (lf 747686057956655112) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1515681) (lf 1125976880844259340) (lf 1515681) (lf 1515681)) (node (lf 132507192058063) (lf 1071965570347876402) (lf 132507192058063) (lf 132507192058063)) (lf 7379400274593406222360)) (node (node (lf 22542605918217) (lf 88520753315862) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125265038) (lf 9224263827654508593166) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1144052860663513306) (lf 9371765728147973521432))))) (node (node (node (node (node (lf 141837671120900) (lf 7600959361861928157208) (lf 141837671120900) (lf 141837671120900)) (node (lf 89464347826477860678565896) (lf 10804936730) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7583965257) (lf 9224317870850037137422) (lf 7583965257) (lf 7583965257)) (lf 14020102025498824769596)) (node (node (lf 1155211) (lf 8043537107742221467678) (lf 1155211) (lf 1155211)) (node (lf 11879686289) (lf 6051171642093026263048) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061472918) (lf 1125981278891311124) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3473693)) (node (node (lf 46732801187861) (lf 7896107275837910876200) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 1107960283043627016) (lf 1531963) (lf 1531963)) (node (lf 17114587351) (lf 135247849914394) (lf 17114587351) (lf 17114587351)) (lf 3260783)) (node (node (lf 85835946946058649289785356) (lf 1071945231127920648) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 14228750536) (lf 9224263826554996965388) (lf 14228750536) (lf 14228750536)) (node (lf 140203773255855) (lf 115456506216498) (lf 140203773255855) (lf 140203773255855)) (lf 6346391613663047041048))) (node (node (node (lf 1543626759) (lf 8043744270026546003992) (lf 1543626759) (lf 1543626759)) (node (lf 12550791307) (lf 141298250973220) (lf 12550791307) (lf 12550791307)) (node (lf 185823505580115) (lf 675621314945531924) (lf 185823505580115) (lf 185823505580115)) (lf 1056893)) (node (node (lf 918820095555379338) (lf 7896026205547059920926) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 93089501971846011145191444) (lf 8781316786604770230280) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564270233) (lf 9076545764274534137878) (lf 14564270233) (lf 14564270233)) (lf 3162419)) (node (node (lf 954862087250813074) (lf 7600959373956556062766) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4094009373) (lf 7748299120674179547148) (lf 4094009373) (lf 4094009373)) (node (lf 1810641) (lf 90167738515492) (lf 1810641) (lf 1810641)) (lf 3219847)) (node (node (lf 855771900802154638) (lf 891801246301208588) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1035945575865450695) (lf 666610817155891214) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 68727597867061) (lf 1107994367904088134) (lf 68727597867061) (lf 68727597867061)) (lf 6420223625954293252120))) (node (node (node (lf 7305658333200028598407) (lf 6420223628153316507676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1548461) (lf 108862456528966) (lf 1548461) (lf 1548461)) (node (lf 14832804051) (lf 738671709728833556) (lf 14832804051) (lf 14832804051)) (lf 3326211)) (node (node (lf 113811198828687) (lf 8043744273325080887326) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424633258023) (lf 7305649318299359805448) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 1107967979624923158) (lf 1810525) (lf 1810525)) (lf 3227975)) (node (node (lf 118209782210711) (lf 7896107283534492270646) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341883) (lf 76969169600524) (lf 8523341883) (lf 8523341883)) (node (lf 16040911015) (lf 1107975676206317604) (lf 16040911015) (lf 16040911015)) (lf 6641530507245635469328)) (node (node (lf 3557072901) (lf 88520216346638) (lf 3557072901) (lf 3557072901)) (node (lf 1486237360290627594) (lf 78073110413326) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 135805189939383) (lf 1108016358136643694) (lf 135805189939383) (lf 135805189939383)) (lf 7600833261072361553944))) (node (node (node (lf 110512261111943) (lf 9371783744745506291740) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040452263) (lf 135250735710324) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215052822) (lf 7748524305053594992660) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3277077)) (node (node (lf 7674566190327676371080) (lf 7600869298665473605672) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1515577) (lf 74773770420232) (lf 1515577) (lf 1515577)) (node (lf 16980353229) (lf 945847186716147738) (lf 16980353229) (lf 16980353229)) (lf 3277139)) (node (node (lf 7969822190145161560200) (lf 8855365006862502707272) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1056829) (lf 747674510937079820) (lf 1056829) (lf 1056829)) (node (lf 16913400012) (lf 945847188998209574) (lf 16913400012) (lf 16913400012)) (lf 7822230214356251344912)) (node (node (lf 96218610196615) (lf 88520619098132) (lf 96218610196615) (lf 96218610196615)) (node (lf 7449731087) (lf 747675611254013966) (lf 7449731087) (lf 7449731087)) (lf 69827377979483) (lf 7896017195049270280216)))) (node (node (node (node (lf 9799024774) (lf 8855337958876459368472) (lf 9799024774) (lf 9799024774)) (node (lf 97318121824393) (lf 130852689133594) (lf 97318121824393) (lf 97318121824393)) (node (lf 16174948559) (lf 1125977980356329486) (lf 16174948559) (lf 16174948559)) (lf 115457138711704186634616894)) (node (node (lf 24740957921293) (lf 7379481342685233922078) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686353) (lf 7748272096877392019464) (lf 16174686353) (lf 16174686353)) (node (lf 5973401673) (lf 738672805616582678) (lf 5973401673) (lf 5973401673)) (lf 3211559)) (node (node (lf 86321931657363) (lf 9298059825442386935848) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558541550665754) (lf 6051171644292049518604) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114587295) (lf 747687701452734500) (lf 17114587295) (lf 17114587295)) (lf 3457393)) (node (node (lf 121506572181645) (lf 725160913262510092) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 9224317869750525509644) (lf 1630279) (lf 1630279)) (node (lf 1144046262788145326) (lf 135247849914418) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 6862900447727854010392))) (node (node (node (lf 4764917767) (lf 9372062965723380514840) (lf 4764917767) (lf 4764917767)) (node (lf 12483657866) (lf 945847192018108454) (lf 12483657866) (lf 12483657866)) (node (lf 133605361377491) (lf 738671705165348884) (lf 133605361377491) (lf 133605361377491)) (lf 2105597)) (node (node (lf 1171471) (lf 9150422816960100646942) (lf 1171471) (lf 1171471)) (node (lf 846777897163456660) (lf 6051207670890045292552) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6376087579) (lf 1071939182068645910) (lf 6376087579) (lf 6376087579)) (lf 3309875)) (node (node (lf 17044108140551) (lf 9150485876150976970798) (lf 17044108140551) (lf 17044108140551)) (node (lf 12685107373) (lf 9076464693983683182604) (lf 12685107373) (lf 12685107373)) (node (lf 2105561) (lf 891802893152731172) (lf 2105561) (lf 2105561)) (lf 3416479)) (node (node (lf 8191210140627843072142) (lf 1071945231396356108) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1035945575865442438) (lf 6124994650483552600078) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 68727329169461) (lf 1108000964973756498) (lf 68727329169461) (lf 68727329169461)) (lf 7379454317788934766616))) (node (node (node (lf 22541129293829) (lf 7600842270470639566876) (lf 22541129293829) (lf 22541129293829)) (node (lf 12684992677) (lf 115459526295634) (lf 12684992677) (lf 12684992677)) (node (lf 14832803989) (lf 9224110708565712601108) (lf 14832803989) (lf 14832803989)) (lf 3482023)) (node (node (lf 7600842271574581174410) (lf 9298140884738121613342) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 65424633159703) (lf 738665113464373256) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369941) (lf 1107967979625021462) (lf 8389369941) (lf 8389369941)) (lf 3490121)) (node (node (lf 7896026202252887867526) (lf 9150512902146787754038) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523341855) (lf 76973598785548) (lf 8523341855) (lf 8523341855)) (node (lf 1108016365720617126) (lf 9224443983734231646244) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 7379409277394614468624)) (node (node (lf 11544101029) (lf 88520618360852) (lf 11544101029) (lf 11544101029)) (node (lf 1679437) (lf 738668407570071566) (lf 1679437) (lf 1679437)) (lf 9150697582724241866934) (lf 6862972505321892069400))) (node (node (node (lf 900803498022609030) (lf 9298140883638609985564) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 105015105872015) (lf 5534653800828964536328) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804653068499) (lf 9076689878363098628116) (lf 135804653068499) (lf 135804653068499)) (lf 3293463)) (node (node (lf 10134659219) (lf 7379517376979811090472) (lf 10134659219) (lf 10134659219)) (node (lf 8120639541) (lf 1125974681821003784) (lf 8120639541) (lf 8120639541)) (node (lf 6376087639) (lf 108856349179930) (lf 6376087639) (lf 6376087639)) (lf 3424597)) (node (node (lf 50029725442059) (lf 10805583898) (lf 50029725442059) (lf 50029725442059)) (node (lf 1564849) (lf 9224119711366920847372) (lf 1564849) (lf 1564849)) (node (lf 138554572898476) (lf 1107976775717945382) (lf 138554572898476) (lf 138554572898476)) (lf 7600959357463881646096)) (node (node (lf 100617059360903) (lf 747686058896179222) (lf 100617059360903) (lf 100617059360903)) (node (lf 131406606491847) (lf 945833992576712718) (lf 131406606491847) (lf 131406606491847)) (lf 1702429936701104218) (lf 7600878297068635340824)))) (node (node (node (node (lf 1409392645) (lf 7600977376260437671960) (lf 1409392645) (lf 1409392645)) (node (lf 6789194545579406164104) (lf 141303753916442) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027432081) (lf 1107963581578510350) (lf 14027432081) (lf 14027432081)) (lf 140204578889919)) (node (node (lf 95117487743115) (lf 6715425577628246376478) (lf 95117487743115) (lf 95117487743115)) (node (lf 168229171789875) (lf 9076437670186895654920) (lf 168229171789875) (lf 168229171789875)) (node (lf 14564384981) (lf 8781388851895389683734) (lf 14564384981) (lf 14564384981)) (lf 3326247)) (node (node (lf 117108525670547) (lf 7896161319033439420456) (lf 117108525670547) (lf 117108525670547)) (node (lf 137451705696443) (lf 639588120685297676) (lf 137451705696443) (lf 137451705696443)) (node (lf 1056861) (lf 8781397866791225835556) (lf 1056861) (lf 1056861)) (lf 3277175)) (node (node (lf 990895282853224588) (lf 88520081489932) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1468216364308684806) (lf 1071933684913651724) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 16175194289) (lf 135247850012722) (lf 16175194289) (lf 16175194289)) (lf 7822131139562495524888))) (node (node (node (lf 11208302727) (lf 7379409283991684235292) (lf 11208302727) (lf 11208302727)) (node (lf 11068316686594672459788) (lf 1107976778603741222) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1089990970819895442) (lf 1071938082556821524) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 3195139)) (node (node (lf 43433863553039) (lf 7600959365160463040542) (lf 43433863553039) (lf 43433863553039)) (node (lf 103366241058964) (lf 8781325793804024987656) (lf 103366241058964) (lf 103366241058964)) (node (lf 8255135771) (lf 891795196571336726) (lf 8255135771) (lf 8255135771)) (lf 3359035)) (node (node (lf 30238650327047) (lf 7379517383576880857140) (lf 30238650327047) (lf 30238650327047)) (node (lf 12685058205) (lf 675616913275142156) (lf 12685058205) (lf 12685058205)) (node (lf 9445732885817342951584) (lf 9224263839749136498724) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359103)) (node (node (lf 1319071) (lf 725160913396727822) (lf 1319071) (lf 1319071)) (node (lf 14027399367) (lf 9224047654872394416142) (lf 14027399367) (lf 14027399367)) (node (lf 69827109511223) (lf 1108000964973854802) (lf 69827109511223) (lf 69827109511223)) (lf 7895963151853741735960))) (node (node (node (lf 40134925950981) (lf 7822230220953321111580) (lf 40134925950981) (lf 40134925950981)) (node (lf 61026049777679) (lf 10805477480) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232641470487) (lf 747678909788897300) (lf 52232641470487) (lf 52232641470487)) (lf 3211529)) (node (node (lf 9346855575561) (lf 6641611585233067819048) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322663) (lf 7748380183268449107976) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369885) (lf 891802890870751258) (lf 8389369885) (lf 8389369885)) (lf 3293515)) (node (node (lf 13745439023113) (lf 7896107285733515526202) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325179) (lf 7305649320498383061004) (lf 17114325179) (lf 17114325179)) (node (lf 7047028777) (lf 891803990382493734) (lf 7047028777) (lf 7047028777)) (lf 8043492064049366286352)) (node (node (lf 30239724216359) (lf 738678859507204116) (lf 30239724216359) (lf 30239724216359)) (node (lf 1810637) (lf 8781388847497343172622) (lf 1810637) (lf 1810637)) (lf 66528305946681) (lf 7895990173451506008088))) (node (node (node (lf 1138699) (lf 6641584558137745408030) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715618958) (lf 7748263089678137262088) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804116164759) (lf 1071938082557460500) (lf 135804116164759) (lf 135804116164759)) (lf 3195163)) (node (node (lf 1220629) (lf 8043600163634562908200) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 9224263824355973709832) (lf 12416639129) (lf 12416639129)) (node (lf 8523604055) (lf 137447141163034) (lf 8523604055) (lf 8523604055)) (lf 3375457)) (node (node (lf 50031738740763) (lf 725162012505718792) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548465) (lf 1071933684510507020) (lf 1548465) (lf 1548465)) (node (lf 1648386740367253582) (lf 1125991174495961126) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 6420169582758764707864)) (node (node (lf 1035927981128999046) (lf 82470351675414) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 999913480378695822) (lf 7748524301755060109326) (lf 999913480378695822) (lf 999913480378695822)) (lf 139105067229371) (lf 8855256894083166552088)))) (node (node (node (node (lf 1006706695) (lf 9150512885654113337368) (lf 1006706695) (lf 1006706695)) (node (lf 828759099802173576) (lf 945846087204503585) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1728595) (lf 6124994653782087483412) (lf 1728595) (lf 1728595)) (lf 9445881521099197104318)) (node (node (lf 112711552835723) (lf 7896017198347805163550) (lf 112711552835723) (lf 112711552835723)) (node (lf 29140480991253) (lf 6124985639985762959368) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564368585) (lf 7748380190965030502422) (lf 14564368585) (lf 14564368585)) (lf 3440941)) (node (node (lf 117110136316053) (lf 8043618180232095678508) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124061) (lf 6051198665889813790732) (lf 4094124061) (lf 4094124061)) (node (lf 1827025) (lf 891802890870865956) (lf 1827025) (lf 1827025)) (lf 3424633)) (node (node (lf 52228882882575) (lf 1157515273583230988) (lf 52228882882575) (lf 52228882882575)) (node (lf 127007486189767) (lf 5534689832924518449166) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846315731) (lf 108859436630086) (lf 16846315731) (lf 16846315731)) (lf 9150296712871999160344))) (node (node (node (lf 13355835527) (lf 8043492070646436053020) (lf 13355835527) (lf 13355835527)) (node (lf 12684992677) (lf 130852689133618) (lf 12684992677) (lf 12684992677)) (node (lf 12544200349672429731860) (lf 6125057704176870785044) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3260675)) (node (node (lf 81605370723245044522893318) (lf 9298059819944828796958) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 31339772796951) (lf 738665108095582216) (lf 31339772796951) (lf 31339772796951)) (node (lf 1126021967399051474) (lf 945838392905187350) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3408193)) (node (node (lf 10256777044238889312262) (lf 7896107282434980642868) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16980091037) (lf 8781325796003048243212) (lf 16980091037) (lf 16980091037)) (node (lf 860197) (lf 9076743930354720194596) (lf 860197) (lf 860197)) (lf 6715299469142098378768)) (node (node (lf 1351717) (lf 747686058359308302) (lf 1351717) (lf 1351717)) (node (lf 14564270217) (lf 891790796242763790) (lf 14564270217) (lf 14564270217)) (node (lf 1684415537855774774) (lf 1126030756914511976) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 9297915701458217795608))) (node (node (node (lf 79790579942186610048679940) (lf 7896026204447548293148) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040468655) (lf 135248588226664) (lf 16040468655) (lf 16040468655)) (node (lf 65427317907479) (lf 1071938082557018132) (lf 65427317907479) (lf 65427317907479)) (lf 3244303)) (node (node (lf 79724190736521) (lf 7895990182247599030312) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974287310998) (lf 9076545756577952743432) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14832853149) (lf 90167738400794) (lf 14832853149) (lf 14832853149)) (lf 3490125)) (node (node (lf 6789122479188201341064) (lf 8855419042361449857082) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819226783) (lf 738667312487628812) (lf 12819226783) (lf 12819226783)) (node (lf 16980517069) (lf 8781541983078813581350) (lf 16980517069) (lf 16980517069)) (lf 6715398548333900709904)) (node (node (lf 1324083581899038726) (lf 88520618557460) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 7449747535) (lf 7305658328797149446158) (lf 7449747535) (lf 7449747535)) (lf 1153058410315055288) (lf 9371729699350954491928))) (node (node (node (lf 1812062219) (lf 7527028273677414498334) (lf 1812062219) (lf 1812062219)) (node (lf 11879702697) (lf 9076428662987640897544) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002144061571270) (lf 1071938082960162836) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326235)) (node (node (lf 46730922074117) (lf 7822257249148155150376) (lf 46730922074117) (lf 46730922074117)) (node (lf 16711622837) (lf 1071931485487693832) (lf 16711622837) (lf 16711622837)) (node (lf 14967070927) (lf 1107994367903711258) (lf 14967070927) (lf 14967070927)) (lf 3490145)) (node (node (lf 10404369013426366930954) (lf 88519813251080) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 2105529) (lf 891789699013197836) (lf 2105529) (lf 2105529)) (node (lf 132507192058031) (lf 108859436351538) (lf 132507192058031) (lf 132507192058031)) (lf 7600761203478323494936)) (node (node (lf 57727112241189) (lf 90170758299674) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071978770998018190) (lf 945833994053369870) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1135045111048782010) (lf 7379535382582227583000))))))
set_option maxRecDepth 524288 in
private def p27266 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x60c0cd8e690f22197475982b3030604943c383271d6d3a2e26a8e588cbb0134024812d1d4a066c0278e690f0a3a84024804d025a3a940cd80150022004c0da80db009e01440f680d903b60cf4734818300060004091878b16622c845918263062a1bc43c780b702e20a4432e4e69825a3a2a19ec19b025a39a40888785067a26ce4d987869d6b074c11049b3864e1e4439ac2350d42193c343818b09a2135475a8796867b04443c88e970f160c8c4d98eb1067a1e8431384d703161a2432887350c0a16bc2d387970f3e127c2f14eb19d2e26cc1428383048626724d9c78b0c5e18c43d0879f0b4e26ca088c1bb022139a60c18e690f0a3ac43c383271d663ae44c98b1f131e2c84104838306721e8426b8e589d730c9c3c88183024a3ade11a86a10c9e1a1c0c584d51d6b0e143c94eb38246074c58f4eb1850a3a5c0918993163e263c754c23f07053a5e14283350396267e4cf899d070539a60c1812d061a3a5c24584a3094e12a424e888b117622e445e832709a218a40c586830d0a192c32686f90dde115421f41ed9cd207b228bc3230a2d39a606a8183001a39a2088c15f061a3aa408884a70646226a757c1bb061a14bc1c14ead83960882754c1bb02be0c340888113094e12a444d88b9117a0bbc26885ab03160aa43428e998e421ad20f6c1db0306066c0968051009a013c06a80af002600540248087014a029c1208e9906da3a3c7548785001e0bec17a81230f1a31046278c3f059207b46268eab8b3614ea754c37d03060bf4180887d094e05841c281289d33060c06a8087014a090411d8ea51d163a6274bc1bb1d2e057a752c0af036e3a940d34ea78566074a752ce8702e23a42751c38501593a860e58e9f866a0ac2745c30d09463a2a74ec31f05ce0bf418082f710ee21e428bc2910686145c1534e9b8a9a14ea74cc2210f093a5e0dd830d0a5e128c253812910fa3a5619a828507053a4e0dd815e9d230dc405781a906be1474281850d061a1f6405b881c9d1f06dc0d34e8d861a3a2e253838a9d0f0dc405781a906aa0d7c28e850d061a39fe40080b70f9d39ae43d83010f1d397634483690ca21b0a487c7bf02ca243a716c1b703761e12710c61b0b152696155820b03a11bc644781650f111a3e214866d9c4219a232ec13b1c5a19a22f7c3cf079505960dd84a702c90c360dd8164859706dc1aa81a68583197439386d084ab388434741db9cfe17bc008804f009a066c378866d16f60144735853b0b3a2dcc25a89a501b206d4001800103b6095c12a80b7079a144c368831f0c7219a4186813a83b70044378866d16f614ec2ce8b73096a004c4d2800303b60b0416587251d0e0c7c72e86bf0c961a0c0c584d109aa109c1e58e899c3e1b92743c003030217c433e8e858dea1cb2735c003000239aa73fc5ef009e01340cd866d00a2004473f86f10022000c0008b7b0a7639ae2a4854316e22ddc1f48e6b04ae3a0e05f8e819cea1b1a73fc19b0cda1bc45bd859b16f91bc600086f09cfb37443684e7b8a8a14ea392c32b0e4939e605f8e778d2239d638a865e88ab115c22a85189ce7150c29d4e718d8a18e436883c89cdf18542a185d29cdb11cc21c4e6b80020e5a336c001059e19b2734c3db014d145607885149ccb15146a14e638cbe18f434881de8c27189427c86129cab189430947258c4e135c1b4818b0d7e1cbc34146f1858a19b2320c25103a517be0c180d51cc5145622584368a27000c0c0867b0c82118e36a83cc861b004c00882cf1cba1af435f86530c961adc37887370d06062c28985150996134426b861300060004732839708c60c340c086770cf218e431e86690dca395409e4463800239a4231813d0cd218e439285ee9cd3109c2f78e678dca1ca638a87289ccb000c36286390cee1c940c085ef0619398e1248e6187b602b272fc08704820292336c13b0cda190434981e09cbb0b0416583689cb71ce43784e598316395e343864f0d4208da34ec3690d7e192c34e82369cab109c2314e538a92173a28bc6b30d6a192c32686bf0d0a0da428b818a83b700040ed813b1ca31a4c727c7090cd938d671a83968d971bd43654e4d87820e2a725c0171c9338640038e479be219e2722c1990301191600386438c8a190a721cde1072d192632486969c831a5c71fc39b1c7b19243664e3b8336060405f86771c731c9c32e4dff9bfe078a71bc4750086054a71ac6cb0dea1a52719c43b071938c61cb83b1071138be3628e2d8c721b441e64e2b9c460e6a714c4591c4f0e6c712c4291c471b14710c7270dc5387e38a86d29c3b0b1c14c4e1b8dca109a706c6330c5e3832332c7230cc938660c2817e9c2f0b1c22c8e089c2b00d40074e13852e381c2134e118dea1ba2707c7090dcd383612185689c1700c40f04e0988520a64703c6e90dea1aba702c02904ae078a701c7270d5104360c28017021938060f08dff8d1e18e435482989bfb37443544df781e237da6fdc2a1052d37e615182969bef112c09446ad8e121ab26fac3cb1be7001c3698df18e2a18ea6f7c0df006602140664ded8dea1b5a6f5c083079937a601f800e9bcf0f846f2c3cd1bc70e6c6f0cdd50da1377e23a83ae9bbb00ec0074095830a02526edc0851bb300cc0074dd7810a003a6eac7270d89374e23a84389ba31c9c3474dcf87c20e6a6e6c03103c5) (q (ReplayFast.packedGroup 6 0x14dc0f4850b06c93ac61a0835906c21e343d18ea58c4a117a74ec049002a004400981b501b60364027804d00a2066c088818b034e1e4424f8347025a1e3c1a986f10e6702dc3ca840d07420f021a3c19b009a012400a8011002606d406d80d9009e0144088818b034e1dcc0dc8785068e0cdc399819509ca13a427586a10f261e843c3832909a51cce0cd804d009200540088013036a036c06c804f00a204440c581a70ee60d1c19b81b90f221e1409680af022a04843cb86a10f0e08dc1c1827f0de202dc3ca87330d461e4c2748e9d032d1a8e26686a29d3b103404e800f07420f0474bc51d07ed3a2e1d080468e67013402787850ee60cdc0dc838304fe005400881210d421e1c19487a109d6065c34fc087045908de31786310f421e7c26783290b4a124c22182370dde1c8434f46a19d2e028c1c64347809200540088013036a036c06c804f009a01440cd81110316069c3c287730f160d1c3508733037206541c184e909d60a143c987a10f0e0c9426946a18336013402480150022004c0da80db01b2013c02881110316069c3c287730d421cce1bb871186763ad236fc48b0932129424f87990f3e1e5c17785ab099e076a269c4d30d4708dc1e886a30e021b7a350c1b501b201340cd811100920054008801301b6013c028818b034e1e2c1a3877303721e443c2812d07060a14146827f0f0e1e7437883210c5602dc3ca8e8b1322065c26384e509d61e5c3d085af046e181c35087110e6526460dc818f13213a2e315832100220054001800109da13fc28585050f361e8c3cc834d0aea3a1c09d86690c7219dc0bd85ed046a184439c869a9d0f0ba42dd8e5986d239544d9c6bd0e731ce439b4991881a1e2c29b848b0932129424f87990f3e049c3cb82ef01e216ac0ed84c9097a1e6a1a3c013002a000c00086230c5a18bc31887a30f421e7c19285a705de0aa4359864b0d7e0da41a3834b02f604ec33b88bf8e4e19a245ec6230c5a18bc31887a30f421e7c1a688b9864a0bbc43dc5a70a2d069e02480150022004c0da80db01b2013c0268051033604440c5812d015e06dc0d381a906b60d7c1b18e8706820dac28d851d0a3e14342f08195032e1b7439a862508be197445a887b0f4e02dc3d948b58fa202dc403487b86de21ea44dc5b70b7620aa445c4b31a8121ee090811500921dfe343809d0719117e18d82e905220da422f82a68eef1cbc35947358fbe02dc41146dd8f9a02dc3f74687801e087c02283c08cbb1f2c05b87e48bc31ddc05b877e831704b405781bb02be0c34245851d0a4a14bc25184a7095212740d4887d117622e445e88370c52046c44d85ab05de062c0ed84cd099e22d445f833f0706065c1a080a311160c8428bc2a906d2117e359872f0d7d076e31484430dda192c37c871d0a32117c2ec418b850a222c19082a90d6a193434f82348223066c096804d009e03640da80af0026004400a81110bca062c173836d06ea3a3c0ed878505f60bd43c5878d0a2e0c5c73541db86ea0db41808e9d062e21ea0c5c11103b6066c0968051009a013c06c80db036a004c008801500923a9473487850f2219743438993163e26444c78b2104121b741c1818b0f16072c3c383270e69062e1a0832313661e5c268818b0d06192c35f836905d20bbc3c6879f05ae12942f049b386460d0424f83850f2613540c586830c961afc1b482e905de1e343cf82d70bc11b7611f81d3065a2c8c185878e8d0f1e440098011002a012436e836f044226cc2f2818303961e1c75b8687024926ce2f281830d0e04aa36ec0130022005436e8e9713651b760c18013002200540018123025603c421d86dd1cb22d545ac830b096a109c0c086e50cf31c5433c4e59847e074a36eceb113651976024804d025a3a940cd8051002a0044009804f022239a43c280d90cba0dbc36e822101aa06d40cd812d1d4a39a43c287910306072c0568787070a0c9c72c46dd80920134027878506de1904110468786e60dac22786870c120cac3d0465d8092013475280510f22013c3c2818301aa004c00a86dd1d163acc75e865c9d67060c7598ebd866a3982759c5e503063af4092838d01e20f6418b8eb29d7b060c75dc3851d73021c0534eb389861e3c0b8879a9d17060c72f46dd809a01443c8804f0f0a035400980150092397c19e865d06ee088232ec9d713b60e0c1428e60867b048c0f6c12b001a07361c280a68223076c0c1819b025a0144026804f01b2036c0da80af0026004400a804903da04441b68e8f1d1607343c2879105f61e2c191833d04161b7458f433d8f160c8c0c186dd1641073600582fd06020bdc74e887b10f219740e68b5316aa0cf40fb4e8b83063a2c3c282fb02462c7c1058b209d170df40c1812d05fa0c0417b8e9d10f621f443c8877094e0c8c0b081290cba21cc1c28e8b10fd19760e88b5304462d540f9833d8592152c5b0411183da076c0cd812d00a2013402780d901b606d40098011002a0124752833d06de197408887851d661e1c75a8eb706d60aca75bc327023239663cb84d11cb13ace0068eb303962d8c75b8b529d67066c09681110f2200347598b3116423ade18a826304613ace3c5832303061b760958687870a1e4c26a818b0d0e193c36e83d08cbb012400a8011002606d406d80d9009e013402881db03da04b4752833d06d6) (ReplayFast.packedGroup 6 0x35409286b71406266c36ec1cb1d451ade09680d50d460e14056899716860ab41c18b4704fe082416d8b45058a1b72351c1cb13fe3a52344c123139e30bc4e98b1d03a60a1432ec24d0705194621984350b3e1302302c0491cd117860e580a48ba3174405b80b5111d174645b80b3124d137605281d3168506a609680af0c0a06a21b3c60f061f26cc1b441a986ce06dc096804d009e02bc2e8835f03521e9c05b84dd0f6506a60db812d015e137418785d106c60d7c1ad835506de0dac1b381b700a2013406c81b50026005402486dd116a1cd473f8625068619740d4851b0a3a147c0ca8197022a04843bf41a9836e04b405781a8861f17441b381b7022204b402680d9015e004c0088049061e137628681a8861f0d8c1af835b06aa0d0409681b50e6a39fc2f08625063e3a440c386a30bda1a2418786510d710afe3be88150ffe1fb4312831f030e1a0434186530c961adc35f8369057e0c3c2f285ed0bd2203440984dd0c1119de33b88148ddf06dc0d446c387720fda352c40d07820e7c0fc821e8ba304b40578e8e8b9b173429c85d08d4706d439a85e10dba061c1a582bf1cb91a6e3128629105d19de31286388cd3079416d46398fda1f8c1a187fe86cf04b4057804906ce18161b68e8e8bf3240448182cd11fd13de47688e9059a23aa278ce030cd11106326871e887f062428c86830e5e1be21b3c1b7025a0c3428e81a8868f25ac49e89450c52117a166c4c906cd069e72e8186822304b4028804d009e036406d81b5015e004c00a80030002066c08881a706da0dd41be8e8f059a1dcc3c282fb05ea0c0c3c5878d0f3e18a41a1817b0cee18e4334813d068e06541fec4c709be13943cd879706cf13bc21f4347836a036c06c804f009a01440cd8111034e02bc096836d1d1e0b343c283030f3e0004001801500260bec3c582f50f1a18a41a1817b0cee18e4334813d09221e443b9837d06ea0b9c06a834703ce16ac3cb84e5032e021c124838501510d0e1a1845e868f06d406d80d9009e0134028819b0222069c057812d06da3a3c166878506061e7c17d878b0f221dcc1be837505ce004c024800300020c84192831b0f0e1e84735817b014613ac33b8793032e18e404d8669027a124418e87970b5613340ed431d893e045c00782230e661e22166c37d06ea0b9c0968013002a0124001800105fa0c0417b8305106221f443c88771112129c0b0811d110616ac24981e706420c6c439817b014619dc43f8639099a19a40ed813c83cf18a415486b30c961afc38e8369059a17620d3c11103360144026804f01b2036c0da801300220054024818b034e1dcc0dc834706d6079c0ca825989ca08d6274838c83cf11041a3836f06d6066c0268049002a004400981b501b6036402780510222062c0d3877303721e1409087971d5a1e1c0f387930d460ca411a87a109d6065a11ac1e700920054008804d00a2004c0da80db01b2013c0cd81110316069c3b98785068e0dbc2208ead031e04843cb8793099a1e1c096800300020d9c18e83290f1e05ec3d0835706a619dc3d186f10c7202dc3348795027a13dc21f879b09fe17e426041e78336013402480150022004c0da80db01b2013c02881110316069c3b98785068e0dac1b784411d5a1e1c0908797022a0d040dc8791025a02bc2748413032e027400786050d861e541d08e8b03aa07a40f386f109e20c1c1b282350a161a6c1fe86530ae21a9412c44f18026000c000878f02f60d5c33b87a30c72189433484f102791b0e1b780b70de2079c10f4605809200540088013036a036c06c804f009a01440cd81110316069c3b98441022a0d1c1b581b909d2065c04e800f0f0a0dbc756878702421e5c3c8812d015e000c0008367063a1e3c0bd835706a619dc3d186f10c7202dc3348795027a0e84278c4f709e213fc3cd84c9087d13c620983f6814706e427480a3032d11061a3836b0336013402480150022004c0da80db01b2013c02881110316069c3b981b90f1613c40ca84c709be139427484eb0f3611043cb44f1809200540088013036a036c06c804f009a01440cd81110316069c1a3878b06de1e1475a834706d6066c0268049002a004400981b501b6036402780510222062c0d3877303723a743cb84f1032e131c26f84e909d61e6c220c7930f423acc31385af0d8617ac30287310c9a1bbc259844089e3066c02681a7009200540088013036a036c06c804f00a204440c58e9d0f2e1e4409683471d621bc405b8795081a0dcc3b981b9000600040c780a30f26133475986c3060e1bfc3d183650c4a0aec09d86690c7219dc0be84f1087e1e6424c85050a6d10fe24684210a3210fc376c6f90e5e1bb237fc40d06e60d041ae850b0f1a14dc22f84a50c521e7a361c341000600043c7817b06a20d5c33b878d0f4618e417486250cd20da409e86c3091a13dc32886ff0a313ac61a98eb10f1d3ace26683470682069c02480150022004c0da80db01b2013c0268051033604440c5812d000600041b3831b0f1e05ec1a8835706a619dc3c687a30de218e405b8669027a123427b85bb0a321bdc32987370c1e12dc2894e9d868e0dcc1b5819b009a012400a8011002606d406d80d9009e0144088818b034e1dcc0dc87910f0a04b405784e5093e045c0cb809b001e3a741838eb10de202dc3ca840d1d16))) (q (q (ReplayFast.packedGroup 6 0x6e409681b5049a1bc40c382590a4a1b7c3d0833f032909663c588bd081a06e40d38799064e178c3cf862904b10d26198834783720652193c40d07820e841cf86a503f20a140e9821c830f1e2c45e81b9030e147429286df0f420cfc4c88196831713340518792830f06e43c588bd030e1e7c314840d034e1e640c5825984b20ff429b425985de18a427684ff0a161e6c3d185b5069a0964153878f063f0c6c2f68366854f06e41988351070509661a682ef0c520a1414687870f3a0c842ba8e58834f10340dc850504b214da0c5c78b037222f40c3879f0c521e341a1878f05de10343cc849103161e5c2d581db059a131c33b879a83171e7c3c687990b720d24314840d0f1606e4272853709da142c3d185cd03160a1414687870f3a0c842ba8e868317045c19884e50372065c67086870136074a0c3c4a50bc5046e0dc812d036a057c186816502360474087851d0a4a12a424e8187016606740c5827f063e0b0c0d382a705d20bbc4a442c386b219a2153c1a7054e0b0c314896d0272252218fc33106a63aba161c45f068e0c6c4a485ab0a2d0a9e4a1813912ad069e49b8139127d062e0da8929125624bc31482cd125a062632884bc830f060c0c5411983520444028804d009e03640da801300220464173818703121ebc43e884905fa0c140ce88e508aa24320c4c2e705f60c0418187e30f221df42658810830f046417381a90222013402780d901b606d40098011002a01240c481870f0a1dd4059819d016a1e9c3d981cd034e0c7c19387ad04461e920e6c40d06fe0dec312862b0f821eec2c38598830f0df4173812d036a035405784a705fa0bdc1828161039a061c0ce80b5054e0b0c0e88b4285870dfc1be82c31d7210341c283d903a218140948537140203c4285850519b217342fc84f719c2117c22e88f48587021c11184dc854f239c48a84551095061e4188877111221e41918629030e1a0c342864b0c9a1afc35a836905860a9a0e6c1b5039a02cc0ce88d7108e115447041cd906221dc444887910ea0c8c3148349034d06260888013002200540c481cc8997067422ac3230c52069a21fc0b7016a1e220e6c0d5185e397c58e418982320c0417d811101aa004400a81230256003426e8385014e090c5a14119835204440968051009a013c06d81b500260044024811903121ebc43e8849061a067c24584a30952241448684d10c5210fa0c4c11903520444096804d009e036406d81b501aa02bc0098011002a01240b287850eea02cc0ce819f016a1e9c3d981cd03110cf61a98382831304b44e78c2f13a627440e881cf0c0a09f419a87b90706132c1b0835306b206243e087ad0f561a042f681390ca61edc39b84990a0a0e7424385b30c1d073609681650eea1e140e6899713362d0c4cc81d1039e1814156827d0f720e0c5a384cb06c20d4c1ac81890f821eb43d586810bda0b2432987370c1d07360968165039a10341ac87ab02721edc282839d07ed0736206812d02ca1dd419e86b70f5a0c7c0c386810d06194c32587370d7e1be40e6800d01e20294053827d066a0f6429084bd07f61ee42b885830b0e1eec3e0862b0bda18420e6c12d02ca1dd419e86b70f5a0c7c09281cd1d46027c22a87b10c4618c450984d506d21ef42eb851888ab103413e8335013e14841c1844b0f620fdc505896f09aa0e7422a87b68d6f1adc006822301491ade75d81248d471b141cc467789fe14da126c24d0cb9181627f81ed0d85158627e85368a4314842918382857f13fc20686b6849b02dc05a86f083db136426d838c823318140d48111025a014402680d9036a03540098011002a093400681ed0f2202cc0ce87d10ac20e2c08c82be8ac3003426e85e10fc615843be45e186c20d4c1ac86768ac30c8c0c386830c961afc33487ed05d21c941b488130c56158440742bf985e178458e41ed849a07b415f800d02220044024871f06de035475680a48cbb1e5405987d283db0934006811101aa004c008801509ba07b46178251163907b608880110e3e181412680d503d90afe126800d0c0a06a4088804d01aa004c0088015057e197435180a516862c744cb812d0e39197650185e113350afe126800d022203540098011002a137414282bf139e30bc4e9865d16390afe00a801102220354126800d09ba0a14302812b070a029c4cb899b1d522d0a126c60503520444028804d01b206d40098011049a0d041b583730da61e4405987d106c20d4c1ac82be8da7044406a80130022005436986dd185e2c740e58e608dbb1814369824d0222004402486dd0e3f2d3c29e8b4a8dbb049406a836f070a3ab405646d38c0a04440098011002a048c617864116391ade10f827107f51a2609c87ee849b18140d4811100a2013406c81b50026004400a86890f221df405987d104fe093435b87c50396280c35146b7864e395c0c3424d8246273c61789d3163a0e0c12681d28d1318140d48111009a035405780130022005400186890d6e0f7436e89cf13a62c7474a80ad079e0f641e486d30c7a1aac361851d0a1614144e9829b1866178c14a82bb0592173461d46c3881a1b0c29b46dd825a035409286dd132e266c5a1871d855a0e0c5a3827f04122d1416d82c50dff1e3405987cc8dbb1bfc36e8a028dff1a8c75146b781aa1a2435b89cf13a62c7474a8e608d6f) (ReplayFast.packedGroup 6 0x79c190822311a5057e18282f706020bf41bf82e7037204b42538161023a057c20682a7046e0594475891b122e246431484930b5613241944237827223dc47188f311f2132424985ab03b5057e173891511ce23c44898629092616ac1a181e711fa0c8411188d482370c1417b830105fa0b9c0dc812d10fa21dc43c8889094e18a40b08343023a39ac44184930b56079c190822310e5045608a887d0166236a08ac115037204b40da84a702c2047408d80b311b204e40b288de8237103415388891106221c0b28629059a221208ac115016602d446e411590ea02dc440410f823206a40968051009a013c06c80db036a02bc0098011002a012408a810f0f0a1ebc059819d033e02d43d387b30236057c311862f0c62243c3de8237067a1ed211bc1211326276c0f7c251039d057e0af82bf0f6a061c28e852509321edc16682ed0f7107960f78e8a823704b43d4811b0c4618bc318890f11721ef208dc7a90f5e10340dc812d02be046c3da81870916147424c84a50f6e1ef409c82ef0b561eac0ed8359099e1efc19f838307f6098416d41878f6a103415381650f720b343db411b8f5e127c08d4165881a06e4282825882bf1034312862b0f821eec2c382830b31046e3d487af081a06e409684e50a6e142c28287c10f6e189409c87ab06b2046c1c1827d0f4a0c842f187bd05de1a7208dc7af06320cec19f87a5121e134c1c287b0821f06e409681b502be0c340b2811d021e147429284a9093a241448689070c520b340c48908822b04640d4812d00a2013402780d901b606d40098011002a012408d81150f2202cc0ce87d1030e0afc1c5418784fe06e43f185e1030e0e0c311862f0c62204c45c8810830f0cc419f88130c4e0b0c31c411580920054008801301b60364027804d00a206a408c811b0372044409681b5030e0cdc0f2819d033e0454245851d0a4a14bc24c84a5093e08dc13f838306c20d4c1ac83a106821fcc416880311360d34176882686830d841ac869b05da093211bc0b3036a1f5c3ed87d50c520b3417687d8822b02d40cf819d036a08dc1a0836702290cf6249833c822b09fc2998529022a0dca1d0c7f1027220921b3c12113a50d0613f833703720e0c1b0835306b2178c34d8341064e208c40087ef103e16dc15f881909260d3440e84df09fa14dc2098817099a146437c864b0db60f421a0c337037209fc1c1836106a60d642f1869b0742103415382bf049a1fcc415882d10062094413849311360d32126c1390fe20b343fa4237833e02cc09681b5049a0c9c3eb82bf0faa123411b86230c5e18c43ee87db067b169426783298a321bb42214237881a0a9c3ec82cd0c52178c3ed41e5836a08dc0f2851d0a4a1264252849f0f321e7c3cb8629059a1e6c176c115031107960f2878d05da1e54193833d0f310bb60f2878d04fe0d04311862d0c5e18c431987a30f421e7c3ce84f906960bb42db85731caa1cdc32986bd06d20ca47568786868307943c6827f066e06e41c1834106c20d4c3d1878f09f20ff42f1879f0b6e0afc3cb849306ce0d343cd84df0ac10d3631284c90bda14641a6860e87fb0cdc0dc827f07060d843d18625068207943c687990b76178c3cf8491057e1e5c166879b09be04541b38373866e06e43bf819686cf13e4312841308321e4c3ce84cd0ae6146472a834d8e721bda11bc1b5015e093411b852f0932129424f87990f3e1e5c31482cd069a1e6a08ac337037204540ca434d8372181211bc40d064e1e64187879f0c520afc3cb82cd0f360a9c1b982370d421e1a15fc33703720afa19ec30f0f3e16e419e862d0b9a285a19ec3270f320c3c3cf8629081a0cdc0dc82a70f360b343cb82bf89ca04840ca42a783720ff212cc38d09d214da0c3c049002a004400980db01b2013c02680510352046408d8111036a02bc0c3819d033e02d41538259091614bc24c84a5093e0d341d081e504fe06e415f87f31056209417486290b560d0c0f3880306320cf215fc27f037204e43fc87f10c520d9c1668383057e1fd21d0c81b03ca1a2212cc27f07420964206830f064e07940dc84550fe620ac314834310060cc41a983830c5a173441685b7142d115609c87f906ce115431687fd0b9a16d450b445583720e0c1b083530ffa1fac2da831f0fea0ff626f867686cf0bbc3148319067e0da43fd86bf0b4e192c35982a884b309fc0dc81e50fde0ba41fe8259103e18a41a1880106620e0c317836710410ff61b0835310463a9440043a18fca0c9c1a6c7e7027207943f042a7816606e409680af049a1f2c153851d0a4a14bc36142a7881a02cc0cf819d036a0c3c3ed862905de0c9c3eb81390dfe0d34153862f0fba0d9e192887a854f06e41538536869b137c27287d9059a1f52153c2ef0c5213fc28587d90fbe16d418f87cf054e0a143e183210d390c7e1778629063d0c9e206839d07810c3e31885e2830f012400a80110026036c06c804f009a01440d48119023604440da878b030e094c13f8eb103ca1e3418782590f3d0c3e08c81b90352013406c81b50026005400180010c520bbc1a1830f0f1e02fc198865f070618f4317866b0f4204f419285a70922079a0f2c27f03ca087a187c2ef0c5206e41a1878f06620e0c316862f0c661e8c3d0879d069616dc1928573061e184a12cc1b90c621c441c141878f16)) (q (ReplayFast.packedGroup 6 0x1aee13981f48d6f10f4151824c8d6b0a9c2de46b382ba0492358c3c90d4b0ec4314c3cf0711134626883d089e300ac31440ff8002042407f829509e204fa351c3bb0d4300e4037469d85321a6e33f86d88c7b12cc214462987c60e6a28cc1a70a31189e2df84290c1612ac300460f805e18f22ecc6250c1d165631485d881bb06d406e41b38c5616520adc1b302b505660d981588c0f189c30346978e021b3a345c7010d1518be35d862e8cff1aec358467d8d7619fa338c6bb0ce1196635d86588cf71bd433e466f8dea19ba333c7210de5196e384867a8caf1c2433346478e2a196a31bc7270cad146637e85188c6b1bec28c46338dee1462003c635000d18be323800687a318dc00341a1836206821b9c4ff06e50d86317836086cf06f41e84343837a0d9a192c3250685067e315819e8c63010c6ef410f8372043a06dc1b701b518b617d8ea081db06f407640e7837a039a075c1bd01d503a60de80e8832706e40c94191837206420cbc1b9032d06be0db81ae835706dc0d545998c6616620b3c1bb02cd05860dd816082c706ec0b146218c5a18822efc6310bbd177631885dc8bb718c42ed41ad836e06b230fc62d0c3d1876316861c8c1318bc30445b9810e16e21bfc1bd06fd028e19d80a2839b00d40e646898a8a0fcc01f83ae8d0f021406f80a88d0b109c1e78e3287ff116425883ff000a19d61e6851f9d1210a21ffc4590ce90fe61ff851f07f10ff603f83fc823700c408d468385422502340c08904ca00f406946778b3a14ea193c089064d19d62588e268ce7167c29d466b80563792334c5f31d0a1b5a31fc63f000d198e02081528cc3099401e81f88cbf17544a7465d8112034a32ac0d70179194e6ea86a88c9f14f429f8e0d144d193625a84268c9739e40f146438dea198231ec461073518ee01c800e8c73010400746238c76001a309c037001d1846215838a8bf317542de45e7857617322f1c20303c117861cd85bd0d92175e38487168b771c2439545b9849208ba2dbc0311c6a3732290c5210735169e6f983cc8b4b01ec70c45878106158625b83cc8ab738fc358453383c614be00386430d2914a60c2833c8a431b1c28bc60d0e2a1c142bd44f984a637fa27bc5f31cce10a2276c5590ab624ba271c6f50dd210a226ec02f08c213561cd84d3800e1b14393863689a31c9c35144cf8c1a15ea265c6d10af613263938702898f114c1cd44a980620e5a249c72707621b141cb44918576078a245c5e70bda256a22fc45f0eae02e43b2445f816a02dc44a44558876109a221c92712d215d44b3443f8ba21dba1fec19b004e02fc0038df10cbd0f4614380e8874315e41e48ded0e150dfe20e828f01d50dce20583f686d3104c26d853686cf106c074436189c618221a6c03b01910d0e31384cf0b5e181a1a0c2a1054a316219ec0071c8e05ea08dc11b03c10c9e1328230864311d40a5431f87760e2218ec3bb00e50c16182887110ce05dc4224305860a22cc0b6896486330eec038430582e205ac46842ef80660672176c7210ce90b9e3608368859b03c421a42c38c9e198a153c7270e25096610681d0849b10947038294846f00c40f3c1e103cb1a4c0edc6ad052907360ae80ef029d06a615487770ce5069e327870e813f027c007419f84f610242ca419d8112003a0cac0810791062e2148187800e1b9c384863e82cb15141d7415f8e46195208dc6971c7a0e6208cc2c51bfd045e02183ae822b12c421341118c5a142c29b410f89be065a06dc35503590366028804d009e036406d81b5015e004c00a8049022206a408c81b9021e0dfc08a811b0f0a1ebc05980b50f4e1ecc0e68117030e147429286c2822f10341bf81b9025a139424f85370a0a1edc09c87ab03ca13941ba81b9032e065408b811d810e003a08dc11506ea0b9c0da80d5015e0bec17a83030236062c0ce819f016a04743f688070fc6204409c8629101618e40b28809092616ac0f38321064a1f1440980a309d6057a0b2c50506fe06e4272849702be102c29b415f86ea06e40af8196823b0c0c17a82fb06fe0b9c0b281a703b604741d087f30fce20ac24985ab03ce0c843e4831b0446200a0edc30305ea0bec17387e50fde207c40c8629092616ac1a181e710020c8411187c6834f06e4229813907421fbc3f087f9092616ac0ed8629098e093427f86c282cb0c0c17a82fb093e069c11b83270fe61f9c415862906860594401423786060bd417d87e50fde207c314834302ca20020d3c49f09ca0c0c17a82fb06fe06e409c87ef0fc21fe420682a70a6e1fd428587fd0b6a0c7c0b287ea83170c0c17a82fb05ce06d43c8878b0f1a1e7c31483431cd6062c3cb84930b56079c19082230f0d062e06a816589ca0dd40dc8197070a057e11382230151046e17a8115087e1bfc32e811b016604e43e887d7023b1264193411b822a10fc32e82f50dfe0c0c17d837f06ea0b9c0da87910f161e7c31483431cd6046c3cb84930b56079c1908787023a12643cc818b03b5047620681a7054e1e64166879a823710fc32e840d05ea1bfc181837f0372139424f8537034e142c3cc87a30b9a16ec1a484e505f60dd40dc819719c2074c04d831c822b0dfc17381b9025a06d417e830105ee0c1408a811b033e02d40af88e511de243409c8629120e0d0c24e88fb02c2047448284930b56) (ReplayFast.packedGroup 6 0x6be28781ae929f00a400f8ad4892f127c24b83ac9293153402284c3098213fc23683ae928b146c29383fa849f093c12582b68f1f10643c785988d7700f42a386ba9287152c755493f80820b540fc493d88b6109249bc287039d09862a38037041a200c3f2826103a209c4403864e925f106c075492d89d60d1a403c037100e0bf40e8480780da0d0c403492b86c6143c0d6492984c60ada482c2411209249e121856a92370be415b4905845a08bc27089049233150c4384917894a12841c549158a160d7430e436989fa0da2489c2430ad9242628487ca920b09040f789051212074a393c4b10e4d243e004890d845e08b40e781d3120e0cb44864909865a2422486c353121309fc15b490783a60bec0e74215842a0742482c24103de0bec0e9489b808a226a20cc4190b3124061068900920700f42a3827303f124060e7833503a123fe23e814e91fb01141d74895847e0ddc0e98339112923ee25884288937126c18748f98a16187a47bc301029107c601b821103e11f362a687cc91e7055c0314675896219d246fc08904ca00f42a388df064d23b622c86bc91d708c4197822c8513096c146828903ea002411648e98a8e16421b4c49906d1239e1f383cc91b7153402288da91c70c4c11748db83ea236c11848e18492206246fc1f511b708b41a882f511a1236611888d10459051e1fc804506b614341fc83fb035e153420681470759235e1f382c1879a0b0405f40db84ce151c46a80db04ce151c46a888906b606b246ac50d0a1e1642468c285065e0ada467c4b70be523060f888bd86a208c2459c03d116522de0de81bb006e22da45cca05030a277245bc20d00d922d60de81b71167099406441518a920542454c1bd03721e4c72f89a300f6281a3c9ca1b0a7e28f23c2c1b7037637546e8839b0f2604d409c8784903706f40db81bb10361d0405a87988b070ce41b0c55f06c20e32273c5690ad60ce427386088507103c2c182830b31226e2a683aa912b15b4447c569082b10542cc488984ce151c118800903f1220e0a0839b0ce319c4366487f8a8618542e4487b858a14bc0f04877810a037c34380a7102f0cec1a340e781da039c14088168857125c215848290eb03cc23b859d08690c0e181830e8b8b141c1ae85c50c3921ce14780ec82a3010c23e83ae829b053400581508f4f166c739476f87b60e22270c087045a0d4c117444989b6138421b418f8a4a063c2248129024a0bf4186464f8c9e1e9a39bc64f0e6d1c0e32787028e5f193c3b746058c9e1cba1b4c64f06d114de32786048707193c29b42b78c9e0e0a15ac2b706ea0ad2438c599050608f611e822c90df193c11681f503f208f417a838290d300ac1cb481d903a233a432c16d10c9219e0fd81d08f0320f409887808ef720d4099877a90970aec22986b6908f114c214484590d223040b58958906310ac25e482f81be01ba415c4b71c5d209643c88f502661eaa411c2c505292086225838c903f11f416e481d92c605ac4374819810e02a240bc0890459205602281f69027066412980d2902301040fa44f78c1a13da407c07f004e38ea406c3b107c600ac7218194901301141d646bf81061afa403c037041a01ca18cc0390631200e10681ce8f3707ec3cd4801833602fa3ffc1ff0f251fee35782988fef095c01481de8fe300e41d6469f84921a7a327c64f0a8214f47068a228c9f193c52c47eb8fee04cc45446598cb21b323f2c20d0fc700dc0fa47df804a1f123eec00901d2039c14580728fb7064c0cb8337024d1f66292851d094612740c447d589ca0cc40cb47d189b213023e7c0c70f951f3602281f88f970d7c0d647c980d60c040b347c787720e2a3e2c4d3072d1f0e06980cb0f830a0407647bf87c20f223dec65305291eee00984d48f6b142c1fa47b393f627e41c147b1984e004c55a47ad85920a623d4c50d035905f631f865b02f91e9e19a827d07051e964d589a907051e8e1388e208f430b1c0ee479f858e0a52374c4610dd11e6e14d81d08f2f175c34942e580560b923c9c02d03c11c5e22e82cf0e2d1c1622c87048f1f103c1d5478d85f6087a374c2cf0dd11e1e20b83668eff011401f8bcc8efb0f8430747778d5a18fa3b7c59f086e10d4234872e8d630fac38842e587c61ac2170c2e506da0b82358c6b1072d1d9612981e28eaf05dc05f473981e2112421b47378b3e03c422582cd086e0e1c23483b70e5d1cd625584530e551cce10c806c8e5f12e425d85368e57167c21c4727879a1c9674484268e47182c2df4721887a109235ec4b30d791c7e74483cc8e3b061c2124717805a050238ac2cf005a078a389c3bb07151c461db83aa8e1f102c1c4439587c20e52384c8bf02811ae61ee819901a5189e2eb86268d171a2c35c470580620e62381c38b0712125c27085368e03057403946ff85420a5237ec4250df70ec421d838a8df316f42ae81e08def005c32246f587660e62379c01316591bc601583e31bc60f22376c389071a0ec421d83991c461092374c1570026008409f8e4f0c7d1b9e00f86448dbf191435782948dbb10ec21246db85ea0b7a36bc41701d5186615681d28b1318642c442618a8e098410481f487b30f641c646d3802a1352367c02f07311b1622c845d19211b0e1e686c188a60f741d746bf89660eac1d683dd08a61af61e68e890c79)))) (q (q (ReplayFast.packedGroup 6 0x12223c2c0310f092026016887a900f00bc4414805841a201a3e4c08311d9098645b82608f47236c3e646f181021bc21dac40b07691e860778e148edb098c46040e781da039a089c4a30225087601e899a843708741bd821a8e4300ac4a746998486243a34bc0f31ba5181e46f8902885713f421545eb811222d22f4c0891165172e2cd8e6e8b67166c43f45a384ce23a22cac03103bd16162a387a2863b00e418e430580820c122c0c08913250c86021832086c7153447e426986c609a20d7c363035d15962a68808860712941814557883a21ca2a8c4a70f91146612181d289af07dc0fc820b041224a2262c30102c5130e1338c10876b10341c442078aae150410383b50d2e1a62245c4c50a36130a220c46107310c162a582d903f1077617e811f0565067e5fc83e1181105c62048519033d0246298837d06f214ac0b886090122077418285a3061e21b43908960860b21b40db81b910390776048853d06f214ac0b8860910da07742f58a6083bb02441bc852b02e21824436853106fa172c2d1830f108902460b8886d14d2295c29f8a2503ba12dc04841dd94d20de4295860910da148c0db81b906e217a418282430456187c2c085688123295c29f8a2506fa14c4187817114d20de4295860910da148c0de81b703720dc40dd8861100a1db44b189610656135c2a8849505e2181c4af8731088216544b685b3136218740478091060a247c2b1848a82e315940b8852306e207742cf86010c42295c29f8a250b0a14ea0eec17103ba170236ec02508b207a604184b3031507760b88a5110da14d41c08243039e07742cc8a630f4215ac45b83db131226c40088083096620ac1158265139507760fd8171148215941be81b703720de41b881bb03a60a6c15981dd11120aec16f81e9052a03bc0a586af024a114c70886dc83bb05c4520856514ce28d4163879f0d5237440ee825304551e86121884082e30df429885650bbe0de42a0853d02e20a6c51087a1056521061c08371045e08ac04482768f4321b40dc8535070206ec51e8a5d1082167c5278243039e07ec3d085990ad60f3c04184b3079608bc36a800d1c1e115409247a1848608ac129826714621e7c6fe87a09083148c1b886010a7618842c2c5850f6b090c11545ff821a1994003417190da06dc0dc85ff0f6a05c40bb88330b5221023dac1b703721c842d488a102d62162390c1b703721c822ffc86d0bfe25842d4893a8bff06dc0dc88450b5222640b688528b83289429f8a568acb25bc30a88cd14c6166c2ff886d036e06e429a81bb0a76152c2a485c10b8628d4525814d13fa1ed41f088c514a21cac52080f10aca0b144f3885d136123364b7859b0a7a14ec2a585490b82170c518838106f20dc41be81b7037605343d98a4712de185452a859b0bfe21b40dc853507c21ed44628a4f0e5628f40788565058a27944d6885d830a2172462c45b0d7915960de81b9001a02942b280a69163116437648af84a6033a436ca110a7a2832432c1bd036e23143b880b31261218e01385a6908715044ff46678b3a39b231ac60d0b7d147e28f83ca88cb18d433384648bd706dc0dc817702e217ac4214845836e06e4457816d10c5172e0db81b90b951c86436816b119917a60db81b90bda17a440e45cb90ca22c2245c1b70372122c42241138226058a24dc6150b96126c737466988b21c822b0c083061612dc2b0860d0cd1205e4c880310d9a0e5a1cac3e107160e341d883cf1ce20e5226fc4df102d26ae17e811f1353128c0b3499b84ca07d217fc50903550a1e17f830e81db0a1c076499980fe18ba4c9c26d04612646018862e8d7b020c35e42c187ce095c160498d875a10341d7496f8b3618024b6c2510c820f6c2c1c56b0b0615b23f8c3bb0fe120ae00f83e70b4d143e36c83cc84d3143c30e425d84d2097415b468b81060f844158dce868b12c4188c4271cce17c20d0c34506221a2c0d043c58a56148c1e2841f097925ae11081f6903f0df40db83710376010c0a4881f029525a64b4807900fe265a4b4c98d00f626ea4aac53f13d925460db81bb05760b140a689b891970c1c14b48c98a8e099c2c64829836e06ec4a888c9026220a2416c1b70376255446581311059259e22e8e088f2b06dc0dd8795026a230a4b2c03b01951ade22d82c50d6d256e22d82c51c1125660de81bb00d923860de81b901490f161e2807d01022634454c1bd07b623821e2c3c5037a06e403b80a712b50f160de8077036e256406580c90a4614d413683f50106282c19081bd010601dc0db88b501960f741e784ab078a1b446e88a05037a01dc0db80c904a600140f188a9058a27aa4adc08300fa265a190c1b7037603cc1904959879e01dc255803d006600fc01d8959046209b41be81bd03720e04002807d010627ac4cb8a0512f228245078e5f07c2085c4ff83c503fa1e14368495986fa06f40db81b90702001403b807d010627ac4cb8a0512f228240528e5f0446085c4ff80cf03fa0f743c286d107890bb61be8381044200dc10c42e785da0b9a477c203144121f63bb82988f5f06dc0dd887d02621eba3b4c1bd037623bc3f680590ed1255e17b81f690630bec17981f6866b0cd419c856c81a3136427e8830819f033c00480d086cf01b4039841b06cd1d063aa81310e81122601583e309a91216244851d0909) (q (ReplayFast.packedGroup 6 0x374433f88fd0f3d056e0d4815a9dd30b1414a829911fb0a6c14881d103f6382a16bc45911fa3872137c2d704de07e2773c4b11dcb0f844874ee38a9637120c3c083030e30c2770caa101de2aca27bc45909ed259e16489669dbf0b2422e8eac9dbb0f847134edb87c21af276cc6950fed3b3e0168ecf0c891e5e22e87969daf12cc6f54ed5851603aa769c9df01de27c2723ce47045d3b4609680f49d9f11743378e110e2e05d42144ccd999a03bc6404ecd88ba0b2431f818b1c9e1ab40a081770f593b2e37184249d9314bc7024ec7847e269415b4ec5858e3812761c02102ae04fa760c5f70ad93afe2b086c109ed178e01185e29d7b12f40484ebb8486073a753c90d04860de41be8ea68303066c0c0472589661c9445a4e5b805a0b1443e4137853204dc0c044679cb6119a486c00d0486243225fc3710a560de418b84be8aa3152400585509d6f0acc28c4eb5896220ae040882a90830a8c4204eb389ce074a2a8c0ef0aa13ac634a81e09d5f0b1c6da4c8b8592322a6b4c2c5059235a2756c07f004e066c30cc6190c7d3aa615d814c9d4b12d41858e5580fe009c0cd8e550c7d173e2e785c8991b30fc0778c8c9d47318c0778cb29327264c6574ea1998e03bc63d46199c9e050211fc23f0c313a7655a80ef15492ade5d980ef174d2a9e55b80ef154d3a5622e88fd0f593a4618b809084fb22dc13e4b11810201f45884e8f84ce1e8a745c30b0531322664e80ef189d276e4ed8c888fcb12dc1e5427d92021f94106880303ee074413e835910620ada741c2cf03c1193e418864e920b066c28948f3804223ca120c9050482238232ec2650f450bfe32e82fe99db007c4cc45518aa20c1474181510a1a1f2a645cc8b058a33b2299c02d058a14ca743c5491d553a161518d329d0705442a880c7060921ce0ff80291ccd1976005865c8aa30b6423e855110e53a0618382988cbb0fcc1368689028a19722a8c1f70aa2053273fc029133139c616286de9cdf095c05f4e6d865a0aca721c69f1c8616e2735c2a3052939a623983ae9ccf14bc3fb43f187e20fb41c14e6188f20fc41d74b4b96960a62513c4b30dd61b6431e8453075e0f746f54421805a289a09ec29b030610840958155027939760108a8687430f9c1d04e59804e266272bc1390531395632d81809c8f08b4721c30709f11c6622e82c90bf2109470887189c7f00845484a27858a289a71ec2c51c09289e00686950d5e289c0f142ff801600341f985810d1209b4069835505fd23e642e81e28b9f173c1ae88f88c6b0b2431a446b88d60eb271dc02f0766055c10180629c67080c0ef48b5810622d2717cd2101e6323a715c43d084d389665680f31b05143e04183e31416143a711c2f9061d38866c180f118b9316e62d80f301e23082335c3e30cd5386666c80f31911383618a823099cf09b46734e099c1203cc0788c2699cf002c00682310cba0c1c72247098e120a62618c45b0c79227e61880f119cd0b2e1f183fc835f227c16581af0c01382665e80ef18e10e4e1c9863c9c0f381c07880ef1925381e60e80f31889380e62380f11a7137fe5e98ac916b237bc1368d3a9beb390c1e44df18db21efa6f2c3070b0129660cd8a5898b732ac0778c5a9bbf05546ef4de38a1a06aa6efc3b100e52ee603c8bb88c17182c2e945ff80f60a942ff46a78cca1a9a198c19106620cec117434380da0d0c03948618d2a1abc4304dd3853e2cb249ec43d12792186006886094af295c6dd8d6d0c0e302a61dc0790c8930ce1338304985f208c6fe87fe9697060433d86ae968f00ac7418396963b1184164880694d3095c1fe4a61805e323252cc4610281290612981de944f217414c40bb833602ea511c02b00fe19123ffc2c50ffd285e0fc82f503e9182e305857a8e131c243544a139ca21c5a505c02b13311aee10686ba940738ac2124a01998a03bc63c49fb988203bc64749f9988e03bc64a40bb9d0202ea4edc0ef185d274e0aa813e85a70b4c0fc46cf88b6389436749d182aa042a4d9c1ff1c15266e65680ef18b9264e0778c5e92df11641cc496b84ca0c124b1c1f503f20bd41104961998603bc63b495f8dc6382445f8173028120762598083103913162628070929f116c017839a884712cc44c86eb08451b3e22d86ce9277099c0fc40a5814a02a427483469273114c1b149318762114c2b2492d88ea0eb2494c1ff03fa2a4236bc0a50dae02aa48fc2b1066e049224ec2fd093a0c3248dc18302fd243e22d802f1c4d240e017864491fb381c21248f786a20ada476c1f90db607d2474c36b06ee0dd416f896a8adf15bc05583331259225e0fc827f04410b4602082d111ee07da2fec6150bf91f8649c889702661f8244fc5030ddd1f9e474889f02621f9a474c139026a1e2a471c3e10ac1237e0dd81b9024523364668ba9053e2fca429c08710a5236e13388ea919b0a841528ba2918312cc21348b589660f2a459c66d027d22866f68dea8f2f07fc3cb4899810618ba3cbc02d059e07843cb85f891130a843cf488384a6165243fc0870b96214c48d85b290f712cc0418df490470a84411487388fa010c1d6486d81e20472430c2991b9a217618382530461214e12288e2908b094c2c844bf897e0242420c30b096a384a11dc23b04be08b240ec187084d0b9604082e482e318ac0b844898102) (ReplayFast.packedGroup 6 0x3bc22887a714c60e2c1c683b1079e020c23fc3e11be905de07d838f0e8e06ec0db85310a4611fc0a681770a5603bc22882bb0a6a1d9c048830705321abc708838b078222dc1a5866914ce284422c863c8cd315044eb866914511d9e291852b097915ce3b38972888714d41c0859906fa087c1b88277017226fc4e48973138e110c101890b0ae624423c5c7fd12e51de612b8a5489db0df41c0821f130a25f44c3825711ba13b4499476787d2261a3a3c5310a460df40db8371037611fc16e814c82ef14c4291837d036e0dc40dd847f05ba01040a54175928e05ae21d8f1f02d503ee1a5837d036e06e41b881bb01f603bc09288df08760a6c0b58041008600ec51689c302ea114c0a682bb05ba0a543548dd11c0a29243d384be82eb148c29584250dd619fc14b83071d7905ae0db81bb0292052c15d8453049903ee07d894a820306dc0dd81491096052a07dc37906fa0acc295853108a20d2c07d8a11054610f442181bd0ece06e442b8e5f132e023c121891c81f70d2c0de81b901f60a7c1518a250202061472f89b0820314ac2988451020212cc0dc85230a5612f443541018a56148c0dc81bb020212cc25e878281f70de41be82b30a5614c422881bd036e06e40dd816b087a292c3518989002603ec3bc87471066012c3c5817702ea1fa63bb82968f17148c0dc852b097a216207dc523036e14ac0dd80fb0f1605b425e87e882d706dc0dc8857113a05b40b58e12928f06e40dd8124897f148c25f411b837a06ec036806f03f60ec408d48bb8642292a451c32108ee2932405c80913811fb60db81bb11461fb43c881391015228e45d89470266228a45dc135026222ea4a5c9e50a7a279a461c45b08c2294a40dc5230a6a0fdc0db884f1036252c09888c2926b151c29d49239302270c4158a488ffb0ecc4e347f38ff21fcc2da87fc8c6f18dc1e84921858a0b3c521405387c62732027c1bd0376013c3ac804d0f55013e0de81bb00a6013c39f489188a23932427c3e31e46292240bc031036e06ec6ea8dd1073637342298ea88f1304d409c87888fa7134c434476387120ec440b475f92461d7c05a888c8697294429e8a4e86470df41bc838106e21ecc29e89fc82b328bc2598a0481f30df41b882e30a4615c43108535015e0fec0de81b7037206ec1f3892112661f4c3b1884f112224d449180f9064618ac13d834b02b13c962988535078101660de81bb0fa61d8c02c88dc914b27b42a089fc90cb066c3cac1b70f2a229222fc1bd036e117c4324f2387c20f9c4e14f21836a28e24cfc3cf10f514a64b4837d06f20e041b88a19137a27fc4f689d7133e00a40cd8528812b268c4ef8095140d25960de81b712c93c7e14d88de9e3b23344de4be5937e27bc5028a2b145e3b7c51b45fd8b3617f24cec205040628623b0c9bd0a7e271a2e8c97b0a7e261221fc99d0a7e26b205cc1bd036e174421f876101721d3a21fc1bd036e10fa49bc4ab060e0242361ce111bda002c3618428922f23fc1ec87c7070523fe226844f0705139602188fe86070a1410f42eb922e0c0c14381d085cf13941a44213842624dc03a41f783ee09fc0fc41638946058a0d8cbe507c22f7a0acc1b102620bac17381589e370d6c0a786ee9e330ce43044e99806a0522398c7e103210aa63988e99055122f61ac88bc9e2f105c2b54f01882e0e2220ec41d1e0108e611c8f158426073a758c0291d6230ee0148c3a9e270f4c1c44f118a9a09f2787c6e3186123de17988f68b2f165c27346f9854e37446ea803108b20b1c37c8704908310f44204707899e1834383427184e224fa786c03502ba0d9a3f3c2d9008207da0f3c1d3039e0a6c0fd81e68fc3048c09384e5032d0bfe04482ff001d14063f387e084d71364280838282c7047c0b1418180fe060212fc26b04bd3c2e2a382890b15222e3e58ce3096233623e5c4b71115051e1fc81470a1a1f2c3e64f099a9e12dc66e4f078d8a116c69a4f058082052277fc28d039d1c1e2f985bb0e0d1a3e34781408413082477f4de38192378c0664f03883a1662780c28f01d13bfe11c81ce9dfb0a543548dd508813bee25285da8b1315141f785888217055c009810a8fbf0ecc3ef436986d20e2a744c63d1d1222d21b4c38d06d210da775c4ff07053b3e03c8ec88cab39d432a4e618536219e43388089c7715246a3466b802638ea0dac0810cd505c60da817085830204160427d806e09f2479c01311e520161bd8804831f03c40c7426f811209ba49dc03f1cc120be2a3893a8477021c11d4709806620ba303c6070bd700f42f5407181be00cc03846db837606e409289dc8cbb00f40ce433d84ce151c0fa42d78cc20874193826f06a21b6a12fc25f056d0b4e02285eb01121972137c54b007a09942f582d304dd04f6013807f0c7e1ab4727843b033604f20bcc02f08b60b1419e82d702f205d4384433d858a00bc22d863f03163bac72d413d9caa0cf409e82968483021c120417388ba00b47678ecd0d5e1eb40b981790d1d05ce016871702e63b32738c02d1ce13be61838ef7811208ba137c21d04ca09bc46c4ef586720aca2abc55701993bce124856c9de332a40778c589ddf0f843e448fd8d921b3435686490f3e23f470e4eed992203bc6214eeb9c9e05dc0a0495f805e061a16bc02f08b6257c21441a988b20b5c21286e30dd6))) (q (q (ReplayFast.packedGroup 6 0x282402589f3145a0b1404187fb009627cc516802d06fa0e041fa4217809627cc0de81b70bd228b40f18a39058a0df41b882db005a0e041e282170d2a0fd610f804f0c89085e02589f3037a06dc2f48a2d14720b1421741e3809625dc0db8979037a17a44be802d0a460df429a837105b625fc16282170956078c4c084c7019e0f741fa84f907361b1c70f8dea89f3012c4bb845308c2172c4c544c7837a06dc2f4897d04a609b46e689870d2a0f8445043218a4606f40db8535019617ac06441e3809625dc01681bd036e00fc06580c907ba094c0f18e7d1bd5085e0258977037a06dc2f4897d12fe0b1410b802d01220c1c14c86a91baa37441908981007e13e40644321837a06dc6e682530192033c00583dd098e1caa10bc04b12ee06f40db85e912fa0df41b881bb13061d9c048830705b625fc4bc82c505321abc7088083096618f45a581330fe905b603d86f6829b06f40dc81bb0e8a016c3ba40618c6e0182058c8b91341029601d819c80af00c429785948097015c02588a91345012e02b812d0a4606f40db81b90a5606ec03e80a501e63b4c5038a3b097a005c0c284b301221d2c41f8783060e392402580b112fe27043518610814b015c0de81b7014a27042f4881f0c210296057816d0956015c03e8523036e14d429581bb097a13041908a3907ee0f8c10b8a3f014a0f340a6814b0da20aec0208dd11c0a28aa10bc057064228e4255837d036e0dc40dd80a5029a052c0208a2b05ba085c30a8543108905b602b81bd036e06ec5038669145601042f4814b1382114c0b68321147612cc31e86e51c3e1b4c51f826708be0f7476b46d387ce3b5a0b6c1bb036e015c3348a2b0082052c22981bd0bd22704503807d0a4614d451c83f700560f8c0b680d712fe22dc50d801909a919a602b8a070a4606dc29a81bb03aa207c51c861113820fdc1f1816d01ae19a44bf416d837a06dc0dc87490ea605b43b846118a4606f40db8535011225941a685eb84da0fd22e3ca190a7e28c22e1ca0913c206144d3455b8ab626745184177837a06ec35140b3945a05dc4be4059837a06dc02c875d016622022adc1fd11dd0d2e0de81b70ebd085e1e284ab07c60f3440b86d082d70e6451640a588a6015c1908f2080af015c01a834b116e05ac0528321143a14fc52341eb853e043202bc16b014a0c8407981b70376015c0208f0505b2052c22982bb042e28244c0801f03d6293403f887d1302007c05785230a6a0c1c04884ab07ee248c4cc85a30e361c8a10bc1bd036e17a44e141eb802615cc4f04057814a0c840b5837d06e228b410b834b0076270c02b82dd0b3a07ac3548dd11c0a39cc52441eb814a0c840b58a2d042e03cc14a829b11be278473588ba80af07ac1d8816b014a0c841a5803b138628b410b8981036e06ec0a68611004602441838a0900fe0a6435486af1ba2078402b8644888714c41be853507020f0410f8768885f178c523434b814a03cc1be81b706e206ec36d814a83d70294190816b01e614c429a83c103d5085e0b580a5036e06ec15d82c7114605320f5ca2d13020df41bc83810ae6046c4f08a1d042e0abc14f81fd11c905ae05280f306fa06f40db8371037605ac01a8e9900da052c23b82dd03d60d2c048837906e219cc18b434b814a03cc0b58035037606dc74c81bd00da052c1be837108ee0b740f5842f0a7505ae052816b06423c920b5c0a501e60df40de81b706e206ec0b5800900ee052c0a4806f08a611dc16e8573088617ac4db89730696004c31786cd0f160e62221c0a501e605ac0db81bb001205240a582bb08a601dc01583e30ab60c1c04884ab01a20e1c1e784428ae706e40dd844b0249156e229855b053105d63bb8e6a82d7029407981b706f20dc40dd8175029a052474c801d007615cc0488307062e046c2cf8437089605ac229808107c6170c4ba897b003613522e1c6d30f76275a0b5c9bb12e626f44e5808302d515ce068838a88870f8c2788de1078d05d62e380a5064203cc291837d036e14ac1b881bb05ba11dc43a859d0872052c22584ab098200ec01a87a707020dc413b85230a6a0fdc298837d0ede14ec10f830f0b32170c221878b02ea213c2b984ed105628ca2b9c38106e209dc2b984ed002600444c745738ae60fa400889ae8db7052423b82dc8b8f0294079863886970094015897282ef0ecc518417587020dc413b85230a6a0fdc42784ed00b20ecc3bc411b86fa0de41c5844b1d6d0296052834a81f7398c05e40a5814a00d401d804102ee03ec1c7811a82d737ec00a87768237002c004838106e212fc3d3827706fa0de4116811b11be090c158411b8a5614c429a8890814b05dc07d838f014a03bc25f89430a5614c4228837d0a6a0e041c583c112b23a9c10c41019d5612fa052c6db01f6171c0808177036e06ec0a482d902960aec22985310a5605ac0ba8031023611444e781e912ea06f41bc8011131e0e3404f80a48db705dc0db81bb02920b6415d814b08a6171c08080fb00ee05ac018811b0e8e05d44ba8011010e263a0b5c6db02d627723a3c18b0c8a12ac3578e81012119a601a8e9902960aec229811a8b8f148c29584bd01220c1c50884b301f605dc25f8669071e14c42e3843b08a23c7c70945c78a6206dc29a81bb07163aac1e080351d32171c0a54669928628d401885310a56) (ReplayFast.packedGroup 6 0xe04339854902de0df40de81bb071610dc792800b1d4e1cca033c37106f2024418b808f12d2024403a859d06e20de418b83811ce6023c13b86730a9205bc1be838d05660234112804d073a18bc366817707120ec479280930016019c21c81d108a605640b58399109e29245348a088127012c1be837105b601340bb81bd0376003c036842d03f6014440589be811b0df40de8381037608b40e9800904320e240368f2480eb148c1bc852b06e2250c0b9405588e60d8a028c84f0a4614d41fd817703761e5440d813902661fba026c8a900aa024c00b8051009a02342e040518202024c02a807500a10406049801702de252a049c9ad0a7a26c2045c38b079e0ec423f4055887e0064510853d1449014600b801112ea22dc0dd81bd0d4627840bb804b0a62148c1be837113c6120422d805105b6015203ac177009614c4291837d037a06dc0dc8371037605bc04582df090601d2045c16f02ee012c298852306fa06f40db81b906e206ec080854b0a920b6c240807580a20154099877b01161cfa02ac1bd0372217c045876a80a305dc0de81b7037206ec09c878101161d02026c04d071610ec0bb805100aa26144ba816f130625fc4c48719131601d44c08549020101d60bb804b0a62148c1c7845b090214ba02ac093071206f40dd86a3116e13e4037803300aa05bc4f089dd136e01d41f189e102ee201c16289de80eb05bc4f0817708a611841c889e900ea16741b98438812706f40db81b90e9e022c41b4075837a06dc0dc883b01161d4a02ac1bb037a1a8c0bb804b0a62148c240852f08be06ec0de86a300ea13e445b81cb11bd01460de81bb131e25c40b786a3012501360db81bb00aa0134028879081270dc41be837907021e940bb804b0a62148c24089a708b615ca046c1770a6206f40db81b90a6a005c008808d070a024c2e383c1116e04ac0b789df098e2772095c1770256117e4f0845b13c504ae45b81b903760494095800b12b2072e0e5800102ee174422d8a2f08be28ea2e8c00102ee28b422f8a388b8f114c0bb853106fa06f40dd86a312ea05bc4c1845d097e0c3c4c5859b1ca5024e025837d06e20b6c16f88b70a9625d40b78100811b06f40db81b901261d0c0468838812706f40db809301161d422e0c52f0022005c02585310a4606f40dd85c10d460e8c4ba816f0202120a2e0c3b1000205dc02585310a4614d424083c102de22dc4ef89e113ba0b141cc8671028115ce0bb804b06fa06f40db837103761d543cc804d12e222dc4d182db13420b14453452f837a06dc0dc8755011620f2176c1bd037601d4176806e89f306f40dd800b00dd131e162883501161d3222fc2c503cd110e44981310fad05ee0bb80270c7e196c0bd442f837a06e475c417d860e1fa20bdc19b02f624dc0be43f5896e39521d2c45d03150e760bb802d005e28b20bec027033605f21a5c6550c450c8e133822c86431bf44b741e3805619120bbc04b064505ce2608e9082df03c42b9408f8112023a05bc7f90266254a05ac5c110460a8c4eb404f816a023c025837d06f20e041b8854d0a8a15241cf83a3074a0b6c13b804f001e03c41598177043e07440ac816f13e228ac05b8a0682df012c1be837105b606dc0dd816f13de28d450c82a10a0105be025837d06e20b6c4528921016e0d2c12b8a0e82b3012c4df89b9138e27044e58c2f1379013e1c083710a9a023c2a28277045a152405a83a507460e7c3b38243049225a41be838104320dc413b804b05b606f40dd806d009e2f940b9816f08be0f441908dd113d6283450387ff13fd013e1c0837104ee012c1be82db03c6117c0ac8321009e27ac6458a068643012c05b84b313e902de0de81b7124221940cd834b016e1d320b9c04b137227044dd89cd02e6271207cc04b04ae03e2027c04f0696095c4c341e380960df41b882db137e25cc4e08951009d05be0258023005a25da05ac0b50aca15340a64055837a06dc0dd874f00aa1cf20a6c04b0a62148c755814c82d3061442840b5837a06ec0b7807503c61744025837d06e2078c1bc8381064205a402dc16f0ab6012c1be837105b6016c3c9804b06fa0dc416d855b016a0b247438a36842f152429d405b837a06ec02d40b5837a06dc162821710f21d6405a88f08643023c3b0405b8ed21d6402d87aa83c73aec0b7c37d037a0e040dd86a1043d023e0b7808f00660c820b7c177011d05363398482811f06f40db85e9029a171c0de81b70bd2078c047803f019605342ad837d0702087c0b78793042f012c1be81bd036e0dc40dd82c505b61eac43c87590266016c47a839d0ed105be02588a482d325543d9414d87020df410f8eba811f078c0de81b70bd2012c1be81b906f20e041b882171e4a05344f7821f0f660ecc101875b109205a44f68e5f0486265404788d282d30e041b8837d00960de40a6853f0f6505360f1821707ea0ecc01281bd036e17a41be8381043e02cc217814d1d76288400a8a0d08860f441e2816902de221a221c1bd036e37443c281df07ba22ba217c37d0702087c75d855a87eb3c9410b81e3037a06dc2f4804b06fa0dc41fa82db0fd90fd6792804b06fa0dc422982db06fa0e0410f81bd0372110c3d7855b1cbe0fd4162820314790fd60128a051342004403d84d0842f078c0de81b70bd2012c1be837105b628e410b8091060e)) (q (ReplayFast.packedGroup 6 0x31e04481a3018e08c44758316873f345429e8d18873b14f45674399979a15045f343919ad6081468b4383995211646554381987e080c623437d8a7e2b9a1bcc53f15b10dce0ff8a9e86e314fc61343698a7e2bc21a3c0830fd10cee1f5809e86430f6c1c642fb993614fc66342ed9e3606b2152c2a516450b8e171829f054a3632171cc790542317216dc02d02750ae633f8a26856f0ddc1bd82b2855f0bf4749428381e2112c02340978a9a0d8c4c684ff013d01b6004815d1e1a025c036409b801a0574091809b06761cc2139c0290e2a066c73c426b89fe13642228133013e02cc387425f801a00241d785390869014e0a581530946014a12ec0431259093e077815d0295092e22c86a90d5e37547088320841f083c1088094844b13ac19f83468447088c5628acf05462a72111c22315d60a94550422385420a7c55441d796022b2c1508ae6839702240438a6a837b14141c4840b017106ee1ba82fb0fc106e604083e30ce9011e0238434836f0e341c583cf101905ee006800b019905e67208594808f011c1b44177808e193a0b9c04704bd05be02388fe82d7011c48b4159808e09aa0a6c04711ed04f60238ec68273011c7474135808e2432099c04707e104c6023887e825f011c26b412b808e093a08dc0470d310446023825c8203011c46c40f9808e2342076c0470f450346023886e819f011c39b40b9808e1c0a05bc0470e5d02d602386048167011c29b40b1808e044204fc0470705025602382b6812712c428f40918e2e204c38a408f814203b2046c24b1dfd01d604083e300561f4a02dc14b00a70bdc0b3404f9aee14f46b8404b808e03cc1dd847507520eb429c804b07161a5c224840b088a3baa026c59d1ce5012e1cf8388808f148c1bc852b06e205cc454804f008e01340bb81bd036e01d40258a151412118401784d50c8a0f441ee83e307c21a546ea89bb141e023413980ce8097014c0b78075008e01340bb805b005e0f446ea808f009601344da89cd13d206140bd404b88820ec408d805b02ee1184047804d00ea013c025805302de00bc1e88dd5008e14c4291848706fa06dc1bc837103760ae416f850109e23c72046c177005e06f40db81bb0882183c1d883dd019e094c38a80b3006601ba02dc04f1496013c29e8a4680a701d4029843b009e011c298804b0a46121c0268177036e14ac0dd84bd00b629345228a0908ba108c2598827025e231a02dc04702ee230c017804d07a218fc6ea8e0f084a13c404789c480a705dc02385310096148c027848700a6024c0488307009a023c4b4805b005e230c1e8808d1baa13c202dc96902ee013c023804d149a28e45228a091386016c09e8e948127167c2184053808e148c02681770a560f1425e816f07160ec4047805b005e0f446ea844100a60e5a02dc04f009a28242e1817b1385013e1bc8371009e024418b81bb037a1a8c025804706fa0b7c1c0805b1d76087c2a680450f9a3a6c0a683af04460a0c2fb8568811b011c0268177138227344dd8ecd1389016e1b8837901220c5c047804b008e0df416f81bb037a1a8c0bb85310a4614d41c08221012615342a280b70b3209dc0468483074605bc157815900b625f407c8986812706ec0de86a306fa0e04110837906e2024418b804b008e0b7c40a80b7029a0232027c5230a56130425e859f1cf6013a046c0b10169013e291852b098212f42cf816f008e012c027842b0a760e8c1c5404f8a7614d41c0859906e2012c023837d05be024c0dd81bd0d46153410f808f009e09dc043809f012a0232058c0b102ed02de2ad898512f607fc4be40b582ee06dc0dd8824816302c409c81351c5902c60bb81b703761edc0988884813f14c41be85df06e2148c3108177013e20b4492895311ea15d42ac8a54813f14c41be85df06e2148c31081b7013e223445688ab0aea16d4532409f8a620df42ef8177037604cc05b87f30f56156452e409382ee06dc0dd80930fd620a2046c177036e06ec0468442812b05dc0db81b90376025409c81351c5a1dcc0eb80b0812b0dc429180470c420df402582e302ee06dc0dc81bb105a1e042ba80b1059e2992049c177036e06ec4148139026a1e72046c177036e06ec3c44075811e25a2033c00900dd01661f0858680a3196c0bf404780960df41b8807505b601340bb85310a46011c25f808f1d56166c7398549090201444df89bb138627140bc89c0808f167403a85230a5639cc02384c1011e19cc2a48059009605bc026839d078a1914357837d06e20b6c0bb80d100a226fc4db89c113960b14735405980ea167473980470a4614ac26086730a9201641c08371011e09dc1e2816f06fa0de41c58f251d6e0e2c1d8852b071a0f3c0b7804d073a191435786230c8e18bc36681770a460df40de8381037608640368009001608b4118865104660c1c229809502d60b1405a829280b30e041b885230a56130404782770d3d011e2ce8e7300ea0df40de81b906f20e041b881bb01220c5c04786730a9201640438e5f11c20864023838b086e3c94005806c808f10bc025837d06e20b6c1c282ed02b2011c028842d013d01661b8837901220c5c33985490b3a39cc29a83810b3201d404782770a460fec183804b02de0134298837d00ce02341c2811b05da0c3c10c852902b2213c05c84ed016607f402c408d8b3a) (ReplayFast.packedGroup 6 0x5462646b59636006460e461d859e3ab219bc33709d909a62a1826889e31164278450b8106020458640e18a161872019c095022200cc04480e11bc5025e02280968abb1b8c2ae86b48f0f020432240c182ba00d42ec80730516030410c81ad86da06b2292c52509d917162e28915075d1e161f183fe8f07112c0db437f88a60dfa3c0c2571c7a1da673b87688ef706642e847798076034a050c0a10f0d083e10787e28eef14f469e4775804a00c45614773877211a41d6477180262b0a3b5c01315991da603f802710011d7600a801914e91d6e3ae802d0eb51d763ae8baf00462a123aec029004e1d72235c3b908d51d9e71f8bb28ec30c044ab475f83f2285c4b1836f05bd1d7600f8ab08eb7009c0108a888eb31fc418e845313a51d5e00b863e8eab10f4709471f8e3e38aa3a9c4b31c55182e15d860a8ea3098c04a46998016003406f869906aa0322157c9ab055e0aac746449d84061fda094c49d02510e8604082570741127e004800d029d056624f81588cc703143d444d985b2198a04bc4d9092e025a2adc0450a9a0eae3f883bb076a156c1d543b5876a1c4207dc02901f51d3e0178efc8e9b00bc52c457580523b3a031c02500c50e460df839084e701fc139432b802e15d2154c32b05511d2e04088d689970f9c26543c5805a0f1217fc03f05fd1bd60968f0685af022416b4131847604c22c1c58303a505be1dd816e8d77020c3f243eb91b60faa04bc045012d0b0601482c084c31aec13044fb805a3a0a1a7c4fb069d093e01a824e809700e402546b18a8a1ac2347c25b1e1503e62a380f884e3151c13846058a9224ea06dc60701b504de00281368bff005c2ff413d841204f220cc76f07b609440f784190ad508f612d823c8837106c0348ed480c70ecc10180630de907d634783888197002c00680d3019607d478087c086470ec43b741f58016003430287c281f3002c006882f04ce0c8c0fa8a1701f208c2270c41b07810a060118e3284ef0a04270827686bf088410d82f50f990d661af83590291141628285070b211d2617a82188e8f150454a473385461cca3a2c3390ad11d0e16382c9194505e601881788e832d8439fc54117350d0638a8d7f0682347a147c28f1e051cf62a08dc08e6f14f46a84733853e352a398c54116011b1e29e8d748c9f14fc53c42a58d8e193c1528b548e5f360422d8d8887070b1c16783828e4732c41638cce8e3733041638caa8e3332b429e8cb08e2b1c5414f82a118d91c567428c428e1f15046ad43bd877a3c4a381cd1b0a8235d2319c0b50e55119e14f86de8703119c31941b384f206ca1b9c53f162908161b9820507011c0629f8d988947136c27f84bc874f152423983a6877f0efc1c584a300dd1bf6021898c8def12cc415449d893a10d2139c25704e51b9e01f85491cd11b6e1f387570b5d1b1e32782a305422c7a353c00b0ab60eb217ec59d08710afe3b783db0c8209440f7838d00d20afc056416385fa058a350c31501291a66019808501be378a347cebb0832249a33ac0450a9a07d2338c2c703c119a66e887f68cb306dc32ac43b0e4d17660ae80668abf0054373420583fa081462944a19932323c1518c1c86c312841b04373954a0dcc54e44a18bb2150c2af859906f612821c8c65507222b6a32ac1fd03fe2bfa1b0c5d91d56157c1b0837509430c3c25084a5070d194e29e8c4a8c9f2d7c6e98b788bb3157c77d85db09420e1a1a7c34f0bb1191e1f6803f076e0ea231bc3cf1c6110de21c84370c6b11b4310c447013d184603d8e4a89bf0c2c04184b7079a1b5436c865b0d5a04dc0bf829702062262053c0a709be02a2302c40d0836032a2f5c44b0715177e2cf82828ba3057474c45c785421b7a2b2c03b1bad0cee1f7833a82df00e43f8816f075506f62b281bd1135170e20b831e8b831164212437f895606d2112c0ad044a15b2075c37f1e2e03aa265c4cb0b5d14b62968e968b6b1b2c6f682e48b5f0204473458b85921174347457580f600c472445738a9211cc196c439064b10d41d7898d09fe136424b809e829b0cb40a642a98b5e0c9408382a88ab7141405c45598636068229bc43b079e1c9229ac2950d4e042a243c543090d14c61f1886882df14140b7452f8c1e194c3d642b185e60b741b582b08a57153440a442384863aec117822d03a6241c13f84228a470b1c2f145018a8a140408b83b908f6027a274c53d197d084e1c284ec82df0e241c5840b02dd038e1c2815d0d46084c20b809901d205bc23d80e2832f049c1798522813b028c274800f03a602740cb433789d20492071c03b02ba093c03781a501c605ba0cbc337032d018e32c80628a5300d43804523923e049a28fc37706f60ac2280c043075513e663987a115f913b63ed8124893b127409244eb875e263405844d780f6004431f44c78c1e118436485d70c691306140892e897f0cb41a88316890f18542c5448381de3772240c4ff07f50d4e18b8353045911fe1f3808110c5117e223838c889315046bf4443858e1b7a220ccd70a7e33e207cc35101f110fe18b83530d3d10661468418885f140c0d6408f882e023a215c59d08de10e2211c32d06a602521f8c6ad1c1e16ec14b84270b5e17c21f5c2670462151c417835101a105de022854d03ea20540e881cf06b205da1e2c2cf08c204fa1d1c07b1771))))) (q (q (q (ReplayFast.packedGroup 6 0x37ec6d6447d88fa20da39fc81d0876267c1c64575858e23e470e447d85be00a41ed88a907190b7e16f882305be020c01487011d0e11f45c68b73058e1b7c1508b8a88fb3a1c04180290c8a15d434a88250e7e15141d5847d0ce2222629f8dae88fb07540fe847c8e7f36ac4568db48aeb21cc2ba8d83058e36ba1b9c541114d0b7e04188ab06e622ec74380290c8a1abc40e843b0e260b7c46188890e7d230e29e8b7485bf191434a82df16f122f629f8b9091772e0c29e8b7e915722ac41b48b98a7e2e9a41bc541106d22de2a08c0a915700a461d869511563a1c457881d08761c4c2a082df8a7e370416f8b00915f150429f8d8c915b07fc33848ab810600a431786d918761a5436985411afe36946cf87a703fe19c46d348a988762072453c53f1b59229662487a71899228e1628eac914300a400880d70766080c030489d8a7e30d244cc53f17e1224e29f8bc29123008c566488d992a221e29e8c988ef72f6429e8bd48b6f0fa412b85b7168e0aec3bd488590c634ba440cd350f4e34c243fc07b00fe2c3a43ece3b1a5d033601d80cc90ef2d7400b8c4890df1e445388013163d21ae0088b6090cb0e7456548638a7a34ca42fcb57002e310a42cc2cf08c21a9a27cc4f9197d215e6d787a71b55214629f8b28909f14fc638484b8f4e31ea424c53f1711211659487a11679210e3658e110fc920fe3d38d8e8fcb1f942e045ff887617fa41ec53f15f11876230861c907711640c5427784ee08b241cc07f1ccd20de29f8c0a906b006400a864e9067008c546482d8a8214fc6cf4829996e20a45d847a39b021e8c38b8ca8905715046d6482980fe21ca019c03302223832413c53f1b3920962a08d868abf07f42af8ed8904714fc5ff481f9bfa1bfa40dc08904da08b2199c5b904920f6c21f83330ad9205e03e80190b4d205640a85490a8633ea40acd0b0a8a33fa409ccf90a92341a406c07d16a1189e29c8e0f0c4d1e5625586968cc314f467542f581e61e5216fc1fd0ce102c60438e14812f167402282290ee6025c239805501f2263428189450161087610e866101120bd416f4289802a3ad20f9c351044207ca070c04104ce09c44b182890d1e038446442df917a0b7a405c0451015051e022877309b618c402583ef01b6051a091c045024620ba114c045043a099404483ab12c60dbc1bb8285062e08a2405c26707561d7a400c3db0d0d1f3e1f08a0308760e520a9c30505b201042a8815102a614343e747fd85ca2ef2352c0930d4a1b3a3fcc59f06491fae25885a68e730c4c1074735803e020426ac5a70fd6062a22fc7eb11f50b5e26a87350b4d034616b804104ca022449f88eb01a1103625c87388817340c29e8d08875f11cc2ce8773075a26341d78503016a102c22f840c85cf0f6c12485b901560b9c1c647f581de003a249c727079a10ec368849307151fb604484828ba3021c31d4529932237c2284c7ed19b1065e0cb81cc81830ec429480c089b7208423a84db0c6103062e881cd0a1203021ffc3e107fd1fce29f8d068dc31b843f7c53f0a8234121d5c03907551fb629f8d008fab0f6c1af46e199b614f466f469183861b7a2ecc11d0bb21e8223dc47b0a5218ea2ecc15d0fba176228bc5170d2119d6674853f19a50c9602184750d2e03cc192435f84923b042dc41278f6a12fc0e9412384ce151c022855b0b8a19d4347835e8137021c0ae809b0246049c3ea822a82930524484814e82171b84332810a8ddb0f6c37647eb87ba24e223cc089084502e62a483bb007202e2031c45b00c50ed62a4800b01730eb41da84790171038e18f871301c61e820d4c8fd03521f9637d87048fc711741678ec30e3b394427d417987d2095c0bc44d18e3a1bec2684749858e1b7c322829b0d2a07440fd86708a531764294828b0e9111ee31d81cd0ba211ec06047db8a9619da3a7c2c90e9d1f5e123822a80c7004c0ab80628fa700a476443a982660ea2360c24303cd025e2ce8096842b0aac10a44c58d82062a037c4c500dd0b362cf82cc886711d407984328f872c7c5948b23164230bc596479d8f3a2d9a0cfc19f07ce0f8c6ce47c1853e1fa23ddc2c50d4f00c47208e0a8c430f6c43b42ed85da052a2e9c53f1b21172601883b31c6a0a022d8c35b085d0e6e018845d001600346ea88bf1ba20e6c1ee8090862316b42d8831088c70fc423145838486160a281c5c91c46174a08bc04301e611d431883a9022e14e41db85030c4210d21f7c47501e6010c02d416182ce058417b851a82b3111c2a4859d0b920564353416587de059223ecad715f207fc564415388fa054a238c30b052d103620680b0834b03cc238803b034a014a3dbc0f305dd146e0798e3688a3146c28e84508d4f15242ce82fd0b92002c27543b981e6010c029850d0a06045a1c3c44507720e1a02dc05b02a5102e2ce85490816199c21883850d4d136e3d5844b01e2136c27f81888f6703cc01d805283570584749851d06da06aa3d7c03907511eae22580f1086514d616285348f53074c4838e6c8f4b112c38943d9888e0f623d1cca917da066c677479d8a7a2daa3ccc3d708bd1e562cf809f016a11c421c41178d2e11d429c81168f27167414140978a96199c239809708690d4e22d81b4831b06341a94791802e00640088a9c8b2f165c3c6478b96be14f45ad47899556) (q (ReplayFast.packedGroup 6 0x29c207866d03fe1a44096819b034e1c047438d950a8a03d40b78aec8e0335f43d38d808d233bc44c9854507563b82336c2df014e103c00d899b0336101422e87170cda18f2341c1711521199e2a283aa839b14fc01487870d5e1a542f280bf1b5615d40e6457b8a7e3892202c83f1b1506ce04180290c5e1b64369887307ce095c1fe8e24834f284c27d40bf810600a43118e750c5e1b643c3870b0d2a095c1f388391d8a065405f85790af60d3c202873b034e06ca331c3e11dad1856018824b0f3d17fe4c987a71d4517f631786d91dad06561f38194814f029c41b40cf952a033c54b455f952a14f454844ff97e214f45f944358b3e0ef43cc804705eb111417a442f87c20b5a1b8cb9f17461ffc5d340538b3e010c34b8475097610d4176805313520db421742a597522e9c6178b9e81d72ecc29e8bb4819f0b1c40f8670814f03ac2ef80a7054a006c00a8541155102de22580cf07aa02da152c2a50bbe03aa152c0a700fe00a407582a50bfa01fc1b8855f0a7e147c1bfc59f06fe39ec3d38da086ff167c6ce82171b790dc603f851f0a7e167c578821716050a9603f802901d617f407582a506e214fc1968d7a86e301fc2af853f1b150a9605380eb054a13fc571832d8a8a19ca152c07f10e62b9a0bcc7f702f21a542298ded087212ac2d740a781d6177c05341eb8c9219fc2ba40e587a2374416386910ce1029e075859f06fe07ac152832d07c6006c00c81d50bfe0dc40cd82c5100e114c21a8439088a02d43e180e507aa021c053437180360dc22ffc035023a2142196c01b003217fc19686630072185408e8b2e865b308c30a8c2c854b006c00c82c7054a0cb41f184f906e10cb600c801b058e0a940ea832d0cc600e408e87c28cc731a46178c6c854b00d42ff811d165226cc34982a503b517fe01a811d00962c922c8c3e70f010cb635a85d1184507ae1bf807f005203ac2fe807f0b3e147c0f5832d0b22185429f85fe8c2b11cc2a487f08bff1e9c6ce459180fe00a41e88dd11cfe1b6471e85af105212ac333432d80fe164429f8da11b7a331c01c85451146114c196459180520f446e888731c7a331a0f5c07f1cfe147c014863f0cae1b642cf8035023a164423b88750f4e10e421d84ab0b5e012c63581eb170116462cf85910a7e36846de85450ff1164643985af0f2a368228fc02907a2374416386710dbe07fc171437f81d6147c2c8859f06fd16462c8801900360194591437f889614541bf84348bfb0f8c16b45b188c20b3c403459187c601fc01482d68a6f1e94591451f81d611243d2853f0a3d0ebe2a483ae8a3f00e40148c5d001e021c5ba87130bfe363210cc21906850dde1bb851f0fc111ee29f8c68881b167c206435b88b2185431e40eb81d620da13bcc3104aa13ea0b8c3bb071214dc38940eb82e20054075883d04ee03ac0b88015003600641ad83e31092021c70a847b0b221e9c2d887811b6630bc6d545b18a8232fa2c8cdaf198230bc6db447b810e0f8c23d84f983362c7223dc54109f10d6e00d801903aa0d6c38080390776047423d8b89171630bc59d435b98ce1744593427781d605c400a8ae502e2006407582771af20f8c1ad8b731b06021c3d381ff1c2a362442c8caa86b70f8c5b98d831b0a021c0ff82571c2a16543b48caa856316d434a42778072003c0438b72839b1e9c6d741979b3214f46cd40eb82e2005400c800103aa065c1f184b3081e38a41a985911c4e114c13b87a7039a29fc043823b04920f6c07580a8839b0f8c00c81cd16820196043811d04920f6c3b780650151073600d80191c2a021c59781cd049e2e6c158835a84ef00041f184b31c52005400c85b70b6209dc53d45b7967e09de043824907b609da2d8c01b003238540438b2b17320734127859b172e24ac2d885fd060e18022c8c3530b2216dc3d38aec8b6f0d4c2db87a7196516de70a80870f4e2dea2c8ccaf15d200d408e8b7686b70d6c2d886630d050da63d38c628183385406085b6832f05c42c884b3032e15141b483ab0e3a3aac3cb47a3802a006453c8a6f185e29f23cbc01500322c0c53f8b07023a30bc0218aba8e3b005430a842908ba20d4043800f008618ee29f8ab486d3151400a83691d560eac5764369802a0eac573875d15d6047402187971565065e2c881710f4e12cc00a80190c76065c6d08b8515ea369c0438c2f1c2a32ea0cbc0150c2a10a4213845308ba10ec1b482c7003600640008e4316722c940ae81968cf705cc70680948c77005400c8b711af62b8c6c0808703fe38543d1871d19511856375867f0dc637440008671038307043cf45fd8542000c6fd8e130d5e10ec33d891b0d65172e2a08d8c8b6714fc6d0459182e2005420788270b22021c31d84fe8b23006445e44ff8a7e2bfa257c53f1605121e34288b4881f1b4c3688dd1038a1fda1b0c3bb0edd05c64538171104509de13b881882e3222416f88a7010600c41c783d10912374422981710a8618542e585b30576373412984870b22103c1b083f709fe17f20b8c0750912123c01883d11c72264438686d907c614fc6d582570b5e15e405e84af095a05c2444c8a711120b7c01888a701060f446e8863f0d5a22a433882c703fe1bfc6d648a9904a229e41b82df08fb12cc28742df85be11f441142df88fa0b7c2dc830700521e1c29f86af1b06) (ReplayFast.packedGroup 6 0x2b245438029010218bc37586e10ea62b3a02fc0730bca008c02f80bf0406008c16281571012178c04080830d2a1a4c5e9866f0d5a3b0c09d8299052a115c14e81a080bf018c011805e80c7080c03980a700c61f8c0c481ab9d0e34a20c4cbd1110205ee37b86e0800f01cc0038c45153a008c768873f13b5057e039802319aa27ec12a8187189a3a1c621400780e60e7400380231da202fe1e1802300e6287c70c80830c8a1a542918d3f0f4e34ec1af8e871a59001e011800700bf01cc66a873f1c5d001e0538157025a080c01181d50436002c00686e10966020c32280070d2a057c14088f300be094c1d880d5019205ec1c481ab09461ee2053c203004601cc37080830c8a001c34a815f09f623cc3358d3f07620ed469640738a7e029c00a801b003202fc039882b0312177c20241899056005400d801901e22ca4552814f87b21882053c0a7005a007429f80bf00e620ac044800f01e60e42053c14f031203c405386e1010622bc217853f00e602240ff8483039907fe0a7818901e201cc29f80a7115e1b8404180891bb2191435786950aea10bc0ea880903fa07fa0a7c189014e14fc45780730dc2020c32280070d2a1abc33282db085e100c22180891ce2073401d86df0576121c63b814f1b79121e32286af119616020a7c47710ea053c21d89d0839b19140e64403853e31dc044857510950b6e45780830c8a0624053853f017e003407982db088639c44fb835f03990b6e45780830c8a14fc05f829f08423822053c53f115e01cc05381890dc21504201808301ca03c42cf803f0ae637020c4c53f017e20aa053c0a70b3e14fc45780730dc2020c32286950d5e121c14f82db01e60622243cc69011215d47438c7a85b7110c7388cb71d0e331a053c53f115e02fc6cc8c71053e1b840418443014d06262a08d9f0d2e11d425c84bb05b6062202fc15700bd10165948ddb15490bd629e8d8685b7167c34b84b908ea191c17a41db88b60b1401683e11b9e1eec36481c303b50a4e1628c311c22218205fc6e105260b6c05f84b3084237b4708848685b71b842778293017e01cc01682db0a7e020c22d84b31bce1012277c53f052602fc03986e1001600340488d7b1d0e363a12ac45d09f6095431e42938dc2147c05f853f00620a4c277451f8dc202fc29f84ef0036150439f80231b3e05c458044ef8a822802256c249100111961d88708817f14fc232803100e602246ec88af017e006400a800f14f200ec55a840f858a390a05fc46500e6022445784ad03fa103c14f82a109c6120c05f8cc4881f119401888af081e01ca271c54118f112b603980891bb21cc2232c53f00e60224007803f0805103e207839b0c89103e34686af03920a5c1198ef8880715046cf419d807e06721e1c73f0dc10e6e04186e087231504662437f8cf2386a1b8c4b30dc10da63658ded05bd0d7e04189910e1a1b3401883e10a52373c2d387c5080613bc256848f08ca18ac312857686b700c439f42df87c218dc3df42db87363c3a149c01b0e7d024622e863d0d7a1b8c1ee88bf1ba202420d9c809038639c205fc2c508b602fc40441a788b61342042c0850905055600c801b164d050600c801b164502fe70586a70d2a0f0c27140a79d0e36ba039c6e1014e050420f80f301e2069c0d9807300360a9400d853f07c638242c884f9109631da039c0310016003404186450d2a1abc03983710a7e0a7c5d982c50a66217414940738a7e01d41d8803101060f4445f86450bca075405f81cd0c3a0b140cd880905b607ec0fe815500e607fe1c887a7160507363578695198615d43d38cc6836706cc00d8ba31c42316c1f181ff0cda21641b48c5e836722640d9853f1c4a362c30e883e834f029c0a080f101e6069c0e6801b002a0a94078841f0e2e164416f8c2f0ce631fc2a28c6c85bf31a4552866718ed073607880f3039a020c29f8bf9174e2ecc14f802d08863a1c60641cd8a7e03c403f851f0bca02fc1bf41a7814e0504078841f034e006c00a8ba3154231647108c5b075607fc336854518bd069e44c81b30a7e35ec1968d8a8283029c0a081a7039a0d7c411801b09660d6c29f8ab71dca0b7a1afc1cd0036069c1af853f07c638242c884f910ad0d7e00a801b003200340ea84b3081e0d4c1ad85b10f4e15bc0778b4107b61a7c124835f0a7615fc2b5456f965e1c041ed869f0b72092429d857f0add16c60068ccd154e16dc75583bd01de246459583c787b609242b541cd8062020c4c886d9039a14fc5ff81e90cc6116416f41cd834e003423e81cc834f069c44c801b07c60f1c62d8e21033607fc2d8866d1b0a1e9c6c443c787c6006c01884b3081e0d4c71485fe834f069c41b42df98121e9c60641a7904a01d41d883e30106264436c84b30c520f1a0a0c1411046050416f80150a7e1a0c5fc414185be005400d8001014e002c0d386910e2e0b140cd85910e3a1ffc61786950cde05042298d9b1b6615141d683bb15f91c766cc8af90cce36aa38bc53f1c111a4629f86908e031f545974691881e12cc00a80010d2204b40cd80f50b161c043d38b031b4215140b747019b3a3a1c6de4691881e005400d8019000200344b08e9d0f4e211475082c71c85069e16f80150036029c0d38e2118b607fc3368d851af215141d58ae48cdb0f9c12b87690fed069e16f80150036))) (q (q (ReplayFast.packedGroup 6 0x4ee01680810fa604ea135cd510a7a351a12ac2eb1a4504ee6ca8dc70b8e353204ec0450a9a0eac3b989a508962084186809d0249016e141826b088a045c02d405582760154093c54d0ce5015609d854d0cee04ec02a82e3024e02ca0a3c53d182d02ce29e853f17b1015612a801f004e04ec02a81470602153413e863104ba03cc23a80450ee605dc059820b09b610cc0b3829d05d90c0600f802705e33c4429e8ab8828f007c0a3804b0a7a14fc5674147803e009c2a683ab0a7e2aba02ac54d00aa051c13e8ab485d714f429f8d2684ab04ec171812704aa14fc29e8d5284ab020431786d904aa0bc41f382ea85e314f429f8d4a84ab09541ee82eb8b0e1b82171c13b00aa049e022854d0412090c093878f1d65049e022824304ce049c417413b827607fe5f1853d17cd04ee09d859d0a920c942398301027602040ad81598b3a11cc2a4815909560bf4218800b092e111c275850282b318bc36c84730b4e0f2c1ee83cf074e0e341c382eb076e056209dc3a505e20e940ff815b02760e94040862f0db21e1c33986c70a8a1abc171859f0636014c14187431cd631521d2c13b1ab235bc1d2802700a632821d2c59f0f0e1abc02982831942314c1648e6b1ad904ee09d83919ab207fe29e8d5a8277056c09d8027003e07fc178c01f05e2009c29e8ca485e314f4178436387562b7a036c06d039d04ee09d80810c5e1b641b185390a8a14f4171831a86c70eac1afc2430a323aec3c6828d09cd04ee040862f0db204ec2a28d6b05c706541e781f48277020431786d919d235c42c3830b07ba18c409d40538b3e03cc025828300a5056e171815a863739ec6b9430995ba17445b543018fe21d6a178c04b15b90b8e29e853f1a310b6e014864a854f01e4450429d88ea0ee20ddc30103750a4e079843484b7111431a41ab80fa142a0bac54908d504de2a587e680e706fc039412981021b6a07ec0f1025101560ad854d028e03f40d580450a9a1dcc370813707ba226c02a83630e220eec236875f11d2027c12d8263012a20c43b0817501e2063c3f0417582ea09de45b8bd482eb020413b8c951a8e35146238027059205d213bc2e30722009c36f82c90e79025e2a68097101504de04184b70616161c2d386d50cb61ab409b8297192a0a846624255808a151441785c50b45093615d824b86161a742c34201810612dc2d341ff9942012c56c41ab9a92057e2a08dc282b7345409fc5411ad904ee6508be307ea35c207fc0271cb903f62e58d228193020c2fe40a78b221b8202fcac900222d62003c00700be029c03180c90dc203bc0398e87110e12cc07b800100e60b140ad825508ba259c10082030c7a0c2437186eb117e0a9c33f813f0bf216f407f879e8193029c031805f000e000406480ef00e6221c37084b300e603f429e8d3308b63b7207ec073052634c2064c063014e1b84077805f000e0004006807301921b1431e81eb0dd503263d38571096601cc4408c9b12b60d4c183858117b5029e05380730ca5029e00380a7019201cc370817101f90326053800700e6057c62240a780e6001c05380c9027505be1f08e2882771b8400084b310c604ec33183e102d71b4436a8dd51c1e0e5c37d842681fb004c1ce40c980be029c00380730f4e03240b58c43189a03f44ed416b800e017c053807302d605bc66b86f90c2a1b8c08485c082df017c053800702de03f637c845901f905be163800100e6390c42f416b8f4e056e039873681fb1b8c31e40c9800204b416286f5090a032402480fd1886313437c86e3058a18541258e1d06361f943648e4f0bae0f142fc85bd05e203fe24a815a81fb000407f824d084a03f445940c983aa04b417086f5058a086c47a8203040a2b1c56880ff0df23b2a053c007000600040398c451a5a004c00b8ac916b23b4464980a71a760f841b4870b095a2f4c12b85790b260f1a053c07300be1e9c69f82c7014e16d443040a780be01cc3d38d3f058e15c40038c45002e2d640098ac90002002c0068bd301be21846ff826d0d960f7406483970286119202fc00700e6029c02f8cd51a4205bc69281ab01ee27ec66a800b0406004412a866d16aa34a45e785490c0a05ac0e6c3ed0e2105be03980f713f633543d385451a5205bc12a82031589017e053800700e6017c66a8e2f13f6004c0d5c1711589017e053807300be06ac66a817100e6075410282551d0e31320d5c0a700be1b8400380130a7a05c40398ace8343004c562415f8026005c564836116b1029e0038003000201cc02f80a702be33544fd80170342349433183e10da237541cb83b10ede2d520d0c07319aa12cc3d38d2908b238a431e83dd07c61b9433c8ce7179d057e02f80a70dc2001c03984b30342057c3d38736834312cc22d82cf04ee18f42ae86ce82bf000422d80031bce04ee29e8d4a814f01cc68f400780e6001c07b80ef0dc204ec0af80a703122abc1ad81711dd90626011873e814f020c05341878a66217472d415f8966020c03989fb005a061c1d281ab1a3d04ee00386e1010603bc0398d211926029e01686450841001e00380630276029a0abc67f1c3904ee0b886e0817f00a439f40a780c6029c01883c2814f01cc431406380e61dda02fc0731a41001e03981d5000e017c6228ba1153a08140af80290f0e1a5424e86711149017e003807300be) (ReplayFast.packedGroup 6 0x63c029859f0dc202dc0518788816f0b240c7821b0dc2066c0518205035e21e2051c01b00262b342c88ac2814303c405b409d8546346204bcc3f0542315a02dc127009704ec04b804b012e010c0798475064a016a04bc09d04d6027404b805512da028407888210146112c0e982af066d02860508a6b00262c2a050c01700222a0a04ec097013a0eec2ad83990ede01543d280a1161e005c5d040a180aa006c1528216813b025c02a8001013a1dec00a8929019e2a2a04ec055031e0564050809d0a9a1dcc0b0418f831e2a1c00d8a82831f00540098ba082c320840c783d51292027c23687aa813b02745e6415982b2005400c8a6a82b32a1c0088b0e814301143bf809d802a2a2204bc055012e056404e80a104822cdc00b816081432acc008896d166d027604b896d012e027401c80a0813b02744b68096813b056404b80550002027414682f1051e028c0f382c706d61c8a178c013002e29ba147ca9b00222c6a04ec055013a1ec4178853d00221bca146cab100222cd20acc09712da056207dc1fb01f505660ac8039012e02861dd87130f4a0c7c222806f082e03a40508f1482b3056404b896d00aa049429e8aeb00222de2092cae700222dd2051c0f1089620840518df7055e04920acc159012e015416280010d81056604b815904d700e41dd83ab0e260c7c2a2844b088a01bc14780a11d65056604b815912da01541358ae100222dba0acc09712da01540ac826b813a07120f2c1e514fe005c55541e58022004c597409d81e202720e2c1c503ca005c53c853d14f90796552853d15510716008801305ed056602a815915be00445b6415980aa000c1648159158200445a2416595ba14f456c4097812e0a720b0c7a51841029e00082c7038a071c0f28670812f015404b816504aa000c00080a702c2353c1f382571c7a1a543218ded017a065406c83cf063e2b4a053c16104d6029c6e4426b858a07140e381e509f505960b28254842f006c00c85370eb905960b282ed00aa0a34135416582ca0c0402a801500320d8410b430180aa005412e4217842e15345b7416580aa000c0b282dc85ef2cb429e8b28812f015404b825505ee0bb40b0c2c50006058217bc54505ee0b140008e4285ef0eac3d1409784aa025c02a42ed9aa614f46a442e381e2003a146c00302c9097629f8b04842f0eac54041658592058204bc545012e0e7c001841f002a006400d836302ca0eac57041658592056444f854106110586370815983360c2c25b8b4a81d70b1c0f3405582b2058402a816501d5058602a8159064a03aa02ac0550277167410b405580aa00b40ac813b04ba167c73d816084bb04ec02a815904ba00b40b0c41902c22fd458982cf00fa191434a82e282c300b416286c082b304ec0ac808105ee01520acc15902760c642cf808100aa0584029828d1b2a0c041f3825707fa33d2146c1670519058602a831902b204ec02981610e320b3c176416181020b1c0b387d302c10bb601487870d2a0bb2180cd9519661e54180430383a20c0c0e94319865a0562146c36b199d09ce12181f51d7615a4146841482c3332c29e8cc2813300e41dd831f0d46003c20b80990fb905660b0808100aa00a40ac813a82c305840b282728603095c01485af05821b440cc8dd10922146a0b2c04301e611d4025805b82ca14e421c805b008d09ce0b0827301020154014813b060232cc65a8caf07ce095c267870b0e1a190c32480bd0fee03540fd81ef166e035c18c8ab2860309cc09d8055010200a43c3869506010dae29e8cc6863714e414141618a8a19dc18d854504e6058438c43258a8a058218dc055027609cc04080290f0e1a542a2816106030c0429e8cc70052110c3cd8670860300a439186c084e70154139813b01020bde014815884ef364c29e8d8a84e704ec02a825d04e600a43c3869505da0b3c6ca82770fed0bb601482e383c209de0fd8eba84e701540408e710536219c09d425d80aa04ec0ea82430a8a14641d58597039d059e7308e708277015409d80730ef6020402a802905c604ec039859f02ce152423987f90dc2097464b899907ce095c3e9870d0c15097637084730a920204014807303361e1c31186951cea097469282c50fe209da12ec08100520f9c737416785c6015409d807302ce09740298c8e84bb015409d82e302ce01cc040805304b9059e039808102ce0bb469283e704e61b82176c2cf010200a403987d30886177c175c7331891059e69481671a990b8e196813a85bb09ac29f873c84ef2b342f18d4284bb326c64b82c70fa5059e12b85328277095409d805504ee15242a281670a7e14f46a58d5304ba35420b3c54902ce39946a38d4904bb0f9c12b85171d89059e04080290a8203946e0413b8cee01540ea816704ba095413b813b0539097623a80f300861bf412e863109020fec4a284330a1a146c0a582f705ba0dac1b786090f1e0e142b3416782ce095612a82eb0b95059e0b0805502ce09de059827682cf059c14ec88d035b150429f8cc482cf020401482c51ce220243c383d103f6070c34a88bf02ce14f43ac81ac82cf396c0b38d48835b354456785231a8904ee162802d010204ec3e980e51cb6353c0b3c30b0dc1059623a86fd0c620fec28e850d09b6012c1f7416188ea010c0b2804301e611d4025877305da136c0b081ad02cd)) (q (ReplayFast.packedGroup 6 0x346c5ed8b610756005c0608c4c87f70e1c22c83fa884b38543ba8eef07c212cc33180c90daa0eac7078565084e100c5ed441782961b8420b80770112109422c82dc884b1b84202800107f510167778404882f18e4206ceef193510261f080c8880b11f45ed4403887606da200cc9319360ffc64e43fd9286344a1fdc4b31bcd0fd64718c9a864b2b241928ad287df18bc36c82d70b0e353a1a9c4b306a50fb622d84b10d490f56008873e878f116c1dcc6bd0dc10eb66258d5119320eb45af42fd88ee0bf21dbcac507c2009404580fd0b4e10bc25b8d2a876b0f8433186d11baa253c4fd8ac50026009406443af8d9a1b6417243ad802e13721d5c86b15a10ea67078455036d0e9e1bb8c8e874b020c16fc62f0d9a1b6416f4399805600bc5d6423581e6112c0ae86b3046a13b21c3c02b00622f321c0c02b004a2a1a1bdc02510c9022e225808b07190d2e008834a86ef116c3e7437589620f84370836b8106124a042c013002231140428b5886c71f7c69c436187c20cb21a7c4b109250cde2588462865b1f24370432587fe2b4218fc3ff16c10c760098c4e86370094008831988b2134212ec30b04b90c362308e2e861300c41f482570a410c06012802f155d0bee0188a60859b3134670861116c10b0e03d875684bb12d430841fd802e2d7a0abcad119361e84626413787d2095c2e4412797ba18345ed406f873601ba08aceab1b8501be053854901a21b841668015014e02642a4804502ea01bc08a811309661cd40b1853f0ecd04562a882d909c901be037876105b2225c09b40e5822a12c421d82f4814f029c0728113024e020c3f9412780e60e3c17d801503fa008c31786eb0db214fc52d8a5f1b8a12c447d81150b4e0f2c24684f5080213344048380814f0394093801d014d049e07281270046029e1cd80a6824f039404c81570a8a0974370830b1c3a14fc3558aff0e52049a12ec07304b9055e08980e505861b841858157144d0b0e03982c285f7026425740e581ca01140ad42f7857211c217ac5ef07190396072813f8a7e04fa072c2cd002a14fc2a0854d02260b4c37080e518150bc6142853a859b026429f87308587026412e428584ce0cf44b182850d1e17ec11542c186163afa135c081003e058e26285a681cb33b451340a7814e0392089c04b0226052e3bb8d388227150429f804b1b59038e04c814b022502e6040807d1625026616082170582026407181bd02960eac2a2838f017220545e28c3704820b1c0408b4d002e058a05cc3bb07120f3c1d580b9071e0b0c409826b17910b0e1dd8389079e0b0c5e1853d178d0b0e1618ec48133026416042c39cfa065204cc217077602641c541bd82960eec0de81e48583052c37042af8a921b0a152c6450d2a1abc2ba428f896213520b1c0291d621e6c36f414b82e2052a04cc519026a058c04c414b8cce012c0a5828b85ea360a12fcd830a7e34820a5c25f042e012c12f80b907760e240de828b180235940a580290d810a2e1e7827b05160a365ff853d18050a2e0ca83a10da2374476287f70aaa36ba13dcd630a7a359a135c19507421b442aa866884bf020c025855b043202e418f825b079e09ac29f888b1a8234fc1e5830b04bd09ae6d88daf06161aec12fc69b1c39096e03180731a710866689853f1ac5085e09a82ee81bb00a425980830da60f9c12b82c109961b441a78e3909921cec05e85790586102413d80dc841f0c1c6e88a410f69052e7578d64826735a438d8c9e822f0c541338738818b0ddc10c81bb068502861338271041e0c4c3eb409d89562d2a025c04b007e027407981330142052c007809d08ea012c0628117088a097a0a5c09d01e611d4025803f02960fbc3d987d9086507963308ce88143027418d84da813b012c01f809d0a9211cc1d686890dce18142ce81e50b9e129405041e5809600fc1d740a18a06028418741cd876e3c4a0e2cb5b040629c204ec09d08f2012a04ec25500960224211809c8343020c406409d838a068417d802d058a012c044803f1c86073404e82e303c907360c3807d0e81071602580890846068402581cd0e050686025808908460a740d082c7009602240168e431c8e090c0258089007e0712102cb930a822d6a0e6c54d04390686025808905a606820e2c6e10106061c00780f1013a028a0d0c42302b50276025803f077637643898447088a10b41d44097812e0a7c04e41619a9614f46a1413380960eec389831f088e11141e9813304b61eba09dcd0d0a7a341a093c60d119d044e678810f8a7a33ca05bc03f039902861b6861e80df1d84186405b8cfe0a6202ac29f00fe0c2c3f4405380263072025c0530a9219cc025405380960154029805b014201bc05b810f0026005c53a410f9542004459140a180960cb402a804b00b602841b0841901fb03f45508015188103f600d81a080b7012c029805500b603f403782f1016e0a3a07ec04b065a1064025805300b6028402a8361024e03f400d8013155d03f660e8073183d016e02a804b00b601bc02980b70389033e5908011153d02de2cf80f1081a112c28a82cd01fa13b4234810f06ea0c32037c05300721e941dd8713088a01bc2e1844500a6167c05a80e9086e0dec14581130639028e4378791002a006c536405b8096016c196841880b7012c029805b05c20d8419680550142) (ReplayFast.packedGroup 6 0x14407880f3189233747848c9701060c2c287802f09be396c5eb863f07ba345c32d8e450d010146019805117ae3374784850e80a300cc6928d4f000a02246ec8acd004a33747848083061618fc32d86ad02fe11c40c1829b1bee0baa019c00500660144032800d01e201a4620801701862d52034c069000600041b483e101e61b8414e80710842250c0ad40718ef60a7427c82dc80d3000c00083690b3e14ec35780f3053a10840ad854b0151019603280690002000c045859f0f32037402383bd05261114319809f016a114c283846f1b9e180436483070d5a01c2028c033000a0004001808b00a202140608c41002e2d54082c0870185019600080030116310400b8b5500ca03f2060c59d0002000c06080f306d214ec14e84210a96056a060c59d0002000c04583e10dc2011c223844501ba0ef429d8049013e152c215815b095637ac6f386d11baa37441cb83b1091e0e241e7877b074205e470282790aa6101c15e82071a89021602880010006022c04280fd1882005c2568b54810b0004001806901e60da414e826f0842056a034c0890002000c0458dd9001e028c01d803d00a6103c06040518002000c045841f00d204146958d2901fa310400b8b55010e01440428e2e80a3184c70a805108c2323a082c3e10dc20b742b082ec81bb1094051405380a62aba060c771187d01a600080030116107c37080691a5634a407e868b061a0bba034c6e107c2000c000806901e60da435780a901ba108406040dd87ea3272061c3d907b609242dc8349015502a6193830700e30b743d6829c80d3022400080030116376400780a307b61a7c12480c3015100ce00280690dc200cc04181050dc2020c1f0808904de03740798e150eea0b5a019c0050dc2020c01982df07320a4c1c0403381121b8404183e1083e01c409b80f1074a00bc18082fb1936381c1328327192a23ac34c819100662ccc0f882f305f206141d684a10baa216a09bcdd906020b5a038c0890dc2020c1f080f31c2a0dec16b406980d20014370808300e2041616f87db070d01c6370808900e203761d2826f05f501a61f080690dc20374041802b05bd03765e78bdb0ac22f72034c3e1000a0224370808300d2037417d84d30b4e12dc6aa860f1939037604183e101e638541db87750b4e12dc6aa82a51a3901a63708083011200f4132832711d60c5c1b6836f0eda0d5411085e91bb201a41c480f3079e1efc36c829d005e18ba060cd1d098e346a038c0f310ea0bf470a844b034a1f4202cc87f07462d0a002c161000a016469083e1078e0f844fd8cd5191e0ed404187c90cc6012469486d10db237546e88071179e11f4434801707620e2c21d87271a5603744a18d0e80e300344b58d0f006226441cb801707622d54384807101be050c0fd8883069901660028d21000a04145e7802b01020e9c0028059020a2f3c04081571a1e348c09b8ac5006a030408e8c4116aa1b8400b847c82af0d844a18d28820b02246ec8ac5004a02941cd83a680b30164690408588c21a2c370405980b23b9c695405980b234ac6478d0f07c2021403b80890cb22f3a042ce15158a37745e781371a45016602c8d2b191e25ac18284b1179e094c01581b50e96114c0cc84d880b334ac1ff8d2880a3343c1848bce800b02140a583b9000a0f84028894300b2198c25986d10daa3754707842708760e2c1d884a902b50166669800719b501461f086e1081a12cc04187c901de313438f8d50800b001401780511a820f84370888b1bd60c2c041868b0b4e1b5428986ad1cad0146002802f08b61bb40178ee706ee01f45b14005800a35047038e190f960c2c02c86d50cb616ec2d285f116b2180c1ed8ef2800b01440ab8005005600c408286e10f960c2c1f086630e4e1b5432d86ad0b7605fc23882990be20ba415441578dc21f2c0ab83e106d5055e64483e10cc6032436880171baa2d8c191839680a3003420080ef0dc2222c0288001004a198c1b08405064a055c36a8d55095a196c18585a5063d041664e8d1d12d62f72028c16f061613dc62683e10cc6020c06487270daa0414028416f82de35520b5c2c90e9902160a583b9010a089c127816b04b60ff20b5c3e112860e1c37084b302d63b5a16cc4b31dae0ea436a40639a72018c689424f814a0a72113c37507c2089c6498c9d069e2eb2113c3e1044e35045e9802b05b2021c370888b16b20c2c345850f082e144c3088453159206641278c4485b32f4c70a8ac90c720fea113c3e1071e0fe41a58077010e1b84445848b085a089c16c838709250b661c383e116c634745ee80c901820a4600b8c4e844f002416c830502922534113815d12ba0ad41488940885b021c03b83e10702124c569841716c50d2e70a834b084b0f6c3b782490d3e130440c434f810219621a5ce1507020f8431c834b069e2c3c5a9842514e10d3e1c083e1085a2a1c03c834e885b0f842588416884b04dc5ad4375811237640528c9306020dd464e441780fa00442d343fb9a2604dc69c434b95a62f745b18d1d04ae01e41a54085810a0ee40178d3f059211841f0877d0bc21b2435682950b5234f21dcc45b07c20ee2158c3e10a5d021620b86e107f634fc6498d13010602140448bd305623b12042c0311c2a07ac1528ac90d9a1b6404282e517a50fee206842500ee0224043840507f6)))) (q (q (q (ReplayFast.packedGroup 6 0x24c40f4417b8022012c0bd8d4082f312c46f68e1108be0f3202dc113008a153441782bb00b61b820b0c5470fb608d40704123853e0642080c41b044901a6034882c81ff021c11e82490b72063436b406f894e0f02034c06900de2262034c06f00962094013806f01fe0404043813901c601bc013812315d20054034412381c60a241be410181c61d740808069808a153403480e3008a153457481230dc2054c5138e59156504063ae853f02f62b9a07fc02702f101e629f8c0e80c3007c03c806081db0cec28040db8a7a31a2030c0d700c1026607f8bac804f095404c810101b62f4407c894300ca34d407b80f119ae3bb46968027033612cc2c540db8ef600340768253128603e4089855b01b600040eb80ef0dc2058414e41d781b21dac0b741618966066c2c5874b1a99036e4a180f90226156c0b081f701de1b8414e84b31dbe11fc6a64099820222143bd80450226026410e800f010e028c37080db0576088414a81d700221e2a0ebc39d03ad0886022854d0571087637084b3043a01142a68acb0dee0bc46a1421d8a7a1cd456741f7808a153406c82f1189105be06c8c4882c303dc06c80990a9a011429d828502c10406037882c81b701142a6852b03ee06ec11040a984ce204406d82d104e2040408b809b1d3e08aa047c0510a9619dc0ec405183b2012c028865d049e03c4047882d00c9023e04781d900a21974127803303b203c4054801900361e6431088508153076412786e10152020c07982df005e06b2047c05103b2197413280f3001a00f411883151bc608b4047804b071a0e2422284e08153150429f8dba80a309540ec865d01e6181c028804b043a0c9c183816f03b21974079832704ca0224475831706aa1a041ee86e10b0e1b5435680a885030054556416f8a7e3b8c0b78dbe84f3150429f8dc280a30764025860701a2014429c828301b101460288d3084df00cc127c5470ce50766169860703b2093c13782dc849f093c12ec82d1109093e37084590c0e00cc05781d50a8214fc76d8a56845313a465e42278032005453b421b8036005455142079bda3844101c8b509661a120f8c59b126907661b98004836b0b243de877c834b036469d412b805e04aa02dca270616016a0ccc0d91a9d033600a80cc83230a5c70986af087637b417a418f8032006c592418b8032006c5984183805e069a0bcc06f0ba500160028d2c82df368c6c882b11991055e29f8c7c8287020c6f68e110c8a0e4c2c34137804a1022095c46109ba1ae430c4119853e11c2032c0651a61041e095856a81b315c403240cd80421cfa055c0f305f90196019809d00ca038c05540658156044c032877b10ca03740bd40658156033456280fd00ca0b4c687802318823484044803f1a46001c6eb8b5500fa191434a828104a608c418386e101ab12cc30840cd8066019405582d30dc20e7c4328e87022612cc0418089007e008c06680071bae028c15282dc819b008c6238013054a21f40b140c185463542055c033110901960328033013b012c697804b10c5019604e80e300c901c6599815316c10196055806501fa01c2032c0ab013a222c370811300ca1b8406680c101ba1bdc5618e7f0db216ba060c18f150e030439f40cd8dc2153402280cd01aa2a7416083e709be030a06ac0dd0ded0336022854d0dc2063c04184d5058203fc0668bda80cb2b4c03286f717b902ee03f830b096a007c67686450c7e1bac357865b01761932066c1531759030e5688153155d030600f8023179902ae04e80ab1a42335407e8ac50182062468740ab813a044c04480c30b720f6c124843f01560cfc2b640c3813a030c44586e10616122c04480a30182020c0668a9d13b2275461f8023103a18fc0c580c910f6123426683f107be0f9419440cd843621041988d19019a21340c28b5e819b0c2c0e2825d0b4a076433c86ab053102ee05d817e818702740328d4119c62b4c06081891a3903062a682288177041c238409d8066347c6218cd7006634dc6968085908234ca038cd211a562b1475a8bce80d312c41354065863a2b4a019c033000a01a40788065001a030c43b40658066001403480f3192e349466e8083120601942108d1680cb00cc002806901e6325c0178d2500a2337404183d1117e240c357894300ca35340b58bd680d301a400280510066021403480331a4a001406080bb17ae0f8c0388d1700a233740418e15192e0b140cd82db100e094c22982310e560c1c04e40bb8066001405d8050818300cc002806900a20bbc05dcacd0026177c624407180660014034805100e2021604385df10ed01c601980690cba2f5c1f18d43000233740418613001e2b3402083b3192e14c406c80ba80d300cc0348bd70056001466e83e301060fba034c0890066349466e80831bb22b3401283d10c7e374435680651a2e350c1d987df0bc6080c14083dd058a01841298c9701aa0332032c03301123494002803d064e0b8c1838c490e660a5a028c0331a4a00146a780510002019407880f3189221dc66e8c9700260c2c26f8acd07ba0f8c5eb8def04a6099408c8d1680cb014400180331a4a353c0028cdd1e120c2c0328bd707c6161c36a865b0d5a05fc23881830536040c6fb8c4880cb00cc692805100020224177800f159a00f401d80111a2e325c2078b5c80a300cc6928d4f000a) (ReplayFast.packedGroup 6 0xa8c00b8ad11ce20a4c64d404787c6026412a85df056a04143cc819300b21b840138033009a0b1c27c804701ba0a4c17086b5094205a459940478b3e00ac152848900ea003422983b1008e1cac1c4844507a602d2054c0170549026612a80270066013437085b50d5e0bb40ad82dd06163872049cc930096324203cc0790a7a2b3c0088b5e80f32b2c0088b5a80b7369429e8d9c804f009c12a4055879e024a013c055004e1dea022c02b00f1009e0138055008a016c01b86e105da02643578ded00d10286040805f836e0f8c32a405d85222d8a022c05b004e015401985470ce61e9c1de8037071e01141338117105e028405488ed04560d742c285a30ac60fdc228838c80b7015402e80270066017c02d804d0a8e038202fc05d00b6009c02a8033009a151c133875f001208f446d8231062e0db40f9405d80b6009c02a826e80b7016c02e80f900be009c02a83e30066021c0228267008208c464983070dc2222c482405f81f2017402f805a81770f8c01580ba80bf000c01380550066021c0228267008208c418383e300be327419b8c9881f301540a5802700aa00cc02d802b0f4e0f6c45882dc80bf0d4c370405b804e0154019805b00be03e4093801116c606e43c2845b075630cc599412780662b4c0dc878508b60eac6198aae81f3016c013805507c600ac01987a7075602ee22c84031405016e01383e30102015402d8363159102660138055006620bc37082bb1d15015602a80bb006e01141de8098817702ec00c80c28153250c01b8547067a099c07c81170152084411588ed1d3e091c2c287e10ac601ac1c440ff82ba084c2ec40c38a7e081204cc3db013102ee02e88368133021c12488710ad501c636686eb00e101fe1e886231baa387c172407981020f8c3f5405580aa095202ec02700ba1b82038c96f0df6170202ac079017601e400a8055008218ec013807100f201fc00a8019089610941c58a7d0f260ec4150874f14fd01fe01386e100f20154020807e80f31b8403c807100aa009c04c8041003a00240618541176a130c04182310c7e0c1c35687ad0f26305a061c01d017b020c045409980f2015404c802680e3037402a802700f21b8404c88cd003a0024038826704620c1c1a3409980821504601895f176901e602a80270dc200744cc83ae80e3020c005801d0c7e150403886ad183204645d44055804e015403c8019002a026405e8a9303960faa05ec02700aa01e404c86e1002a006405e886d0bbe29ec54083e3049a20ba05ec0150032000405e8087044e29ec25983e3105e38a415d8a7f049607c454040bd81ee0fac0078afb06a62a9a04cc6e1000600040458099017710940ac4099802a006404c80870c9d02663fa807f884a005400c822706a629ba03cc6e101060154013807f0bca0c2c03c8099017601544368027017a1abc4818645004a2a4c0b08a84817b0a646fd82bb105e304205dc0bd004a02ea05ec30b15262a3c417814305761fea05dc30b0c7e18bc3568e0f0db20a6415d882f0406300204cc0790a8202ec54a8025011501fe02a802700fe02f404c863f0d5a030c603808b182a20bc15d86ff1831030e31786d90cc6257c2598c15176e20ec6198c1a817b01fc02a80270bbe02ec05e81f10a822a5460186dd182d02f65498c01004a07a422c8943182502ee2a08a95026e300a03fc055004e01fc3c1854108fa36e203fc0550bbe009c2a083e308fa2bf43ef8dac80bb282c1d7405581ba015445c8055113a0174013807994161b64034c3e30b0d015602e802700aa0204041889280c312dc2d2405580aa01a431f86ad0232224a02ac02b00aa1b8202ec05d00c2006c1404061804e017403c8bab155a30f403f83eb067a021c0fd8b3100c20ecc63e407f80fe320c1f487df18f901e6013805d013201e41f5882f00ee0aec23340998056009454c407980ba01e40408083179501e602e807900ba009c015853f05be36fa02ec0dd00ba20da038c42f182101a6012874680bb009c015805d0a8e0fac41780770576078c37086af0dfe119c23e80ba80bb1b84013807f00ba016c015838f0a7e067c1b980f301790176370805b004e00ac03f863f1c9e02642a5805d00e205ac034405d94461abc50586cd00fe00ac1c7829f0a7e0a5c183819f10d2017400680bd85ae0dca02ec29f005601fc1e88e3914461a3411782310466094c0e482cb017a017455a409980b602642a080bb8ce631ca04cc02700b600ac03f83d11c72288c3578a0b0db20a7c2a086730dbe0a5c15d81f904a604a46d94069984e2a6c0348c2880e331ec6408aab00d30fa43ef405b8dc211f4013c069004e2212022c08707d5009e034804b00b634840138d2b09622f3c0718ac5008a153413580fd002203fc5aa405b81c601a4013805b010e04e40388bd701fe0362038c069004e016c04381390dc2044c03880ff01b205bc0eb80bb159901c6034802700b6021c09c80ff0331016e2ad817b00b605ec0348027022601640bc872d0d5e12c4022854d0dc20c2c51385f305320aec3e68253018601c45eb8159024e0a3c0a9809880e319f4370830b022612c4022854d19da0604008807105822d72061ca87159a0f9c0258ac9150e2b3455f84b50616203c38380c282f7012c034802717ba35045b18ad302f6353c00f8011008a0cf40fd86e100c2)) (q (ReplayFast.packedGroup 6 0x35e01680d681cf0f4410787e881af0b1470040c3855606ec0e840b98b3210542938f19122502560448779069a1044073406f847e08540378173062a1ed2048c6950ec901be11f8239042a025202fc59b0a86126a02cc05f0bbe017c0398059008e03dc037803f0dc202240078113000e3a1c6a3809113f101be02c806f00be019e039888480b311e403380e30172016414580e3048203e406180b500460044076873f021e049205cc059048202e413b80f909fe030c75d825701ae0f9c07d40f995d614f457340c391862de2033c05900de049a02dc44d0f8d016623c805b00b2038c16386c10052008c2af405b80b2017c071805b048207540d0813b0a32090c75d829b0f1a023413f89270ad21ed41e783070bee0a5c73d86af1bda22d41e48067180902760ea806a80cf0f9c094405988f2016c02f81d5013a0afc02c8066813b016c0ea806f01f201ac28c82431d760a6c15581e7043e0b1c13f8af5170a33fc3da809d09ad01ae1ed825103de241c2b5808d043d016e02d806b00bd016e02f87a703aa01bc75585490846146475d81f501120a6c15581fb079e019c10f827f0f6a0c1c14b86a91ba2016c06187f717ed019e211808900cd030e35486af1ba237b43fb88b5177d01be061806f04a90266018809880df01bc02f8073018600cc37087ed0b020c1c3d3825b096603a670b895b1935030e23c806e815b048420d80ac80df017c0398047048201ba035c7a70831019e05a806680b3085402c4067826a019c035838a80b308fc11c8173012a0c5430d805905c203fa04ec6ad119501be037809d09fe017c0398047047e085411c8095062a06dc03381730f690276037805f00e6011c018809d00be07541c781b7075e113428c842304863aec32482870556047c0fd821f1c160dbc046827f0576041c2b487b5079e17d437884530b9a127c38c83830e5d01be02f8073008e075411f806f042a08e404a83150186016417080e902e6186c07fc3650dde06bc29c88d481d3017c0398047047e01bc10a8239012a030c0ea831500b20b842ee838f07f203a407f8c01180a04cc5ff8c0307c2197a07fc1a9028e3032074c05f00e6011c03381b680b303bc0ae87a1006a0d6402c83430c5a08aa033c2390a32108c0fa83bd023e0e14074806681870c54018859b0c2e18040f684bd0a3a13f428c86c1050e179a037c05f00e6011c06180ff00de0414146406f81fe017c0398047006206a4082806f16320f5454b4105847e16d4357851905360aac14b8173060e1ed207fc1d500be01cc023838f0a9e14ec28c8ebb04e60aac10f85f704fe1ed2061c0c3051a075402f8073008e1e9c0d5851903ea3aec14d82ab079e087c13f87b5060e0a5c3578ded0f7e22d420540c380be01cc02381d5036e16d434a86af1dd2030c11480ef020a0a6c08f8295052e0aec183811b02921ed2061c05f00e6011c2da8695036e10ec3d381f51d760f3c0fd87250fee102a04ecbef16262a2c1ea8bbc80df2f240d48bc080bf02744b6805f08960e2c410841301e2012c06183c100de1492066c6bb0d3611c2061c05f013a112c1c580f1016a01ae75d806b09d901be025806f0bd5027602f844b01e2012c04e80c3008d027602f844b01e2012c04e80c385de02d441083d307160f0428e84990ca1027602f844b009620b40db883680bf017c23c805f03aa08fc75d80b50a32046c09a82410486160c1e981bb0c12122c2738273011a10740b98095043e1ed407183bf01fe0d5425f8357061e027c04e85a1090a14ec2be8510813b150c28285cc80bf030c04e805f022e0334071853f0a8236ec12a81ad03b620b2066c5410a7e06b458080cd0fdd027604e80c386e6045a04ec1170a7e1fb402f81170186057c2a08837066636ec58081371d69017e08b8373013a00c408b8279028614fc2a083331726017c00c807d0271050e018853f0a8202841998137172620dc03e87ed0273069c0d640c38f42021c02f409d822e02741b9405f8fda017a04ec09d022e199c416409d822e02d4199809d018620b40ea82ff01da1d6c29f8ae714f21e8c03e80c481872bbc57b8b09160a03b46178abc813b008c00a825504f220b4061807d013903e601480f8826f006400a8a7c816f181401f854902ea02dc04f41299b5614f46d941279af614f46bf4125995a0494678802d0e7d03b602185450d6203b424b87c6822f052c02387ed05da045c14e888507360fb208bc0470fda222c08986e1008e02246f4803f01060a7412a809108420abc16e410583a206ec18140f9806220ca061c1bf0185039604d821881c3063c42f406580660192053c1bf014d0346068802681bb20140134079815e01e2047c08f004d0146028802681370764013405981de026a023c77b008e016403c81131a5901e6013807902b5031631786d90dd6039203cc059110a031407180290dc201e439f40c581c6109205ac3d7089e0e3204ec5450962058c0048043030e0a72031c01700fd016602c8047004e018c02c80330f4e02ec16e409983d601c202fc035004e057407780c480b30164040805f05d901660a58047813a026412a85df056a04143cc81930dc200cc026804b004e0f8c0238d1b1a3230fc68a879d012e06142ea885510b614b42ed404784aa00cc02680990bbe041402c80471aa2351c6268b61054e) (ReplayFast.packedGroup 6 0x11c0448b5b188e02a46a3405580b231d2000c543000201ac037805500ea01dc29f873d053e185203bc06b0046011c03a806f0002150c03b8d470b020c1c1b88e1680ef01ac0118047000201d403780310a8609b42c0830700ee016401186e109661a7c16640778df21aa470e407581b601aa038c0230dc10156000806f00ea150c035807100b2008c620854300e2016402a807708b2016447d807d0dc6375429f870506462ca203bc07302ad0156039805918ca12c422c84290dc6375438283b100aa0e2203ac54300d60164011807480e30164011807100eb31ec29f8c4c80e300c402c802300ea02640388077011219fc31781c1008d01d61638459006219c411b86950d26384435685d70b8210a470e85bd0b7e0c1c2d585ed0c4e321a037c06b00b2008c2a2806f08f6310a037c06b000215142a1806f0b6615140398075053e14fc3cf8da30d5e12c4708842708760e340668cf880eb1514224406f80d6008c2a28d2f0046218a035c06b0a8e056a035c0010a8a150c2a3806b00ea047c2a385430a8a000403580750d8e000403584590176085c2a3800117763a241e785830bca01ac2a3821717d601bc09c40759ade357405d821717c501ae08b80010a86151c035812700ea35bc56c831b16cd049e03b842280eb151c08b80010a86049c03583b300ea00443ce4075804a060c18c8075194e2fa409a80a4822f045c2a3854515aa09045b2801100fa1464121813905360ab4155881b02e62f7c3da872102f9049e29e8adc8243357408fc53d1ac1045e2a383908003151c13d80230a8600046d7853f1a7d000602c80230a8a047c16381210002045c62280171c862d62090c059024214fc6cc8c7100620a7c22180831a0104860118d2d008e00c404482a50106336208fc02304bd045e00d884e8223008c69780731b4503461208b6680a3014409f854b037e034204bc01519d9014604b81bf00a21c3a04bc0a7037e014429f8d6f0a7e06fc0288d5d0a8206fc0288d73012e14fc2a081bf00a20f8408880af0fda047c08b86af194a359c16484c7163a14bc48788c5052a13cc2ac411f8bbe32942638d768223043408880bb1acd04363c18be6812f06fc02880970a8235ca04bc1bf00a215040868097036a329208bc6cb0efa3282086c3e1037e01442a0810d065a359a088c3e1065a2f82086c0f3014a15040df805117ce15040df8051010200ac62b801b00fd041e54f8ae102322b02082c17103ae1cfa07fc01b08f503ee13a8355069903e656480131889024601882cf1206024409540e783fa312a06dc02304a901760c5805c81a70444069409d810226441d7405f81da1bec03a405787c2198c36886d51baa383c1cb86fb1181008e02c802303aa00a612180e300521462011c0570046016402f8c6d18c2027463981a9190a04e410b8eab17520284643409d80b2008c63081390a3219cc14d8c390b060334643405f8046016406d809d00ae008c02c80ff0a7a04dc0d480310046016412182170d82241c63d8ba70576017c0508c7c813b027402c802301b5027602c809d01ce04da075c9071de9039e018802300b214f41218c71009a03ac63d409d8046016407f40578486074c02c81d500530adc0834023813a015c011805903aa090c28c84231d76241c099829b056e01dc15988950ae21e340718d7f17f603ec01480e680af008c02c824308463aec3d4822b026601dc0fd82530b2a015c34a80170b6a2c5a011c02300b2075407c853d0486146475d8907056e0acc19a8895079e15c43c6804901c61c740908cf881f70164000801701d604340a440f980b200c407c82a30a7a090c2118ebb0f5204cc115807703f6094c07381df002e1a542da8b1481f3008c07c803100b2090c2118ebb0f5201dc0fd87b504a6077c02b8695002e210c5b940f98062008c07c8d8916f610f400b881d19e903e602c82431d7604e43d4813303f63aac3da858304a60f3c09440ab854614d2011c24100b204ec08b81270096050c07c807d02ce02ac6d48cfd00460c2c07d40ab80fa00c408289910e921b640a58147079612ac08f8cd10156372a0a5cd09009a343207cc04b17062d3c01880830e9203e45cd804d172d050e00b8b4f173a14642c1829b019b0f3c0664023809600a4011802d17f62bcc3db8cb8822f049c02c81170277167c09c853a822f14f4151804b00b204ec0a1814900fa090c2c180e702660f3c0148117019a2efa0a4cb49170e03340a3c3cf0b05050e0008142827714f41518031028604ec03e80e68277016409d414380b2005c09dc13b058e1b0209dc1390a7616745ca40e79d7607ec0734139848614643d4890704560acc19c88950afe15a2093c24100b2049c09bc2430a32241c44a82b282671ea477b412780b2049c33982430a321ea448387b5056615fc3a241278096016412184231d76160c3d4808903f60f3c3da8253024e04a601885950d2a1b2c6f681290d761ff2094cb7d02da33da080c1ef04a20f6c080876e824b07bc128806b07b61dbc3438100824310f4392411f8c46387c35d4117806200a45fe410b887a042c49e40ed81da0b0a04ec2bf0139043e3a78ddf0789043608687a71702005c635410d970a005c63741078f1a073a082c07d01f103fe29e8c5c81f30f8407c852881f712dc30840f9879e1d8a076c6570219))) (q (q (ReplayFast.packedGroup 6 0x2f40058135073d00360258120801704fc005800d07d6014200bc0c904f601647688004802737940234003804603dc02580030e2a0a8c07b80230096019402386e101060014005800d009a354404886e901ce053c111400381ee008c0258005058a00b40968295004a1aa40018017002622fc6e8804103c207ec02e8ac714e22b44191805280bb008c002800b110a043c16e40418046012c0268064804b008c3708005010639c2003c8af000e06fc37080050a7e0a7c00d81bf01ee0034738807b05ce0812003c1bf011e04fa002c05d000e02ec0798041004a008c69680050176008c37080f3000e020c018804701de3114690800b001a01ac2c0881b11160c1c197832b062e2d641b680fb0346034c06f83dd01f2169a020c041019a04fa020c007017603cc0df850900ce017400380bb01de03cc427808300e614fc6cc8db100620102033c0070af5017600380250046044a012c0cd000e02ec079827a800f00940668391017603340778007024a017401280cd073d001e02e800701c604d40128007019a02ec077804701321a241f981450195017602e81bf004a001c06680bb01de002c07180bf014e1cfc2a48151144e0f7433f8ed70daa383c460843b071a3a1c1eb8107016e007c0ff405d804a001c06680bb01de006c00a80e3153d009601280da80830c2c0604025800e038c01180bb071e002c0338025014e15243708a270cfe010429f8e9d02322c12020c01503110096071802301de1b8402380d905fe22440564007800e010403c80cd0a820092020c00d0846001c066804101ba01e464680470066081c2c086af060e37e40124041800e033400684231a1d001e06e8079017603bc079800d004600c402e804700661604183808518821cfc06a80fd16aa037c69180070081021606e8083004601e402e8033008e160418380bb01e6037407784b3032201bc04b808480bb01e4018802301ba02ec077800d00e603b404184b30e7e071c067805c81db037403c8031017603bc006873f05ce050206ec071019a037409a8cd281bb06fc05fc0cd0ce9025e01880230f961cfc0c8810302120dfc0bf408599120c44625407980f203346728023088101e603c81350176020c2598097017e347c7768067010a34da05fc44901de11ec04184b302460c2c29f8110812f033405d80ef1a22355c04b805117be37940c84079826a01e406680bb01de037462880ff017d037600d8541017e033402140cf86160642066c0bb01e6032609a809a817b04d404740bb826a0a72058c05901e90176173805c815b0414032403d807a009a024c0cf0092005c53940a18a7a35aa04bcc51053e355a029c0310046110c3a7805280af163c134858c808b15040364043808600946b080e315ba014468c8097008600946b0804b1ace04040ff8d7307ce0112012c13f1a3204040ff80431ae606dc21d80ad0a320094675829b16d6015c0768d67017a315a021c15b0086359c0258d61015a04040ff808104822dac1d7810d019a18ba021c0ad020207fc04080430c4618bc70f8ceb0dd6080a022c0ad0191010e021809715ba06f46b080451aea04040ff87a7014235da056c10103fe00ac00f8d6101c62b72022c043008a35840718add012f004406e4045820202ec0ff40439ab604040ff8d19008635d405380bb1ac1010e02280b116d6021c20f8001008635dc056836d1a3204040ff813119d6114c35e83e31ac2038c04b8adc808b02c45b58087083e00040218d77015a0db468c86cd0dd601141b88847026102c668c810103fe02c456e81bd1ac200ac1f18371102d02c668c8019083e00040218d77020207fc040801f0c5e1b347558045820207fc6ad8d75014e13c46b040439a32356c08081ff096201146b080e315ba00541358043194a3a946754045896204040ff802b07c601140dc88170036005422d8b6b18ae2b7465280ef01610406044813f0846346206ec24116d503260648cea819b005c62b40b387c60f9c6af40ad90a608ec33d406d80663442020c81b0b020914066403784863aca017c3e10401008660580b300420096080864103de1dbc1ed8251015a0c82010c02f18062c5c03e80210166008c5f38f1104b2200c480820d04fa00dc1308bfb06ce152c6088c1708b207741ca402181662c5c54a8011005e300c0108bb500822fec012806c8083008c5f38041162e03745d48bc700462f9c0bb820b0a9a00bc60184b3144e19f42d28307022d03760118be70a9a010411f813d05aa04ba010c011005e300c010806d8e7e2f1a017cbf300962fec0938129006200bc0128be7176a2a540138259041a24040798e1512da01b406e82b28253049c0948333162e00640088047152a008c121880317cd04a65e381271832020c18587e901660a6c28c41278252009c09341298ce6177c09c412783fe008c039804680ef082403b81178412045c3da88950ea1047e104813d00ee098c3da411784ce1ed2066c0fb062d01260248013019d030600d87c08153090c44789128133036468b407786261a8203ac607004d01be033806b80e6008c01980471036092437080830b020c1c01887a700b201ac037853d01cd019e03a802300cd01d60118073008e0bfc03a802300e6012c003805901b2350a03ac02300e60674023406f8046011c04482a50fd20304626406b8046) (ReplayFast.packedGroup 5 0x660008027000602040068087005200c403f80190a7e2e4a001c00300520082001c003005500261368009003d00ae01281ad001900a62a0800c804b0094013c0010046012c12e4025804e1674739800d0a7e15040128001005a01cc0118dbb04f200bc37040278002008c1cd8001004a009c73880da804f0094000802d001a0f442a081c31ba2202427d8d96804b003400bc01b0032000403980590a820ccc596400d8002008c023800d0066005c026826d00b21a7c0514017802200040118047001a00cc2c0830704da022401280171cb6035c03e869f0081005e00b800100460a72012c02300ba011a00bc0010046000c023400d801a0004011804700b2005a006c0010046011c20f804b16ae01f4044800d01c2347c0c380030125007e13680890ef200ec2ab80568023036c000400d80b20002004c0c70129001600080050046138c0b740058002008c29f816e8003001408d8009000200141048267105e00340e9814d0455003612180048013002400080050412090c05480eb0a310026004842300090026004800500020824121813d0a3200344838077022e02e41a8882e801b00140008243006e241c08f4005800a000404d804b00ea014403240058002009c044809b007a0b8a000c00d04f600041c7813f000a01b423c800500020e3c01281ff05b20792002c13f000a011c669881b008e022402e8ac300021dd412483d516a5001600080430486206c0ff83e30a7a0b6467440018242000401f80390022001421280450002007400f8011078500060148051024201ac033802900221b8400f800d00021afc1dd802b008b005400c8a72805707fc259826b06f100a6008807b008d007e008800d01c9004609080e302ca00a42b88121048201ac0ff8081003e07d41e7879d032a00446f94029824200ac02782410052010c050805b016a3aec0e68079043e027c0468588805717941af400d801a0114015881b0086150429e82431a2900ae01580430a8214f40688046805707fc3c180430a7a0204015806318a50116021804b008a023c120808500922da456d807d002211e403f81fe809311e40428241011e07fc588808b075e01243174085811e0214050408f803a00ac03d81fe810b01340ff8081011604da03dc089001d000e00180a480f3000c061406b80060672033c003023901760018dd880a7000c2b2404d80060bba007c003001d010601181c4804b02cc0d8401781120b9a005c08705cd001e10d80f8800b1dfc05780468007002c0028003083e04b405840038016036c003800b0046005c07880030049001e003853f0a82005c0788c78804b312c29e8e028017)) (q (ReplayFast.packedGroup 4 0x2407440078002008c002806b008d00160008059002e00440078003000a003400385410106029c2a4853f018a31e400e829f05ed001e002800d0022029c2a485410a7e0452002c0170002000c1ad800e8007000c145800100b2002c00280030002008c0aa8007009a011a002c0030016003c0008059004601bc0418113001a00c431f865b000a31140d28b591a82004c03040058006003c00080590106008c089800d0062191435789910db2001400c806902322e9200cc003000a003c000802302260034018806f001601545c78c07053e017a002c003000214fc0378db10006022402e800f0002016404180230226003401886450d5e264436c806f0016161c08c81b307ba309400f80048017000402c800a802b000c0008023008e0164044805d00661e9c0048015188a34840038ac9192634f40c380ab00fa10ec1908b58802b000401180151a56313c64e86b71aa500560008023008e00cc2c08307096200546208ac5191e349c21e810b0b5a0d1200ac0010046011c0198581060e256c60e8c9909421d52004c08900ba014c004400f80e20002006c82d001a000402c8023008e347c0328c430b0201bc1838d3709620d043aa8d32801b065c001c029004a003400080590032000c00a801b001e2aa401a8c2a80070004013809d0005) (ReplayFast.packedGroup 0 0x40118005008e016400380650b020c1c00680150022000c007806f0966))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27266 : (runProg 6 (evenMask 217) (s27266,get4 s27266 0) p27266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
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
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h37 h50 h66 h77 h85 h89 h98 h101 h116 h118 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u117 := (R u118 (R u113 (R u85 Z2714 85) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s27266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5004,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z998,(R Z6295 u77 77),Z998,Z998⟩,⟨(R u48 Z2032 48),Z7154,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3157 u117 117)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z5200,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u96 Z1235 96),Z6730,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2237,Z7288,Z2237,Z2237⟩,Z3451⟩,⟨⟨Z475,Z5367,Z475,Z475⟩,⟨(R u96 Z1456 96),(R (R Z6871 u116 116) u122 122),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2430 112),(R (R Z7468 u77 77) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3763⟩,⟨⟨(R Z644 u9 9),Z5994,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1655 96),Z7005,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2822,(R Z7703 u89 89),Z2822,Z2822⟩,Z4915⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5034,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1041 u116 116),(R Z6378 u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2084,(R Z7177 u89 89),Z2084,Z2084⟩,Z3262⟩,⟨⟨Z289,Z5242,Z289,Z289⟩,⟨Z1316,(R Z6753 u89 89),Z1316,Z1316⟩,⟨(R u112 Z2280 112),(R Z7326 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3531⟩,⟨⟨Z504,Z5513,Z504,Z504⟩,⟨(R u32 Z1530 32),Z6904,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2475 112),(R Z7515 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3861⟩,⟨⟨Z748,Z6050,Z748,Z748⟩,⟨Z1798,Z7039,Z1798,Z1798⟩,⟨(R (R Z2942 u89 89) u122 122),(R Z7785 u116 116),(R (R Z2942 u89 89) u122 122),(R (R Z2942 u89 89) u122 122)⟩,Z4935⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5070,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1127 85),(R (R Z6522 u89 89) u122 122),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2161 u34 34),(R Z7204 u89 89),(R Z2161 u34 34),(R Z2161 u34 34)⟩,Z3324⟩,⟨⟨Z328,Z5280,Z328,Z328⟩,⟨Z1368,(R Z6780 u77 77),Z1368,Z1368⟩,⟨(R (R Z2345 u77 77) u101 101),Z7381,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3616⟩,⟨⟨(R Z538 u9 9),Z5627,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1572,Z6930,Z1572,Z1572⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7551,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z4745⟩,⟨⟨Z897,(R Z6126 u89 89),Z897,Z897⟩,⟨(R Z1869 u116 116),(R Z7075 u77 77),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z3042,(R (R Z7840 u116 116) u122 122),Z3042,Z3042⟩,Z4951⟩⟩,⟨⟨⟨Z164,Z5143,Z164,Z164⟩,⟨Z1181,(R Z6670 u116 116),Z1181,Z1181⟩,⟨Z2209,(R (R Z7245 u89 89) u122 122),Z2209,Z2209⟩,Z3388⟩,⟨⟨Z385,Z5337,Z385,Z385⟩,⟨(R Z1410 u89 89),Z6817,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 Z2385 112),(R Z7409 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3697⟩,⟨⟨Z613,Z5744,Z613,Z613⟩,⟨(R u96 Z1607 96),Z6957,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u118 Z2775 118),(R Z7602 u122 122),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z4816⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z6198,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u37 Z1989 37),Z7100,(R u37 Z1989 37),(R u37 Z1989 37)⟩,(R Z3103 u116 116),Z4979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5014,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1016,(R Z6314 u77 77),Z1016,Z1016⟩,⟨(R u48 Z2050 48),(R Z7159 u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3207 u122 122)⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z5205,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u96 Z1242 96),Z6735,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2241,(R Z7293 u77 77),Z2241,Z2241⟩,Z3456⟩,⟨⟨Z479,Z5377,Z479,Z479⟩,⟨Z1472,(R Z6882 u122 122),Z1472,Z1472⟩,⟨(R u112 Z2434 112),(R (R Z7483 u77 77) u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3823⟩,⟨⟨Z693,(R Z6018 u122 122),Z693,Z693⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z7016 u116 116),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R Z2834 u117 117),(R Z7716 u89 89),(R Z2834 u117 117),(R Z2834 u117 117)⟩,Z4923⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5043,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z6394,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7184,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z296 u66 66),Z5254,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1333,(R Z6761 u122 122),Z1333,Z1333⟩,⟨(R u112 Z2287 112),(R Z7344 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3555⟩,⟨⟨(R Z510 u66 66),Z5544,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1534 32),(R Z6911 u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2479 112),(R Z7520 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3869⟩,⟨⟨(R Z772 u77 77),Z6074,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R Z1813 u97 97),(R Z7050 u122 122),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u50 Z2961 50),(R Z7795 u122 122),(R u50 Z2961 50),(R u50 Z2961 50)⟩,Z4939⟩⟩,⟨⟨⟨Z141,Z5078,Z141,Z141⟩,⟨(R u118 (R u85 Z1131 85) 118),Z6586,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z2169,Z7211,Z2169,Z2169⟩,Z3328⟩,⟨⟨Z347,Z5299,Z347,Z347⟩,⟨Z1376,Z6799,Z1376,Z1376⟩,⟨(R u48 Z2349 48),(R Z7387 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3647⟩,⟨⟨Z559,Z5669,Z559,Z559⟩,⟨(R u32 Z1577 32),(R Z6937 u77 77),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2615 113),(R Z7556 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4760⟩,⟨⟨(R Z904 u17 17),Z6154,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),(R Z7080 u77 77),(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,⟨Z3046,Z7851,Z3046,Z3046⟩,Z4960⟩⟩,⟨⟨⟨Z186,Z5160,Z186,Z186⟩,⟨(R u85 Z1188 85),(R Z6706 u122 122),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2217,(R Z7259 u116 116),Z2217,Z2217⟩,Z3424⟩,⟨⟨Z403,Z5345,Z403,Z403⟩,⟨(R u32 Z1414 32),(R Z6835 u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2389 112),(R (R Z7417 u77 77) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3704⟩,⟨⟨Z620,Z5767,Z620,Z620⟩,⟨(R u32 Z1642 32),Z6967,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z7616,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z4839⟩,⟨⟨Z970,Z6226,Z970,Z970⟩,⟨Z1996,Z7105,Z1996,Z1996⟩,Z3109,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5018,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z6338 u77 77) u122 122),Z1023,Z1023⟩,⟨(R u112 Z2065 112),(R Z7167 u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3235⟩,⟨⟨Z262,Z5227,Z262,Z262⟩,⟨Z1255,(R Z6742 u116 116),Z1255,Z1255⟩,⟨(R u48 Z2248 48),Z7311,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3501⟩,⟨⟨Z488,Z5381,Z488,Z488⟩,⟨(R Z1490 u21 21),Z6888,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2453,Z7492,Z2453,Z2453⟩,Z3830⟩,⟨⟨(R Z718 u77 77),Z6035,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1770,(R Z7023 u116 116),Z1770,Z1770⟩,⟨(R Z2839 u117 117),(R (R Z7722 u89 89) u116 116),(R Z2839 u117 117),(R Z2839 u117 117)⟩,Z4927⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5057,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),(R Z6426 u116 116),(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨(R Z2130 u97 97),(R Z7189 u77 77),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z305,Z5266,Z305,Z305⟩,⟨(R (R Z1355 u89 89) u122 122),Z6766,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u37 Z2312 37),(R (R Z7350 u89 89) u122 122),(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3561⟩,⟨⟨Z518,Z5561,Z518,Z518⟩,⟨(R u96 Z1548 96),Z6916,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2483 112),Z7535,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3876⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6090 u122 122),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1818,Z7059,Z1818,Z1818⟩,⟨(R u50 Z2966 50),(R Z7822 u116 116),(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z4943⟩⟩,⟨⟨⟨Z154,Z5115,Z154,Z154⟩,⟨(R u118 Z1140 118),(R Z6642 u122 122),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z2185 u122 122),Z7218,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3337⟩,⟨⟨Z351,Z5306,Z351,Z351⟩,⟨Z1394,Z6804,Z1394,Z1394⟩,⟨(R u48 Z2361 48),(R Z7396 u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3663⟩,⟨⟨Z563,Z5694,Z563,Z563⟩,⟨(R u96 Z1599 96),(R Z6944 u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u50 Z2639 50),(R Z7564 u122 122),(R u50 Z2639 50),(R u50 Z2639 50)⟩,Z4775⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6175 u77 77),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1950 u34 34) u54 54),Z7086,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,Z3050,Z4969⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5186,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1192,Z6717,Z1192,Z1192⟩,⟨Z2228,(R Z7272 u116 116),Z2228,Z2228⟩,Z3430⟩,⟨⟨(R u65 Z441 65),Z5355,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1432 32),(R Z6850 u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2404 48),(R (R (R Z7438 u77 77) u89 89) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3716⟩,⟨⟨Z628,Z5954,Z628,Z628⟩,⟨(R u96 Z1646 96),(R Z6983 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2787,(R Z7622 u116 116),Z2787,Z2787⟩,Z4878⟩,⟨⟨(R Z983 u81 81),(R Z6250 u89 89),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z2021,(R (R Z7122 u89 89) u116 116),Z2021,Z2021⟩,(R (R Z3130 u53 53) u57 57),Z4995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5029,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1037 u116 116),Z6350,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u112 Z2073 112),(R Z7171 u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3251⟩,⟨⟨Z277,Z5236,Z277,Z277⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6747,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2273 112),(R Z7317 u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3514⟩,⟨⟨Z495,Z5403,Z495,Z495⟩,⟨Z1519,Z6899,Z1519,Z1519⟩,⟨(R u48 Z2471 48),(R Z7498 u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3856⟩,⟨⟨Z724,(R Z6043 u77 77),Z724,Z724⟩,⟨(R (R Z1789 u33 33) u51 51),Z7032,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R Z2891 u116 116),(R Z7776 u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z4931⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5064,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1122 85),(R Z6498 u89 89),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2135 u97 97),(R (R Z7199 u77 77) u122 122),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3320⟩,⟨⟨Z320,Z5270,Z320,Z320⟩,⟨(R Z1359 u122 122),(R Z6776 u122 122),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2327,(R Z7367 u122 122),Z2327,Z2327⟩,Z3595⟩,⟨⟨Z531,Z5592,Z531,Z531⟩,⟨(R u96 Z1558 96),Z6923,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u113 Z2512 113),(R Z7546 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3881⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6106,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1846 98),(R Z7068 u77 77),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z3009,(R Z7831 u122 122),Z3009,Z3009⟩,Z4947⟩⟩,⟨⟨⟨Z158,Z5122,Z158,Z158⟩,⟨(R Z1170 u21 21),(R (R Z6664 u116 116) u122 122),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2203,(R Z7239 u89 89),Z2203,Z2203⟩,Z3359⟩,⟨⟨Z359,Z5328,Z359,Z359⟩,⟨Z1406,(R Z6812 u116 116),Z1406,Z1406⟩,⟨(R u112 Z2375 112),(R Z7404 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3670⟩,⟨⟨Z586,Z5720,Z586,Z586⟩,⟨(R u96 Z1603 96),Z6952,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2646,(R (R Z7582 u89 89) u116 116),Z2646,Z2646⟩,Z4787⟩,⟨⟨Z944,Z6179,Z944,Z944⟩,⟨(R u98 Z1968 98),(R Z7092 u122 122),(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z3075,Z4974⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5196,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1219 32),(R Z6725 u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2232,(R (R Z7280 u116 116) u122 122),Z2232,Z2232⟩,Z3445⟩,⟨⟨Z471,Z5360,Z471,Z471⟩,⟨(R u96 Z1446 96),(R Z6863 u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2409 48),(R (R Z7455 u77 77) u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3759⟩,⟨⟨Z638,(R Z5970 u77 77),Z638,Z638⟩,⟨(R u96 Z1650 96),(R (R Z6989 u89 89) u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7698 u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4908⟩,⟨⟨(R Z988 u81 81),(R Z6270 u116 116),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z2026 u101 101),(R Z7139 u116 116),(R Z2026 u101 101),(R Z2026 u101 101)⟩,Z3141,Z4999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5006,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z999,(R Z6296 u77 77),Z999,Z999⟩,⟨(R u48 Z2041 48),(R Z7155 u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3158⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z5201,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u96 Z1236 96),Z6731,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2238,Z7289,Z2238,Z2238⟩,Z3452⟩,⟨⟨Z476,Z5368,Z476,Z476⟩,⟨(R u96 Z1457 96),(R Z6872 u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2431 112),(R (R Z7475 u77 77) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3820⟩,⟨⟨Z671,Z6002,Z671,Z671⟩,⟨(R u96 Z1658 96),(R Z7006 u122 122),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2823,(R (R Z7712 u89 89) u116 116),Z2823,Z2823⟩,Z4916⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5035,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1070 85),(R Z6380 u116 116),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7179,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3264⟩,⟨⟨Z293,Z5248,Z293,Z293⟩,⟨Z1317,Z6757,Z1317,Z1317⟩,⟨(R u112 Z2281 112),Z7328,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3533⟩,⟨⟨(R Z506 u66 66),Z5524,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1531 32),(R Z6906 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2476 112),(R (R Z7516 u89 89) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3866⟩,⟨⟨Z767,(R Z6058 u89 89),Z767,Z767⟩,⟨Z1799,(R Z7042 u89 89),Z1799,Z1799⟩,⟨(R u50 Z2957 50),(R Z7786 u116 116),(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z4936⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5071,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u118 (R u85 Z1128 85) 118),(R Z6526 u89 89),(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R Z2162 u34 34),Z7206,(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3325⟩,⟨⟨Z332,Z5286,Z332,Z332⟩,⟨Z1372,Z6793,Z1372,Z1372⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z7384 u116 116),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3618⟩,⟨⟨Z539,Z5653,Z539,Z539⟩,⟨(R u32 Z1573 32),(R Z6932 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2612 113),(R Z7553 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4751⟩,⟨⟨(R u50 Z898 50),Z6134,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u37 Z1886 37),(R (R Z7076 u77 77) u116 116),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z3043,(R (R Z7841 u116 116) u122 122),Z3043,Z3043⟩,Z4952⟩⟩,⟨⟨⟨Z165,Z5145,Z165,Z165⟩,⟨(R u85 Z1185 85),(R Z6690 u122 122),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2210,(R Z7246 u89 89),Z2210,Z2210⟩,Z3395⟩,⟨⟨Z386,Z5340,Z386,Z386⟩,⟨Z1411,(R Z6830 u89 89),Z1411,Z1411⟩,⟨(R u112 Z2386 112),(R Z7410 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3699⟩,⟨⟨Z614,Z5745,Z614,Z614⟩,⟨(R u96 Z1608 96),Z6958,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u118 Z2776 118),(R Z7612 u116 116),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z4818⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z6206,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u37 Z1990 37),(R Z7101 u116 116),(R u37 Z1990 37),(R u37 Z1990 37)⟩,(R (R Z3104 u116 116) u122 122),Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5015,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1017,(R Z6322 u77 77),Z1017,Z1017⟩,⟨(R u112 Z2058 112),(R (R Z7160 u116 116) u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3211⟩,⟨⟨Z258,Z5212,Z258,Z258⟩,⟨(R u96 Z1244 96),(R Z6737 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2242,(R Z7305 u77 77),Z2242,Z2242⟩,Z3465⟩,⟨⟨(R Z483 u9 9),Z5378,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1485,Z6884,Z1485,Z1485⟩,⟨(R u112 Z2435 112),(R Z7484 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3824⟩,⟨⟨Z697,Z6022,Z697,Z697⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z7019 u122 122),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R Z2835 u117 117),(R (R Z7719 u89 89) u116 116),(R Z2835 u117 117),(R Z2835 u117 117)⟩,Z4924⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5044,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R Z6406 u89 89),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z2110,(R Z7185 u122 122),Z2110,Z2110⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z298 u66 66),Z5255,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1347,Z6762,Z1347,Z1347⟩,⟨Z2295,(R Z7346 u89 89),Z2295,Z2295⟩,Z3557⟩,⟨⟨(R Z511 u66 66),Z5545,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1535 32),Z6913,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2480 112),(R Z7521 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3870⟩,⟨⟨(R Z773 u77 77),Z6076,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R Z1814 u97 97),Z7052,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2962,(R Z7819 u116 116),Z2962,Z2962⟩,Z4940⟩⟩,⟨⟨⟨Z146,Z5080,Z146,Z146⟩,⟨(R u118 Z1134 118),(R Z6590 u122 122),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u98 Z2171 98),(R Z7212 u122 122),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3331⟩,⟨⟨Z348,Z5302,Z348,Z348⟩,⟨Z1377,(R Z6800 u116 116),Z1377,Z1377⟩,⟨(R u48 Z2352 48),(R Z7392 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3649⟩,⟨⟨Z560,Z5681,Z560,Z560⟩,⟨(R u32 Z1579 32),(R (R Z6940 u77 77) u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2616 113),(R Z7561 u122 122),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4763⟩,⟨⟨Z920,(R Z6158 u122 122),Z920,Z920⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),(R Z7081 u77 77),(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,⟨Z3047,(R Z7852 u122 122),Z3047,Z3047⟩,Z4966⟩⟩,⟨⟨⟨Z187,Z5173,Z187,Z187⟩,⟨(R u85 Z1189 85),Z6713,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2223,Z7261,Z2223,Z2223⟩,Z3425⟩,⟨⟨Z404,Z5346,Z404,Z404⟩,⟨(R u32 Z1419 32),(R (R Z6836 u89 89) u122 122),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2390 112),(R (R Z7420 u77 77) u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3706⟩,⟨⟨Z621,Z5771,Z621,Z621⟩,⟨(R u96 Z1643 96),(R Z6968 u122 122),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z7619 u116 116),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z4843⟩,⟨⟨Z971,(R Z6234 u77 77),Z971,Z971⟩,⟨Z2009,Z7106,Z2009,Z2009⟩,Z3115,Z4991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5019,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,(R (R Z6340 u77 77) u122 122),Z1027,Z1027⟩,⟨(R u112 Z2067 112),Z7168,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3236⟩,⟨⟨Z265,Z5229,Z265,Z265⟩,⟨(R (R Z1275 u9 9) u17 17),Z6744,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2254 48),Z7313,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3503⟩,⟨⟨Z489,Z5390,Z489,Z489⟩,⟨(R u85 Z1501 85),(R Z6890 u89 89),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2456 48),Z7494,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3852⟩,⟨⟨(R Z719 u77 77),Z6036,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1783,(R (R Z7024 u116 116) u122 122),Z1783,Z1783⟩,⟨Z2840,(R (R Z7727 u89 89) u122 122),Z2840,Z2840⟩,Z4928⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5060,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,Z6434,Z1095,Z1095⟩,⟨(R Z2131 u97 97),(R (R Z7191 u77 77) u89 89),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z308,Z5267,Z308,Z308⟩,⟨(R (R Z1356 u89 89) u122 122),(R Z6768 u89 89),(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u37 Z2313 37),(R Z7351 u89 89),(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3564⟩,⟨⟨Z519,Z5562,Z519,Z519⟩,⟨(R u96 Z1549 96),Z6918,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2484 112),(R Z7536 u122 122),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3877⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6092 u122 122),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1828,(R Z7062 u116 116),Z1828,Z1828⟩,⟨Z2999,(R Z7827 u122 122),Z2999,Z2999⟩,Z4944⟩⟩,⟨⟨⟨Z155,Z5116,Z155,Z155⟩,⟨Z1148,Z6646,Z1148,Z1148⟩,⟨Z2189,(R Z7221 u116 116),Z2189,Z2189⟩,Z3341⟩,⟨⟨Z352,Z5317,Z352,Z352⟩,⟨Z1395,Z6805,Z1395,Z1395⟩,⟨(R u48 Z2362 48),(R Z7398 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3665⟩,⟨⟨Z564,Z5695,Z564,Z564⟩,⟨(R u96 Z1600 96),Z6946,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u50 Z2640 50),(R Z7565 u122 122),(R u50 Z2640 50),(R u50 Z2640 50)⟩,Z4776⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z6176 u77 77),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u118 (R u98 Z1962 98) 118),Z7088,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,Z3051,Z4971⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5193,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1193,Z6718,Z1193,Z1193⟩,⟨Z2229,(R Z7275 u122 122),Z2229,Z2229⟩,Z3433⟩,⟨⟨(R u65 Z447 65),Z5356,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1440 96),(R Z6853 u122 122),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7441 u77 77) u89 89) u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3719⟩,⟨⟨Z632,Z5958,Z632,Z632⟩,⟨(R u96 Z1647 96),(R Z6985 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2795,(R Z7627 u122 122),Z2795,Z2795⟩,Z4904⟩,⟨⟨(R Z984 u81 81),Z6258,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2022,(R (R Z7125 u89 89) u122 122),Z2022,Z2022⟩,(R (R Z3131 u53 53) u57 57),Z4996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5030,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1038 u116 116),(R Z6358 u89 89),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u112 Z2074 112),Z7172,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3252⟩,⟨⟨Z281,Z5237,Z281,Z281⟩,⟨Z1307,Z6748,Z1307,Z1307⟩,⟨(R u112 Z2274 112),Z7318,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3527⟩,⟨⟨Z497,Z5405,Z497,Z497⟩,⟨(R u32 Z1520 32),Z6901,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2472 112),Z7499,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3857⟩,⟨⟨Z735,(R Z6044 u77 77),Z735,Z735⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z7034 u122 122),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2930 113),(R Z7779 u122 122),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4932⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5065,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1124 85),(R Z6506 u89 89),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2136,(R Z7200 u77 77),Z2136,Z2136⟩,Z3321⟩,⟨⟨Z322,Z5271,Z322,Z322⟩,⟨Z1360,Z6777,Z1360,Z1360⟩,⟨Z2333,Z7368,Z2333,Z2333⟩,Z3613⟩,⟨⟨(R Z533 u9 9),Z5603,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1559 96),Z6925,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z7548,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,Z3884⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6110 u77 77),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 Z1848 98),(R Z7069 u77 77),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z3018,(R (R Z7837 u116 116) u122 122),Z3018,Z3018⟩,Z4948⟩⟩,⟨⟨⟨Z159,Z5124,Z159,Z159⟩,⟨(R u85 Z1175 85),(R Z6665 u116 116),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2204,(R Z7241 u89 89),Z2204,Z2204⟩,Z3375⟩,⟨⟨Z360,Z5330,Z360,Z360⟩,⟨(R Z1407 u89 89),Z6814,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2376 112),(R (R Z7405 u77 77) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3672⟩,⟨⟨Z591,Z5723,Z591,Z591⟩,⟨(R u96 Z1604 96),(R Z6953 u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2647,(R (R Z7585 u89 89) u122 122),Z2647,Z2647⟩,Z4789⟩,⟨⟨(R Z957 u17 17),Z6180,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u118 (R u98 Z1969 98) 118),Z7093,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,(R (R Z3099 u116 116) u122 122),Z4976⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5197,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1221 32),Z6727,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2233,(R Z7281 u116 116),Z2233,Z2233⟩,Z3446⟩,⟨⟨Z472,Z5363,Z472,Z472⟩,⟨(R u96 Z1450 96),Z6865,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2411 48),(R Z7457 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3760⟩,⟨⟨(R Z639 u9 9),Z5974,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1652 96),(R Z6990 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7699 u89 89) u116 116),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4909⟩,⟨⟨Z989,(R Z6272 u116 116),Z989,Z989⟩,⟨(R Z2027 u101 101),(R Z7142 u122 122),(R Z2027 u101 101),(R Z2027 u101 101)⟩,Z3144,Z5000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5007,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1005,(R Z6298 u77 77),Z1005,Z1005⟩,⟨(R u48 Z2044 48),Z7156,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3181⟩,⟨⟨(R u65 Z221 65),Z5202,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1238 96),Z6732,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2239,(R Z7290 u122 122),Z2239,Z2239⟩,Z3454⟩,⟨⟨Z477,Z5375,Z477,Z477⟩,⟨(R u96 Z1458 96),(R Z6873 u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z7476 u77 77) u116 116) u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3821⟩,⟨⟨Z676,(R Z6006 u116 116),Z676,Z676⟩,⟨(R u98 Z1749 98),Z7007,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2831,(R Z7714 u89 89),Z2831,Z2831⟩,Z4921⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5036,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1076 85),(R Z6390 u122 122),(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7181,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z294 u66 66),Z5250,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1327,(R Z6758 u116 116),Z1327,Z1327⟩,⟨(R u112 Z2285 112),(R Z7329 u122 122),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3536⟩,⟨⟨(R Z507 u66 66),Z5526,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1532 32),Z6908,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2477 112),(R Z7518 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3867⟩,⟨⟨Z768,(R Z6059 u89 89),Z768,Z768⟩,⟨Z1801,Z7046,Z1801,Z1801⟩,⟨Z2958,(R Z7791 u122 122),Z2958,Z2958⟩,Z4937⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5072,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1129 85),Z6574,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u98 Z2164 98),Z7208,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3326⟩,⟨⟨Z341,Z5287,Z341,Z341⟩,⟨Z1374,(R Z6795 u89 89),Z1374,Z1374⟩,⟨(R (R Z2347 u77 77) u101 101),(R (R Z7385 u116 116) u122 122),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3644⟩,⟨⟨Z551,Z5665,Z551,Z551⟩,⟨(R u32 Z1575 32),(R Z6933 u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2613 113),(R (R Z7554 u116 116) u122 122),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4752⟩,⟨⟨(R u50 Z899 50),Z6142,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),(R Z7078 u77 77),(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨Z3044,(R Z7842 u116 116),Z3044,Z3044⟩,Z4956⟩⟩,⟨⟨⟨Z174,Z5146,Z174,Z174⟩,⟨(R u85 Z1186 85),Z6694,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2212,(R Z7247 u89 89),Z2212,Z2212⟩,Z3412⟩,⟨⟨Z392,Z5342,Z392,Z392⟩,⟨(R Z1412 u89 89),(R Z6832 u89 89),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 Z2387 112),(R Z7414 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3701⟩,⟨⟨Z616,Z5746,Z616,Z616⟩,⟨Z1624,Z6962,Z1624,Z1624⟩,⟨(R u118 Z2780 118),Z7614,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z4821⟩,⟨⟨Z967,(R Z6210 u116 116),Z967,Z967⟩,⟨(R u37 Z1991 37),Z7103,(R u37 Z1991 37),(R u37 Z1991 37)⟩,Z3105,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5016,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,(R (R Z6326 u77 77) u116 116),Z1018,Z1018⟩,⟨(R u112 Z2061 112),(R Z7161 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3222⟩,⟨⟨Z260,Z5223,Z260,Z260⟩,⟨(R u96 Z1245 96),Z6739,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2243 48),Z7307,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3495⟩,⟨⟨(R Z484 u9 9),Z5379,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R Z1488 u21 21),(R Z6886 u77 77),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2436 112),(R (R Z7486 u77 77) u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3825⟩,⟨⟨Z714,Z6030,Z714,Z714⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z7020,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R Z2836 u117 117),(R (R (R Z7720 u89 89) u116 116) u122 122),(R Z2836 u117 117),(R Z2836 u117 117)⟩,Z4925⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5046,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z6414,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨Z2113,Z7186,Z2113,Z2113⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z299 u66 66),Z5257,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1350,Z6763,Z1350,Z1350⟩,⟨(R u37 Z2304 37),(R (R Z7347 u89 89) u116 116),(R u37 Z2304 37),(R u37 Z2304 37)⟩,Z3559⟩,⟨⟨Z512,Z5546,Z512,Z512⟩,⟨(R u96 Z1546 96),(R Z6914 u122 122),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2481 112),Z7532,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3871⟩,⟨⟨(R Z774 u77 77),(R Z6078 u116 116),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R Z1815 u97 97),Z7054,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u50 Z2964 50),(R (R Z7820 u116 116) u122 122),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z4941⟩⟩,⟨⟨⟨Z152,Z5083,Z152,Z152⟩,⟨Z1138,Z6594,Z1138,Z1138⟩,⟨(R u98 Z2177 98),Z7213,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3333⟩,⟨⟨Z349,Z5304,Z349,Z349⟩,⟨Z1379,Z6802,Z1379,Z1379⟩,⟨(R u48 Z2359 48),Z7393,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3651⟩,⟨⟨Z561,Z5682,Z561,Z561⟩,⟨(R u32 Z1581 32),(R Z6942 u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2617 113),Z7562,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4772⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6162,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),Z7082,(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,Z3048,Z4967⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5184,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u85 Z1190 85),Z6714,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2226,(R Z7262 u122 122),Z2226,Z2226⟩,Z3427⟩,⟨⟨Z405,Z5347,Z405,Z405⟩,⟨(R u32 Z1420 32),(R Z6837 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2401,(R Z7421 u77 77),Z2401,Z2401⟩,Z3708⟩,⟨⟨Z622,Z5776,Z622,Z622⟩,⟨(R u96 Z1644 96),Z6969,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R Z7620 u116 116) u122 122),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z4854⟩,⟨⟨Z972,Z6238,Z972,Z972⟩,⟨Z2010,(R Z7119 u89 89),Z2010,Z2010⟩,Z3121,Z4992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5020,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1029,(R Z6342 u77 77),Z1029,Z1029⟩,⟨(R u112 Z2070 112),Z7169,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3248⟩,⟨⟨Z272,Z5230,Z272,Z272⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6745 u122 122),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2261 48),(R Z7314 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3505⟩,⟨⟨Z491,Z5394,Z491,Z491⟩,⟨(R u85 Z1507 85),(R Z6895 u116 116),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2461 48),(R Z7495 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3854⟩,⟨⟨(R Z720 u77 77),Z6038,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7025 u116 116),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R Z2866 u54 54),(R Z7728 u89 89),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z4929⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5061,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1116 u21 21),(R Z6438 u122 122),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z2133 u97 97),(R (R Z7196 u77 77) u116 116),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3317⟩,⟨⟨Z309,Z5268,Z309,Z309⟩,⟨(R (R Z1357 u89 89) u122 122),(R Z6773 u116 116),(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨Z2314,(R Z7352 u89 89),Z2314,Z2314⟩,Z3566⟩,⟨⟨Z522,Z5565,Z522,Z522⟩,⟨(R u96 Z1556 96),Z6919,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2485 112),Z7537,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3878⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6094,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1844 u34 34),(R Z7065 u122 122),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z3005,Z7828,Z3005,Z3005⟩,Z4945⟩⟩,⟨⟨⟨Z156,Z5119,Z156,Z156⟩,⟨Z1165,(R Z6658 u116 116),Z1165,Z1165⟩,⟨Z2193,Z7223,Z2193,Z2193⟩,Z3351⟩,⟨⟨Z353,Z5319,Z353,Z353⟩,⟨Z1403,Z6809,Z1403,Z1403⟩,⟨(R u48 Z2363 48),(R (R Z7400 u77 77) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3666⟩,⟨⟨Z565,Z5697,Z565,Z565⟩,⟨(R u96 Z1601 96),(R Z6948 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u50 Z2641 50),Z7566,(R u50 Z2641 50),(R u50 Z2641 50)⟩,Z4778⟩,⟨⟨Z936,Z6177,Z936,Z936⟩,⟨(R u98 Z1963 98),(R Z7089 u116 116),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3054,Z4972⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5194,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1194,(R Z6720 u89 89),Z1194,Z1194⟩,⟨Z2230,Z7277,Z2230,Z2230⟩,Z3434⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5357,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u96 Z1444 96),Z6854,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2406 48),(R (R Z7442 u77 77) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3756⟩,⟨⟨Z633,Z5962,Z633,Z633⟩,⟨(R u96 Z1648 96),(R (R Z6986 u89 89) u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2796,(R Z7630 u122 122),Z2796,Z2796⟩,Z4905⟩,⟨⟨(R Z985 u81 81),Z6266,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z2024 u101 101),(R Z7126 u89 89),(R Z2024 u101 101),(R Z2024 u101 101)⟩,Z3135,Z4997⟩⟩⟩,⟨⟨⟨⟨Z88,Z5031,Z88,Z88⟩,⟨(R Z1039 u116 116),Z6366,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u112 Z2076 112),Z7174,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3260⟩,⟨⟨Z282,Z5240,Z282,Z282⟩,⟨Z1313,Z6750,Z1313,Z1313⟩,⟨(R u112 Z2275 112),Z7319,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3528⟩,⟨⟨Z498,Z5436,Z498,Z498⟩,⟨(R u32 Z1521 32),(R Z6902 u77 77),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2473 112),Z7500,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3859⟩,⟨⟨Z741,Z6046,Z741,Z741⟩,⟨Z1796,(R Z7035 u122 122),Z1796,Z1796⟩,⟨(R u113 Z2933 113),(R Z7783 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4933⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5067,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u118 (R u85 Z1125 85) 118),(R (R Z6510 u89 89) u116 116),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z2146,(R Z7201 u77 77),Z2146,Z2146⟩,Z3322⟩,⟨⟨Z323,Z5274,Z323,Z323⟩,⟨Z1362,Z6778,Z1362,Z1362⟩,⟨(R (R Z2343 u77 77) u101 101),(R Z7377 u116 116),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3614⟩,⟨⟨(R Z534 u9 9),Z5610,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1560 96),(R Z6926 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R Z7549 u122 122),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,Z4734⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6114,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 Z1857 98),(R (R Z7071 u77 77) u89 89),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7838 u116 116),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4949⟩⟩,⟨⟨⟨Z160,Z5130,Z160,Z160⟩,⟨(R u85 Z1177 85),(R Z6666 u116 116),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2205,(R (R Z7242 u89 89) u116 116),Z2205,Z2205⟩,Z3384⟩,⟨⟨Z379,Z5332,Z379,Z379⟩,⟨(R Z1408 u89 89),(R Z6815 u122 122),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2377 112),(R Z7407 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3675⟩,⟨⟨Z593,Z5727,Z593,Z593⟩,⟨(R u96 Z1605 96),Z6955,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2648,(R Z7599 u116 116),Z2648,Z2648⟩,Z4791⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6182,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1977,Z7094,Z1977,Z1977⟩,(R (R Z3100 u116 116) u122 122),Z4977⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5198,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u96 Z1229 96),(R Z6728 u122 122),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2235,(R Z7282 u116 116),Z2235,Z2235⟩,Z3447⟩,⟨⟨Z473,Z5365,Z473,Z473⟩,⟨(R u96 Z1451 96),(R Z6866 u122 122),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2428 112),(R (R Z7458 u77 77) u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3761⟩,⟨⟨(R Z640 u9 9),Z5978,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1653 96),(R Z6991 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2819,(R Z7701 u89 89),Z2819,Z2819⟩,Z4911⟩,⟨⟨Z992,(R Z6282 u122 122),Z992,Z992⟩,⟨Z2028,Z7144,Z2028,Z2028⟩,(R Z3152 u117 117),Z5001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z5013,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1015,(R (R Z6306 u77 77) u89 89),Z1015,Z1015⟩,⟨(R u48 Z2047 48),Z7157,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3184 u54 54)⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z5203,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u96 Z1241 96),Z6734,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2240,(R Z7291 u122 122),Z2240,Z2240⟩,Z3455⟩,⟨⟨Z478,Z5376,Z478,Z478⟩,⟨Z1466,(R Z6881 u122 122),Z1466,Z1466⟩,⟨(R u112 Z2433 112),(R (R Z7477 u77 77) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3822⟩,⟨⟨Z692,Z6014,Z692,Z692⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z7008,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨Z2833,(R (R Z7715 u89 89) u122 122),Z2833,Z2833⟩,Z4922⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5042,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1082 85),(R Z6392 u122 122),(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7182 u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z295 u66 66),Z5252,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1328,Z6760,Z1328,Z1328⟩,⟨(R u112 Z2286 112),Z7330,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3553⟩,⟨⟨(R Z509 u66 66),Z5543,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1533 32),Z6910,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2478 112),(R (R Z7519 u89 89) u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3868⟩,⟨⟨(R Z771 u77 77),Z6066,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R Z1812 u97 97),(R Z7047 u116 116),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2959,(R Z7794 u122 122),Z2959,Z2959⟩,Z4938⟩⟩,⟨⟨⟨Z139,Z5074,Z139,Z139⟩,⟨(R u118 (R u85 Z1130 85) 118),(R Z6578 u116 116),(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u98 Z2167 98),(R Z7209 u116 116),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3327⟩,⟨⟨Z346,Z5298,Z346,Z346⟩,⟨Z1375,Z6797,Z1375,Z1375⟩,⟨Z2348,(R Z7386 u116 116),Z2348,Z2348⟩,Z3645⟩,⟨⟨Z557,Z5666,Z557,Z557⟩,⟨(R u32 Z1576 32),(R (R Z6935 u77 77) u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2614 113),(R Z7555 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4755⟩,⟨⟨(R u50 Z903 50),(R Z6146 u116 116),(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u37 (R Z1893 u33 33) 37),(R (R Z7079 u77 77) u122 122),(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨Z3045,(R Z7849 u122 122),Z3045,Z3045⟩,Z4958⟩⟩,⟨⟨⟨Z177,Z5147,Z177,Z177⟩,⟨(R u85 Z1187 85),(R Z6702 u122 122),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2214,Z7258,Z2214,Z2214⟩,Z3417⟩,⟨⟨Z401,Z5344,Z401,Z401⟩,⟨Z1413,(R (R Z6833 u89 89) u116 116),Z1413,Z1413⟩,⟨(R u112 Z2388 112),(R Z7416 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3703⟩,⟨⟨Z617,Z5764,Z617,Z617⟩,⟨(R u32 Z1635 32),(R Z6965 u116 116),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z7615 u122 122),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z4831⟩,⟨⟨Z968,(R Z6222 u122 122),Z968,Z968⟩,⟨(R u37 Z1993 37),(R Z7104 u122 122),(R u37 Z1993 37),(R u37 Z1993 37)⟩,Z3108,Z4985⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z5017,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1021,(R Z6334 u77 77),Z1021,Z1021⟩,⟨(R u112 Z2064 112),(R Z7162 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3234⟩,⟨⟨Z261,Z5225,Z261,Z261⟩,⟨(R u96 Z1247 96),Z6741,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2247 48),(R Z7309 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3500⟩,⟨⟨Z486,Z5380,Z486,Z486⟩,⟨Z1489,Z6887,Z1489,Z1489⟩,⟨(R u112 Z2437 112),(R Z7490 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3829⟩,⟨⟨Z715,Z6034,Z715,Z715⟩,⟨Z1765,Z7021,Z1765,Z1765⟩,⟨(R Z2837 u117 117),(R (R Z7721 u89 89) u116 116),(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z4926⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5055,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z6422,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨Z2121,(R Z7188 u77 77),Z2121,Z2121⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z300,Z5265,Z300,Z300⟩,⟨(R Z1354 u89 89),Z6765,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u37 Z2310 37),(R Z7349 u89 89),(R u37 Z2310 37),(R u37 Z2310 37)⟩,Z3560⟩,⟨⟨Z517,Z5548,Z517,Z517⟩,⟨(R u96 Z1547 96),Z6915,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2482 112),(R Z7533 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3875⟩,⟨⟨Z775,Z6086,Z775,Z775⟩,⟨(R Z1817 u97 97),Z7055,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2965,(R Z7821 u116 116),Z2965,Z2965⟩,Z4942⟩⟩,⟨⟨⟨Z153,Z5107,Z153,Z153⟩,⟨(R u118 Z1139 118),(R Z6630 u116 116),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u98 Z2180 98),Z7214,(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3335⟩,⟨⟨Z350,Z5305,Z350,Z350⟩,⟨Z1380,(R Z6803 u122 122),Z1380,Z1380⟩,⟨(R u48 Z2360 48),(R Z7395 u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3658⟩,⟨⟨Z562,Z5684,Z562,Z562⟩,⟨(R u32 Z1582 32),(R (R Z6943 u77 77) u122 122),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2626 u116 116),Z7563,(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z4774⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6174 u77 77),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1924,(R Z7084 u89 89),Z1924,Z1924⟩,Z3049,Z4968⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5185,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1191,Z6715,Z1191,Z1191⟩,⟨Z2227,Z7263,Z2227,Z2227⟩,Z3428⟩,⟨⟨(R u65 Z434 65),Z5353,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1426 32),(R Z6838 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2402 48),(R (R Z7435 u77 77) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3710⟩,⟨⟨Z627,(R Z5895 u77 77),Z627,Z627⟩,⟨(R u96 Z1645 96),Z6970,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7621 u116 116),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z4860⟩,⟨⟨Z979,Z6242,Z979,Z979⟩,⟨Z2020,(R Z7121 u89 89),Z2020,Z2020⟩,(R (R Z3126 u53 53) u57 57),Z4994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5021,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1036,(R Z6344 u77 77),Z1036,Z1036⟩,⟨(R u112 Z2071 112),(R Z7170 u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3250⟩,⟨⟨Z276,Z5235,Z276,Z276⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6746,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2269 112),Z7316,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3506⟩,⟨⟨Z492,Z5397,Z492,Z492⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z6898 u122 122),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2463 48),Z7497,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3855⟩,⟨⟨(R Z721 u77 77),(R Z6042 u77 77),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z7031 u122 122),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u118 Z2870 118),(R (R Z7730 u89 89) u122 122),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z4930⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5063,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1121 u54 54),Z6442,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z2134 u97 97),(R Z7198 u77 77),(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3319⟩,⟨⟨Z310,Z5269,Z310,Z310⟩,⟨(R (R Z1358 u89 89) u122 122),Z6775,(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨(R u37 Z2315 37),(R Z7364 u116 116),(R u37 Z2315 37),(R u37 Z2315 37)⟩,Z3589⟩,⟨⟨Z529,Z5588,Z529,Z529⟩,⟨(R u96 Z1557 96),(R Z6921 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2487 112),Z7538,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3880⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6102,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1845 98),Z7067,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z3006,(R Z7830 u122 122),Z3006,Z3006⟩,Z4946⟩⟩,⟨⟨⟨Z157,Z5120,Z157,Z157⟩,⟨Z1167,(R (R Z6662 u116 116) u122 122),Z1167,Z1167⟩,⟨Z2202,(R Z7224 u122 122),Z2202,Z2202⟩,Z3352⟩,⟨⟨Z354,Z5327,Z354,Z354⟩,⟨Z1404,Z6811,Z1404,Z1404⟩,⟨(R u48 Z2364 48),(R Z7402 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3668⟩,⟨⟨Z567,Z5711,Z567,Z567⟩,⟨(R u96 Z1602 96),Z6950,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u50 Z2644 50),(R Z7579 u89 89),(R u50 Z2644 50),(R u50 Z2644 50)⟩,Z4779⟩,⟨⟨Z941,Z6178,Z941,Z941⟩,⟨(R u118 (R u98 Z1967 98) 118),Z7091,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,Z3068,Z4973⟩⟩,⟨⟨⟨Z194,Z5195,Z194,Z194⟩,⟨Z1199,Z6724,Z1199,Z1199⟩,⟨Z2231,(R Z7279 u116 116),Z2231,Z2231⟩,Z3443⟩,⟨⟨Z459,Z5358,Z459,Z459⟩,⟨(R u96 Z1445 96),Z6855,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2407 48),(R (R Z7443 u77 77) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3758⟩,⟨⟨Z634,Z5966,Z634,Z634⟩,⟨(R u96 Z1649 96),(R Z6988 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7631 u122 122),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z4907⟩,⟨⟨(R Z986 u81 81),(R Z6269 u116 116),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z2025 u101 101),Z7138,(R Z2025 u101 101),(R Z2025 u101 101)⟩,Z3138,Z4998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5033,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1040 u116 116),Z6373,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2083,Z7175,Z2083,Z2083⟩,Z3261⟩,⟨⟨Z283,Z5241,Z283,Z283⟩,⟨Z1315,Z6751,Z1315,Z1315⟩,⟨(R u112 Z2279 112),Z7325,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3530⟩,⟨⟨Z501,Z5459,Z501,Z501⟩,⟨(R u32 Z1522 32),Z6903,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2474 112),(R Z7513 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3860⟩,⟨⟨Z742,Z6048,Z742,Z742⟩,⟨Z1797,Z7037,Z1797,Z1797⟩,⟨(R u113 Z2936 113),(R (R Z7784 u116 116) u122 122),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4934⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5068,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1126 85),(R Z6518 u89 89),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z2158 u34 34),Z7202,(R Z2158 u34 34),(R Z2158 u34 34)⟩,Z3323⟩,⟨⟨Z326,Z5275,Z326,Z326⟩,⟨Z1363,(R Z6779 u77 77),Z1363,Z1363⟩,⟨(R Z2344 u77 77),(R Z7380 u122 122),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3615⟩,⟨⟨(R Z536 u9 9),Z5611,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1561 96),Z6928,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u50 (R u49 Z2526 49) 50),Z7550,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z4739⟩,⟨⟨Z883,Z6118,Z883,Z883⟩,⟨(R u98 Z1859 98),(R Z7073 u77 77),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7839 u116 116),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4950⟩⟩,⟨⟨⟨Z162,Z5132,Z162,Z162⟩,⟨(R u85 Z1178 85),(R Z6667 u116 116),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2208,(R Z7244 u89 89),Z2208,Z2208⟩,Z3385⟩,⟨⟨Z380,Z5334,Z380,Z380⟩,⟨(R Z1409 u89 89),Z6816,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2378 112),(R (R Z7408 u77 77) u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3677⟩,⟨⟨Z612,Z5743,Z612,Z612⟩,⟨(R u96 Z1606 96),(R Z6956 u122 122),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u118 Z2774 118),Z7601,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z4814⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z6190 u89 89),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u37 Z1980 37),Z7098,(R u37 Z1980 37),(R u37 Z1980 37)⟩,(R Z3101 u122 122),Z4978⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5199,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1232 96),Z6729,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2236,(R Z7287 u122 122),Z2236,Z2236⟩,Z3449⟩,⟨⟨Z474,Z5366,Z474,Z474⟩,⟨(R u96 Z1452 96),(R Z6870 u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2429 112),(R Z7459 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3762⟩,⟨⟨(R Z643 u9 9),(R Z5986 u89 89),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1654 96),(R Z7003 u116 116),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2820,(R (R Z7702 u89 89) u122 122),Z2820,Z2820⟩,Z4913⟩,⟨⟨Z993,(R Z6294 u77 77),Z993,Z993⟩,⟨(R Z2029 u101 101),(R Z7152 u116 116),(R Z2029 u101 101),(R Z2029 u101 101)⟩,(R Z3156 u117 117),Z5002⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27266 ok27266)
