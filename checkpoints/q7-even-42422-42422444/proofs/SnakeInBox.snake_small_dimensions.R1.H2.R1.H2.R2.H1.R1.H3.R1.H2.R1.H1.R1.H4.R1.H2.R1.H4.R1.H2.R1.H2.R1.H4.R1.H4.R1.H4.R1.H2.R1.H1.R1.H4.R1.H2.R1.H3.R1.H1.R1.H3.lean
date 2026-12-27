import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s18339 : Store4 := (node (node (node (node (node (lf 1106053) (lf 12550750362) (lf 138555109966004) (lf 765690009897746446)) (node (lf 1171471) (lf 121509793849541) (lf 3244363) (lf 82471560331286)) (node (lf 2080612379) (lf 972895731106496662) (lf 738665113598590984) (lf 8781559996377811468324)) (node (lf 102816082665643) (lf 128658297356482) (lf 8781388846397831544844) (lf 1071950177722286122))) (node (node (lf 10134560903) (lf 8412634141899923931268) (lf 69827243729007) (lf 1044913187063660558)) (node (lf 927837191354318991) (lf 131406606491851) (lf 3285391) (lf 765696606967513114)) (node (lf 87421577519247) (lf 16711884953) (lf 7453367386077380771848) (lf 7305676356389798494246)) (node (lf 130303739125901) (lf 1071984270166769830) (lf 765688910654554124) (lf 909835984299442246))) (node (node (lf 92918464454789) (lf 8486466157489704943750) (lf 3162391) (lf 882786898744475668)) (node (lf 810733705035423876) (lf 120410953392339) (lf 8855211866882985787432) (lf 84670583586842)) (node (lf 1026915284316102788) (lf 14832853205) (lf 74774978936840) (lf 909818392113397798)) (node (lf 131403384938639) (lf 16040943787) (lf 76974002192396) (lf 1062960570922008650))) (node (node (lf 614415) (lf 1044953874296258696) (lf 3326247) (lf 693636814174634006)) (node (lf 118209782210711) (lf 14832804037) (lf 639585921796259848) (lf 7305793448880598712356)) (node (lf 22542605918217) (lf 17114587351) (lf 6051225687487578062860) (lf 7453376411968333201450)) (node (lf 1523894) (lf 9372026984762366017742) (lf 7453223274187839537166) (lf 1523894)))) (node (node (node (lf 9463472261) (lf 1630403) (lf 8121147479) (lf 882783600209592334)) (node (lf 43433863553039) (lf 121509793849485) (lf 3424599) (lf 8560027925209495666714)) (node (lf 120409073901723) (lf 5973401625) (lf 7453232278088559411208) (lf 8707809048879858073636)) (node (lf 128654538801323) (lf 15638241445) (lf 7231871351402665394188) (lf 891820486546735172))) (node (node (lf 11208351879) (lf 179225630408775) (lf 1056889) (lf 1071934784827932686)) (node (lf 79724190736521) (lf 122609439662223) (lf 3187075) (lf 891797396534116378)) (node (lf 122056462254222) (lf 121510733439131) (lf 882780301943144456) (lf 8781415882289246978086)) (node (lf 1062944631225090188) (lf 1621361843598065704) (lf 891789700221157388) (lf 1044943973120802886))) (node (node (lf 6198790635083801870468) (lf 57729259986953) (lf 3326231) (lf 891794098267668500)) (node (lf 954862087519248516) (lf 1744981) (lf 9298086850338686091310) (lf 7748380198661611896868)) (node (lf 161631296618535) (lf 14832804045) (lf 6272532573176966791180) (lf 1044926380934758438)) (node (lf 1433745) (lf 62129722466349) (lf 666610818095415310) (lf 1044950570190569554))) (node (node (lf 1155085) (lf 1486237360290627659) (lf 3522871) (lf 7748398205363540017174)) (node (lf 963870386419851398) (lf 47834326425623) (lf 6051207670890045292552) (lf 8707745998485074772004)) (node (lf 11342766245) (lf 17114587295) (lf 7305604284502109274124) (lf 8560199070791429079082)) (node (lf 1482917) (lf 9372026984762097385646) (lf 8781388847497343172622) (lf 1482917)))) (node (node (node (lf 10000375941) (lf 178125984563269) (lf 7986667575) (lf 891790799732785166)) (node (lf 43433863667727) (lf 1062970472097464460) (lf 3440993) (lf 738675009471676442)) (node (lf 119859250970779) (lf 14564384969) (lf 747672313121783816) (lf 1044925281423130660)) (node (lf 24741897609229) (lf 1876165) (lf 747674511876603916) (lf 945863682075279428))) (node (node (lf 13356032135) (lf 127007486189767) (lf 3547567) (lf 693635714394570772)) (node (lf 1220629) (lf 1071970524325265550) (lf 7379409281792660979736) (lf 945840592062660634)) (node (lf 1351717) (lf 122610245001371) (lf 909801899707416584) (lf 8707745999584586399782)) (node (lf 11745452199) (lf 8855486620552901755048) (lf 8707809035685718540300) (lf 1071965570885075014))) (node (node (lf 7379454317793767399558) (lf 110514274869385) (lf 3227941) (lf 8781596016378737475604)) (node (lf 47832447049751) (lf 14564368595) (lf 5682227753418909384712) (lf 7305676355290286866468)) (node (lf 127005875314855) (lf 14832738461) (lf 639588121087950860) (lf 1071947978699030566)) (node (lf 1974445) (lf 139104396091597) (lf 675618017350172686) (lf 1071972167954841682))) (node (node (lf 112710479126669) (lf 981897982156300482) (lf 3227973) (lf 7748542320551616135190)) (node (lf 84122774184073) (lf 119311441748119) (lf 693629117593239560) (lf 7453376408669798318116)) (node (lf 15637749927) (lf 1810649) (lf 693631316348059660) (lf 945849388155682858)) (node (lf 65424633159703) (lf 16175194345) (lf 7453232281387094294542) (lf 65424633159703)))) (node (node (node (lf 13221666949) (lf 112713432342661) (lf 16712007896) (lf 909805198242299918)) (node (lf 113811198713999) (lf 61028197523471) (lf 3309929) (lf 747682208726433818)) (node (lf 120956816408716) (lf 16711885013) (lf 8560054936911655288840) (lf 1071946879187402788)) (node (lf 11611234469) (lf 15638257831) (lf 7453250294686092181516) (lf 1062957272387125316))) (node (node (lf 1188989886728896521) (lf 8486466157489772093634) (lf 3326217) (lf 747678910191550484)) (node (lf 117108257235077) (lf 5436465169) (lf 9371720692151699734552) (lf 1062934182374506522)) (node (lf 160532187676709) (lf 999920078253801626) (lf 1044909888260341768) (lf 891803993872318502)) (node (lf 16040452263) (lf 16040960235) (lf 1044912087283597324) (lf 945866980610162762))) (node (node (lf 352269) (lf 128107668906181) (lf 3211559) (lf 1062930884108058644)) (node (lf 100615582834823) (lf 14295916741) (lf 630578722809937928) (lf 8707628904894762926116)) (node (lf 1035923583082487942) (lf 14967070927) (lf 666609718852222988) (lf 8707746001783609655338)) (node (lf 1080959579624636560) (lf 69826572574767) (lf 693632415859687438) (lf 1062977063596425320))) (node (node (lf 918820095555379332) (lf 1679437) (lf 3211591) (lf 8707809041183276679190)) (node (lf 118757524684948) (lf 118211661586583) (lf 7748371176069194350600) (lf 891802894360690724)) (node (lf 1044928033423917192) (lf 1876163) (lf 7231862344203410636812) (lf 1044928580226449450)) (node (lf 3825655833) (lf 974931) (lf 7453250295785603809294) (lf 3825655833))))) (node (node (node (node (lf 1597573) (lf 4094074925) (lf 138555109834932) (lf 765690010166181902)) (node (lf 5301739535) (lf 130305886871749) (lf 3293515) (lf 6272631660065350516762)) (node (lf 102815008792731) (lf 999917878962077846) (lf 738665113867026440) (lf 909817292601770020)) (node (lf 129205167038635) (lf 15906709733) (lf 738667312621846540) (lf 1071950177990721578))) (node (node (lf 11208302727) (lf 8412670170696942895236) (lf 2089182) (lf 1062927585304739854)) (node (lf 927837191354310790) (lf 122609439694991) (lf 3252619) (lf 765696607235948570)) (node (lf 122606218076303) (lf 9150562459341049888920) (lf 7748515291257270468616) (lf 7453250308979743342630)) (node (lf 11611185293) (lf 1908841) (lf 882782500697964556) (lf 909835984567877702))) (node (node (lf 110510650499205) (lf 1646665) (lf 3211543) (lf 882786899012911124)) (node (lf 954848893111279748) (lf 117661972979906) (lf 7379481348182792060968) (lf 6272640672762163413028)) (node (lf 1026919682362613892) (lf 14832853197) (lf 5682236762817187397644) (lf 909818392381833254)) (node (lf 1071952929991475342) (lf 15772246187) (lf 6272559595874242691086) (lf 1071967769908330570))) (node (node (lf 352283) (lf 1044953874296242312) (lf 3309867) (lf 8781388851895389683734)) (node (lf 819742003801809030) (lf 14295802005) (lf 639585922064695304) (lf 7453367401470543560740)) (node (lf 57727112241189) (lf 14967038111) (lf 6125012663782550487052) (lf 7748524317148222898218)) (node (lf 1482805) (lf 9372026984762366017710) (lf 7748371179367729233934) (lf 1482805)))) (node (node (node (lf 10000343173) (lf 1663171) (lf 8121147447) (lf 882783600478027790)) (node (lf 3154370575) (lf 130305886871693) (lf 3490135) (lf 8707601877799440515098)) (node (lf 102265185861787) (lf 5973385241) (lf 7748380183268449107976) (lf 8781596025174830497828)) (node (lf 128655344107691) (lf 1941733) (lf 7453232280287582666764) (lf 909834884787814468))) (node (node (lf 13355835527) (lf 179226167279687) (lf 3350935) (lf 78073513820174)) (node (lf 9731956877) (lf 131405532684431) (lf 3219847) (lf 891797396802551834)) (node (lf 122056462221454) (lf 121510733373595) (lf 891787500929466376) (lf 765703204037279782)) (node (lf 1433647) (lf 136904835915977) (lf 7748542315054057996300) (lf 1044943973389238342))) (node (node (lf 7379382255801213173892) (lf 57729259970569) (lf 3490073) (lf 909808496508747796)) (node (lf 1237015) (lf 46734814781461) (lf 9371873826633658515502) (lf 747687706016137252)) (node (lf 161631833489447) (lf 16980353237) (lf 7453124193896525578252) (lf 1044926381203193894)) (node (lf 1974447) (lf 1639371844329504812) (lf 666610818363850766) (lf 1044950570459005010))) (node (node (lf 3020038157) (lf 120410416455883) (lf 3350935) (lf 765694407944257558)) (node (lf 1253401) (lf 65426780905495) (lf 7231799291609604079624) (lf 8781532974780047196196)) (node (lf 92919941079177) (lf 106390194915959185433296928) (lf 7748326142271943819276) (lf 8707773023381373927466)) (node (lf 1482901) (lf 9372022478413690945710) (lf 738668412133474318) (lf 1482901)))) (node (node (node (lf 11074117765) (lf 178126521434181) (lf 2039929) (lf 7748542316153569624078)) (node (lf 87420906365063) (lf 1062970472097415308) (lf 3514795) (lf 6272640667264605274138)) (node (lf 86322065875085) (lf 16711885015) (lf 7231889363602151653384) (lf 1044925281691566116)) (node (lf 59926403964965) (lf 1876133) (lf 747674512145039372) (lf 1044942873609175108))) (node (node (lf 7305658333200028598407) (lf 113812943986823) (lf 3178761) (lf 693635714663006228)) (node (lf 46732801155093) (lf 1071978770998050958) (lf 7379454317788934766616) (lf 945840592331096090)) (node (lf 1315079681447624741) (lf 120410684874907) (lf 945830696458010632) (lf 882796794349125670)) (node (lf 11745452175) (lf 9150634525732254580904) (lf 945832895481266188) (lf 1071965571153510470))) (node (node (lf 7379454317793767399556) (lf 128107668906183) (lf 3309861) (lf 945837293527777300)) (node (lf 1252030385236410391) (lf 119311307530389) (lf 6051162634893771505672) (lf 7453250307880231714852)) (node (lf 127005875364007) (lf 16980353181) (lf 6051198665889813790732) (lf 1071947978967466022)) (node (lf 1384593) (lf 8855504637150434525356) (lf 675618017618608142) (lf 1071972168223277138))) (node (node (lf 112710479093893) (lf 1053955576194228418) (lf 3293509) (lf 909809596020375574)) (node (lf 119307280507017) (lf 119311441649815) (lf 7231862342004387381256) (lf 7748524313849688014884)) (node (lf 128104447402121) (lf 14899970264) (lf 693631316616495116) (lf 945849388424118314)) (node (lf 11437512784544570728470) (lf 16175177961) (lf 747675611388231694) (lf 11437512784544570728470)))) (node (node (node (lf 13221798021) (lf 117111747289221) (lf 8523849851) (lf 945833994992893966)) (node (lf 783713206245908614) (lf 122609439695047) (lf 3342697) (lf 7231889373497756303386)) (node (lf 120956816359564) (lf 14564368537) (lf 8781415865796572561416) (lf 1071946879455838244)) (node (lf 11611234445) (lf 16040911047) (lf 7748398199865981878284) (lf 1071964471373447236))) (node (node (lf 1188989886728962057) (lf 7896134315035445444742) (lf 3457297) (lf 765693308432629780)) (node (lf 99516339626117) (lf 5436448785) (lf 7379454321087469649950) (lf 1062934182642941978)) (node (lf 99517145063557) (lf 990912328639266970) (lf 1044909888528777224) (lf 7748542329347709157414)) (node (lf 96218744414351) (lf 15906726091) (lf 1044912087552032780) (lf 1044946172144058442))) (node (node (lf 614413) (lf 128106595131529) (lf 3227943) (lf 1071938083362816020)) (node (lf 118209782161559) (lf 117112149942421) (lf 6051171642093026263048) (lf 8781415881189735350308)) (node (lf 1035927981128999046) (lf 17114587355) (lf 6051207673089068548108) (lf 8781532978078582079530)) (node (lf 12550856885) (lf 69826438094895) (lf 693632416128122894) (lf 127551537070184))) (node (node (lf 918828891648401540) (lf 59928551710789) (lf 3227975) (lf 945838393039405078)) (node (lf 118757524684936) (lf 122609976533143) (lf 8560027915313891016712) (lf 7748542328248197529636)) (node (lf 1400875) (lf 1925351) (lf 7453223273088327909388) (lf 8781713122063677227050)) (node (lf 8120639513) (lf 1007699) (lf 8560054940210190172174) (lf 8120639513))))) (node (node (node (node (lf 1597575) (lf 4228309039) (lf 136354744402100) (lf 8707745986390446866446)) (node (lf 25840603766799) (lf 112713566560397) (lf 3490133) (lf 7231862351899992031258)) (node (lf 120407194837147) (lf 999917328870719638) (lf 6272640657369000624136) (lf 909817292870205476)) (node (lf 129205167055019) (lf 1908965) (lf 738667312890281996) (lf 93466676609066))) (node (node (lf 13355786375) (lf 8412670172895966150788) (lf 17114710238) (lf 1062927585573175310)) (node (lf 1187857) (lf 131405532717199) (lf 3449251) (lf 882790197279359002)) (node (lf 87421510402190) (lf 1794139) (lf 8560172030501967134728) (lf 7748398214159633039398)) (node (lf 15906218149) (lf 1621361844068098088) (lf 882782500966400012) (lf 945864781318471750))) (node (node (lf 110511187370117) (lf 57729259987013) (lf 3277079) (lf 8781541973183208931348)) (node (lf 954862087519273109) (lf 119860996235458) (lf 8855337967672552390696) (lf 7231871364596804927524)) (node (lf 1026919682631049348) (lf 16980353243) (lf 6051171644292049518604) (lf 945847189132427302)) (node (lf 1433773) (lf 1071986469458493610) (lf 7231790287708884205582) (lf 1071967770176766026))) (node (node (lf 614427) (lf 1663051) (lf 3506485) (lf 738672810448420886)) (node (lf 963857191877664902) (lf 1761367) (lf 666607519560531976) (lf 7748515306650433257508)) (node (lf 57727112241161) (lf 17114587343) (lf 6272586616372495335436) (lf 891806192627138602)) (node (lf 1387141674337476628) (lf 8855513644349823500462) (lf 8560027918612425900046) (lf 1387141674337476628)))) (node (node (node (lf 11074084997) (lf 1728707) (lf 8523800663) (lf 7748524301755060109326)) (node (lf 5301854223) (lf 1062970472097464516) (lf 3539287) (lf 8781388854094412939290)) (node (lf 119857371906203) (lf 8120901657) (lf 8560036922513145774088) (lf 945846089620799524)) (node (lf 128655344124075) (lf 15906676933) (lf 7748380185467472363532) (lf 909834885056249924))) (node (node (lf 11208417415) (lf 179226167328839) (lf 3482023) (lf 675621315885056020)) (node (lf 9731956873) (lf 1071978770998051014) (lf 7379454313390888255504) (lf 909811795043631130)) (node (lf 270361) (lf 122610245066955) (lf 891787501197901832) (lf 765703204305715238)) (node (lf 61026049810471) (lf 9150666052579048063176) (lf 909804098462236684) (lf 1062958371630317638))) (node (node (lf 7379454313395251101828) (lf 119310502125765) (lf 3178789) (lf 909808496777183252)) (node (lf 30238650343447) (lf 12544200349672429731860) (lf 945833995731091470) (lf 747687706284572708)) (node (lf 161631833538599) (lf 14832803997) (lf 8707502790911056789516) (lf 1062940779444273190)) (node (lf 1417385) (lf 139104127639757) (lf 6124994650483552600078) (lf 1062964968700084306))) (node (node (lf 5167521805) (lf 129206509478091) (lf 3178821) (lf 765694408212693014)) (node (lf 13745439023113) (lf 103367511432038939215151126) (lf 7748308125674411048968) (lf 882795694837497892)) (node (lf 128104447402149) (lf 1827037) (lf 8707556834106585333772) (lf 909820591136653354)) (node (lf 12148056213) (lf 62129856946281) (lf 738668412401909774) (lf 12148056213)))) (node (node (node (lf 13221601413) (lf 178126521466949) (lf 13872528070710259286072) (lf 8781559984283183562766)) (node (lf 113809185431687) (lf 1695823) (lf 3178857) (lf 8560036932408750424090)) (node (lf 121506572230797) (lf 14564384921) (lf 7453250292487068925960) (lf 1062939679932645412)) (node (lf 59926403964941) (lf 16040927463) (lf 7231889365801174908940) (lf 1044942873877610564))) (node (node (lf 1122313) (lf 127008023060679) (lf 3211529) (lf 8781388850795878055956)) (node (lf 1243039680132481045) (lf 1071978770998018190) (lf 9371702677753190219800) (lf 1044919783864991770)) (node (lf 160531650773029) (lf 999920078253867210) (lf 945830696726446088) (lf 882796794617561126)) (node (lf 16040452267) (lf 9150666052579047833768) (lf 945832895749701644) (lf 108859839397958))) (node (node (lf 122893) (lf 119310502125705) (lf 3326245) (lf 945837293796212756)) (node (lf 1252047979033067543) (lf 121510330785989) (lf 8707493781512778776584) (lf 7748398213060121411620)) (node (lf 819750800968704134) (lf 6376054863) (lf 8707529812508821061644) (lf 91267653353510)) (node (lf 1974441) (lf 9298226494919463764140) (lf 6051225688587089690638) (lf 115456909164626))) (node (node (lf 112711552966797) (lf 1053962173263995074) (lf 3342661) (lf 909809596288811030)) (node (lf 84122707067016) (lf 122609976631495) (lf 7305649318299359805448) (lf 8781541981979301953572)) (node (lf 11342749833) (lf 1892581) (lf 6125057699778824273932) (lf 8707908131370195288106)) (node (lf 12282290327) (lf 132507124990184) (lf 747675611656667150) (lf 12282290327)))) (node (node (node (lf 7231862348606289805445) (lf 8412670172896167502018) (lf 16980484317) (lf 945833995261329422)) (node (lf 927828394321764486) (lf 131405532717255) (lf 3244397) (lf 7305676349792728727578)) (node (lf 1302559) (lf 16711885001) (lf 765686711362863112) (lf 90168141725732)) (node (lf 15906218155) (lf 16040911015) (lf 8707628891700623392780) (lf 1071964471641882692))) (node (node (lf 84122371432583) (lf 8486430125394151096454) (lf 3522833) (lf 765693308701065236)) (node (lf 117108525670533) (lf 1728595) (lf 9371873817837565493278) (lf 1071941381629263898)) (node (lf 810742502202318980) (lf 999919527894007962) (lf 1062924286769856520) (lf 8560199068592405823526)) (node (lf 131403384971431) (lf 15906726059) (lf 1062926485793112076) (lf 1044946172412493898))) (node (node (lf 221199) (lf 972888033719779464) (lf 3260711) (lf 81372048703508)) (node (lf 100615985488007) (lf 14295916693) (lf 6272532570977943535624) (lf 765702104525652004)) (node (lf 1035927981531652230) (lf 14967070879) (lf 8707538819708075819020) (lf 882798993372381226)) (node (lf 1491124) (lf 1648379043718479918) (lf 6272631653468280750094) (lf 129750560325740))) (node (node (lf 918828892453732493) (lf 42336231399437) (lf 3293511) (lf 945838393307840534)) (node (lf 118757524668552) (lf 999917878962176198) (lf 8707601867903835865096) (lf 8560199067492894195748)) (node (lf 3154485291) (lf 1892547) (lf 7748371178268217606156) (lf 1062942978467528746)) (node (lf 1531963) (lf 16711852213) (lf 8707628892800135020558) (lf 1531963))))) (node (node (node (node (lf 13020217476) (lf 1614019) (lf 138553767657652) (lf 8781532962685419290638)) (node (lf 43432789811215) (lf 130306960629963) (lf 3539285) (lf 7748371185964799000602)) (node (lf 120409073885339) (lf 5973401685) (lf 7231871349203642138632) (lf 8560235096289913225252)) (node (lf 102266259734699) (lf 15638241477) (lf 6272640659568023879692) (lf 891820486278299716))) (node (node (lf 10134610055) (lf 1630279) (lf 17114710238) (lf 1071934784559497230)) (node (lf 10035389081661512728588) (lf 131406606491847) (lf 3506553) (lf 882790197547794458)) (node (lf 122056462254230) (lf 121510733439179) (lf 882780301674709000) (lf 8707628905994274553894)) (node (lf 15906218125) (lf 1621357445551554600) (lf 891789699952721932) (lf 945864781586907206))) (node (node (lf 110512261177481) (lf 40136939708425) (lf 3293463) (lf 891794097999233044)) (node (lf 954862087250813060) (lf 119861130453186) (lf 9371846801737359360040) (lf 7305658340891777351716)) (node (lf 1368103) (lf 14832853149) (lf 6124958620587021942796) (lf 945847189400862758)) (node (lf 1433769) (lf 1941613) (lf 7748299121773691174926) (lf 111058862653514))) (node (node (lf 614443) (lf 5302231115) (lf 3473719) (lf 747680009703178262)) (node (lf 963870386017198214) (lf 65426781003847) (lf 666607519828967432) (lf 8560172045895129923620)) (node (lf 57727112224777) (lf 14966972575) (lf 7231817308207136849932) (lf 891806192895574058)) (node (lf 12148056213) (lf 9372026984762365821102) (lf 8707601871202370748430) (lf 12148056213)))) (node (node (node (lf 13221568645) (lf 1613893) (lf 8523800631) (lf 891790799464349710)) (node (lf 5301985295) (lf 990904631520952460) (lf 3318163) (lf 738675009203240986)) (node (lf 119859250954395) (lf 14564384981) (lf 747672312853348360) (lf 945846089889234980)) (node (lf 1417261) (lf 15906676901) (lf 8707610877302113878028) (lf 945863681806843972))) (node (node (lf 13355901063) (lf 118211393167559) (lf 3514795) (lf 675621316153491476)) (node (lf 9731940489) (lf 999912930287337614) (lf 7379400274593406222360) (lf 909811795312066586)) (node (lf 270353) (lf 122610245066907) (lf 909801899438981128) (lf 8560172046994641551398)) (node (lf 61026049777679) (lf 9150666052579048063144) (lf 909804098730672140) (lf 1062958371898753094))) (node (node (lf 7379454317793297612932) (lf 128106595147973) (lf 3195173) (lf 8707809040083765051412)) (node (lf 47832447000599) (lf 119311307530437) (lf 945838393777602582) (lf 7231889378995314442276)) (node (lf 100617059377319) (lf 16980353229) (lf 639588120819515404) (lf 1062940779712708646)) (node (lf 1417361) (lf 139104127639725) (lf 7231799294908138962958) (lf 1062964968968519762))) (node (node (lf 86321394720901) (lf 129207314784459) (lf 3195205) (lf 7453367393773962166294)) (node (lf 84628054252200188107210772) (lf 119311441748167) (lf 693629117324804104) (lf 882795695105933348)) (node (lf 11342766217) (lf 1827033) (lf 8781343810401557757964) (lf 909820591405088810)) (node (lf 1499191) (lf 16175194349) (lf 6272640660667535507470) (lf 1499191)))) (node (node (node (lf 11074183301) (lf 117111747322053) (lf 16712016089) (lf 909805197973864462)) (node (lf 113810124972175) (lf 61028197556295) (lf 3211625) (lf 747682208457998362)) (node (lf 120956816408724) (lf 14564368585) (lf 7748398197666958622728) (lf 1062939680201080868)) (node (lf 59926403915789) (lf 15638257863) (lf 7305676342096147333132) (lf 1062957272118689860))) (node (node (lf 1188972293469110281) (lf 118211393151111) (lf 3293449) (lf 738671710936793108)) (node (lf 99516339658901) (lf 5436465229) (lf 7895981166252251250712) (lf 1044919784133427226)) (node (lf 160532187643941) (lf 999920078253867162) (lf 8707908112678497615880) (lf 891803993603883046)) (node (lf 11745419407) (lf 9150666052578913616040) (lf 8707908114877520871436) (lf 945866980341727306))) (node (node (lf 221197) (lf 128106595147913) (lf 3162407) (lf 1044916485598543892)) (node (lf 1252047979033116695) (lf 14832804051) (lf 630578722541502472) (lf 8560054952304818077732)) (node (lf 1035927981531660455) (lf 14967070935) (lf 666609718583787532) (lf 7453367404769078444074)) (node (lf 1974417) (lf 1957999) (lf 6125012664882062114830) (lf 1062977063327989864))) (node (node (lf 774704907479523460) (lf 1053962173398212802) (lf 3162439) (lf 8560235088593331830806)) (node (lf 972861642219094152) (lf 122609976631447) (lf 7453223270889304653832) (lf 891802894092255268)) (node (lf 15637749925) (lf 1925349) (lf 6272631652368769122316) (lf 1044928579958013994)) (node (lf 12282282134) (lf 1007735) (lf 7231889366900686536718) (lf 12282282134)))) (node (node (node (lf 9597689991) (lf 7822338331541218279556) (lf 16980476124) (lf 1044913186795225102)) (node (lf 927837190414786694) (lf 113813078204559) (lf 3244399) (lf 8707628899397204787226)) (node (lf 17044242358287) (lf 14564270233) (lf 765686711631298568) (lf 7231889380094826070054)) (node (lf 130303739125925) (lf 15503777959) (lf 765688910386118668) (lf 107760327770180))) (node (node (lf 110511187370119) (lf 8486466154191170060422) (lf 3195157) (lf 8781532965983954173972)) (node (lf 117110136348821) (lf 5839167571) (lf 7379472340983537303592) (lf 1071941381897699354)) (node (lf 1026919682631073957) (lf 6241820749) (lf 1062924287038291976) (lf 8781559997477323096102)) (node (lf 131403384971407) (lf 16040943819) (lf 1062926486061547532) (lf 1062960570653573194))) (node (node (lf 352271) (lf 1044945627757707400) (lf 3309863) (lf 693636813906198550)) (node (lf 118208171532423) (lf 14564368581) (lf 7231763262812585050120) (lf 765702104794087460)) (node (lf 1384489) (lf 14967038159) (lf 675616918106980364) (lf 882798993640816682)) (node (lf 1523892) (lf 1648386740299874350) (lf 7231862345302922264590) (lf 130850071953518))) (node (node (lf 918828892453707908) (lf 59928551661581) (lf 3342663) (lf 1044917585110171670)) (node (lf 1269787) (lf 999917878962176150) (lf 8781388844198808289288) (lf 8707773020082839044132)) (node (lf 1342104577880981547) (lf 1925315) (lf 8560027917512914272268) (lf 1062942978735964202)) (node (lf 12550758555) (lf 138555109966036) (lf 8781415869095107444750) (lf 12550758555))))))
set_option maxRecDepth 524288 in
private def p18339 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46a4b1c30f060524e6018893892c30d241b9495f82da0e640a0800102b52576018824092b7091c108495981da00ea49dc93b0751255e1ac895586be0b1a4a3c1bb00520f041ce894692a706c40e8818892a305cc46c494f87820e741f5494d862221824a5c1a1110601f403d81070022045a4a4c3c3073e00c44a3c159128b07340c4494381c20d8c09549418786062a49fc0290376026a457c161029222bc22b493d848a0e9c114893b88fa126249cc39f047924de06b822d0893112423f4935861e2162499c35d0212049a498c1c9031124be1898418890b0c3c242492d872a21ea495c361084524a61e181cf0311234614188d0924f0c8407e492580220302491c1bd11cd24861a18349058901fe03f81cf00f1247e1fa81cb123b06740c4491b84f20a541394919853e09da146c0150519118617581f108c1245e1f48212922b07dc0f04913822601fa488c01102260322487c497079524360b0846092170ccc13a4909850a09ca483c1ff11152416018823e80a70034029490382c60522480c42b093523fe0f788fd83c6077247dc3b9070123e6012884291ef0ef41c040438086027247ac29f11b523ce0b1814a91e306bc0a448ef804a08fa476c02511d7002c00348e9877a2392473c3bd03420622472c38b070101be085806f0135238e0ff818c91c308a446fc43908fd237601487f682d705ac46c48db87760a2c13948d98046056246bc2450422235641c822891a70ee41f148d1877609ca467c3410671233605188cb83920272464c2e5118f0b2416148c5872a0e02461c20d000d230609380a2917f0e6c11e48bd863603e245bc399116d0bf6071831505f922ee124822891730b9c11548b782da056245ac24b094922ce172823e904b0e5c11e425b84b62092458c24304551fbe1c887ee915f113444e48ad85b20b0a455c0ab00ed22a61f683a6914f0e640dc88a582e20562451c1f10299228600782510445227e1cb824f047922760b08134904b003c412489b840e0e1c1c04899849208aa44bc12110ad225619080c691270d4c08d44ab873a06e4254c16902b1129613d82108947064c249449d83c61012249c1670269123e0e08158891707d40f0442981e2030a20ac02f041211a2027c00f009d04be2148414814f04bc05340ef825a03ba235c493091511262358448887311ac21c4447891e111a21bc48f086d12262528488892f128c24e44958956125a21ac4ab08691246254849486d712441b547f7840e1fda42fc20710bd2176103885c905f00bc417482b840e20aa416c3171059209610388248443081c1104273841609ca10fc207043d0896103822485870834161421d840e087211fc209047d08ee104823a847b082411e42c5841a0b12163c20d058d09de105827684e3082c1384275841609d2448c1210139223e1cd82ab111b00ac120488b82420442444c479089d221e00c8006910b003c13040e9805a03a2441c3bd0342062a440c839045521fe0dd802902b920ee41d822890fb07bc0ee48518416214243dc385070121e600587fa90ef0bac116487582ca052a439c33304ed02e600380b901c9130e0b284c290e3127c23d486f90020532435c86b0459127e251849e90db11642374869804e21a2435c47b0842128c24f83de81d307d40744869824203a2433c0270242028a402c80502991ffe00f87fe90cb0df41ba80150441218e122821080a705ac0a0405180a60004028442786b6109a430c34306e5215606d885490bf0e34110485d871a089242dc31110b30d7c1b94857804e026a408c20d1021215618a80f888c311840a543b7876e084a1d7c395075d214e1cb8262809f0944027485187860e023f1c2090fc5129e0128006890b0b0417f44698026001a217c42f090910c621884688897129c249844a909f00a4003443b81b603ea216c42d08750ace1598240909b092c263484b87261002424c1f703b9211e1088473026d10f6218843c908b008c421c009000d050e1c98142876f11cc09a43b5876e0dd41da48418022001a41fc38507fd20f6115883b842620e62368476906f201c0a5447388a60fa6247847287cf0fa41bd83e6906b07fc0f0483382420432418c0391007115c219c4a908651186230880304551fbe10687ee905f0be4120c209048120b610b825c855f081c1ac882b055e0dcc1358317044920ae1a0834304490f761f683dc855f0abc1b94223840e088a157c24d055d08ce1048233000d20a61df8380888712ac2214827863a1062412c3870445208e1cf83809043083416c82c4903f07ac0ef481d863603ea40dc1e903b9206618f80fa902f0e6c1c0480d83de20340ee481587820e02409c20b078609da408c2dd0589203e106880e8473082411c480f85b60b12406c1e903d6154a250c393070111760fe81e0888b1174250844490032004114447d891e11f2405c149101304dc403c44d08ad10ae2158460900b11841168803885611fa400c47d091e117a3ffc00f000d1206251848088ab10ac22a47fd8416005414282248ff7008400347f9835e05323fbc015000d1136254844c8feb02a400f809e8fe711640a44483891e120a3f8c02b000d11b6254846c8fdf0b6411247ed83e2052a3f5c027000d1fa600f80068fcf09ec10a4479895611e23f2c37f0fc70be41634459895611623f0c2970459) (ReplayFast.packedGroup 6 0x202a545c1f5024d2a2601680e2950f0b1c17b81f694d70d245354a85868609ac19c4a838786062253ec343067104fe0f4813e867729f419d413f872604fa09dc1b102752a0614a88d094ff0c0417f8311047929f619b8343135d04ee0b4813a942b026c50a809e94f70d4c08c4a75869a045a09dc19914ea0dec1bb813a94f300b40fa815494ef07fc0c34a75833206c40c44a73800229c60f489c4931b10cc0b0898d007529be16180010722253205ac0ed016929b61bd8935926a09d2535c30f10b129a61a0830f14cf0d5c1b9494d929a088a44ac89508092536112894d058929961ac837294c7088c110830f12c12986142822094bf0e5c43d496f82c222744b7814894bb07ac4884a5b92e2101a486c2471219223e1cf888e932b0eec4ca42f3872e0bca4e5c39713951fc610587f094b3044c0854a578416001a52ac2090fe1011e018839f008d294e14982708283058c521413b827e04ec0a048ed841223b2447c031111d127614f802b0939223e12b81730016223a446c20b109d21c614f888c87bb0f7443882289417282c50346ff80ce1a8236cca530db20f0c37f4a53877a0eec36943b383aa0eca528c3990fb5245e1228917140d248e4918488949f01943b04a0788a6117c5034a4d8856281a525ca3f00ca1f1a0d0c3bd034125e62268a04911f05640e4804c808f0aac447804712f208f20d0c1a105160f4a524c0590aa1291e07680d48a9701642a54a45865609d2521c8370269290620c84049447288c1fd83f90f0928fe36083f914511a0633d83f90d010f2e1e58134940f058c503481d83e223ca24ec23d103a0902209c413093928f602e86208ac7016c2b14a3b80ce01842f74a3987f21c0a40ec29f103a25f251bc3fb07f21972235c46b08c928d61fd871a94671ee41fb87b6946301742f14a2f925e0ffa516c18f030d19ee33d83f70cf928ae03186868fa71f4c1fb87d094531ac4513c3f70d65289638683f70e1d288e3b883f70ee5288632a83f70ca505ae02981c502d5287e0ca8582943b092c4ac49a3934622a2501c2a906e525fe02b854a8d3b25fc50145978d3a015c2cb4a1b80b2169a023c2ab0382123c04f8047047928660b2814893e309144f84a0f823e283a50bc39307221b9250ac367024d284e02a85d4942309fc4314a0b88fa0fa45054a0f85d6035a46ac24711a9283602e8686941708a448d88629413058c1e48456940f04d44b78902940b078c09b4a0382c622a246ac8d512b5114612284fa879711441e54a01848e0b2c24849ff848e08a2470c24911c227d2487c36d05591e963d383f70f4911c6487847093fb06b4123886e93f71e441fb878e93f31f2c1fb87c8934b0fb40c989a493ef018c35249f58492059c4ac49f387f21bda248c213107227c21e4c245089a11b4248813510c60f241d349f185d208aa4f7c2cb05d20c7e122883c81eb03d407c831f009927b603b807b06a2045a4f5c359119d27a61bc88f893cf250c085427784ee09cc1ab8343066d248e49188da93cb0c5407d449784e60d6419b4451892e11424f1c107022d2786123822a93bf0dd417789810585216642c827693bb0a5c41d490585de094c482492386b2248c15a49db83ea0772179c02f04a60bcc11f434986820d2413a426984f609a24ecc32d0605275e122822a93ab004406349d388ee08aa4e8c2f1058525be0c7896e926b24d413b49cf842a20e411649cd86820dca4e5c02504ae08fa4e4c1ff03bd0a261448372903b253413b423981f6206418a82388183030440e80c8938f066c0da818880df0004037419f871e067a495c39b125527161c98142932b0a0c4ca47fb80121fea4d9c029136526ae1dd89aa93230e4c4c849c3872200641718222825f0c3409749138022244a242c3570909257e1c4895e929f06f44a749c183fe0442439c20d10e5013e012804e92bb0e7c4ae4983872e260a482c39f120906361e1818c92d30d4c20f419f877a067c4b4813e937f092c10948238696107a402c20910450cf614c81af10090cee19e836d067526f6175822a937706bc3fc83df093e116a472c3b911c926e61ca889a860b0ee418249b7854a2662244c3bb051609d21b5c36b09120bb24dac347022d26ce0dd815887cb0f041f249b181c20d8c09349af878609ca4d6c2df05c20dca4d5c28304e926a61e081bf03190a3603e807706860a324d3c10904012696125816709260e9c4d1c495089d23be12888ee934307fc4a0499f86d2108a4cec333058d266e142827090a70dbc12088530475050e0a281cd028524d649082c7126a0b124ccc3bf04ed265e00487e8932b23441ac82749327065c09a4481890209a24c8c1e9080d252e145894a931f09ac03e498d88da113410980b3026d262e1238460931304844458987821626161a3811a9307095c012823c860b0e0c4624301860a0dbc180412f83f604ba092c12502520bdc1ae82c690cb0a14432415d86f6056e0ae81c702b5260618b830f047d25fe1f4849892fb0a7c139492b848224ac1f3497b873e00c449c824112f30c44131448f80520e742474977877e0a94139497586b20ad24b9c023071222dc0e2805292e30d1420f413b800204ec0ac436586ca108a1f0c3e103960faa4a6c357129925be0d5818892db0f040c4496b878625a60e3818892cf0d4408d4965869a)) (q (ReplayFast.packedGroup 6 0x73c050408b8116035c04789368117022c23f808d0459022e215808b02992cce018815a96630a6443b4b2f84ea2cb6143837296570fe42f54b2987f21b2a593c0570b052c961a4831716470a8c1b94b2180ae15f258fc3f70e252c761fb86ec96370fec3894b1982ca2a322b4c06300b215a2586c28512ed2c2615083728be3074c50a45d78bae01942f84afb80ce1e2a526c3fb07f21e7a1d9c45514990eb61d983ac954b0c9c1b9498188020c6420348ef82c220da1d7c3f1075d214e0e281c913d9111606a84450299085e4b08217105a00ac429443f8682260421f485f91de094442f823c950b059c09b42e387822c2201fc2e3007d24ae1ce892a938b004457d485d8052217217dc02f05f507b60f689c48463009411844a9805212a2530c01514c10d661ac8a84917f0aac45f4961862e25824a8c39912a1271e1e089c691bf06c448e48878492059446f88988bfb081c443454d872e2a9229bc31306e514661fd85ca87d701c414943618a3213ea186cb0d0322064c2a641fb86be0d841f5412f8322065c2fe40ef861a07ec077812e8a3314dc0c98518962f0d74084812894cf019c2a445258686299a225caf30a4a058c28340ef889603ba58acad916270cbc1b94b1186ae0c0c1b88338961f07fc47181c5031527560fa802d024221740db811983a6026a083c00914a903160f581df155e0b7440880c513aa041c1a38118961b15140ca85e682eb0034538413d834605d409e4b0b83fe0632584c1bf160f06240e7809e917f00ac45f4af5877e2bd2582c47508aa11bc22c8b03829623fc09b4b01848a22a257fc031073e056257ec33113352bee089807685370ccc138829b058a0b1c562830f069a0dca57cc2eb03e20cf2552c24f15490276093809c957f0e4455f4af787f61bba57ac2a107c12bce27986e702ca1b12578c16102c61462577c34f079a107a576c02d03ea056a575c8631072275a574c163106d0c6618c841895cf00041ac835d01452b96196836d10e609c41dd829295c70cb41b68935058e0eec1af8a5295c326544d64aa388322a8a56fc387129924960898924820f0b0408380c495bb0be40178adb86360b0a56cc2c7058a2b5e17a82d506e5050e0f3814280f326d403c4ad58a3e0fdc28e4ad387ee147a463c245118e275a552c23f047a0e1c42f4223847e2a9411e421b87220b6410e821b04452b4618882c2959f1ff4142837704e52b3608d88329597009c3fb42a7854e0dca564c00d094f082425344418866110253dc1eb03b927964f28aae94c70d5c19c43d585160f521eec29907b905a60b481f693870b1c4b3c2c304820d641a0898106e525060838a7a923b0ef448e485f86be298a17dc2fb053608ea42ec1b702a9068647381cb03410b4e16989d0818f0ccc142828105b60b3c1b980c710570d8c4ce40c792ce043201fc2070032270c06381dd000e2a4401f44898912236c1ac828b002a217c1c6885d062e20ac1b9418d831a07144a040898112052246fc8df0075215e0e9885692b7278441c895a906f20dc09b4ac78022044c52a8ac582560432463c2e5118e084a423c24702c2211a561c24b02ce211a535c163026d246e23e83e90452246c10849d38666274c16349cd85f22732508c67305f21e824f2c9e50185274e1bb833314d52206122888114210f2612581670792274a044c08900712736163802f13992a3e161832710b529ae53582c481bb03740954a6f85aa0b12442c225110a0872532c31106e5214e12e82a910a515b62b685610d060654345481986ee0ffa190c32101f50da61b48126807f00fc40c4a13835e06b430149a3873200b40fa838502ba2a3c1c043cb87da0f2a4aec2cf06e523e61bf88f88947059c4d184a2855f0abc13a475985b229ba34fc057142513d618e837288a313d422884f28adb15b40cb81910d3d15b62b681930ac909f63b5827d0eb1253600c82db129920be1ac8852887f29944ae431b81ca0c6c07e40d3804e048407240b5816a03b4069843e85e70e5c41787e305f20bcc1ac89eb06520dca2c5c06700b2162a560c35d06c60b1a06bc14d088a035a0c3c19b0362061a1a9c353022d27ae16189eb058d2afe16c894c938b005c4e24a3f947e0fec5144abd8dba0fe436a4abb848e12424a6c94d0585000e0018380939b0dd412083590586277c4e64ab9853e2342466c123119924c60e789308463003c12882f9047608fc1ba823104461f8c49082cf14c908c61ba8231044123ee1c688fa956f003c5534ab585ba07ac20344a1841a12821eac3bb07a9205e10483c1102d0e0e1c188f69567082452f4ab185b60b0a418c83102952abe16e82c2955b0f044dc485f8506217a10dc21b0589226e1cc889a955705840a4415782da0e640ab4aa9853208b2553c20b0fd12a961af82fe954707a41c9840495430c5407c4a9f858e0b14187835f06052a7620c892f06320b0a46cc16f036e2362495c031037205640ea892a953725c4549841e884f0f8c1538422884b10942138361058d0c5618a831b05852a66187834b86960dca073c02701cd2a5e0e38048888709444e140d38886034a54ac1db058a02fc0874a9385ae0b12548c0d9000d2a3e1be800502b52a360d68148895306dc2544895870a0b7416282c306ae2254181480390ea05944018a1c88770c5421d480b82c2) (ReplayFast.packedGroup 6 0x227e00a8a54901f08345c5442980c2016c5c3422f848e263207cc429101e03e210fc22f043d203e51f86ad157e0054359c05b0ae110a61fc86b284c31aec47486a2843f006416d880f05862c4417882f7067224841a3821f08520982117c22f05b6203c49082c305ea0ce2359c6b301f1086e16c821b115a08741ab8a7c8d670fdc3594359849e0e1c3ac82d91166227c1ac821c8d671acc3568abf002a2e325b9c0610bb52db6103838d11ed23ee10388fa95870b6445688211196298a42fc00f004a217a0a0c1f1028128265b688ac81f303e44f4c6a513270fdc35340f981f223ce15e8a3e81f701842ec40f98d5a03e434786970d6203ec35488f316721ad2479c6b1041a019c35085430d7209ec43d83c10d7a0a5c46a884780c2016c5ba4543841a0e0a07dc6ad0d2e211c3508a090d6a2e1435c854303de23cc574845f03c60fa43f382c9153603ea2a1c27b12ce08340ee899303c60e0456184ef015a016c4f485429413211c3508697041a1ab4179865f1566264c0f7806100b617642b8802b11f22104277863102c203524c9c1e1024e0614030805b0bb215c401580ab0135211e03386ac81f32dfc5bd8847147e07bc35680f9171e2e144c983f70d6e1aec5c18a090d55264e4b383f70d6e1aec40e816308be115c1f4844d116a264c5b94b8f8d5a08341fb88e90d7621ec13d83c10d7e2e3c355829711aa2e2a5c7c2f303ed2e3602d857297030b1458882c296e713c42538572908f2dec4238a3f0d5a03e45c28b8107ee1aac35b8b730d752e1610688e8908f2dec51f80f90d5a2e1410683f70d5607741c281e311ee1aec13d88471717018402d8b8989e22e1e2ed89970ae52e161fb89670cc207741c28a7b03e2078c550883711de057c27882570762075c02844a78012129a5c1c8f30d6d2e061fb89670cc21adc0ee81e316812076330881d0d6d2dfe1fb869896fb063c09c4b7b8d5a0fdc03386a296f3078c5744b778dfe1ab25bac5710bb2265c2774b7384f62dc60b18b0510c52dbe0f188ee96c7069409f415d805a05724dec1b3123922de1c981e903be26044b8819f040105b60b68a73027e071445b4143802e050a224c2eb137a1124523493b848e084a209c93b08262d224afca2f16c60b120abc157038a257a41ec2c9107922560078abe887f10fc0f5800b11292db617a82ef05b2232c1b949bf937e21b450c4a03940608ea4b3c2f90d5f00bc4b387e28d5b1ab41fb86ae96d70e4416c8821115a101c1ab8b63868a0ce2558c81b03ea05a24cfc24b074d0f760d783dc93370fdc34749578d1e03e61fb869081ab052c22f8437088e0352025c0f9009505c60b881f68a6f0d5c29b408b83e2022a485c35714c914e629d83f70a710f8e4cf83e290b31a64400c3f70d2d04a609480e48fcb09244008a18859f0e7447240f7862a03da126c01500f108d61c882d9115a216c10e422196c60b3c16a82c710b2266c42d83770441089610f8957044908be00c82db1562087c1288019049a0b6c17a82f9043e08bc11a8ad906e60d1c061429b8666242c13887e505352b4618b8ad094df0c9c53749df877e0cc413a431b805e0c6c1ae87e2849b0b3c126821d043e00044ef4ad795ae25f25b4c41916cf107c1ff4891804e22421b4c36901412d96015823a874f0fb41d34b63859e0cc257ac91915af0dec4384819883e20622d8c2ef15ae0cc4162447188e216c40c8870888e30654238857c95e7005452b4aa586620dcc49082709333004c52b429b853e0a6a11ec02b14ca08f24b5c1cd12d525661a283fe91970e44517834510411106523844112b10e9e50c8901074d22ce127821a8a4b02740e488c085030a041b9428787760a1c292885890cf232c433468192fa0d0c48c443f81e20312129c39f058610fc163423f872e094c11f459b866629b2225c44b15e622cc0b3872e84730af41fd8680818708e4061433784fe0cda238c1970326166a19bc47104210cc61968aa4853b0cc414e839b077e266419683e086630a744cc829d07360efc19b833107c3108c1f0433796c60d0c1cd833706b62bd25b1c29d077e09ca5b0c1f110052d7e02e865e96bb13bc02e84e08bab017c03185d49167058457943a782ca0e9a186c161026d04be1868549025e1772129c25306e505760fa815c81ab256407682431166035258fc28315c20892547c1f71035229e01888a68e232c7c388495786ee255c1568b5d151e0b125aec349062e0dca093cac1024d150e03280610a850f961fb85b286cb0ddc1ba83e306ca0f92056c1b301592d6e1fb85a6815b007c0568a1496b30fdc2c84b5787f616aa5aac3f70ae12d4e2d183f70b492d462a783f70aa12d3e2cf8b4d87ee168221fc031087d2d2e1fb85ae92bb0cb4193895d05852d2654288899112226249dc167049224ec44c4b47817e2592507c9bd03e211245074b45858a0e2c1c2897101f52ce60b18b39160a231e23f88c696870e2c2dfc5bd07ee16fa5a0c16303e220da01fc1eb007d109e0b7885c83730ddc1ba892b037205640ea8426967f0b140f081df021e2a544b24b3d85ca22c24b7c45308be25ba59dc00914ad2ce6215845516052cde47f814a966b00b40fa80d693530ddc58744038052056a07dca9d0805035e1ba815a807b00f407d408f851625da046c9b7054a26a40df893312da))) (q (q (ReplayFast.packedGroup 6 0xfdc3af4ba187ee18da533cb97006210541cf825302b6250c132806508520b04030892b172e0e7c129803102b610544a1826500ca10a4160806100ce0fdc301492b80ce1802472c1cd02b10a9e02d806114cd06e6104839f11ca094c177841900622a6c0dc83ff12560b5c1534b958efe0fdc3be431b85ba2abc177831a94830f04587431b870607ac520421f85f20b0c3f188cf043e08c418d49dd82ce28722f7c51107ee143a2ebcb8d0e9d10564ee816d13ba105403380cb04ca01842f785d716cf07fc48a45cd972a1cb22a3c01314e1105602d80610a8e10542e649dd87462772433c02710cd0d361b6834c883b0e0c20e421b8722086a110c01504412cce1ba8b6688e305ec238431b85f20c6a465c2d9119517c60e385f0868b0db41a24b1f871a2c7a597c39f16650c5e1dd8b2e842f0c5c10b43eb86a20faa417c357105d19ee11c867a91e701944794b9f8726255a167c20d059d03661e18934807b036401e4ab587062ad24f1c34713c52e765838b9b84c2270a155c3c105552e361fb874c96ff2e4c2f64b1d963a1bba51ecb7f0c1527760338b8d0e920e7c018815b04a6250c1328b990582277451e805d13830fdc30f42c1841a07fc4d489c1021623dc1608969145d2e663bc83f70eed02fe0ff89c9017e04ac0854b8d971a2e5e0308b7a972b0fdc3954b9387ee17aa5c8c6df171f0fdc36e4b8d84ca241403289dc96f3180c1fb8600920b094c17a890516f12e2e1fb875c8e97174c1fb85d08e931d2c1fb87488d971b341fb86ca970f1cd45c1c3f70e652e0602e85e4953301742f64345868a2a641624b1580c2177a56ccb1506522b621a6c329069a0b125bfc3f70c112dee2fa83f70be52de65838372869b0d3456246af85f20e5c3574b0786522a4a155c2ab037e00ac58349018356239c38448a9951a24044544b7794721bea01bc0ed006d2b362ca89970a2502f605e8acc84c72b441314a7f90ce29fa5bac7a10a5e041c2d640bd8fd602f44194acd90660d3456648678242219a5b9c015157d2dc602c85aa966f018c02b85988fff081c3ff454d802a1532592c98702212ace0d6814c92ff0e1c10e489d815e27b2430c06500ba25fa403c7eb00e620ca2fec161113a201c54642e3804e17f4566408d811a009c15282e284ab09544304a7d80ae01742a24a63835a228a4c6c247123525be02f86d492130fe436e424d80b21b520ecc0ab0336076204ac285121209d43fb8095049901fe08b807e91d7114c22f8865966e0c3242cc1ef16f1211e123891b12dd20e64f08839127502260b089ff048e02222a4c05700c601742a4481d8022295a157c81d06ea219400a8285055e242240ec37510ca1ff459289088797065c1e546bf803e23aa34ec0251675197e0108b3a81f710a407d4633885228fa2a1c6bd073a1a5a214c6ad01f210a44ee8957128e0df41ba8859073e0e742a186a90d7a0a5c561841d0d4a18c412283c700b6018413d85710bb21ae44cb84ef11c220ec34e865e8a8703e42148859073a0e7c35689dd12ae251c1be837507ee1aac35f8ac3083a0a5c3538633048a0f1c02d827b0d7601845c488e110761a743304429928e2b0c4f4842913ba255c0b189470d5a2074354824516e22c1413d82130d720b242a18b80903b10a44ee895702c6251c35683f70d562dc4582824508c209ec10986610d761a7616485428853251c56189e90d5a03e41cd89dd12ae0df41ba84290d7a1074318884702c6092c033869d131a1a8435c845711e226f42ec442981f20df41ba86ad07ee1074319842901f20e6c35f895713ba251c35684f104961a744c686bb08ae207401787e305f2150c41788ce93bb251c4acc6b707ee1ad245ac0110fd51a76125869d1169251e4a38a3e92a70b9c19e494781f20e6442c895701f225641ca86ad06ea251c4a986bd0d4a277420e863093bb0a5c1be895f108d254e1ca89530d5a251c1ba841d13ba264a20ecab5102210744b849dd852e0df4030805b07ee18cc4af8b88883b2ad44088aaf083a298a4afc24713fe263423b495986ea0b6410d8821115a0eac4ac890a92a70fdc35f4947872e24fe354892187ee1aaa479c05b00ce159246bc95306c903ee07d8690914b0e444a640fb87f61a1a07cc8f3114a03ec07c892111ae1ac2490c8a501f603e451388d785b22482452c0fb147e0d6450448899112124a07dc8f301f51bfe01481b711490f1e14b88d681f728fc07d80f90d5a0f1c35286b50dfe1aa449f86b904f6019c03088630d42176423789471366125435e815f160124fe35482450d52083435682cf12421af416489dc92432bb45c046ff8d5a03e437f80610bb2203c43f89b104a50f1e4c980fb01f224845768b8105920f1a490c0f90062056c12989b116f6203c1fb8b730d59203e49f81d31365150e1c582c305ee257a1e3c3c707ee198435582eb063d0f1e1fb86b6870707ac16e8b4484c30bd4177837281f728fc4f4826101f21ab41e386a907061ae403386a101f609ec4a381bb0d7a254414b88d509dd0e0e106838316ed0f1e3568b7b0a860fdc35d86ab04f62bb433082eb12b6203a130ca2901f21ab413086ff0d5a2ccc5768061114e1762130c0f904c20f1c17986ad07ee2ccc03085db114f05c44d943c79566229c1e242618d5a0f1c10483f700ce0982459c1ef16dd) (ReplayFast.packedGroup 6 0x41c2c5c58b0e451ace06181070d5e1a0602d86808d5f030c1cf88d88d03019c2c345f3878625f434082928a4b0194359449d8aca03e211ec52504790d66061802b053e21cc24e423f818600ac11f8ad906b10bd6061802b047e0e5c14f887105ea2a922e8c73f08421d0a255c06709551496583859b0ba108f6292823c8ba3030c0158b9a8a4b0dec061802b053e127648c834f865a149211ec0c3053e1274438837705ea08f419382d7069e09c22b2c0c300562e722a4c06700b216b21a7c34f145d129e04c8050882b1db40dcc05b0b3d030e06181b9082a17443574415882a2a3c06144158a9206e40618031094e10544cc85650be524ae1fb84ee90db1a8c1fb86a08a93030c07f85490d5f1abc58b480580ae15422a4c0c3151e06e40618031094e26642a447e3974e19aa2f9c5d907ee176a12ac23b065a09522e8c3330fc5159602a805f0ac9105640281b9882a06e430b841503722582255c0630d5906e6061801b03720e5c20a84ab018606e40b680cb151d16c63c683f70f1512ae4b384018cea0fdc33942ef8e860fdc3a041b988020bbc1138415037228440618673058e259c1bd8b0f116d06e606581b9174a030a200c2ef082a2eda177c0c3082a100417783f70cea1f8c0f489c9116d0bbe20a80c305de06e40a3892b03e20fdc3de864d100629c400685308803105453642ef882a2ea20dcc41503721d0417780c3006212aa177c1b9082a0bbc3a041b9882a10040dc82368803105411b82ef81860e7c14dc13b09420f14094cab116c5030e09480c30b622574163423787ee1d0a094c237080217ac20080c3046e08242f9829b078604a430485d114be0f0c58785d90c3e058c503843700ae153c18d869d0b922874270429b880208dc061886d06660a6c16382ef05ea1804144896980b2153a451c0570a9d17ce20082370186228c43684a70be5228e40285f290db08dc20086010beb018c2ec4401846e2b1c1fb8401018608dc14e86290c1617d42ed833305360b1406c87e304f20b2450985d3042a21b445145f5846e030c200820900c6180c1e181290ba617d452f86208beb051c5a04401818608dc1fb85f5100a129c2ed80630c0508de061823712d2100419980d900be1b72200c23712d21002535c05d0d19299e34780630db925a61fb80c3046e25a419980d900be1b7a4b4c23700ba1a42366c3f70d9925261fb840180ba1a3a18cca990d2108de0618209046e0e5c18c83c310f50c66061823706322eec02f83f717610c661cb896706660a6c40282c5058e0bbc17a8ac505122d1c424428780be1cb211bc0c3053a08dc574828707862c3c094831900ba0f0c58786bd0d6a06bc4818457089a2524535431980ba1a5a143cae901860a1c18c83330fc6299a18cc05f15d22ee2143c0cb17760ccc14d89d3058a0b1c18c82ef05ea0a1c562828912d22d1c2004bbb80be2ee602e86a096df015c2c84ae9846e030c5b7812907ee0f0c587866107862c3c5da805d03e21adc4a48ae8976b017434c4b6f80be030c11b8b6f07ee19b44b3859b176301743514b6f80be0fdc5b74baf866624d25b7c0cb0ef21cb45a0cb411293078c424412981860f0c587802f0252295a11bc0c3094e08dc02e880500be1a8211bc4a7046d198602e8660894f06c44a4423780ba0fdc402805f0d45030e06184151209030e20a80c3094e08dc5208bb694db0fdc5d744a7818608dc1fb8a41082a2eba061c415120a030c4b3837b082a08dc5878baf07ee2eda061c41501860532160c3f70e09053638283f70e05030e20a80c30c2e29b416080c3082a017c5b3876c81870b0420a8a6d12c210545d98415176a1054061839707ee1d0c5d887bc818710541fb8743035e07c40a6845f088e2ec43de80c300be272c3b7853116de2722061c2e500aa16bc25380c30a62291c3264bb19682078c4e48bae85831054160890592c2185a160c25305ea04ac5368bb1120a10541cf825305822ede02f876c97632ec45364bb587ee19d25d9c3f70f892ec612982f5025610541fb8905073e094c1608baf80be1dba5d5c05d0bc129b6214841514da08dc30b4ba987ee1e32536c41500ba25861fb86188253259c536832d00020be40948315066120164e9829b0666094c40282c505ea09b44b08938939b018c02e85f893771c641fb871a916710844dd4415916610540a3892b175229c40f4800d139a077a5d4c8b3082a2e960a38a8e8037006c55f4b17916e1f8a4e6c7e3162e2b72495c14303ce273442448f99536260205fc32f017d22ce0308b7f00c222cc5d285d112ce0dec47c892a974b0184459841504ca032c033860110962eb2459c06111662eac4b3837b07ee2ea447cc265161e2eb2459c8b300c21054132806508520fdc3108b4103c627245d448b380c22dfc1cb820910f601845d2805b0a9e24ac20a8265072e23e4270806501f227244598834974b09941798061175610540f88265072e01845d283f700b601942a880f9094e27245b784e2975b01942144bab87ee174a563c3f70bd9299e02f866a9097051c5b3448587ee199211bc05d0851030e17a801111862b1c0898025046e1214061441980b615121b7c2dd122108fe1b8836f05de08fa20ac415172e094c177841914ce07a4551884b15622d8c4114ba980ce180a5d3c3f70cd92e960338b789747)) (q (ReplayFast.packedGroup 6 0xa640d787e481a317b421085ea819b007c0bc8711003e097c013818509fe1bac331868d0492059403186db0786246c093845f097621d406680d1110d061600f825f030a085e28181d987ee14020dcc1b303362a0a0c2c027029105ce1dd891a82930594124895700c610942638b1d02ca09240c2817307b61b640a4891b08bd06160b287e507b224f20b9c29502ca267c1f681ab07b6131426381d706d105c65918270820312bc08084b0820f197400885c081871d141fb874681730f942da404f8fee11c2025c12110ad011e0218a28808b003c128802508860b7c02581d3117a013a021c0c30056011c17c82c300860a7c56b8173042e08ea021c04705f20b0c061802b0412010c05c8043008e259c1cb82f905860b1c061802b0309010e02382f9058e0b0c1a081710186089c01a8231020e011402186ad093a0fdc1ac4173808e0be4061802b053e2bd412a8ad682e3030c015804705f2099416382c305e605c40b98185843e20bc467417382e2011c17c82c3018600ac10480b882e3019402382f9058e0b0c1a0826505e601141a78428808b011c17c80c3005608243f580d301e6011450140b9824202e456e414188961b9c37486eb11521b3a023c047047e2824023c23702e608f406181d90412011c1cb82f50056230c0a08447003a11040b8852f0e821c0c339864b02c203540f781e110f606140558a1482e7030c0ec804705ea05041138035159205cc5b38429037212d211ec047072e030c01589c304c20d1455a41d9808e0a6c02382f5028205c43b683970aca12aa0b8c04705ea0e5c0b841b9808e0e5c17a8ac902e315945d64047818600ac18d823d02e206e415580431186011c222801d02f2098416b8345145e0ddc48f81b303b1011e11e8047151d06e611e8141018600ac10481b908d2092e2a48414837308f40a081b90cd6019c33941b982820c6c11e81710372095c129817901ee098c325852f0e061eec0b0824a84c7050418d823d02e206e412b825302f203dc03386dd0eee18ec28e8af10497092c07682630965094e57d875c8373094c4ae4171847a05040618227006a041c0ba81b902e22d9c2148525096b015c5ba44a98b46016c3c541b98282030c083823d037215243b641b98282030c083806703710d663b6805916e9095e39580670e8108de5478257018505060a08237053705b45474237828208dc54783590282011e061839f008e0a6a1a7c8b7058d095e1cf84a8846f05d40a0c0c302820d3c0218257072e09841a28447085208dc03284b505820fdc061802b0a6219d40b081f101aa2ad432644b5820e12d211bc141069e010c12b84470a12110411b4509869e2eb2223c3970ac911061cb80c3114e2cba021c0c30056230c16382c313860d041bd8b0f13d60ce411d8ac1008620ba12bc141069e095c1728447028e2d9c21485090ba20b0406182e500560824290884107ee1c4c33286370a06059412584408ba30d3c061802b041201941fb87bd0a6219d424e816304962104220864c8a1305041a78447028e2d9c28484288a430fdc02d85848a13030c083834f00ca12d61fb849d80ae16ba223c141088a1b340618141069e095c223844504c605e41558425093a1cf42e8850902ce213224ec141069e11145b38bac888f0d3c0b88b6708520d3c0328236869f030c015829f0786204c587834e84af050412b814716ce10a40328ba884af08f406181410056095c22382c70586270c41788cf090b0dec587444782821d0c222c0c3073e06ec59789b3101e26c40e68a7684af05045c3817181860e7c0b789b2828305c40a38141072e095a0bec20103bd05060a080c302fa098c45f444183e211020bec141063605c411e84470a4205f4222848503e22e841fb88030e25111603384f682fb05040b88147063608f4290842501ee05e4337816107ee1fb424e80ed02fa103425a417d82c207c40768a4302fa11123f6c0670c9919be0a0823d0a42019c4b04521828205c418d823d088e2b4c1fb863d0ef22d84336444782e2050418d8ba30a42051c22584ab0cde111c17282c70652272a223c1f10fda117c2238a4707ee190a290c0670a4119be033866e84af1594509417184ae05c41cb856505ea12aa509c1f7142308040f041718b9a095c06183970056056c0b881b715fd095e11e8257028212ac58382611397030c01582c7058620bc168837292f70fdc288425384a62c1c130496187ee14c24aec0c3094f00ac0db85f115fd095e12b888e86b3030c14f897a84af1f8c5d18141018600ac56983f70b9a1de41cf82530496059c18d815b05ca18f40f7844082830504061810706b2095a24ec0670ce90d6617a839700c6127212bc2f512b906461fb876e8283095c0618107094e0d640a0819107ee25844c1c05b0e092586061810700ce15ea0c8c57700b61b4a0a0c3590186041c4b083f713060644033814093070d6403385ae92c30d64061810712bb0fdc42ac5a100b61dba253c257094e016442a41418f7a050433a485590aa223e1fb86de90ab1cfc0cb83f70ef20504336473f87ee1dfa359c05708511abe03386e2894f030c0838b4d00ce0fdc11e85ae84af1abc17a8173046e019c2e6417384ae260c4e58397018600ac0ad817312a2223c42a84a686b30eec1ac46af8d661abc11e873e8e870fdc39a473f8186) (q (ReplayFast.packedGroup 6 0x5961638165058902f610680bc81a303440a640bb83be02ec085416585ca20f2068c02101a205942ea822706660b1c17b82f105120ad4138416580420594068c0d1022a021a06fc333041a2104089810d01be2672068c21f01a104561068333022a20ca10fc20d066602f605e82c482e708f458e4115900e04544ce827105e22c8a010c02102821b5403386fb0416017c02c821f0bc5059602f80590a890346031823e8043094c55e806701a22ddc11e8173144a2bdc01082e315760b2402c816514ba0b4a171c3fb0cc90b4e1fd8665140218da0b9c17300be2cac2f14173847a089c4ea817305e60a5415182d305ea07bc17184f913fa1b22171c2f9045a27fc17142f988fe10ac5598b2885eb009c09082fd10d10b4e36286ef035a0b4a0b9c20b0fd6275411e801d016205cc433829500b215d40d684d3048e203443742f381562242169c2d310d61bb2171c2e70a010b4e37282e70dd909860008ae7118108f6169823d05c6098436a42e392120b4e03382d285ab29a4181836302190b4e11e814c85370e640ad426380ca18ca049c9c501262962130c6d30eb21fdc02d857684bf0b8c487886684b301642bd42578722096412ac417075903460688a2a84a728d4385423d847a08d2126c0ed097108f611e823b111e018c1138221047f01642b0423d8476299a066c3f7019908d611a83f707f21c3a11ac71d07f61c32048c28314de024210bc1ff110502160da891c803f061400f814d028202120b2c3fb0b090526593868e82830fe404ac3fb0e39021638880850d95024611a88d0810b0254042809112ae082c0a081490bd905064ab83f7041617ac4cb823c812301744ab4085828202540bc8a25010a021c5c8808d16fd021e0318956810b097c040812500be065410b824902ca12ec04387e5035602144b681cf0959021e0b282490122021c12981c90959065602e8682828302545128141112a2e440bc823f0a0609240b2805f0bda26dc4bb82a5161a234419682810352161438b8ad1032a12fa11fcb9107ee1404124816500be17ac4db8977161a0cb4141828103522b4425f8a1f0e2905060a08691011a2a620a0c23f12ae1d64579823c812b0efc5d78a24803f007c51c801f1636007c51a801f13e6050400f809501a30fec0318690812b1b2c0a0801f012a03441fd820b0d220c640a4c9970291034648483c307f61bbc3488503048a059402b891b0b0a117c24c8a19160206ac4738716812b025455b83fb06310256068890907860fec348803f00ae02542c240d187f603420a0c6cb003e2c6c51a89f316160504126820b04aa265c48483fb00b2161212ac909035a0fec3778503137e2c6415f845f08fa275a129c249098509360a0824d04a606b41248b19074e1f9422f829508fa234445c871484a72adc01041418282093658589088283017c595402187f6140a00fc14d00421b2c00f818506660b1c17282c5059224d406c8141047609342f2805f0dad0936129824d00be1b6a126c05f0499094e18f85de849b177436786d9048a0f7211dc3331041050619982c705ca0b14164817102821b9c11d883909f508ee19980d90dae08344cb80590afd05060b88333126a0eec16382e5058a0b2406c823b063e13cc1248140847705c419982c705ca0b1416480d9041a265c18f86cf02e701642bc417186660b14163830f05aa031c0b8401f8de61bec385801f0bc62c2c4b7401f8e0e08ec3728245003e13e40b28b0b0daa2c64454845f02e61c2200fc20b003e210c2be8b0b049908fe1fb870c84772adc27c823b16161b5211dc165049206b445487e515021c22010c6cb00421bec3568bab0de21ab438086fd047e1b8c122825302f2097c27b81650e0a1c0c212823a84a708344cb80570af508fe3568057046f2dcc2bd402180420612112c3f70df1088614280150442089456741858df20fdc37b40218d9600843858687030a1b945188707048a1a1c11b84f902ca015c2be80630daa0f0c48d845f093228645808900846f1a1c1058057043f265c2be41858d0e28c4343870b0e0e082c0c284f9132e2c843434185841e09240b280570afa005458f870911521b5450b83c3055e2142010c0210d95025e14280150fdd008601080970fee0614066c1490d21025e0108097019a29ac2f440cd819a1c420ecc3a10701033618c80cd1676061611e899a822f29f434f8560819b05e412f80cd01a317b40c28502819b109406881d8812f26ec3888021022e1a4411b8117019a10943778245004205e412f80970a061c5c0b283a707da087a066c1170d22008406682379676052602b8584822f08dc4de899b00c62e3a04bc3bb126a0c9c19680e515a2082c00381790292025c169801c81cb0eec5918b2d04e5025e1dd8935064e082c42088db05162c8c178831501ca025c0d3811700f908de0108237167608f43428b9f0d16158412283ed066e0e84428856c847b0fdc593423782f2097c21282370492114211bc23709fa1c540b2823b8842131a11bc3f707da14043768165074e087e26383db127905260a484e8819b05e412f80cb0292085a010c759019a00845c086888043087c11b84ff0dd617a43468021048a198c5078718846f087c10b8021046217b438e8af90cc908c64a48b92843f00d40bc825f084a1c44068c24902ca131c4dd80d1030b) (ReplayFast.packedGroup 6 0x288c0aac3c3161e28fa016c1f5005a06c44a2815489fb0fdc3b344fb837a0f0447144f98f9a0fdc3e744f78976122a27ac0610ed913ce1fd87da898f23a43ee44b387f212cc26344ed87f20fec2a044e989a6122a26dc3f70c39134e1fc84c787f618aa262c05b0b69130e52689fa897f063c53b44bb896a12de03087b6896b0fdc03087b889670fec03087c6896311d446342e985d20b9c33944af87762eba256c2eb1111129e30a88510bfd128e4e98470893b0e44238449980aa1662245c61d07ee186a238c20b073a20a2157c37b055d11461068840888f04344158ac4888b0fdc3d6444380ce152a220c04305bd06861c581a0883316bc1fb85ac882b006431a43e587320f621eec24707b70ccc0b243d9841a21ea17cc2f907010f2e00c86f4875b048408542f985b20b0c16c837511960be45b443a797161d7a1cfc11505a50e361c882d9115a2a6c5174377815627b21b4c0190e010d8e13d83c686a70d4c0eb807c8657006438542a3873a23ea118c0190e35000e00180310655041e1fb8764819b019459b40038006041c06681bb04620a8c1fb8770854706ec06682a304630a0c3b94107820e000c0dd80cd04610d7e02c825f87f21702118c3f90a92288a083c00307f6223406680b1144601641fc8106837700a4420801102260df40db88e51155000e0018031837600a4066803104620dec12f8188846300c406680290be226ca018c1bb03ea29e443f837b1289000e5118003046200c41ac42319446000c033833b006308c4018434f87f61f1a001c00314450cde1fd833680070d3c001835980ce28ca1a7c003068f019c19dc3fb07f21f1a19bc0590b5d000e001832b94460c7e0318a3e8007000c140c7a504730fe4027c3fb0f69000e4ea8029111a0b0405d831b00060a04027867b144627e411c8b3b063b0a0c151c3f706010a0e02c85b48473007446d82950472194c4708532847321dc1fb84770caa14d421989f4809f275416080bb0636000c14083f9009e08e2140c3bb005223743ff838d1356265414188d105020cac14a8ae105fa090c27a840503c60a8c1148477089a27e454282df8a6a0fdc29942a3944609b61fc83fb00b21702001c31b05822754001826d0fa600a41518b3b0cf6288c16f830180b216ca16fc2eb07ee1e442da87cb11021f3a151c2c101760a8c51182df0f921f34299878f048a128a16fc2eb07ee1e443e5853507921f3a136c31b0006275433d83f9009f0fec3ed879f13de1972001c2c104da1f4c1608029063609b446e81a90ffe02ec4ea83010546000c1bd82811446013c1b882df1666249c18e82fd04f20c7c3e487cd0a6616cc0b383ca863f0bac1fb84b70caa03b429a40038636000a151c6790cee19a412484ec84db0c6c16080bb0ffe2754014839100060dec14082df0cf60ba41fc83fb14a2104c2a04003872200a44468003036e05640e9809f054609b44d68885043a0dc4413881886370e6437f431987ee14d2188c3f907f61f7a160c39d05810bf61c882fc85830a940e082c084ab0e1412a42ff839e05bc02842fd85be0872140c2fd05462c8c1408a4485fb233414082728493092425142c18052027c0e98158853f0e3c0d283d2830b29d4162401987ae006411a8043030909de02e863284b3019c37d423780ce09620adc1ff091500c6018839f02b607d4253423180620e7c438829f1272056c18881f5119a0bfa10cc023167505c602182fc829300ac1e1829f123225f413b833b16ca20bc10c87f0823b0d1c19a40dd841a21040ff883513922a5452c832f01b9045e0ff881e817726ec00cc235022e09945d682350032045c05d811d004207fc48a8b0f077a2c5414b820d00c20c7c422831a823b045c13280bb003208d40108bad052e08345878835077a07bc0fa811d0292018418f87fb063505262ef86ed11661b1208ec0610bd902ee08b8265046a02ec5d68021019a2d9a05dc021022e099411a806f975a08343f581ff0242222c08580bb0652046c0d9806e822f053411a802101b20ccc08b8231046a008406c83330632045e0a6823500420364199895700ae045c0dc8582822f0fdc0dc8584819b06ec5878a7706f607344d94019846a00640668b73063d033611a80cd0bc2015411b40cd846a089c110823b022d02d659a894d03ea20d409280e915120bc444a80fc803308d401087ff019a099414b805b00ca006431989a903fe20d44e4894d03de2dcc2a981e30ab62cfc26983290236042c08e80b5119224da066c0cd0e0608d4113817104420522066c2c1046a089c0b882210199006611a8021044e0bcc00c86328637179c11e84da85fb0f0c18d42f381220bcc17e4323865e0ab218fc06108310bf6113839105f90c6e199887312aa0ad217ec2d9104222b45378851065a0c0c17cc31316650bce41088ad14de0cb4171c2f106e5097e0e78a14847b09ec46a401983fe081c3f58acb0242097c00c8986843f016c2c040db94f62abc06d80c4804300845c840f395a20b4407982f102e7105c1914115822a087a068c2d113a10086033814d0042017c5bf4087858a258c1634021847a00840b980d1010e083411382e3132e0b4a171c333058e0b9416282c905c60fdc17942f5842a08b413c829504e10bce41c850085c720e428142d386660b14163830f06060d7c572423f848e))))) (q (q (q (ReplayFast.packedGroup 6 0x23e21e5c17d07960d6e4b5835a8797019402b854708310f2640d81ef0296057c1adc199027d0d361fb864086830f0446242fd94e605dc09f81cf038a027a0bec1e902f90bee1df88c4830b26d40c241d9878a076217cc52d07ee14aa15ac2fb13590a9e2ca80570d350a8e1df80f68543018c02c856684ef168402a8602827b168402b86a2802f079c0ee8379002e044c4928a91027a0302129cacd0bed09363ab82970eb508960c38224845b019c5b840cd819a23cc3564225854e12642fc414980860522111c0430445021e0218086837b1a042c541b1808610fa0cac043153d061e02f8442826301944e6402d826200b2001c00300e905be1e0820d07222ab417c40c7818e2dfa0adc391102d031e0638234823f24b400f40f7812208341c882d910420e045378b330a6e22b2074c2a11025031e02180c70dee010c11240c780ea02ec02f804300c2007c1ca8b9107820f6205fc3bf07b102d605d83ca80eb00b45bf80e9017e00b403a80c70de60a7405a40e9818e00b4021805f0da203dc1e540c7805a02ec063805f01d2018408f84710329047e0de86d281d302ec27d8b90818f00b405d80bf00be1b5427d8a0c817f00b40a040b580c21bea03ac02d0032094a016c4b5018e02d401680bf09f601d45bc40bf817e12d406380b5005a01d603a8340817f031c01680bf02b62de205fc0c70e9612d406380b5005a01d41068a3d01960bf407486170c02189c0ff88351352121405f829711ee0b944a1822d0c46044423d827b064a1202074c3f70c32180c0ff805b030e154203ac04309462ebc199859b084a0eec16382c515da0b94164830f05aa0b4c54f811300d208641388aa104f201d4074811f042a11bc23c82910456091c27183f70a05047e304860b0b9e181c30285c509be10840c9824c81d30f0c5bc402d84ee12d4063811f024a00b43a581f501d22a240f082f1036229e420e816f01f900b63a5802d16f1047e25a811f0852031c0328904823f047c13bc0c704ee0fdc2fa427780c6176a08fc0c7023e237c5bc411f896a031c05a82b516f203641e1897107ca2ad408f86090bb2172430f80570962140c110c43913b9047e17583f70c1618942ed8621100a0f2410c84e2816b12d405a839d15da0a8c08f84a304ed047e25a80b5073a2bb408f849d016b02d406382210683019c48242fd896a031c15a4221896a031c05a812f8086088452483f712d103de27d8471037902d607b80c716f2031c25a80b50e9503de25a80f7025e0bf45b982a685fb12d404880cb081e047a097c4b501ee0244063890481ef032c25a80f704ca09dc07b82650196047c25a40f781ee031c25a812f094613ec2fc412f896a031c07b812f037a17e2097c49d01ef032c25a80f704ca09dc27f80f7818e241425a8895018e12d4212804304420ad406582fd11362b7c1c383c30b8603dc3008603025e06a426e80ed09720e6421084a685fb0bcc300812f09ba12b42fd42b580860a4630783f70c2109de0218b0716e62084456832f060607ee568829105f9047e02182b4818f017c03080c7023e13ec25a84a3032106f61ce8aed008606f41e081fb16220b0c4f588cf06b6253a0fdc043058e07ec043411f84ee031c238805d10d9031e02f84b5023e031c1a6834102b61006030819183221db21a0c0c7096a047c1a68400817f0b1c19782c3068207fc05f440180c210021a6cbaf0b360f0c57687e2836306c410042b590422c44456411f80be09dc063811e85631e041fb8782823f047c3f1812b83ea284208fc02d0cc20fdc5af40c780be032c25b84b5023e031c15884f503fe0d3409589c903c601843e18299097e08b2095c2e505860b1c19780bf817e04ac085818702350ac613b80c7823e032c25b84b500860ac45d7833307860b1c1628a9f0f020b941648271053209e406389cf0eb90ac608f84b7096a0ad417282c305920ac45dc805d0d7a0a6441d8245048e1ad429084ee856b12d425b811f05622ee402180d907860cb402e83e50d6a2bac13c82b5135d0ac608f8bb9096a12dc02e82f30d49047e03084b5056212f421284b70322047c4e481e317662cc425fc477089a04e40d884be897b12dc25a84bd0a4a2ebc1e183bb0e7d14961fb8bb10086017435d892300aa15ca25ec20f05d6032c02184bd175e0ccc16983c3153e0864138827912b62b4a25ec3f7097914860d88950897b2ec417583c300ba0f9435b83c9110213c410c8572881f12145b642b1896a14845d4805507ee2dcc2d7411f896a010c15884b7024a18cc08f8bb305d60a6425e840f126d148625b80cb096a149402e8521132514960218baf06660f0c1628a9f04e2031c5d1452187ee0bcc35144ff896a09945d644fd87ee1eca25bc061096d136e26d87a0896f12d402184fd096e12d227ec7a1096a13f402f80430ec913f602e80d90666010c35444b7808612dc26dc3f70f4512de25b805f008613f225bc3c3161e01740218920896b13fc24584b709fe136c25a44b789fe136c25b44ff89fe134a284c3fb0c3113fe03083f909b60d3a263c3fb098d11c60de83bf11ae11c226dc50909fe186c27f850909b500b61e1802c8a1313fc02f85090a422c2c3b8450980be14241fb8773078606c4471452180ba1ac2284c05d144d140e27082190a9d13fe27f850180be134a27fc4d300ba) (ReplayFast.packedGroup 6 0x1c451187a504620254519827306f60e6c0388a23161e097a114c09504e603be0258a24812b0fe413980ef00960252077c04f04e60e6c07780d381a6288a077c273009e0fe41ca837d06f60a042798163048a245c1d98a07059611fc23a849b086e275c4f8822910c60ea407782670076192c17488790a5d0a06139804f07f20e5411884f2809f0fe41cd804e84f3018c34b427587f21caa139c233073a09b61fd8168846f0fe43a04233873a030a118c24506f6282a0feca8303a20f9a0e5c27512ea09ca0d6c49704e905fe10686be82d30fe43aa4121824214040908071008605fa090c12100e205a40d683fb07f20d1c14e88f50622082413641ad80e205a409081ad0412265c47a829d008611040b081cb151a115c2268135032613e20e5c0430fa506b6038804306b105a60b4807080ff0e4403f417b808602e20b4c043046d04860908070825f0fec08a41218096010c11a4115809608c2050c911040101c606982810242034c097817b02d206b4038811500c624fa038c20d132e06b417c816100c624fc19982c7058a021c0ca82c905a20b54560827100e209e4050821503561fcc23741ad80ce136a0bdc05907c904be10680d300960b8403386f081bf044c06f8333088d030608980110182078c5be88aa8193249454881f6801729ec06480c5155e002c21d40d382420b8c097835f02f6034c02f84e882ff017c24540d3824204bc171835f02f60c7c0bd820b132e034c229845f02fe067e0b0886481a7082c4cb817b08fa10dc1f4819f02c2091c4c689e1007624ec1dd83bf05ca03ac15f80d30cf613e44c58232833f082c4cb817b02ff13b416f417b80d2082c109817b02fe017c0318b8907ee17620bfc21304162ebc25782f5077e117c231805f02fe0fdc271862914c6067a0bfc6270c4606b4559819303de11740bf417b842601a41058081132e05ec031892b171105ee105899704262ce4025817b095e274c199859b022a0bd416382c502ca021c0ca846305920b441218ac104e20b54088827900e207f410a80a1160a06ac0e5815f02fe0ec41b0435f82420b8c097835f00b2017c5a842f587d211f419982c7058a0b9416482f486bf0204105823704260d7c02c806316aa2e221afc20f073d0b8e025812f04ca082c0a382e30175032640f81eb156a0b744088941019104be033833b00ce04bc090835f00be28cc1068213066e265c482435f80b2106218ec1eb06de107212cca371441084e0b08247160a084c16482c305ca24344f081ef08ee25e40ee414d8a7e0fdc29e412f8096019c0a64121824204bc12c42b587ee1e5a0bec20b056904be18e812100be04ba05cc17d01710a8e32c83fb0c9d04be27482a3025d0c76090814104b10a96030878c84b3017c51e41878a32171a0a0c1210282019c02f85090c2505065b98186824304842618121028208dc12c834709122c3415283f907f60c4618887dd035a064c45742a5840e09b64cb84ec84b3081c4cb8acb06b22c343d284890cf60b7c1c8816114c2090c23087cd0467064c119423784da0c72119c5330bfa1f420a0c121009602d41198b0d0282012c12c4233840e0db4119414180960502119c04b046d04861c6812104660dcc1af89f700c6264a047c3bf136e0a944bb808f065a0c9c14483e105a20b0c29b8b3286bf012c1068997028e274c257859b0666045416382c5032a09c404382d1105a2b0416a83eb014206ac0e581c7150e0ec40ee844b03c6202c1af8836862f0394193831686e708cc1cf82a08643083416e81eb0706031406d86bf064108ce03385b0817b2c1c05e4121841a05ec02581470466048413282e3877e047a090c04b0d5d009e013820d132e2c1c0908adb05ee0b8a05ec0bd065e03441b9438d90420f2c07b809106f60e3412b833087972dcc02c83b980ce2d2c2a4436d84ca012c0a3801f016a0e1c17d435f8a4e07c4275433792c214ba190c32108090b86132804b028e007c05a82b5870a0bea119c0210dc101fe14287fd14c20b8411989ad15fa01fa128c59b094101164508251056a0112180c1b3014508f614b823c85fb082c17d40e9865a03a20cfc7fb0ba5066635080570b3d012e0258199009607a40cf82d383d20e4c169422d80b608b2169c9811046107c1b88aa2853f0db41ae811b021d062e0ff818a821f07fc087422d80ca15aa025c04b1446151c116428380b21692116c22d06be0fec116c22d14e62664025828307ee012c180422d853e151c0338337009608b214fc04b1445097e0328a3e82fb0fec12f404b82fa012c0ecc1e9139105a602f82908097006c0be8547008607b40258333058a259408682d306660b1c070881a827f016c5a7404b82fa151c021820d028e206c1c981e9053e0bf41d0898103b212841e7813f02d2071c025822485fb05f42a38043028e0ee454780bd065e0ab417e43b98a8e089214fc3cb02fa2c1c0f4839313022a6c2a383b907de0a3c14f43cb872605d4021820d060a0e5454d899102ee0b441f8825d84ba0ec20bec01b02fa010c1e586ab00860f261fb86a8833306641adc177027d05f60ba83d9079605f41e4835b0d590f26106817d07120d04221854707960f2422f847d08e227fc14b805b0add11c602d84d088870f2c4f4443f8086108632483f70c8d0f965ad85a887b305f41c981e9033e)) (q (ReplayFast.packedGroup 6 0xffc1e6889b016a03fc17284130025045602182bd0f46016c0bc411381ee29bc1c882d910420b0c137832d14ca0872087c071003606944d1815d01ee2b0a06fc05b05dd01c603880df05de08ec04b869900ae164a06fc071157e005402d85928193019434c40c180ca0bba038c04b00860af403886f9018204843b3889505c22dcc29681e302f2058406e81ef0191037641a86b28193012c41b86f88183010c03880f7078601ee090876680e301c4060807b112a14c203dc07b00e20b6412d805b16e61362060c39105b2025c07b80c108fe0b1413788ad167a0872038c75900e2032400a88c280e3058406e82d905860b145b982e5018211fc115824312fe01c413780f680e32dcc021807105c6215206ec16107220b6409088ad05ca104c171877881930b641c880c108fe012c10381150b0a0b0c17288990e260bec4c140c180f6225409080c90182136428f82f300b614c2064c1210096045436f817b02dd03062158455033d01ee44a804b07220b64021807105860b945178a9d080a078c54d80911586103c03d409385b20b0c172839115a20c4c10e840503c62a6c57782e9161e01ee28f877916921b7a009c5bb0d6e016c11d87bc8023004c008831c802701ec0098011021e0bba008c0130022082c53d81eb019101ee0f5891101ba004c03d809300ce030203dc26501be0374009806700f5037613280dd021f09ac06fc11303fe043c52c835d066a0d0c0cd891281bb099418e4093841a210404980dc8027004c0dd807481830b6c38f80c116f6037c088c06105dd040e201807481eb01942b1409383fe066c04940c18022083445a817f02262794164801300861c8428286c3127611cc06040b7865e048c0884005800a1fea057c0090786062c4298a828153017c5bd4077844212c200bc31d0015004e00981e7002e068c0a2404d800a265a003c009000e00160ba8004809302ec3634005841a05ac05481f7009a012416981dd000a0dfc00480af033627b403b8189016e2a5a078c06109d102a6026804905a600141bf8009015e066c4f6818901e22a5a026c20b06fa012407c804d041a05ac10580650e750136105837d009203e4032820b041a05ac11b4049841608340b5837f161e0124026819716f501ee13a8724809b0dfc58782d2809301241bf80050412082c1be800901521fd404d8367009a040c45581d107c60ab2026c0490152225c106816b122901261bf8b0f041a05ac002820b0012071c05781c50092013403d89c500ee03d41a8826705020b4c5bd80610e750b4e106826a85030834105828104d704845114267848606ac1bf8b0f041a05ac104820b11220a5442d886903de099c135828184ea019c11b426b841221bc09083fb0ecd099e061886f02421d8a0b5c37906fa05ac00141b189d205260a48905029206c413383f700b6153a133c61900b615420d8c28105a60834133826b03621fec48a800903fe0baa0a4c281041a099c1c2826b068206c40b8814900120bae0cd889c829309ac1068267070a0d040b883c305d60fdc15e880502910bae45185d885030b4c1408b7a85d3024410d429185b222b441083ff068a242a140c04304d6012c0638291050205841098a3d05c722b417982e505c2078c41b813703de113c41a84791162086a170c9c916d50a0627183f709c1099e021826704d60a04148426784ce2dec169c075027609aa133c043052228f40258267018d0abe228800a85030bcc13bcb73072222b416c88a5145e2b0c449883503fe279a135c27304d62dea139c25700e909ae0908b7884cf2ce44e0862084af05b409482d2849f07d440d4231873a2bb20d4c5690b2d06964ea8074832f017c51d872282f7083418241798b52010c2da414f926a24c4198805192d62b4418a8050829318745d785da81170bac04540e5975e035e02e86aa81332c2c0a4407f8462142a020c00300ea24d4193832d01ca0c545688029175e230c135807f06ea035c545814f008202640ac414f8052026c0a7805080ff01fc0eb81d500a101fe17f83d280a70e3c0d2805280db01b40534031806201d2022c045005e045403f806100ba017c3de87c50ede1ab40b188f108ae113450289c880ff0114017811500961864310806500ce18cc02a8602808b01fc02c804504ae1e0a03fc07f02f5011608a824f005e0e4403f80450282051c025817900b2095c0cb8ab904ed065e1fa877f03520fb40cb84c084af010c1e1825e849f00bc02182670f9501fe01f801500fd05060b181610a7500be127827302820e5c02183f904ae00bc111802b00c21872017c14107f209cc021802f0a9a1312139c0430242288c0a08387072e010c1fc8851146505061278387072e05043e38a610b82016442887848283010c3ea806100b6134c44f85c080ab272442c8834809f01541398141009e0e6c0698a41012b0fec1fc8a4a80ab09cc027839b01a60254157814106f602341fc8b0f0502015c02a85d88503153c02e857084cf0fe43ed404f809e0502119c0590e5508c61fc850e82830504119422d80b216320a0c141012a0abc1bd822d0b6a08c412fcb0f00ae28fa118c1210ee508b61bd809502820abc1fb85b302421dc458780570d6105061cd8095041e08b40a08a22845b0dec587825f146508a61168a32812b130c1ca809513f209cc11480950736) (ReplayFast.packedGroup 6 0x22c3ea40af809a00ce0a4861c801300c41d984b0800300044de80af0066000400481a101ed00ce0c68001041623a41c580d70062051c0d083c30096004c57183a101be007452b8033123a06041e98b2d062a2b4417882d102e5035e1e183f3123d02be0048043012713a403ec05d147d0026000819d13410006000800900860552004c001001201f455b809880fb01f400040098002002403ec04300a301742744009813201342f9400180020144004807d07ee015c2d3407d80ae16a2004c1b9001101e622287ae80a301440008b0b079101460008b0b0d55002600080090c220f0c58780d680130fdc1fd800100a20174004405182921832004c3c3161e1aa4000cb0b0222032c018804b017604ec000800900a2066c057405196ba0fe418c4009806204542614001822204ec07e8a9b00020364196800900a20a2403c400181b20cb41938031028e061409280fd009602ec000819b150601f40d5828910920b440f182c31016024c29b883f0a71000606c832d030a0004144819b00f900061788adb0002066c4f6413b83720446088803101960f0c587804b017604ec0a783f70d4e045406f84f0829f00c41e18b0f022204ec065804b01761a9408a80df09dd04ee08880310196012c05d805716a6045409d83f701be136209dc031009602ec065811100ae2d4c08a80df09ad047602e814882230f0c58780f781ee28fa065c0cb0786004c12f40cb8026044405c40ad84b2032c056864b019604ec02d84e500c20524026855681970fdc056813b0cb6139c32680cb0b96013402d8558819700c4021864915f2016c31780050ab102b609d811d01b20ccc06583f70cae196c27380ad01e60cc2056c0430c9200c43178af9015a172a065c0d9027613941998631019618b400280570aad032e31880cb00ba02b42e4413b8062004c02584150086053c324813b0c85053e02183f70c8e0fdc00986410062012c20a813b842600c209bc43f04b1047612c8031009610540b1811d029610ac02184210962004c1a68642823b00c4025841502c623fc09b8455023a196c1fd86510086004c32284b10c7d0476018804b082a058c47f8137089e125404981af023a061c4de82a307da0e942058a370ca50476018804b082a23fc0b1813708aa010c08e83f70c8e00c4025841502c623fc09b8455023a0fdc25882e30c81047600980430c8612c4324409382c62024481404995260b5c52d4031809204ec018804984da012200dc1ff090a006c44583ad05520472024c0c3012e01240218092819310241d4404981920bbc024805b138e164407ac3f7012d0126024809707ee1d42024c0f50086053c0ec8048829f051406482ef00c22dec14b80f5012e2c3c4e483bd03c606cc53b818f02720fdc227845308f2120c3f082e5058e0c94134874c828b025c0098b8281eb032417781450a8e03d20a2c0c9018210a2080c04d16f503a6026859081bf0f0c0a740c9828a037c06481b916f5032607480df0192025c0408171020103a606f80c9012e02345bd80e913a6040602e880081d303240a280e9020205761b882d110a20bf4161892f166505160a280df0192025c1e18935066620020a2c0df012e0fdc06f8b6e81d303a414489de8247010c49a89d9155d032606480df018504461e18b0b072205aa080c0c901be030c06f8097095e200406f81a1012e015c5ac40ed85a2101418982c281bf04ec01840c984da0af409d8002812f057439a814500861ce404b82ef01be164c0648b9681bf037c04bc0970246164a04bc16f028a025c39a81690a220f7434c80ed02222dea076c1690a22025c39a824700c61cb419080d9031a18e419889e315a20c5407680d10ccd03b606580ed126604020b4c04d02f22dea04bc169012e1d1a064c04d01921442069c2bd01a501b615d806c832f0a8415340fb809603ea0c5c04b05dd05fe0f68003041a0244420800a81930324033872c8193091c0648753052e016c03289ff0b261a6423b846d094a085c3a740c9948203220b7c16f0e7104460888179828a2ed419980d9050d05be021814482d71ff4142834903590576009814582d21d1a091c05900ae1cb45858698822b0f0c423411380261c7a087c6330956293a085c0c705560da2084c3c30f4a211c16f40fd839224a207bc0570171013e027881481c7013c1d040dd8e72024e1fb8736812300a403a401b8056010c4668a7f0481004e009801b05b20b0c1c88a2f1196107c04889bd04ed004e0098b7305b20b0c00d8391145e232c20f809107ee092a00dc2d9058a2dcc161835707221d64021801b06e22b44189821d07fe2bbc20f80f713720ba41e882ad081e0ed40e981c7013e0892038c2ef02421d8200dc2d9058a0b0c1ab801b16e622543ac88a500860c0c07e833100e207840718109134e10a406e8065083101c6038875905b20b0c162835700860c0c452820706622dcc4c2801b0722076c070810b043610a419c829107560e04049810f155a0332087c043078a243c180886081272e14066407185b20b141618391080e10141a2853680270e4416c804300e2043c089889510420b0c5b9801b06ae2c441818b0715a20c4c0fd821d07fe0f3444d81150126004c02c84d88027043c0898b7300e2006c16c8391058620841ab804306060c4c5888ad1043a2c1c0fd82cf022a))) (q (q (ReplayFast.packedGroup 6 0x5245918a528147016c02c80051732016402b800511020b9402982c68143001435083330ed9021e02c8057058a016c002805390da001419981908083002c002877e80530794166842f08c900760058b8c80230fdc3df400b800a004400580cd001600440888052801700440058053025209cc00983bb095e223449a801d017a010406881b704c10046008800b095e069c05b4011802212ac029812904e602bc01482cf010d002e050800a80ef03a428740538022048403784af0022048404b80631001008e02f81488023004407680f500ee008c02980748047028c1c58022814701dc02684af000a028a011c077009a00140878427024e008c051c0db0321008e0298023041a0eec020838102a6028a087c07703ea109a076c0ed00ee0014139804d0b3e036c02b8191095e1a82076c00500221caa04fc0050f0101de00880050b9a0b3c00880050b9a027c09480bb00ea024405780ed00ee00145d34077800a2b5404f817f002600141d383f7048e18f4224807703de0a6c5cc40ed82fe004c04f80050eba147431d831b0cd601dc5cc40af80ea27540894011815e0014008801301da0fdc3ae83a3013e012c0a380431672016c00f40ed815e012c04f80050ebe2ce436f4011815e0e8c0258147013e001402180130022007c59c83a68023004c057809f009600141068265002e008459c8163049a0044030847d1176094a057c0051732001405780db032212bc09e83f701d9036e002813e815f012c04f800502f60084057804d013e001456a801301b3084c1d340af829205ec002840100860eec14581ca815700140c8409f81b2027a050c005103e07ac16e80a0813f010c04f80ab095e136a055c09f01b602bc021820d0156024442081a709b602de1c583bb05160f541a983d2815704a406d409f81b604a413280db015e0b3c03a8091021e2754043c09f010e06dc02180a30646065204fc2cf008602dc05581b7055a027a087c265008600140874113800a04aa083c0050086035a057c107008602ba088c25700ea02444ea8043036e04440ef808701460654197811900ea123c1564087958224cc043411184ae01d4048811103b62cfc05b83290226123c0ac837506f6045404f81cf03ae0f4c009828e822b010c156411384ae01d4048811103b602dc211804302a207540e9809f11a60ab2088c9d503c221740e98119013e24cc0ca4107820e12bc02184da820f010c00281a8820b05f400b40f78926115425840ed8332018c02c85708183001408940bd865a0c5a01ec00d154d009e0148468802f00f400b8027072605d453981e901da030405e898106962a8a05ec02702ea07a41c980ed0026010c05e40c195820bdc56d40bd872a0e4c0bb835b03a20972042c0050e3e01c602c8588804f00140388191010a005c01e802704c501c601e8231024201be03382ee804f009c05e403d807a019c037403d818200145c88071007a03cc002806f0086035c07b80fd800a173207bc00516722e643f18005160e0e140bd884903c6107c07b83ff059204140af80fc820b2c1441b87e703e21df207ec385075e03de021841707fa0b0c162832f060503ce00980e5800a0e9a038c0710183012c00282570137151c0de406f800a0644037812105dd01be0378071873a01d40e08091091e00f4106884f059e004c00b88d9039a074c00e809f01360654082828c80df095c0c5403d807a01bc025807101ca0302038c03d000a12ac037804b041a01c434940e59562123a038c02908d20332037c03d009601bc13982ee80df09cc01e804b172d00f601e8005026218ca01ec6330026001401e8063074d00f601e863300de0134032800500860bbc03881210da6084c28a406f800a033201ec31b007a01bc06fc0d901b7010c06e40d9800a010c09080d7820e1d9a037c013007a18cc032800500860bbc00f81210eae2ce43b4403d812217c42474005800a099406b81490062012c037800504ca00c40258065007a18ca06bc061000903160258262815f016c1f2408580c2052202ac03104ca012c03280550c6501ee264841b0995001600283c3126a0c9c196842300f6000404281b5150607f40e88b0906ca057203dc0c501b60c54091403386e2095420b8b32800b00cc018804b028e010c106800501760f0408f401188a6117c5814005802600c4019804b028e00143c682130a62004420c807b00ae2d9c319407b802600c4019878d042614c40088b390f7a012c03d808b80ae18ca03dc0f3015d001600980330062012c1fb878b1672084c3dd852f01160014079807b0c6602be0ff8b0716262cfa03dc3f7000a01ea045c3f7006200cc009878b042614bc01e804b0c6601740a4804d00f7015c2d6403d909600c2019c04309b60f0c49a83270066031453d8ab500160abc18a803d129625c2019c3c3161e010c49f8001011a0472008c04d000a00cc00885cb00f618ba008c03100960044319804d023900ce02680310096031c15e80090066182a03dc031008600cc324808b0cb900ce02680310096031c15e82a5001300cc05780090f721a7432f80d6801302bc019804300121e8c03d83c301c9002606c80330012001433a40098cbe02c4090866d07860004004817d0cfd0366057803301161f1c057812101161e141e18b0f00ba1b02019c04d00c200ca06bc67d0f4e) (ReplayFast.packedGroup 6 0x7e0028121144600141fc820b00161afc18c40178016288a009c6bf0015004600480210022004c293850f007e0484005851c802725ec090800507f2145c291803f0015004600280210012008c00980050042008c0908011000a00240108265002e007c01183f90211008e00284ed0a65008600280090416013435f800b0042008c3a281210ee1008e004804d04161afc00580210046034c013c23300ed008e39b81210ec90086002826b000a0fe400ec22d0e49005e01e8005009601fa009c3f90a1500461fc8516801702340004009800a095c0014005802e0074008800b000a004c00483a716722e6200ec017020d00260828008802f0484008c009002e00440048395017d004600881450016004400e8b7b0042008c122816500c20bbc199809707ee09e404f402380221d22010c04300220372005c011003a031c025800900420bbc1df800b07ae1284128809707ee018c2a1400b80960014008800b0a8e161a005c01100860014390800b0e4e014c060401d80260074004800b002e26dc4bb8327052500860048265002d007600e80170011007604780088023002400881490582005a008c08104e500260088021003a008c002802103ba009c00981e901760024090805900d2144a004c013004600240334023804600b4004806e805b03f4011c05f0013001401181210562008c02c80050096009c009802114f602ec09082bd005a05240e1804900e201043af863d00a600242d04071804e0a640d7800b0242001454d842504ca0fdc3ae877d00a6167c32f805d0142065403d402d80460164016804880b3012c09080050026009c06c80ba809304840028ad4805b00840f08013000a010c026839f0401008e01081dd03c6009c005809701fa0fdc00981e90e6602ec3a6819300c604e434b82f508a50086016800b002600140108121004e02ec02481ef074e0ac41098ad500462d3c0298b9480470484002804d02921fe419e81af0532117c22d82f5093e0f7c02e840d0d41008601080050b9a00840388073001601642c7804d004501ce0398021012d01ce0108071006a004c1fb80270e66014c03b802280e300842f78021004e01c4024824702ca025c1fb833304f101c60098021170d01260098021009201c4033c2ef00ce009c00580050e4e1ca438f823d0a0901c60248013004e00b405d812101ca01a60908027000a084c56a40498042017c17780270026019c02480610201017e00281210322016c0308149009a2d3a016c021005a012c002809a805b00441c480210059012600580050e4e1c7c0298586805b07a40ef85470286002c002820100922124199811b058e0384086401d87320072013c0df00430044010831b00e900860b68010803b055c081401180260044021805f002201a4010802d00e201cc0218021005a0074008820d009a009c05a82f9134a1ea41fb87aa80e7010c008878707ee1e22038c54700e901a6005804300f1017e27e87b0805b00b400e801100b2010c2d4402d803a004402183f71435008600e80110086048406e401d800a010c06b8011804209cc009802104ae00b4034801d0022002c05d82b500be01341fb87930492149a02fc005032e010c1cf83f7095100b6034801d002200b405d805f009a0a0a02fc00b0f2a1e641248528805b008400e8011041a009c1414021800a00b4010801d0022012c009854700e100b6034801d0022002c03980130e5e1cc4124850700be00b4026808480e7048400e4069802600443cd83f70f3900760798011802200145cc8121002201a400e806705de01cc286804d015101ce11f833300c61a52034c01d002201a40488075010e01cc0318958810f019c3dd83f70f7901a62a3801d802200742dc83f70b75004600e801100d20ee400e801100d209140b28333010e018c2b9408787ee018c2b84069800a167c0028b4c802300440348547010e02ec12280050962059421c845506660cb404f809100ea086456a82b102ce2a141f6893d0072078c14a80a513b6027204fcb3901f9021e2a380bb0022064c0348245153a05942a380bb010e0b0c1688330810f29a425884550272078c5a2840480e7295c021833313aa0b141638195061e0b54039827080d3004403480050a8e02ec59c808705de0d8c39440878a8e02ec002824500ea0134055827b10c60f1c237809f0a3612544ad8167019101a60088547024202ec0c9806701ee0bbc03a804d066d00b60168b7a802300740058011009601a404385470b1d021e122800b041a021c0a48027168616f40a1855502ea206c12784d503de11242ae40878016001402f85470b3901a6008801d0016151c2db4011801600740088087017601a459c800b0bad01a612283db012201d4051881d043201a40b380f7096208fc0c7843908aa0cb401c8a85014a078c0ef89db13c6263c04e40a3801616fa034c00b029900460058005172a002c03380110f810076107800b000a015c029801d014601d403480af00b21dd2057c053041e002c00280590ef609f41e3876a80d301a40058043073e1aec1fb86b88147095c00e40878fae0fdc3ec401d810e014c005874f00a60072043c05300160014025812101762ce43ba405380b6016402b800500a6028c043827f05920854237847900b201a410780ab000a05f415882c705ca0b5c168800b1552)) (q (ReplayFast.packedGroup 5 0x6410f4007802600a4016801100660cec0028025000e0032019c011006600940038031028e00bc5b380468067004401988ed026d00ce0198025000e02c40178047148212140ff8025000e2c9414f883512860aca019c025000e082435f802f008e07fc4c4402f800a03fc114402d8026089c0018005096613da009c029000a0f0c5878a3f000a01441058012805313b400f4001853a0002013c021004e00b419d8028804f00cc1e08029004e0b2c056837b005a00c40258065022e03e2013c03306f600c401480270022082401a802f07d20fe43f384c6806b00cc1e08031025e00a2019c005005a00a45878094805b00a40138011006a0f0c04c8b0f000a01f42694029800a009c008803500520f0c04c8b0f012500a60028029005a28cc02a89f8805b00145198005004e0044104839711d200b413d84f8805b00b40028027002200a4018802f07d208441218825005603c2017c16111d500b6018802902c223ac0028027002208241cb88e909f20a541f4848304220854134806104860b24192806509d200cc023802b120e088a014c00501de00c2013c0050062012c11a802d004e091c0188161005e257c4ff88d508ee11fc19f8433089a10ac01d830d026a052c18581f9040600a2017c031005a009c01c844f061a078c017887d121900be123802f04220cfc227830d03c60584183887d029620c422b822f059a121c21e808300d900e61238031004e00b40178211067e0adc0b08479086a116411580890076052c172830706aa03ac09680cf03de00e4208836a8073001426680e7099d00be0b0824708de11d423c843508b21154115803b02960c3409a830706aa02cc06781f90822080c176846b03c900b60138247006200b441c8161127620ec2378355086a116401d8aab02960c2406781f9040a104417681f308621232016c0050062012c11a40278062012c0168027048e124441c816112760b9c41d83b708de11e421a8459011200ec01c8aab029607e415c806b040a07cc053842d08cd00b6018802d057e2784486847703de113447e830c805b00c4025802781760f0406381bf011a0fec47180fb00ca1c12011c3fb005d00860028a22803b09b400280c2802308e400287a480070044001801d000a007c026800c803f001416f401d800a28ca008c3f90021005e002804b028e03e44a380e28023000c276804d069e0014006c05b0171000e008800d0006048400e84ed000a048410586bf002d0076002820b0ee2004c2994003800a000c3a280210a65000e001803d09d9000e00280310006009a006c01f07f2001418c800500620134553800d00060072010c9730005) (q (ReplayFast.packedGroup 4 0x5c131805b090a20d426c855f03de035200bc03f00020cea009c0130061003e0188209001e1fa4009c3fb00890046010815b0005002e0108003006200fc000804b001618cc0ad8005090a26a442f803100960cac4e4883503c607bc477801e8017000c0058a55002a00ba005c05d000a122a001c0210006004c10380cb0722006400580cb0362001425d400b89a60184018801100ba1ab441a81ef07f61f144a987c6800700840018013000a00fc005820700220e4400c8017004a0cec3dc4017802200c402580bb02c2009c0058065002d009601480310096081c1c8801901760584013803f00160094016800503362d5a016c031007e002c0b0820707220064056818903562aac22f843707f600b2014c0050062012c1038391003202ec0b08027007e002c012837b01f200a40f08183006600d40328b56806b098c2d74033802a0dda014c031007e081c1c88019015a002c1bd804b0176058401380f9004a07bc0a5845f08ae019421b844d0052077c0c1833b005b00142d58acb002a19c44f680a5006d00a60f181db026606cc5164027804e00c2012c0310096006405d8161004a0dec02b80f9004f272441a81e303de06cc0a58a7708ae063c2268132804b00c40258b0f01150066002804e80270014003c4c30042009c003400d8216) (ReplayFast.packedGroup 2 0x100120072000c121000a001c0108003001600c40118005000600840058011002600fc000800d00360cec018803f00020312006c0030042295400a800b002200c4025803f0002003452a8015001e00c4025803f005602b400083fb0282))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18339 : (runProg 6 (evenMask 217) (s18339,get4 s18339 0) p18339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h73 h88 h89 h104 h122 h123 h125
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u24 := (R u88 Z1201 88)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u95 := (R u96 (R u88 Z1645 88) 96)
  have u94 := (R u96 (R u88 Z1649 88) 96)
  have u92 := (R u96 (R u88 Z1652 88) 96)
  have u80 := (R u96 (R u88 Z1655 88) 96)
  have u128 := (R u96 (R u88 Z1656 88) 96)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s18339 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1516 u94 94) u95 95) u125 125),(R u122 (R Z2994 u121 121) 122),(R Z7116 u123 123)⟩,⟨Z300,Z1955,Z3665,(R (R Z7397 u123 123) u125 125)⟩,⟨(R u5 Z620 5),(R Z2239 u123 123),(R Z6804 u123 123),Z7542⟩,⟨Z1070,(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6955,(R Z7683 u123 123)⟩⟩,⟨⟨(R u65 Z116 65),Z1761,Z3222,(R Z7162 u125 125)⟩,⟨(R Z350 u69 69),Z2017,Z3823,(R Z7432 u123 123)⟩,⟨Z761,(R u112 Z2287 112),Z6840,Z7569⟩,⟨Z1131,(R Z2626 u123 123),(R Z6981 u125 125),(R Z7774 u123 123)⟩⟩,⟨⟨Z179,Z1817,Z3422,(R Z7255 u123 123)⟩,⟨(R Z506 u73 73),Z2110,Z5323,(R (R Z7488 u123 123) u125 125)⟩,⟨(R Z932 u81 81),(R u112 Z2375 112),(R (R Z6883 u123 123) u125 125),(R Z7610 u123 123)⟩,⟨Z1193,(R u113 Z2720 113),(R (R Z7036 u123 123) u125 125),(R Z7811 u125 125)⟩⟩,⟨⟨(R u5 (R u1 Z207 1) 5),(R Z1869 u104 104),Z3506,(R Z7306 u125 125)⟩,⟨Z557,(R u122 Z2179 122),(R Z6746 u123 123),Z7522⟩,⟨Z992,(R u112 Z2433 112),Z6932,Z7652⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z2834,Z7087,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 (R u65 Z1701 65) 113),(R u57 Z3002 57),(R Z7135 u123 123)⟩,⟨Z310,Z1959,Z3719,Z7405⟩,⟨Z660,(R u48 Z2249 48),Z6810,Z7547⟩,⟨(R (R Z1091 u69 69) u81 81),(R u113 Z2552 113),Z6961,(R Z7740 u125 125)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1788 u3 3) u33 33) u51 51),(R u48 (R u32 Z3283 32) 48),(R Z7169 u125 125)⟩,⟨Z380,Z2021,Z3866,(R Z7459 u123 123)⟩,⟨(R (R Z774 u80 80) u95 95),Z2328,(R Z6847 u125 125),Z7574⟩,⟨(R Z1146 u94 94),(R (R Z2652 u50 50) u51 51),(R Z7008 u125 125),(R Z7785 u123 123)⟩⟩,⟨⟨Z188,Z1828,Z3430,(R Z7264 u125 125)⟩,⟨(R Z510 u73 73),Z2136,Z5564,Z7494⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 Z2385 112),Z6889,(R Z7621 u123 123)⟩,⟨(R u96 (R u88 Z1235 88) 96),Z2750,(R Z7051 u123 123),(R Z7821 u123 123)⟩⟩,⟨⟨Z247,(R (R Z1892 u33 33) u53 53),Z3579,Z7336⟩,⟨(R Z564 u73 73),Z2204,Z6765,Z7526⟩,⟨(R u88 Z1016 88),(R u112 Z2437 112),Z6937,Z7661⟩,⟨(R u122 (R u89 Z1342 89) 122),Z2838,Z7091,(R u122 (R u89 Z1342 89) 122)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z1735 u2 2) u33 33) u50 50),(R u57 Z3015 57),(R Z7144 u125 125)⟩,⟨Z320,(R Z1974 u104 104),Z3760,(R Z7410 u125 125)⟩,⟨(R (R Z670 u69 69) u73 73),(R u112 Z2273 112),(R Z6817 u125 125),(R Z7555 u123 123)⟩,⟨Z1101,(R u122 (R u113 Z2556 113) 122),(R Z6969 u123 123),(R Z7753 u125 125)⟩⟩,⟨⟨(R u65 Z130 65),Z1797,Z3339,(R Z7200 u123 123)⟩,⟨Z459,(R Z2026 u104 104),Z4927,(R Z7472 u123 123)⟩,⟨Z883,Z2336,(R Z6862 u125 125),Z7592⟩,⟨(R u88 Z1175 88),Z2677,Z7017,(R Z7792 u123 123)⟩⟩,⟨⟨Z192,Z1848,Z3491,Z7274⟩,⟨Z531,(R u122 Z2165 122),Z6716,Z7503⟩,⟨Z971,(R u112 Z2389 112),(R Z6900 u125 125),(R Z7628 u123 123)⟩,⟨(R u96 (R u88 Z1242 88) 96),Z2774,(R Z7066 u123 123),(R Z7828 u123 123)⟩⟩,⟨⟨Z288,(R Z1919 u69 69),Z3635,Z7370⟩,⟨Z593,Z2219,(R Z6792 u125 125),Z7531⟩,⟨(R u88 Z1022 88),(R u112 Z2477 112),(R Z6944 u123 123),(R Z7671 u123 123)⟩,⟨Z1380,(R u88 Z2873 88),Z7099,Z1380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1751,(R (R (R Z3103 u92 92) u123 123) u128 128),(R Z7151 u125 125)⟩,⟨Z336,Z1996,Z3799,(R Z7422 u125 125)⟩,⟨(R (R Z721 u80 80) u94 94),(R u112 Z2280 112),Z6823,(R Z7562 u123 123)⟩,⟨(R u88 Z1122 88),(R u113 Z2605 113),Z6974,(R Z7762 u125 125)⟩⟩,⟨⟨(R (R Z164 u2 2) u3 3),Z1812,Z3359,(R Z7226 u125 125)⟩,⟨Z500,(R u48 Z2039 48),Z4965,(R Z7481 u123 123)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z2345 u125 125),(R Z6872 u123 123),(R Z7604 u125 125)⟩,⟨(R u88 Z1181 88),(R u113 Z2708 113),(R Z7025 u123 123),(R Z7802 u125 125)⟩⟩,⟨⟨(R u5 (R u1 Z200 1) 5),Z1858,Z3500,(R Z7286 u125 125)⟩,⟨Z546,(R u122 Z2170 122),(R Z6730 u125 125),Z7507⟩,⟨(R Z985 u81 81),(R u112 Z2429 112),(R Z6916 u125 125),Z7647⟩,⟨(R u88 Z1250 88),Z2796,(R Z7080 u123 123),(R Z7836 u125 125)⟩⟩,⟨⟨(R Z295 u69 69),Z1924,Z3644,Z7378⟩,⟨(R (R Z614 u80 80) u92 92),Z2230,Z6799,(R Z7538 u125 125)⟩,⟨(R Z1039 u92 92),(R u113 Z2509 113),Z6949,(R Z7677 u125 125)⟩,⟨(R u32 Z1419 32),(R u57 (R u49 Z2907 49) 57),Z7110,(R u32 Z1419 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u32 Z1530 32),(R u122 (R Z2995 u121 121) 122),(R Z7117 u125 125)⟩,⟨(R u5 Z304 5),Z1956,Z3668,Z7399⟩,⟨Z647,(R Z2240 u123 123),(R Z6805 u125 125),(R Z7544 u123 123)⟩,⟨Z1077,(R u113 Z2549 113),(R Z6957 u123 123),(R Z7684 u125 125)⟩⟩,⟨⟨(R u65 Z117 65),Z1762,(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128),(R Z7165 u123 123)⟩,⟨(R Z352 u69 69),Z2018,Z3854,(R Z7433 u125 125)⟩,⟨Z765,Z2292,Z6841,Z7570⟩,⟨(R u88 Z1133 88),Z2628,(R Z6999 u123 123),(R Z7775 u125 125)⟩⟩,⟨⟨Z180,Z1818,Z3424,(R Z7256 u125 125)⟩,⟨(R Z507 u73 73),(R (R Z2133 u73 73) u121 121),Z5330,Z7489⟩,⟨(R Z933 u81 81),(R u112 Z2376 112),Z6886,(R Z7611 u125 125)⟩,⟨(R Z1200 u95 95),(R u113 Z2726 113),Z7041,(R Z7813 u123 123)⟩⟩,⟨⟨(R u5 (R u1 Z211 1) 5),(R Z1870 u104 104),Z3524,Z7316⟩,⟨(R Z559 u73 73),(R u122 Z2182 122),(R Z6747 u125 125),Z7523⟩,⟨Z993,(R u112 Z2434 112),Z6933,Z7653⟩,⟨Z1307,Z2835,Z7088,Z1307⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 (R u65 Z1704 65) 113),(R u57 Z3003 57),(R Z7136 u125 125)⟩,⟨(R u5 Z314 5),Z1960,Z3722,Z7406⟩,⟨(R (R Z665 u69 69) u73 73),(R u48 Z2255 48),Z6811,Z7548⟩,⟨(R (R Z1093 u69 69) u81 81),(R u122 (R u113 Z2553 113) 122),Z6963,(R Z7746 u123 123)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1789 u3 3) u33 33) u51 51),Z3328,(R (R Z7172 u123 123) u125 125)⟩,⟨(R u88 Z382 88),Z2022,Z3868,(R Z7460 u125 125)⟩,⟨(R (R Z775 u80 80) u95 95),Z2330,(R Z6854 u123 123),(R Z7576 u123 123)⟩,⟨Z1148,Z2662,Z7009,(R Z7786 u125 125)⟩⟩,⟨⟨Z189,Z1834,Z3437,(R Z7270 u123 123)⟩,⟨Z512,Z2145,Z5565,(R Z7499 u123 123)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 Z2386 112),Z6893,(R Z7622 u125 125)⟩,⟨(R u96 (R u88 Z1236 88) 96),(R (R Z2757 u50 50) u53 53),(R Z7052 u125 125),(R Z7822 u125 125)⟩⟩,⟨⟨(R u5 Z250 5),Z1899,Z3613,(R Z7341 u123 123)⟩,⟨Z565,Z2209,Z6769,Z7527⟩,⟨Z1018,(R u48 Z2471 48),Z6939,Z7662⟩,⟨(R u122 (R u89 Z1343 89) 122),Z2839,(R Z7093 u123 123),(R u122 (R u89 Z1343 89) 122)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z1736 u2 2) u33 33) u50 50),Z3052,Z7145⟩,⟨Z331,(R Z1976 u104 104),Z3763,Z7411⟩,⟨Z702,(R u112 Z2274 112),Z6819,(R Z7556 u125 125)⟩,⟨Z1102,(R u122 (R u113 Z2557 113) 122),(R Z6970 u125 125),(R Z7757 u123 123)⟩⟩,⟨⟨Z139,Z1798,Z3351,(R Z7201 u125 125)⟩,⟨Z475,(R Z2027 u104 104),Z4942,(R Z7473 u125 125)⟩,⟨(R (R Z904 u2 2) u17 17),Z2339,(R Z6867 u123 123),(R Z7595 u123 123)⟩,⟨(R u88 Z1177 88),Z2678,(R Z7020 u123 123),(R Z7793 u125 125)⟩⟩,⟨⟨Z193,Z1852,Z3495,(R Z7276 u123 123)⟩,⟨(R (R Z533 u3 3) u9 9),Z2166,Z6717,Z7504⟩,⟨Z980,(R u112 Z2390 112),Z6903,(R Z7629 u125 125)⟩,⟨(R u96 (R u88 Z1244 88) 96),Z2783,(R Z7067 u125 125),(R Z7829 u125 125)⟩⟩,⟨⟨Z291,(R Z1920 u69 69),Z3639,(R Z7375 u123 123)⟩,⟨Z600,Z2224,Z6796,Z7532⟩,⟨Z1025,(R (R u112 (R (R Z2487 u80 80) u104 104) 112) u128 128),(R Z6945 u125 125),(R Z7672 u125 125)⟩,⟨(R Z1383 u25 25),(R u88 Z2879 88),(R Z7105 u123 123),(R Z1383 u25 25)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1756,(R u57 Z3106 57),(R Z7156 u123 123)⟩,⟨(R Z347 u69 69),Z2014,Z3800,Z7424⟩,⟨(R (R Z723 u80 80) u94 94),(R u112 Z2281 112),Z6825,(R Z7563 u125 125)⟩,⟨(R u88 Z1124 88),(R u113 Z2613 113),Z6975,(R Z7764 u123 123)⟩⟩,⟨⟨(R (R Z165 u2 2) u3 3),Z1813,Z3395,(R Z7236 u123 123)⟩,⟨Z502,(R u48 Z2045 48),Z5198,(R Z7482 u125 125)⟩,⟨Z923,(R Z2346 u125 125),(R Z6873 u125 125),Z7605⟩,⟨Z1186,(R u113 Z2713 113),(R Z7026 u125 125),(R Z7806 u123 123)⟩⟩,⟨⟨(R u5 (R u1 Z201 1) 5),Z1860,Z3501,(R Z7289 u125 125)⟩,⟨Z548,Z2171,Z6734,Z7508⟩,⟨(R Z986 u81 81),(R u112 Z2430 112),Z6918,Z7648⟩,⟨(R u89 Z1281 89),Z2807,(R Z7081 u125 125),(R (R Z7842 u123 123) u125 125)⟩⟩,⟨⟨(R Z296 u69 69),Z1930,Z3645,(R Z7381 u123 123)⟩,⟨(R (R Z616 u80 80) u92 92),Z2233,Z6800,Z7539⟩,⟨Z1042,(R u113 Z2511 113),Z6951,Z7678⟩,⟨(R u32 Z1432 32),(R u57 (R u49 Z2910 49) 57),Z7112,(R u32 Z1432 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u32 Z1577 32),(R u122 (R Z2996 u121 121) 122),Z7132⟩,⟨Z308,Z1957,Z3713,Z7401⟩,⟨Z648,(R Z2241 u123 123),Z6806,(R Z7545 u125 125)⟩,⟨Z1083,(R u122 (R u113 Z2550 113) 122),(R Z6958 u125 125),(R (R Z7687 u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z118 65),Z1763,(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z7166 u125 125)⟩,⟨Z353,Z2019,Z3861,(R Z7451 u123 123)⟩,⟨(R (R Z771 u80 80) u95 95),Z2295,Z6842,Z7571⟩,⟨(R u88 Z1134 88),(R (R Z2650 u50 50) u51 51),(R Z7000 u125 125),(R Z7780 u123 123)⟩⟩,⟨⟨Z182,Z1821,Z3427,Z7261⟩,⟨(R Z508 u73 73),(R (R Z2134 u73 73) u121 121),Z5378,Z7491⟩,⟨(R Z934 u81 81),(R u112 Z2377 112),Z6887,(R Z7616 u123 123)⟩,⟨(R u96 (R u88 Z1229 88) 96),(R Z2731 u125 125),Z7043,(R Z7814 u125 125)⟩⟩,⟨⟨(R u5 (R u1 Z212 1) 5),Z1871,Z3569,(R Z7319 u125 125)⟩,⟨(R Z560 u73 73),Z2189,(R Z6762 u123 123),Z7524⟩,⟨Z999,(R u112 Z2435 112),Z6934,(R Z7658 u123 123)⟩,⟨(R (R Z1330 u25 25) u58 58),Z2836,Z7089,(R (R Z1330 u25 25) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u113 (R u65 Z1705 65) 113),(R u57 Z3011 57),Z7138⟩,⟨(R u5 Z315 5),(R Z1971 u104 104),Z3724,Z7407⟩,⟨(R (R Z666 u69 69) u73 73),(R u48 Z2261 48),Z6812,(R Z7550 u123 123)⟩,⟨(R (R Z1094 u69 69) u81 81),(R u113 Z2554 113),Z6964,(R Z7747 u125 125)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1791 u3 3) u33 33) u51 51),Z3335,(R Z7186 u123 123)⟩,⟨(R u88 Z385 88),(R Z2024 u104 104),Z4789,(R Z7466 u123 123)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2332,(R Z6855 u125 125),(R Z7577 u125 125)⟩,⟨Z1161,Z2675,(R Z7014 u123 123),(R Z7789 u123 123)⟩⟩,⟨⟨Z190,Z1846,Z3488,(R Z7271 u125 125)⟩,⟨Z518,(R Z2159 u58 58),Z6143,(R Z7500 u125 125)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 Z2387 112),Z6896,(R Z7625 u123 123)⟩,⟨(R u96 (R u88 Z1238 88) 96),Z2768,Z7055,(R Z7825 u123 123)⟩⟩,⟨⟨(R u5 Z251 5),Z1900,Z3632,(R Z7342 u125 125)⟩,⟨Z567,Z2212,Z6772,(R Z7529 u123 123)⟩,⟨Z1019,(R u112 Z2472 112),Z6941,(R Z7665 u123 123)⟩,⟨(R u122 Z1353 122),Z2841,(R Z7094 u125 125),(R u122 Z1353 122)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z3075 u58 58),Z7148⟩,⟨Z333,Z1977,Z3793,Z7417⟩,⟨Z706,(R u112 Z2275 112),Z6821,(R Z7559 u123 123)⟩,⟨Z1105,(R u113 Z2602 113),Z6972,(R Z7758 u125 125)⟩⟩,⟨⟨Z141,Z1799,Z3352,Z7211⟩,⟨(R (R Z483 u2 2) u9 9),(R Z2028 u104 104),Z4951,(R Z7477 u123 123)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z2342 u125 125),(R Z6868 u125 125),(R Z7596 u125 125)⟩,⟨(R u88 Z1178 88),Z2679,(R Z7021 u125 125),(R (R Z7796 u123 123) u125 125)⟩⟩,⟨⟨(R u5 (R u1 Z195 1) 5),Z1853,Z3496,(R Z7277 u125 125)⟩,⟨(R (R Z536 u3 3) u9 9),Z2167,Z6726,Z7505⟩,⟨(R Z983 u81 81),(R u48 Z2406 48),Z6912,(R (R Z7632 u123 123) u125 125)⟩,⟨(R u96 (R u88 Z1245 88) 96),Z2785,Z7068,(R (R Z7832 u123 123) u125 125)⟩⟩,⟨⟨Z293,(R Z1922 u69 69),Z3641,(R Z7376 u125 125)⟩,⟨(R (R Z612 u80 80) u92 92),Z2226,Z6797,Z7535⟩,⟨(R u88 Z1027 88),(R u113 Z2506 113),Z6946,Z7673⟩,⟨(R u89 Z1400 89),(R (R Z2887 u104 104) u128 128),(R Z7106 u125 125),(R u89 Z1400 89)⟩⟩⟩,⟨⟨⟨Z87,Z1759,(R u122 Z3201 122),(R Z7157 u125 125)⟩,⟨(R Z348 u69 69),Z2015,Z3813,Z7425⟩,⟨Z724,(R u112 Z2285 112),(R Z6827 u123 123),(R (R Z7566 u123 123) u125 125)⟩,⟨(R u88 Z1125 88),(R u113 Z2614 113),Z6977,(R Z7765 u125 125)⟩⟩,⟨⟨Z172,Z1814,Z3399,(R Z7237 u125 125)⟩,⟨Z503,Z2083,Z5291,(R Z7484 u123 123)⟩,⟨(R Z930 u81 81),(R Z2347 u125 125),(R Z6876 u123 123),Z7606⟩,⟨Z1187,(R u113 Z2714 113),(R Z7029 u123 123),(R Z7807 u125 125)⟩⟩,⟨⟨(R u5 (R u1 Z205 1) 5),(R Z1866 u104 104),Z3503,(R (R Z7292 u123 123) u125 125)⟩,⟨Z555,(R u122 Z2172 122),Z6736,(R Z7510 u123 123)⟩,⟨(R Z988 u81 81),(R u112 Z2431 112),Z6927,(R Z7650 u123 123)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R Z2810 u51 51) u53 53),Z7083,(R (R Z7848 u123 123) u125 125)⟩⟩,⟨⟨(R Z297 u69 69),Z1931,Z3649,(R Z7382 u125 125)⟩,⟨(R (R Z617 u80 80) u92 92),(R Z2236 u123 123),Z6801,Z7540⟩,⟨(R u5 Z1045 5),(R u113 Z2513 113),Z6952,(R Z7680 u123 123)⟩,⟨Z1466,(R u122 Z2988 122),Z7113,Z1466⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R u113 (R u65 Z1695 65) 113),(R u122 (R Z2997 u121 121) 122),Z7133⟩,⟨Z309,Z1958,Z3715,Z7404⟩,⟨Z654,(R u48 Z2243 48),Z6808,Z7546⟩,⟨(R (R Z1089 u69 69) u81 81),(R u113 Z2551 113),Z6959,(R Z7739 u123 123)⟩⟩,⟨⟨(R u65 Z125 65),Z1765,(R (R (R Z3262 u95 95) u123 123) u128 128),(R Z7168 u123 123)⟩,⟨(R Z377 u24 24),Z2020,Z3863,(R Z7452 u125 125)⟩,⟨(R (R Z773 u80 80) u95 95),Z2326,(R Z6846 u123 123),Z7573⟩,⟨(R u88 Z1137 88),(R (R Z2651 u50 50) u51 51),(R Z7007 u123 123),(R Z7781 u125 125)⟩⟩,⟨⟨Z186,Z1822,Z3428,(R Z7263 u123 123)⟩,⟨(R Z509 u73 73),(R (R Z2135 u73 73) u121 121),Z5381,Z7492⟩,⟨Z936,(R u112 Z2378 112),Z6888,(R Z7617 u125 125)⟩,⟨(R u96 (R u88 Z1232 88) 96),Z2734,Z7046,(R (R Z7817 u123 123) u125 125)⟩⟩,⟨⟨(R u5 (R u1 Z213 1) 5),(R u5 Z1875 5),Z3577,(R Z7331 u125 125)⟩,⟨(R Z562 u73 73),Z2203,(R Z6763 u125 125),Z7525⟩,⟨Z1005,(R u112 Z2436 112),Z6936,(R Z7659 u125 125)⟩,⟨(R u89 Z1341 89),Z2837,Z7090,(R u89 Z1341 89)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1712,(R u57 Z3012 57),(R Z7143 u123 123)⟩,⟨(R u5 Z316 5),(R Z1972 u104 104),Z3756,(R Z7409 u123 123)⟩,⟨(R (R Z669 u69 69) u73 73),(R u112 Z2269 112),(R Z6816 u123 123),(R Z7551 u125 125)⟩,⟨Z1095,(R u113 Z2555 113),Z6966,(R Z7752 u123 123)⟩⟩,⟨⟨(R u65 Z129 65),Z1796,Z3337,(R Z7187 u125 125)⟩,⟨(R u88 Z391 88),(R Z2025 u104 104),Z4911,(R Z7467 u125 125)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2334,(R Z6861 u123 123),Z7591⟩,⟨Z1167,Z2676,(R Z7015 u125 125),(R Z7790 u125 125)⟩⟩,⟨⟨Z191,Z1847,Z3489,Z7273⟩,⟨Z522,Z2164,Z6267,Z7502⟩,⟨Z967,(R u112 Z2388 112),(R Z6899 u123 123),(R Z7626 u125 125)⟩,⟨(R u96 (R u88 Z1241 88) 96),Z2769,Z7058,(R Z7826 u125 125)⟩⟩,⟨⟨Z284,Z1905,Z3633,Z7354⟩,⟨Z588,Z2217,(R Z6791 u123 123),(R Z7530 u125 125)⟩,⟨(R u88 Z1021 88),(R u112 Z2473 112),Z6942,(R Z7666 u125 125)⟩,⟨Z1360,(R u88 Z2870 88),Z7095,Z1360⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1749,(R u122 Z3092 122),(R Z7150 u123 123)⟩,⟨Z335,Z1989,Z3794,(R Z7421 u123 123)⟩,⟨(R (R Z720 u80 80) u94 94),(R u112 Z2279 112),Z6822,(R Z7560 u125 125)⟩,⟨Z1114,(R u113 Z2604 113),Z6973,(R Z7761 u123 123)⟩⟩,⟨⟨(R (R Z162 u2 2) u3 3),Z1809,Z3357,(R Z7214 u125 125)⟩,⟨Z497,(R u48 Z2032 48),Z4960,(R Z7478 u125 125)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z2344 u125 125),Z6869,(R Z7603 u123 123)⟩,⟨(R u88 Z1180 88),Z2680,Z7022,(R Z7801 u123 123)⟩⟩,⟨⟨(R u5 (R u1 Z199 1) 5),Z1854,Z3498,(R Z7282 u125 125)⟩,⟨(R (R Z538 u3 3) u9 9),(R u122 Z2168 122),(R Z6729 u123 123),Z7506⟩,⟨(R Z984 u81 81),(R u112 Z2428 112),(R Z6915 u123 123),Z7644⟩,⟨(R u96 (R u88 Z1247 88) 96),Z2787,Z7069,(R Z7835 u123 123)⟩⟩,⟨⟨(R Z294 u69 69),(R Z1923 u69 69),Z3642,Z7377⟩,⟨(R Z613 u80 80),Z2228,Z6798,(R Z7537 u123 123)⟩,⟨(R u88 Z1028 88),(R u113 Z2507 113),Z6947,(R Z7676 u123 123)⟩,⟨(R (R (R Z1411 u92 92) u95 95) u123 123),(R u57 (R u49 Z2904 49) 57),Z7108,(R (R (R Z1411 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1760,(R (R (R Z3208 u94 94) u125 125) u128 128),(R Z7161 u123 123)⟩,⟨(R Z349 u69 69),Z2016,Z3821,Z7429⟩,⟨Z735,(R u112 Z2286 112),(R Z6828 u125 125),Z7568⟩,⟨Z1128,(R u113 Z2617 113),(R Z6980 u123 123),(R (R Z7768 u123 123) u125 125)⟩⟩,⟨⟨Z176,Z1815,Z3413,Z7253⟩,⟨Z504,(R u57 Z2086 57),Z5317,(R Z7485 u125 125)⟩,⟨(R Z931 u81 81),(R u48 Z2359 48),(R Z6877 u125 125),Z7608⟩,⟨Z1190,(R u113 Z2719 113),(R Z7030 u125 125),(R Z7810 u123 123)⟩⟩,⟨⟨(R u5 (R u1 Z206 1) 5),(R Z1867 u104 104),Z3505,(R Z7305 u123 123)⟩,⟨Z556,(R u122 Z2176 122),Z6738,(R Z7511 u125 125)⟩,⟨Z989,(R u112 Z2432 112),(R Z6931 u125 125),(R Z7651 u125 125)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R Z2813 u51 51) u53 53),Z7085,(R (R Z7851 u123 123) u125 125)⟩⟩,⟨⟨(R Z298 u69 69),Z1943,Z3651,(R Z7387 u125 125)⟩,⟨Z618,(R Z2238 u123 123),Z6802,Z7541⟩,⟨(R (R Z1064 u17 17) u53 53),(R u113 Z2516 113),Z6953,(R Z7681 u125 125)⟩,⟨(R u89 Z1509 89),(R u122 (R Z2993 u121 121) 122),Z7114,(R u89 Z1509 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18339 ok18339)
