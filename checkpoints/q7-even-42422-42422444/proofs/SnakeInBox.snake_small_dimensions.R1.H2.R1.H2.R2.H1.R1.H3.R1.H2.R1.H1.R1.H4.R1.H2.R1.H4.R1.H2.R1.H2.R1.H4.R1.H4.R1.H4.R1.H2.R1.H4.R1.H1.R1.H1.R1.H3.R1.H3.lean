import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s35580 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 3514795) (lf 7748515301152875118618) (lf 1171593)) (node (lf 3288719377) (lf 9372062982216054931510) (lf 3288719377) (lf 3288719377)) (node (lf 122609439694991) (lf 115459526328402) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372026984762365821102) (lf 6125012664882062114830) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 11745239183) (lf 7822131139562495524888) (lf 9224263839749136498724) (lf 11745239183)) (node (lf 105015642742935) (lf 1157503178686709768) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003799) (lf 738665108498317320) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372058511608756486326) (lf 9076689875064563744782) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 6107160603) (lf 6862963501421172195358) (lf 9003083055948826001446) (lf 6107160603)) (node (lf 12684992669) (lf 141298384551956) (lf 12684992669) (lf 12684992669)) (node (lf 138003407790235) (lf 76968632680460) (lf 138003407790235) (lf 138003407790235)) (node (lf 140203773386943) (lf 1098986069003108372) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12080971941) (lf 9372080991117006307372) (lf 945853785531105330) (lf 12080971941)) (node (lf 15503843527) (lf 1157559255793827878) (lf 15503843527) (lf 15503843527)) (node (lf 1925351) (lf 7231925394598193938444) (lf 1925351) (lf 1925351)) (node (lf 3457321) (lf 7748515298953851863062) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1188972293469110281) (lf 3375481) (lf 9076743924857162055706) (lf 1188972293469110281)) (node (lf 1466419) (lf 9298140900131284402234) (lf 1466419) (lf 1466419)) (node (lf 7583965201) (lf 1126030759531855982) (lf 7583965201) (lf 7583965201)) (node (lf 16577880243) (lf 7453223274187839537166) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907429036952849072140) (lf 9371909843336049639448) (lf 9003083054849314373668) (lf 82209907429036952849072140)) (node (lf 8120639513) (lf 1157559253780561928) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571270) (lf 945830694041763848) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827243499579) (lf 9076870019049658892302) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 51129237069837) (lf 7527109338470707314718) (lf 1071964470836232234) (lf 51129237069837)) (node (lf 17114325179) (lf 909815645481811990) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 9002686724887965515788) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 6567734527049943171094) (lf 3219847) (lf 3219847))) (node (node (lf 10920724719606218129416) (lf 9371864819434403758126) (lf 9002920942854914785348) (lf 10920724719606218129416)) (node (lf 13490495625) (lf 17247862826) (lf 13490495625) (lf 13490495625)) (node (lf 16040911015) (lf 9224254819355742208012) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 8781596017478249103382) (lf 3359031) (lf 3359031)))) (node (node (node (lf 352271) (lf 3539325) (lf 9076545771971115532324) (lf 352271)) (node (lf 29140480991253) (lf 9372062994310682837068) (lf 29140480991253) (lf 29140480991253)) (node (lf 185823505596499) (lf 7453115184498247565320) (lf 185823505596499) (lf 185823505596499)) (node (lf 134706483601589) (lf 9076545759876487626766) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1237015) (lf 9150296715071022415900) (lf 7453286337776762372134) (lf 1237015)) (node (lf 67623924949019) (lf 1157540562351046668) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885015) (lf 7453376393276635529224) (lf 16711885015) (lf 16711885015)) (node (lf 9372076526007534436538) (lf 84669643309076) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 52228882882575) (lf 9371909846634584522782) (lf 115455969345578) (lf 52228882882575)) (node (lf 1564849) (lf 1157533966220705818) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 6125057699778824273932) (lf 14967070927) (lf 14967070927)) (node (lf 3490065) (lf 9002749780780306956310) (lf 3490065) (lf 3490065))) (node (node (lf 59926672416811) (lf 9372062977818008420398) (lf 909835983628353606) (lf 59926672416811)) (node (lf 59928551710789) (lf 1157536168062566468) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846282987) (lf 1071933684510982156) (lf 16846282987) (lf 16846282987)) (node (lf 3260743) (lf 738675008532152346) (lf 3260743) (lf 3260743)))) (node (node (node (lf 112160656195725) (lf 7896026197850478526480) (lf 801730900873592868) (lf 112160656195725)) (node (lf 1499191) (lf 9372026971011221946454) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 8781289765007005958152) (lf 119311307530437) (lf 119311307530437)) (node (lf 1684415537855774774) (lf 801718806245687310) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 13745439023113) (lf 9150422815860589019164) (lf 8781541983078813581350) (lf 13745439023113)) (node (lf 4094124085) (lf 1157532865903755278) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357895706) (lf 5682236762817187397644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69827243729007) (lf 108856349114388) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1318945) (lf 7600842279266732589100) (lf 882803390747803698) (lf 1318945)) (node (lf 5704851525) (lf 1157560355171254308) (lf 5704851525) (lf 5704851525)) (node (lf 106390194915959185433296928) (lf 7453232280287582666764) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440925) (lf 891795194289405974) (lf 3440925) (lf 3440925))) (node (node (lf 34637770743847) (lf 7896107283534492270646) (lf 1071967769371443274) (lf 34637770743847)) (node (lf 61028331806791) (lf 1098987171535028294) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826438094895) (lf 1098956382188765198) (lf 69826438094895) (lf 69826438094895)) (node (lf 3277139) (lf 945840589646413850) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1237135) (lf 3375473) (lf 9224254827052323602458) (lf 1237135)) (node (lf 3288670225) (lf 9298077849736501100602) (lf 3288670225) (lf 3288670225)) (node (lf 131406606491791) (lf 1157560358258262098) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577380161132323242032) (lf 7305604285601620901902) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 13892837519) (lf 7600842268271616311320) (lf 9002920925262728740900) (lf 13892837519)) (node (lf 7010591510958326464662) (lf 747686057956655112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415315) (lf 738665112927502344) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528070710125068344) (lf 9002920913168100835342) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 120407194837147) (lf 7600842271570151194654) (lf 891810587452260394) (lf 120407194837147)) (node (lf 4228341815) (lf 141300532297748) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029609626) (lf 76973061865484) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881521099197104318) (lf 108858899480596) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 161631296618535) (lf 7896026214343152943150) (lf 1107983372787744818) (lf 161631296618535)) (node (lf 48933166964745) (lf 1157562554328760358) (lf 48933166964745) (lf 48933166964745)) (node (lf 958573) (lf 801717706734059532) (lf 958573) (lf 958573)) (node (lf 3375405) (lf 9076680872263355498518) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13490069641) (lf 3473785) (lf 9076870025646728658970) (lf 13490069641)) (node (lf 168229171806259) (lf 9372026955618059157562) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448465) (lf 1157562559563251828) (lf 14027448465) (lf 14027448465)) (node (lf 9224480056519836713138) (lf 9002749776382260445198) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 97316511015053) (lf 6346391615862070296604) (lf 801731996492840998) (lf 97316511015053)) (node (lf 12416622761) (lf 141296639574028) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061472918) (lf 1107960283043020808) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1702429936633724986) (lf 82466190835732) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 85837127663781805736230924) (lf 8043618172535514284062) (lf 909835981346619434) (lf 85837127663781805736230924)) (node (lf 12819226783) (lf 1157555956185153558) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 6125012663782550487052) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 8781343815899115896854) (lf 3449251) (lf 3449251))) (node (node (lf 11879653543) (lf 9150512897748741242926) (lf 9002956971651933814852) (lf 11879653543)) (node (lf 6107553867) (lf 135250735710250) (lf 6107553867) (lf 6107553867)) (node (lf 16175128777) (lf 9002902897670079692812) (lf 16175128777) (lf 16175128777)) (node (lf 3375425) (lf 1071939182069121046) (lf 3375425) (lf 3375425)))) (node (node (node (lf 614443) (lf 3473791) (lf 891802890870800420) (lf 614443)) (node (lf 101716973740197) (lf 9298140911126400680014) (lf 101716973740197) (lf 101716973740197)) (node (lf 133055269994707) (lf 9076428662987640897544) (lf 133055269994707) (lf 133055269994707)) (node (lf 139104664330421) (lf 891790796242894862) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447049751) (lf 8043555121041219354652) (lf 9002812839971183280166) (lf 47832447049751)) (node (lf 138001394393267) (lf 1157562552583929868) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564368537) (lf 9002920909869565952008) (lf 14564368537) (lf 14564368537)) (node (lf 68727732019261) (lf 891802890870751252) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 87421577519247) (lf 9371927861033094037534) (lf 1126015363751493674) (lf 87421577519247)) (node (lf 1548465) (lf 88521021685786) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 7305649320498383061004) (lf 17114587351) (lf 17114587351)) (node (lf 3162391) (lf 6567788570245471715350) (lf 3162391) (lf 3162391))) (node (node (lf 59926403915789) (lf 9150422829054728552500) (lf 9224281872839343685702) (lf 59926403915789)) (node (lf 114912724082885) (lf 141300398391364) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389533805) (lf 9003083041655174840332) (lf 8389533805) (lf 8389533805)) (node (lf 3457353) (lf 747682203357724698) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1171471) (lf 9371864802941729341456) (lf 7453367401470543560740) (lf 1171471)) (node (lf 65424633159703) (lf 9298239996915272777818) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 74769609424904) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672215) (lf 7453367389375915655182) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 84628054252200188107194376) (lf 9371864809538799108124) (lf 7748542329347709157414) (lf 84628054252200188107194376)) (node (lf 4094074909) (lf 1157536164438687758) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139083) (lf 6567680478356856487948) (lf 138003542139083) (lf 138003542139083)) (node (lf 69826975227999) (lf 130849266024468) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 270353) (lf 9371765739143089799212) (lf 9224254840246463135794) (lf 270353)) (node (lf 13691846853) (lf 141298384584742) (lf 13691846853) (lf 13691846853)) (node (lf 2105567) (lf 9076545758776975998988) (lf 2105567) (lf 2105567)) (node (lf 3408159) (lf 1071939182068580374) (lf 3408159) (lf 3408159))) (node (node (lf 61026049777679) (lf 8855364996966898057270) (lf 9076897073632771997770) (lf 61026049777679)) (node (lf 61029271330887) (lf 1126008769299300422) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203907735787) (lf 6124994650483552600078) (lf 140203907735787) (lf 140203907735787)) (node (lf 3424597) (lf 1107970178647670810) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1630359) (lf 3482023) (lf 9076689881661633511450) (lf 1630359)) (node (lf 11879702697) (lf 9298086856935755857978) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125265038) (lf 141303216980076) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194289) (lf 8781343811501069385742) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187857) (lf 9371765728147973521432) (lf 8781596025174830497828) (lf 1187857)) (node (lf 9076653869361651826838) (lf 882794046778015752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631495) (lf 7453232278088559411208) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130745) (lf 9002956941965119864846) (lf 16712130745) (lf 16712130745))) (node (node (lf 981886983952629915) (lf 8043591150937750011934) (lf 1071954575231434794) (lf 981886983952629915)) (node (lf 4228309039) (lf 747686058896179222) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 675616912738271244) (lf 8389369941) (lf 8389369941)) (node (lf 1056893) (lf 1098989367538040852) (lf 1056893) (lf 1056893))) (node (node (lf 11745435815) (lf 7896044228741662457902) (lf 891820485607211076) (lf 11745435815)) (node (lf 119310502125765) (lf 141300398063658) (lf 119310502125765) (lf 119310502125765)) (node (lf 958501) (lf 9224173754562449391628) (lf 958501) (lf 958501)) (node (lf 3162419) (lf 8781541974282720559126) (lf 3162419) (lf 3162419)))) (node (node (node (lf 110512261177481) (lf 3219847) (lf 6567788577942053109796) (lf 110512261177481)) (node (lf 133603213631667) (lf 8043744296414825070664) (lf 133603213631667) (lf 133603213631667)) (node (lf 16174948553) (lf 5534653800828964536328) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867061) (lf 6567788565847425204238) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674638256168252850312) (lf 6862900449926877265948) (lf 945847186716180518) (lf 7674638256168252850312)) (node (lf 16711622825) (lf 1157509776025010188) (lf 16711622825) (lf 16711622825)) (node (lf 5973385289) (lf 9076599799773481287688) (lf 5973385289) (lf 5973385289)) (node (lf 140204578791611) (lf 82470620020756) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1302559) (lf 9371783745845017919518) (lf 1098987168514752554) (lf 1302559)) (node (lf 516157) (lf 1157560354231730198) (lf 516157) (lf 516157)) (node (lf 8523604059) (lf 7305604284502109274124) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 738672805079711766) (lf 3383707) (lf 3383707))) (node (node (lf 11342749833) (lf 9150548926545760272430) (lf 1107993268392394820) (lf 11342749833)) (node (lf 129207314784459) (lf 1157536166854606898) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712081577) (lf 909804097791148044) (lf 16712081577) (lf 16712081577)) (node (lf 3506497) (lf 9076870023447705403414) (lf 3506497) (lf 3506497)))) (node (node (node (lf 42333143965709) (lf 8043465042451602014224) (lf 1071946878649974820) (lf 42333143965709)) (node (lf 134702591025317) (lf 9372026966613175435342) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995625029) (lf 6124958618387998687240) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135041812513849524) (lf 1071934784022069262) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10671562903) (lf 6863008536317934354460) (lf 882796793678037030) (lf 10671562903)) (node (lf 138001528610971) (lf 1157509776159227918) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626206978131) (lf 9076743914961557405704) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672121417788) (lf 91262283989012) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 122606218076303) (lf 8855220874082240544808) (lf 137447141638186) (lf 122606218076303)) (node (lf 1515681) (lf 1157562553523453978) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 8781388846397831544844) (lf 17114587295) (lf 17114587295)) (node (lf 3326231) (lf 7748380190965030502422) (lf 3326231) (lf 3326231))) (node (node (lf 103915460010125) (lf 9372026952319524274228) (lf 1098987168515063878) (lf 103915460010125)) (node (lf 121509793849485) (lf 1157559257807093828) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722466349) (lf 747675606019375118) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244363) (lf 7748380193164053757978) (lf 3244363) (lf 3244363)))) (node (node (node (lf 25840603766799) (lf 9372026932528314974224) (lf 9002893903664964468772) (lf 25840603766799)) (node (lf 135802102669491) (lf 9372081028500401651824) (lf 135802102669491) (lf 135802102669491)) (node (lf 990910679573217476) (lf 675614718144200712) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 135805995245751) (lf 9002893891570336563214) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7969822190145161576584) (lf 8855419025868775440412) (lf 945847188461338662) (lf 7969822190145161576584)) (node (lf 8389107741) (lf 1157555955648282638) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356819) (lf 7748272099076415275020) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578889967) (lf 882803388063301652) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1319057) (lf 8043699245025388494892) (lf 8781541989675883348018) (lf 1319057)) (node (lf 179225630408775) (lf 891803996489564198) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105565) (lf 891789696731267084) (lf 2105565) (lf 2105565)) (node (lf 3162407) (lf 7231925400095752077334) (lf 3162407) (lf 3162407))) (node (node (lf 131404458745999) (lf 8043744286519220420662) (lf 1098993765584830546) (lf 131404458745999)) (node (lf 131405666967755) (lf 111061479817290) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735727) (lf 7305586271203111387150) (lf 140203907735727) (lf 140203907735727)) (node (lf 3539287) (lf 7453286331179692605466) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 22541666230281) (lf 3252619) (lf 9002920919765170602010) (lf 22541666230281)) (node (lf 16174686381) (lf 9298122885732774887482) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 137449758998636) (lf 7583965261) (lf 7583965261)) (node (lf 16443662547) (lf 738668407033200654) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361882121) (lf 7822347312344609701912) (lf 1071946878650515492) (lf 44531361882121)) (node (lf 3825639449) (lf 1157540562082611208) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 801715503818424328) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 1098956382189486094) (lf 2056315) (lf 2056315))) (node (node (lf 15944730714125) (lf 8043600158137004769310) (lf 891820483057057834) (lf 15944730714125)) (node (lf 8523341855) (lf 1157522970835828758) (lf 8523341855) (lf 8523341855)) (node (lf 14832853205) (lf 7453160222693544607756) (lf 14832853205) (lf 14832853205)) (node (lf 2105597) (lf 137447141638164) (lf 2105597) (lf 2105597))) (node (node (lf 1384489) (lf 9297996778346138517550) (lf 9224263857341322543172) (lf 1384489)) (node (lf 14564270279) (lf 141300800765994) (lf 14564270279) (lf 14564270279)) (node (lf 1892551) (lf 882782500026875916) (lf 1892551) (lf 1892551)) (node (lf 3309875) (lf 909809595349286934) (lf 3309875) (lf 3309875)))) (node (node (node (lf 221197) (lf 3416479) (lf 7748380198661611896868) (lf 221197)) (node (lf 133053390684339) (lf 8855419052257054507084) (lf 133053390684339) (lf 133053390684339)) (node (lf 1522266157846528083) (lf 630578717441228808) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727329169461) (lf 7748380186566983991310) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801155093) (lf 7822131141761518780444) (lf 1107976775717437478) (lf 46732801155093)) (node (lf 67624193450035) (lf 882794047046451212) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973286937) (lf 8781532959386884407304) (lf 5973286937) (lf 5973286937)) (node (lf 9372081034555501134010) (lf 738675003700232212) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 34636696870927) (lf 8043708244528061857822) (lf 111057922768938) (lf 34636696870927)) (node (lf 466993) (lf 88521021145114) (lf 466993) (lf 466993)) (node (lf 8523604047) (lf 8781343810401557757964) (lf 8523604047) (lf 8523604047)) (node (lf 3375377) (lf 7453223278585886048278) (lf 3375377) (lf 3375377))) (node (node (lf 3959791659) (lf 9371927869829187059758) (lf 9076897070334237114436) (lf 3959791659)) (node (lf 128656686547147) (lf 1157560356110778418) (lf 128656686547147) (lf 128656686547147)) (node (lf 136355549855912) (lf 8781596011980690964492) (lf 136355549855912) (lf 136355549855912)) (node (lf 3195205) (lf 7231862351899992031258) (lf 3195205) (lf 3195205)))) (node (node (node (lf 112710479126669) (lf 6862900443329807499280) (lf 7231925407792333471780) (lf 112710479126669)) (node (lf 1098981675520925874) (lf 9372026969911710318676) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 64327135158293) (lf 7305550239107557474312) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827109511223) (lf 7231925395697705566222) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14429708439) (lf 7600896313666168111132) (lf 9224254833649393369126) (lf 14429708439)) (node (lf 9224227824150620029082) (lf 88520215838734) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626341195803) (lf 1107960283043561480) (lf 67626341195803) (lf 67626341195803)) (node (lf 1153060609606975676) (lf 91266713174036) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8191075032088930599054) (lf 8043618178033072422952) (lf 1126035154961088554) (lf 8191075032088930599054)) (node (lf 2105505) (lf 1157536165915082788) (lf 2105505) (lf 2105505)) (node (lf 778321) (lf 747674506776330252) (lf 778321) (lf 778321)) (node (lf 3490073) (lf 9076545764274534137878) (lf 3490073) (lf 3490073))) (node (node (lf 103365704188044) (lf 8043618185729653817398) (lf 9224480031222948347974) (lf 103365704188044)) (node (lf 990906280989769868) (lf 909835987185123398) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1957999) (lf 909805195020632078) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 801725399423074330) (lf 3359055) (lf 3359055)))) (node (node (node (lf 5301854223) (lf 6862891440528599253016) (lf 7748524313849688014884) (lf 5301854223)) (node (lf 105015642841239) (lf 17247862817) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098999269854716100) (lf 7453178234893030866952) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9372063017957968363702) (lf 7748524301755060109326) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 32437673631771) (lf 9372026939125384740892) (lf 1071947978162143270) (lf 32437673631771)) (node (lf 16980091067) (lf 1125988427059118094) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356763) (lf 9076437672385918910476) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204578693311) (lf 909834881834975252) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1315079681447624741) (lf 8855419034664868462636) (lf 7748542335944778924082) (lf 1315079681447624741)) (node (lf 13893181639) (lf 1157540564095877158) (lf 13893181639) (lf 13893181639)) (node (lf 1777825) (lf 1071933684510441484) (lf 1777825) (lf 1777825)) (node (lf 3309863) (lf 801723204292198422) (lf 3309863) (lf 3309863))) (node (node (lf 1071961176731410574) (lf 9150666024534118629430) (lf 1108016358136594540) (lf 1071961176731410574)) (node (lf 122609439695047) (lf 1157559258209747018) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203773255855) (lf 9002686725987477143566) (lf 140203773255855) (lf 140203773255855)) (node (lf 3408225) (lf 9076599809669085937690) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 1237129) (lf 3539297) (lf 882790196608270362) (lf 1237129)) (node (lf 7583703087) (lf 9372080996614564446262) (lf 7583703087) (lf 7583703087)) (node (lf 131405532717199) (lf 141301337915474) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762097385646) (lf 693632410759413774) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 13892722831) (lf 8043492068447412797464) (lf 7748542328248197529636) (lf 13892722831)) (node (lf 135802505322663) (lf 141296371138568) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 7231862342004387381256) (lf 65426780905495) (lf 65426780905495)) (node (lf 2039929) (lf 9224263827654508593166) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 8043555122140730982430) (lf 9076897053841562697766) (lf 50031738740763)) (node (lf 16980091053) (lf 141299189956628) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675210) (lf 801717702841499660) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099734106334) (lf 1107993268392067092) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12081004709) (lf 7600869301964008489006) (lf 9076743938051301589042) (lf 12081004709)) (node (lf 1035945575865450695) (lf 1107976778603741222) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1990887) (lf 7305712370893166362636) (lf 1990887) (lf 1990887)) (node (lf 3506473) (lf 882787997585014806) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1188989886728896521) (lf 3408249) (lf 1098962979259252762) (lf 1188989886728896521)) (node (lf 32439284441139) (lf 9371927876426256826426) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448525) (lf 1157562559160598638) (lf 14027448525) (lf 14027448525)) (node (lf 16846315731) (lf 7748371179367729233934) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849072136) (lf 9372026936926361485336) (lf 9076870031144286797860) (lf 82209907429036952849072136)) (node (lf 12416639157) (lf 1107974028146950152) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 74774038790152) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1702429936701104186) (lf 9076897040647423164430) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 51129237020685) (lf 7600896314765679738910) (lf 1098986069003108394) (lf 51129237020685)) (node (lf 12819292335) (lf 1157536164975558678) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 9076473701182937939980) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 7231817313704694988822) (lf 3285391) (lf 3285391))) (node (node (lf 97318121824421) (lf 7822347324439237607470) (lf 9076707919149887209540) (lf 97318121824421)) (node (lf 7969930299079227113608) (lf 141303216980010) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781959) (lf 7453376395475658784780) (lf 16577781959) (lf 16577781959)) (node (lf 3506487) (lf 9002956946363166375958) (lf 3506487) (lf 3506487)))) (node (node (node (lf 614415) (lf 3359103) (lf 9224119724561060380708) (lf 614415)) (node (lf 64324987412501) (lf 9372081008709192351820) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410953392339) (lf 7748263089678137262088) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 9224119712466432475150) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 30238650343447) (lf 9297870667660967264284) (lf 7748434242956652068902) (lf 30238650343447)) (node (lf 67623924883483) (lf 141296640294924) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384921) (lf 891787500258377736) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 1071941381091704852) (lf 2072701) (lf 2072701))) (node (node (lf 86441664234464075638292494) (lf 8855419026968287068190) (lf 1071972167417741354) (lf 86441664234464075638292494)) (node (lf 1564833) (lf 909815645750247450) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 738667307521572876) (lf 17114587355) (lf 17114587355)) (node (lf 3522833) (lf 9076536757075279380502) (lf 3522833) (lf 3522833))) (node (node (lf 24741897609229) (lf 9372080992216517935150) (lf 8781560015069509140550) (lf 24741897609229)) (node (lf 44535388872717) (lf 945863684692525124) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 1098955282677858316) (lf 16040943819) (lf 16040943819)) (node (lf 3293511) (lf 8781388854094412939290) (lf 3293511) (lf 3293511)))) (node (node (node (lf 112161729937549) (lf 9150404794865009737744) (lf 9002812838871671652388) (lf 112161729937549)) (node (lf 30239992635415) (lf 9298276023513268551766) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771155) (lf 9002650693891923230728) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775538391) (lf 9002812826777043746830) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 31337759301653) (lf 9297996768450533867548) (lf 9002902911963730853926) (lf 31337759301653)) (node (lf 4094124077) (lf 891801246435426318) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439179) (lf 6051171644292049518604) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243728991) (lf 111055640805396) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 270367) (lf 8855220876281263800364) (lf 8781532982476628590642) (lf 270367)) (node (lf 1459212463857270853) (lf 1125990077601628196) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827037) (lf 7748380185467472363532) (lf 1827037) (lf 1827037)) (node (lf 3473693) (lf 909809593067323414) (lf 3473693) (lf 3473693))) (node (node (lf 25841409253391) (lf 9371846809433940754486) (lf 1098989367538319434) (lf 25841409253391)) (node (lf 61028197556295) (lf 1157559257941311558) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648386740367253582) (lf 1125977980355641358) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3293523) (lf 84669643440154) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1368207) (lf 3408241) (lf 7453376403172240179226) (lf 1368207)) (node (lf 7583703081) (lf 9371864826031473524794) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297862) (lf 1157562557281550418) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380161132323012656) (lf 7453178238191565750286) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 13892968591) (lf 9371729699350954491928) (lf 9076707901557701165092) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 1157516372826439688) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748119) (lf 9002749773083725561864) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130805) (lf 9076707889463073259534) (lf 16712130805) (lf 16712130805))) (node (node (lf 120409073901723) (lf 8043564129339985739806) (lf 909824986230177834) (lf 120409073901723)) (node (lf 4228341807) (lf 10805411860) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 1107962482066096140) (lf 6241869909) (lf 6241869909)) (node (lf 9445881518900173848766) (lf 1126008766681628692) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 161631833489447) (lf 9150404811357684154414) (lf 1125997771565662258) (lf 161631833489447)) (node (lf 12101460473106039095304) (lf 97867339808810) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 892997) (lf 8781451896792614846476) (lf 892997) (lf 892997)) (node (lf 3391789) (lf 9224254824853300346902) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11342651529) (lf 3506553) (lf 9076897047244492931098) (lf 11342651529)) (node (lf 102816619602099) (lf 9298276008120105762874) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432137) (lf 1126035157578367094) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 9076536752677232869390) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059469) (lf 6420178592157042720796) (lf 882796790993469478) (lf 114908697059469)) (node (lf 12416622745) (lf 725162012774154252) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 7231925392399170682888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204713140467) (lf 882787994900283412) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 121506572230797) (lf 8855274911780210950174) (lf 945864778902454314) (lf 121506572230797)) (node (lf 17114325167) (lf 1098966829831716886) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 693631311247785996) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 9002704744784033169430) (lf 3482023) (lf 3482023))) (node (node (lf 12416524455) (lf 9298086850338686091310) (lf 9076743947946906239044) (lf 12416524455)) (node (lf 1486237360290627659) (lf 141303753916458) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16711999689) (lf 9076689873965052117004) (lf 16711999689) (lf 16711999689)) (node (lf 3408193) (lf 1098960780235997206) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155085) (lf 3506559) (lf 909817289648717860) (lf 1155085)) (node (lf 134702591025331) (lf 9371927887421373104206) (lf 134702591025331) (lf 134702591025331)) (node (lf 133055538430163) (lf 9224002615577585745928) (lf 133055538430163) (lf 133055538430163)) (node (lf 1135043461982863572) (lf 909805195020812302) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1252047977422454807) (lf 6715398554930970476572) (lf 7305793449980110340134) (lf 1252047977422454807)) (node (lf 138001394393243) (lf 141296773791758) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885001) (lf 9076707886164538376200) (lf 16711885001) (lf 16711885001)) (node (lf 68727329366109) (lf 909817289648668692) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 105014032031895) (lf 9372026940224896368670) (lf 130849266565162) (lf 105014032031895)) (node (lf 1548449) (lf 141297579819034) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 7453223273088327909388) (lf 14967038111) (lf 14967038111)) (node (lf 3211543) (lf 7231871356900223533078) (lf 3211543) (lf 3211543))) (node (node (lf 90671650296583557193433100) (lf 9371783757939645825076) (lf 945864780647383110) (lf 90671650296583557193433100)) (node (lf 114912724082829) (lf 1071964474259128388) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 9076897039547911536652) (lf 7584194637) (lf 7584194637)) (node (lf 3490121) (lf 7231871359099246788634) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2080514063) (lf 7896134284241535614992) (lf 7748515306650433257508) (lf 2080514063)) (node (lf 93696104730989123407855638) (lf 9372026973210245202010) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771141) (lf 675614713715015688) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204444672183) (lf 7748515294555805351950) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 828750302635278472) (lf 8043708243428550230044) (lf 909818391442309158) (lf 828750302635278472)) (node (lf 8389107765) (lf 1157540562485264398) (lf 8389107765) (lf 8389107765)) (node (lf 121510733373595) (lf 7231763265011608305676) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138711704186634747966) (lf 134148203560980) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1319071) (lf 8043618180232095678508) (lf 7453376416366379712562) (lf 1319071)) (node (lf 14228717765) (lf 1157522971909570598) (lf 14228717765) (lf 14228717765)) (node (lf 1826977) (lf 9224119711366920847372) (lf 1826977) (lf 1826977)) (node (lf 3490079) (lf 1098960780235456534) (lf 3490079) (lf 3490079))) (node (node (lf 61027123585039) (lf 9150512902146787754038) (lf 9224471026222716846154) (lf 61027123585039)) (node (lf 61028197523471) (lf 1157562556476244038) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192090799) (lf 675618012249899022) (lf 132507192090799) (lf 132507192090799)) (node (lf 3539285) (lf 1125984577425588250) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1630375) (lf 3506545) (lf 7748542322750639390746) (lf 1630375)) (node (lf 16174686383) (lf 9371873833230728282170) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 134151224066156) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011731607728) (lf 9002704740385986658318) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 9346855575561) (lf 8043618169236979400728) (lf 9002956954059747770404) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 1157533965012746248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068499) (lf 7748380183268449107976) (lf 135804653068499) (lf 135804653068499)) (node (lf 16712114393) (lf 9076743918260092289038) (lf 16712114393) (lf 16712114393))) (node (node (lf 119859250954395) (lf 6863008537417445982238) (lf 1098976173398310954) (lf 119859250954395)) (node (lf 4228309023) (lf 1157516373765963798) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 6567716507153875517452) (lf 6241820701) (lf 6241820701)) (node (lf 1056889) (lf 1107996566926999572) (lf 1056889) (lf 1056889))) (node (node (lf 12282306727) (lf 8043618181331607306286) (lf 8781541999571487998020) (lf 12282306727)) (node (lf 13490512069) (lf 108862456250410) (lf 13490512069) (lf 13490512069)) (node (lf 565285) (lf 7305793435686459179020) (lf 565285) (lf 565285)) (node (lf 3195187) (lf 9002902903167637831702) (lf 3195187) (lf 3195187)))) (node (node (node (lf 110512261243017) (lf 3244411) (lf 7231871364596804927524) (lf 110512261243017)) (node (lf 102266796671155) (lf 9372026963314640552008) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027399313) (lf 5682227753418909384712) (lf 14027399313) (lf 14027399313)) (node (lf 8121131093) (lf 7231871352502177021966) (lf 8121131093) (lf 8121131093))) (node (node (lf 7674638256168252833928) (lf 7379409283991684235292) (lf 91266713206822) (lf 7674638256168252833928)) (node (lf 1531963) (lf 747686058225090572) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 7453367386077380771848) (lf 8120901717) (lf 8120901717)) (node (lf 140204578660539) (lf 1071939182068416532) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 17044242358287) (lf 7896107270340352737310) (lf 1107994367903711274) (lf 17044242358287)) (node (lf 516153) (lf 1125988427595989014) (lf 516153) (lf 516153)) (node (lf 6376087583) (lf 7453178237092054122508) (lf 6376087583) (lf 6376087583)) (node (lf 3178761) (lf 6567779563046216957974) (lf 3178761) (lf 3178761))) (node (node (lf 11879653513) (lf 9298122879135705120814) (lf 1126007667170312260) (lf 11879653513)) (node (lf 129207314800843) (lf 141299190431794) (lf 129207314800843) (lf 129207314800843)) (node (lf 16174882985) (lf 8781559983183671934988) (lf 16174882985) (lf 16174882985)) (node (lf 3522881) (lf 9224480004834669281302) (lf 3522881) (lf 3522881)))) (node (node (node (lf 42334217707533) (lf 5829873768000938803216) (lf 1098968476816850980) (lf 42334217707533)) (node (lf 134702859460773) (lf 9372062995410194464846) (lf 134702859460773) (lf 134702859460773)) (node (lf 51132995624981) (lf 639585916695986184) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982617780) (lf 1098956382188945422) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118208171548823) (lf 7896026204447548293148) (lf 8781532975879558823974) (lf 118208171548823)) (node (lf 138001260109979) (lf 1157515273717448718) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626206978075) (lf 9224317867551502254088) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792886373586534460) (lf 882796790993436692) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 122608365592731) (lf 9371729708147047514152) (lf 1108016358136594474) (lf 122608365592731)) (node (lf 2105529) (lf 1157516374705487908) (lf 2105529) (lf 2105529)) (node (lf 9371950412022486253726) (lf 9002749775282748817420) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3408153) (lf 747680008763654166) (lf 3408153) (lf 3408153))) (node (node (lf 103365905588388) (lf 9372080995515052818484) (lf 1107994367904022598) (lf 103365905588388)) (node (lf 114912724033677) (lf 1107993271278157892) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501005) (lf 78068144308238) (lf 8389501005) (lf 8389501005)) (node (lf 3391821) (lf 747682207786909722) (lf 3391821) (lf 3391821)))) (node (node (node (lf 43432789811215) (lf 9372080975723843518480) (lf 9076680879959936892964) (lf 43432789811215)) (node (lf 101717107859607) (lf 9372081032898448162936) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269854716114) (lf 6051225685288554807304) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310323415) (lf 9076680867865308987406) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 972878685320454280) (lf 9150566931048665137180) (lf 9002956955159259398182) (lf 972878685320454280)) (node (lf 12685107381) (lf 1098966829294845966) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 639588120148426764) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578889951) (lf 909824986230177812) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1351717) (lf 9371864818334892130348) (lf 9002902918560800620594) (lf 1351717)) (node (lf 179226167279687) (lf 1157533967026012198) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810593) (lf 909804095509184524) (lf 1810593) (lf 1810593)) (node (lf 3211559) (lf 7305712376390724501526) (lf 3211559) (lf 3211559))) (node (node (lf 855780697969049742) (lf 8855401025763917086774) (lf 1108000964973789266) (lf 855780697969049742)) (node (lf 114912858300559) (lf 141300801044554) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507191861423) (lf 7453160223793056235534) (lf 132507191861423) (lf 132507191861423)) (node (lf 3490139) (lf 7748434236359582302234) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 40133852274697) (lf 3277175) (lf 9076707896060143026202) (lf 40133852274697)) (node (lf 11879653521) (lf 9371909862027747311674) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 141304022384748) (lf 5436448785) (lf 5436448785)) (node (lf 16443662515) (lf 6567779558648170446862) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398537) (lf 7896161310237346398232) (lf 1098968476817391652) (lf 44533509398537)) (node (lf 8120639541) (lf 141296371859464) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164759) (lf 882780298319052808) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827377979483) (lf 1107963581578444814) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 33537051025429) (lf 9150404802561591132190) (lf 909834881834975274) (lf 33537051025429)) (node (lf 12819325111) (lf 882794047717539862) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 7748308127873434304524) (lf 14832853197) (lf 14832853197)) (node (lf 2105593) (lf 6051225692985136201750) (lf 2105593) (lf 2105593))) (node (node (lf 31338833174565) (lf 9371783754641110941742) (lf 7748542345840383574084) (lf 31338833174565)) (node (lf 13490512009) (lf 115459526115370) (lf 13490512009) (lf 13490512009)) (node (lf 1892519) (lf 8781532961585907662860) (lf 1892519) (lf 1892519)) (node (lf 3326259) (lf 9002920917566147346454) (lf 3326259) (lf 3326259)))) (node (node (node (lf 352269) (lf 3441021) (lf 747687705345048612) (lf 352269)) (node (lf 133053390700723) (lf 9298140910026889052236) (lf 133053390700723) (lf 133053390700723)) (node (lf 1522266157846528083) (lf 6567671468958578475016) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905641320629) (lf 747675610717143054) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1243022086335823893) (lf 7895918118056491204636) (lf 1125991174495354918) (lf 1243022086335823893)) (node (lf 67624193450011) (lf 891801246301208588) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901657) (lf 9002893888271801679880) (lf 8120901657) (lf 8120901657)) (node (lf 9372081034555501002938) (lf 84665214124052) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 52228882915343) (lf 8043735266125826129950) (lf 1098989367538040874) (lf 52228882915343)) (node (lf 96718788214909369626001440) (lf 141297579278362) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 9002704739286475030540) (lf 6375989279) (lf 6375989279)) (node (lf 3408145) (lf 7748371183765775745046) (lf 3408145) (lf 3408145))) (node (node (lf 3959808043) (lf 9150666020136072118318) (lf 9224471022924181962820) (lf 3959808043)) (node (lf 128657491853515) (lf 1157562555134066738) (lf 128657491853515) (lf 128657491853515)) (node (lf 131956832010408) (lf 9002956940865608237068) (lf 131956832010408) (lf 131956832010408)) (node (lf 3162439) (lf 7305649328194964455450) (lf 3162439) (lf 3162439)))) (node (node (node (lf 112711552868493) (lf 7600770206279531741200) (lf 7305712384087305895972) (lf 112711552868493)) (node (lf 1098979476296319140) (lf 9372081013107238862932) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 64327135043605) (lf 7453124191697502322696) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440148023) (lf 7305712371992677990414) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118209782210711) (lf 7896044218846057807900) (lf 7453376409769309945894) (lf 118209782210711)) (node (lf 1126004373065261210) (lf 141296773971982) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072694859) (lf 1125974681821478920) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606779068) (lf 1098969576328445972) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8191210140627843104918) (lf 9371864816135868874792) (lf 7305793456577180106802) (lf 8191210140627843104918)) (node (lf 9445588753034933305504) (lf 141298250907684) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761945) (lf 6567788564747913576460) (lf 761945) (lf 761945)) (node (lf 3522841) (lf 9224119716864478986262) (lf 3522841) (lf 3522841))) (node (node (lf 846773498580074636) (lf 8855274924974350483510) (lf 945866979670638666) (lf 846773498580074636)) (node (lf 990906280989720716) (lf 1157536168196784198) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69826572574799) (lf 945833992576466958) (lf 69826572574799) (lf 69826572574799)) (node (lf 3162451) (lf 882790193923702810) (lf 3162451) (lf 3162451)))) (node (node (node (lf 5301985295) (lf 7895909108658213191704) (lf 891802893421166628) (lf 5301985295)) (node (lf 135802505322675) (lf 141303216980001) (lf 135802505322675) (lf 135802505322675)) (node (lf 1761367) (lf 693629116653715464) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968232630) (lf 891790798793261070) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 50029859676187) (lf 9372080982320913285148) (lf 1098969576329019430) (lf 50029859676187)) (node (lf 12685058221) (lf 1157562552718147598) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855819) (lf 9224011624975863758860) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204310388959) (lf 945863679390810132) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 99517413531813) (lf 9298140892434703007788) (lf 909824988512075826) (lf 99517413531813)) (node (lf 14430052551) (lf 141298385125414) (lf 14430052551) (lf 14430052551)) (node (lf 2105553) (lf 1098955282677317644) (lf 2105553) (lf 2105553)) (node (lf 3326247) (lf 9076599807470062682134) (lf 3326247) (lf 3326247))) (node (node (lf 8781505959783715618958) (lf 9298239977124063477814) (lf 1108019656671527020) (lf 8781505959783715618958)) (node (lf 131405532717255) (lf 1107996569813041226) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372026984762366017742) (lf 9076473702282449567758) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3440993) (lf 9224173762259030786074) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 1368201) (lf 3244399) (lf 8781532969282489057306) (lf 1368201)) (node (lf 3288702993) (lf 8043681238323460374586) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491847) (lf 1157555960211685458) (lf 131406606491847) (lf 131406606491847)) (node (lf 9372022478413690945710) (lf 6567734522651896659982) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 113810124972175) (lf 6420241640352802766872) (lf 909817291930681380) (lf 113810124972175)) (node (lf 135802505322647) (lf 725162012505718792) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215151126) (lf 7305649318299359805448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950812216) (lf 7748542316153569624078) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6107389979) (lf 6715398556030482104350) (lf 9224471006431507546150) (lf 6107389979)) (node (lf 16980091037) (lf 107762944606228) (lf 16980091037) (lf 16980091037)) (node (lf 8191345281055680184474) (lf 909804095509004300) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445881521099734106302) (lf 1126007667169984532) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1368103) (lf 6863008546213539004462) (lf 1071954575231909938) (lf 1368103)) (node (lf 1646665) (lf 1157560355305472038) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 7453286323483111211020) (lf 1990891) (lf 1990891)) (node (lf 3195179) (lf 8781532967083465801750) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1188989886728962057) (lf 3424633) (lf 1107970178648211482) (lf 1188989886728962057)) (node (lf 168228903354419) (lf 9150666026733141884986) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448521) (lf 1108019659557224564) (lf 14027448521) (lf 14027448521)) (node (lf 16846315699) (lf 738668411462385678) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849055752) (lf 9372080980121890029592) (lf 9224471005331995918372) (lf 82209907429036952849055752)) (node (lf 12416639145) (lf 1125988426656464904) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571222) (lf 1071931485487185928) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13946306041455445753914) (lf 9224470993237368012814) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 85837127663781805736280084) (lf 7822257243650597011486) (lf 1107993268392067114) (lf 85837127663781805736280084)) (node (lf 12819292319) (lf 88520753250326) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 9224047653772882788364) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 7453178242589612261398) (lf 3350935) (lf 3350935))) (node (node (lf 101716168335525) (lf 7896134300734210031662) (lf 9224281871739832057924) (lf 101716168335525)) (node (lf 1663051) (lf 134151224066090) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 891789699281633292) (lf 16577781927) (lf 16577781927)) (node (lf 3506491) (lf 9076743922658138800150) (lf 3506491) (lf 3506491)))) (node (node (node (lf 352283) (lf 3383707) (lf 801730896981213220) (lf 352283)) (node (lf 93091568025198314593337380) (lf 9150548944137946316878) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1089990970954121427) (lf 630578721870413832) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104933028021) (lf 801718802353307662) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47830836387863) (lf 9371657643955939688476) (lf 801732000385220646) (lf 47830836387863)) (node (lf 94905178124558541550600218) (lf 1098966829160628236) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368585) (lf 7748542312855034740744) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084845) (lf 90162772344852) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614550798350) (lf 9150566932148176764958) (lf 1098993765584617514) (lf 86441664369572614550798350)) (node (lf 2105535) (lf 1157536165243994138) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 6567779557548658819084) (lf 14967070879) (lf 14967070879)) (node (lf 3178773) (lf 9224110709665224228886) (lf 3178773) (lf 3178773))) (node (node (lf 59926403964965) (lf 9371765743541136310324) (lf 9002920943954426413126) (lf 59926403964965)) (node (lf 100344237589254090412032012) (lf 107759387836449) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250187) (lf 1107962482066817036) (lf 16846250187) (lf 16846250187)) (node (lf 3342663) (lf 9076536759274302636058) (lf 3342663) (lf 3342663)))) (node (node (node (lf 112161730035853) (lf 9371765723749927010320) (lf 9076599815166644076580) (lf 112161730035853)) (node (lf 65424633258023) (lf 9372062999808240975958) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330785989) (lf 9076437670186895654920) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775538359) (lf 9076599803072016171022) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 84628054252200188107210772) (lf 9371783744745506291740) (lf 9076689888258703278118) (lf 84628054252200188107210772)) (node (lf 4094124061) (lf 1157533965415399438) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 6124958620587021942796) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243663455) (lf 115454224187412) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 270365) (lf 9371729710346070769708) (lf 9002893911361545863218) (lf 270365)) (node (lf 117111747322053) (lf 1157562554194542628) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827033) (lf 747674511205515276) (lf 1827033) (lf 1827033)) (node (lf 3490077) (lf 945838390623158294) (lf 3490077) (lf 3490077))) (node (node (lf 61026049810471) (lf 9371864823832450269238) (lf 1107996566927278154) (lf 61026049810471)) (node (lf 43435743043599) (lf 1107994370789785670) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386740367253550) (lf 5682272792713718054926) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3342675) (lf 1071941381091835930) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1630351) (lf 3441009) (lf 891797395863027738) (lf 1630351)) (node (lf 7583703057) (lf 8043708259921224646714) (lf 7583703057) (lf 7583703057)) (node (lf 8191291231262545068174) (lf 130849266565153) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132188794928) (lf 7748326143371455447054) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 113811198828687) (lf 7600869289869380583448) (lf 9224281854147646013476) (lf 113811198828687)) (node (lf 9076653869361651925142) (lf 88519813185544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415303) (lf 747672307753074696) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554777) (lf 945833994321805326) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 102265185861787) (lf 9371729702649489375262) (lf 945853783786012714) (lf 102265185861787)) (node (lf 4228341791) (lf 17247862804) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 6051207673089068548108) (lf 8389369947) (lf 8389369947)) (node (lf 2105473) (lf 945866977925742612) (lf 2105473) (lf 2105473))) (node (node (lf 161631833538599) (lf 7527109347266800336942) (lf 7453376426261984362564) (lf 161631833538599)) (node (lf 12101460473106039078920) (lf 141299189956650) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 892965) (lf 9002812825677532119052) (lf 892965) (lf 892965)) (node (lf 3457325) (lf 7453376400973216923670) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13490266249) (lf 3539321) (lf 9224480007033692536858) (lf 13490266249)) (node (lf 133602945179827) (lf 9372062984415078187066) (lf 133602945179827) (lf 133602945179827)) (node (lf 16174948557) (lf 1157562559697469558) (lf 16174948557) (lf 16174948557)) (node (lf 8389599349) (lf 9224110705267177717774) (lf 8389599349) (lf 8389599349))) (node (node (lf 114908697043081) (lf 6641539521041959993372) (lf 891803990382428198) (lf 114908697043081)) (node (lf 16711622837) (lf 1157507577001721868) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 7453286321284087955464) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140459) (lf 891795194289242132) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 990895282853224602) (lf 9150422816960100646942) (lf 108858899480618) (lf 990895282853224602)) (node (lf 17114325151) (lf 1157559254720086038) (lf 17114325151) (lf 17114325151)) (node (lf 6376087639) (lf 6567734521552385032204) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 9076491721079005593622) (lf 3514795) (lf 3514795))) (node (node (lf 11879653541) (lf 9371873826633658515502) (lf 1071964470836559940) (lf 11879653541)) (node (lf 120410416455883) (lf 141304022384682) (lf 120410416455883) (lf 120410416455883)) (node (lf 15503794345) (lf 9224263826554996965388) (lf 15503794345) (lf 15503794345)) (node (lf 3440961) (lf 1107967979624955926) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1946296333) (lf 3539327) (lf 945846087204552740) (lf 1946296333)) (node (lf 103915996995749) (lf 9150666037728258162766) (lf 103915996995749) (lf 103915996995749)) (node (lf 133055538446547) (lf 5534662808028219293704) (lf 133055538446547) (lf 133055538446547)) (node (lf 1135043461982863540) (lf 945833992576647182) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1252047979033067543) (lf 8043564128240474112028) (lf 7453367402570055188518) (lf 1252047979033067543)) (node (lf 105015911276699) (lf 1157507577135939598) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564270233) (lf 945830695786921992) (lf 14564270233) (lf 14564270233)) (node (lf 68727329235005) (lf 90167201529876) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 122606218076311) (lf 9372080983420424912926) (lf 134148204101674) (lf 122606218076311)) (node (lf 2105533) (lf 1157555956453589018) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 7748371178268217606156) (lf 17114587343) (lf 17114587343)) (node (lf 3277079) (lf 7305658333195195957270) (lf 3277079) (lf 3277079))) (node (node (lf 90673421238059478307602444) (lf 9371864822732938641460) (lf 8781596043866528170054) (lf 90673421238059478307602444)) (node (lf 121509793849541) (lf 1157555959272161348) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930637) (lf 9224470992137856385036) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539273) (lf 7305658335394219212826) (lf 3539273) (lf 3539273)))) (node (node (node (lf 3154255887) (lf 8043735258429244735504) (lf 882795694166409252) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 9298276037806919712880) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206597) (lf 7231799291609604079624) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775308983) (lf 882783599538503694) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 972865490711134344) (lf 8043735265026314502172) (lf 9002920926362240368678) (lf 972865490711134344)) (node (lf 4094009373) (lf 88520216379406) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139035) (lf 7305550241306580729868) (lf 138003542139035) (lf 138003542139035)) (node (lf 115457138711704186634616894) (lf 135247849406484) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319069) (lf 8855274919476792344620) (lf 7748524321546269409330) (lf 1319069)) (node (lf 14228750533) (lf 882796790993436705) (lf 14228750533) (lf 14228750533)) (node (lf 1810649) (lf 801717702841679884) (lf 1810649) (lf 1810649)) (node (lf 3522847) (lf 1107967979624415254) (lf 3522847) (lf 3522847))) (node (node (lf 131403519221927) (lf 9371873831031705026614) (lf 9224480033421971603530) (lf 131403519221927)) (node (lf 100949364644900102929465358) (lf 945866983227408458) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735783) (lf 6567716508253387145230) (lf 140203907735783) (lf 140203907735783)) (node (lf 3359063) (lf 7231925402294775332890) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 891803995751956616) (lf 3539313) (lf 909811794372542490) (lf 891803995751956616)) (node (lf 11879686313) (lf 8043735281518988918842) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 141303619682412) (lf 7583965263) (lf 7583965263)) (node (lf 16577896691) (lf 9076491716680959082510) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854093) (lf 7896107267041817853976) (lf 9076743930354720194596) (lf 26939175854093)) (node (lf 3825655833) (lf 909801896485855240) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631447) (lf 747672312182259720) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712114361) (lf 9224317870850037137422) (lf 16712114361) (lf 16712114361))) (node (node (lf 119859250970779) (lf 7379517371482252951582) (lf 1107983372787269674) (lf 119859250970779)) (node (lf 4228243487) (lf 88520752709654) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 7231799293808627335180) (lf 8389369933) (lf 8389369933)) (node (lf 1056881) (lf 115455969345556) (lf 1056881) (lf 1056881))) (node (node (lf 12282355879) (lf 8855274920576303972398) (lf 9002902928456405270596) (lf 12282355879)) (node (lf 110514274869385) (lf 141300532297770) (lf 110514274869385) (lf 110514274869385)) (node (lf 1958119) (lf 7453367388276404027404) (lf 1958119) (lf 1958119)) (node (lf 3227955) (lf 9224263832052555104278) (lf 3227955) (lf 3227955)))) (node (node (node (lf 900812294652559497) (lf 3342715) (lf 7305658340891777351716) (lf 900812294652559497)) (node (lf 1089973376620331187) (lf 9372081006510169096264) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16174948497) (lf 6051162634893771505672) (lf 16174948497) (lf 16174948497)) (node (lf 66528305913909) (lf 7305658328797149446158) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29139004497941) (lf 7526983236581629083676) (lf 1071947978161602598) (lf 29139004497941)) (node (lf 67624059232283) (lf 1157516373094875148) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385241) (lf 7748515291257270468616) (lf 5973385241) (lf 5973385241)) (node (lf 138004481663163) (lf 1098960780235292692) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 34636696870935) (lf 8043681222930297585694) (lf 1126008766681628714) (lf 34636696870935)) (node (lf 516145) (lf 1157515274522755098) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 7748326142271943819276) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 7231862349700968775702) (lf 3211529) (lf 3211529))) (node (node (lf 6789194545579406164104) (lf 9371909855430677545006) (lf 9003083072441500418116) (lf 6789194545579406164104)) (node (lf 1053962173398221003) (lf 1157555958064201778) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16711753897) (lf 9002920912068589207564) (lf 16711753897) (lf 16711753897)) (node (lf 3547567) (lf 738675004102967322) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42334217805837) (lf 6862891436130552741904) (lf 1107975676205809700) (lf 42334217805837)) (node (lf 846777897163571364) (lf 9372081009808703979598) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 64327135158341) (lf 6567680476157833232392) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 1107963581577904142) (lf 2023543) (lf 2023543))) (node (node (lf 118209782161559) (lf 8043600157037493141532) (lf 9002893904764476096550) (lf 118209782161559)) (node (lf 855787295844221082) (lf 747686058359308302) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 52232909905947) (lf 1071931485487726600) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067245757) (lf 909818389160312852) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 122608365592719) (lf 7896026211044618059816) (lf 1108019656671526954) (lf 122608365592719)) (node (lf 1450145) (lf 141298250367012) (lf 1450145) (lf 1450145)) (node (lf 778333) (lf 9076536751577721241612) (lf 778333) (lf 778333)) (node (lf 3424537) (lf 8781397859094644441110) (lf 3424537) (lf 3424537))) (node (node (lf 96768634421388) (lf 7600896327959819272246) (lf 1126008766681940038) (lf 96768634421388)) (node (lf 121509793800333) (lf 1157560357318737988) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389500973) (lf 801718802353127438) (lf 8389500973) (lf 8389500973)) (node (lf 3457357) (lf 9002758790178584969242) (lf 3457357) (lf 3457357)))) (node (node (node (lf 43433863553039) (lf 5829873772398985314328) (lf 9224254832549881741348) (lf 43433863553039)) (node (lf 135802102669479) (lf 88520216551438) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098997070630109380) (lf 693629112224530440) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204310192311) (lf 9224254820455253835790) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269787) (lf 9298140883638609985564) (lf 9076743931454231822374) (lf 1269787)) (node (lf 12685107373) (lf 1107974028549603342) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356811) (lf 8781289767206029213708) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578889919) (lf 97863783038996) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 3557105701) (lf 8855364991469339918380) (lf 9076689894855773044786) (lf 3557105701)) (node (lf 179226167328839) (lf 909818394999078950) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777873) (lf 945832893065019404) (lf 1777873) (lf 1777873)) (node (lf 3227943) (lf 7453286328980669349910) (lf 3227943) (lf 3227943))) (node (node (lf 1071961176731410598) (lf 9298122883533751631926) (lf 1126015363751706706) (lf 1071961176731410598)) (node (lf 114912858267791) (lf 1157555959674814538) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773485231) (lf 7748308128972945932302) (lf 140203773485231) (lf 140203773485231)) (node (lf 3318163) (lf 801725403315453978) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 40134926016521) (lf 3309943) (lf 9224281848650087874586) (lf 40134926016521)) (node (lf 16174686377) (lf 8855419042361449857082) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 1157559260625666158) (lf 7583965257) (lf 7583965257)) (node (lf 16846348531) (lf 7231862345302922264590) (lf 16846348531) (lf 16846348531))) (node (node (lf 82208726765350394861289480) (lf 8043744270026546003992) (lf 1107975676206350372) (lf 82208726765350394861289480)) (node (lf 3825541145) (lf 1157555955245629448) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068487) (lf 891787497708011528) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979451) (lf 1125977980356362254) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 51129237069845) (lf 9371765731446508404766) (lf 945863679390810154) (lf 51129237069845)) (node (lf 12819325103) (lf 891801246972297238) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 675616917167456268) (lf 16980353243) (lf 16980353243)) (node (lf 2105585) (lf 6125012669280108625942) (lf 2105585) (lf 2105585))) (node (node (lf 22542605918217) (lf 7600977388355065577518) (lf 909834884116725828) (lf 22542605918217)) (node (lf 14027399365) (lf 141301337702442) (lf 14027399365) (lf 14027399365)) (node (lf 16577847527) (lf 9002893890470824935436) (lf 16577847527) (lf 16577847527)) (node (lf 3391797) (lf 9076707893861119770646) (lf 3391797) (lf 3391797)))) (node (node (node (lf 614413) (lf 3473789) (lf 8781397866791225835556) (lf 614413)) (node (lf 1482805) (lf 9371927886321861476428) (lf 1482805) (lf 1482805)) (node (lf 185823237144659) (lf 7231754255613330292744) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664576213) (lf 8781397854696597929998) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1243039678521868309) (lf 8043492070646436053020) (lf 7231925408891845099558) (lf 1243039678521868309)) (node (lf 32439015923739) (lf 909815644810723340) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384981) (lf 9076680864566774104072) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034554964132026) (lf 882790193923571732) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52231030431771) (lf 8043744273325080887326) (lf 1107996566926999594) (lf 52231030431771)) (node (lf 1564861) (lf 1157522971104264218) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 9076491715581447454732) (lf 8523603999) (lf 8523603999)) (node (lf 3440913) (lf 738672809508896790) (lf 3440913) (lf 3440913))) (node (node (lf 1342104577880981547) (lf 9298239972726016966702) (lf 9224480030123436720196) (lf 1342104577880981547)) (node (lf 128657491869899) (lf 891820489163980868) (lf 128657491869899) (lf 128657491869899)) (node (lf 136354878521512) (lf 9076743917160580661260) (lf 136354878521512) (lf 136354878521512)) (node (lf 3211591) (lf 7453223280784909303834) (lf 3211591) (lf 3211591)))) (node (node (node (lf 112711552966797) (lf 7895918111459421437968) (lf 7453286336677250744356) (lf 112711552966797)) (node (lf 1098981675319574692) (lf 9298140915524447191126) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 102762974726248130400632852) (lf 7748272096877392019464) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975031351) (lf 7453286324582622838798) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14429905047) (lf 8043618171436002656284) (lf 7748524314949199642662) (lf 14429905047)) (node (lf 1126003273486450842) (lf 1157522970298957838) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 67626072694811) (lf 639588114242846732) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609204125884) (lf 97859890659348) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8191210140627843104910) (lf 9372026945722454507560) (lf 7453367409167124955186) (lf 8191210140627843104910)) (node (lf 1613893) (lf 1157555957124677668) (lf 1613893) (lf 1613893)) (node (lf 1056857) (lf 7231871351402665394188) (lf 1056857) (lf 1056857)) (node (lf 3375389) (lf 801723200399818774) (lf 3375389) (lf 3375389))) (node (node (lf 1433647) (lf 9297996782744185028662) (lf 9002956974950468698186) (lf 1433647)) (node (lf 1695823) (lf 141300532609094) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 78072573493262) (lf 69826572574767) (lf 69826572574767)) (node (lf 3195219) (lf 891797393312661530) (lf 3195219) (lf 3195219)))) (node (node (node (lf 43433863667727) (lf 8043483061248158040088) (lf 8781541981979301953572) (lf 43433863667727)) (node (lf 135801968418983) (lf 137449759055994) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003847) (lf 8781343808202534502408) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150697582724241866934) (lf 8781541969884674048014) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 50031738724379) (lf 6862945487022662680606) (lf 1107976775717978150) (lf 50031738724379)) (node (lf 12685058205) (lf 141297310679060) (lf 12685058205) (lf 12685058205)) (node (lf 120410684874907) (lf 738667307118788620) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204310388927) (lf 107759387836436) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 98967590600869) (lf 9371927868729675431980) (lf 9002920932959310135346) (lf 98967590600869)) (node (lf 127008023109831) (lf 1157555957258895398) (lf 127008023109831) (lf 127008023109831)) (node (lf 1712289) (lf 1107962482066276364) (lf 1712289) (lf 1712289)) (node (lf 3408169) (lf 7305793441184017317910) (lf 3408169) (lf 3408169))) (node (node (lf 1071961176664227982) (lf 9372026953419035902006) (lf 1126034055449444460) (lf 1071961176664227982)) (node (lf 113813078204559) (lf 1157560357721391178) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762366017710) (lf 9224047654872394416142) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3473761) (lf 7305793443383040573466) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 1630345) (lf 3285391) (lf 9002893898167406329882) (lf 1630345)) (node (lf 7583703085) (lf 8855355991966666555450) (lf 7583703085) (lf 7583703085)) (node (lf 122609439662223) (lf 1157559258746617938) (lf 122609439662223) (lf 122609439662223)) (node (lf 1974385) (lf 7231817309306648477710) (lf 1974385) (lf 1974385))) (node (node (lf 11745353871) (lf 6862972505321892069400) (lf 8781559996377811468324) (lf 11745353871)) (node (lf 135801968320663) (lf 1157507576733286408) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748167) (lf 7453223270889304653832) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710259286072) (lf 909805197302775822) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 102815008792731) (lf 6862972508620426952734) (lf 882803388063301674) (lf 102815008792731)) (node (lf 1564735) (lf 141300398063636) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675162) (lf 945832893064839180) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881521099733975230) (lf 909835981346619412) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1324087980348211239) (lf 7600878309163263246382) (lf 1098976173398786098) (lf 1324087980348211239)) (node (lf 40136939708425) (lf 1125991177113255974) (lf 40136939708425) (lf 40136939708425)) (node (lf 16242262246) (lf 7748434228663000907788) (lf 16242262246) (lf 16242262246)) (node (lf 3244331) (lf 9002893895968383074326) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11342585993) (lf 3449251) (lf 1125984577426128922) (lf 11342585993)) (node (lf 168229171789875) (lf 9298239979323086733370) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948559) (lf 1157560360539963508) (lf 16174948559) (lf 16174948559)) (node (lf 16309182643) (lf 8781388847497343172622) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724190736521) (lf 6198817663272125448220) (lf 9224480012531250675748) (lf 79724190736521)) (node (lf 16711622839) (lf 725157614727577612) (lf 16711622839) (lf 16711622839)) (node (lf 9076770979996205891734) (lf 1098953083654062088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1702428837122097210) (lf 9224480000436622770190) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 85837127663781805736280076) (lf 7896044219945569435678) (lf 1126007667169984554) (lf 85837127663781805736280076)) (node (lf 17114325175) (lf 141297311383574) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 6051225687487578062860) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 693636813235109910) (lf 3416479) (lf 3416479))) (node (node (lf 11342766245) (lf 8043708253324154880046) (lf 945863681135755332) (lf 11342766245)) (node (lf 5302231115) (lf 141303619682346) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 8781541968785162420236) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 9224317875248083648534) (lf 3350935) (lf 3350935)))) (node (node (node (lf 614427) (lf 3441023) (lf 882795691481841700) (lf 614427)) (node (lf 93091568025198314593222676) (lf 9371909873022863589454) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119861130461395) (lf 8781280757807751200776) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905641074869) (lf 882783596853936142) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47832447000599) (lf 8043537106642709839900) (lf 8781451911086266007590) (lf 47832447000599)) (node (lf 103916399648923) (lf 1107974028415385612) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711885013) (lf 909801898767892488) (lf 16711885013) (lf 16711885013)) (node (lf 68727732019293) (lf 882795691481792532) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 86441664369572614550765582) (lf 9298140884738121613342) (lf 1108000964973576234) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 945844442769276954) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 7231862344203410636812) (lf 14967038159) (lf 14967038159)) (node (lf 3293461) (lf 747680004334469142) (lf 3293461) (lf 3293461))) (node (node (lf 59926403964941) (lf 8043618184630142189620) (lf 9076707920249398837318) (lf 59926403964941)) (node (lf 100344827939109294114897932) (lf 107762944933956) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 137454927306954) (lf 1125976880844734476) (lf 137454927306954) (lf 137454927306954)) (node (lf 3424585) (lf 9224110711864247484442) (lf 3424585) (lf 3424585)))) (node (node (node (lf 918828892453732493) (lf 8043618164838932889616) (lf 7305793448880598712356) (lf 918828892453732493)) (node (lf 65424633258007) (lf 9372081014206750490710) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206611) (lf 9224011622776840503304) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672231) (lf 7305793436785970806798) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 84628054252200188107210760) (lf 8043681221830785957916) (lf 9224263840848648126502) (lf 84628054252200188107210760)) (node (lf 8389107771) (lf 909815644944941070) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 639588115719241740) (lf 121510733439131) (lf 121510733439131)) (node (lf 69827243663423) (lf 7248101396) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 270361) (lf 7896026213243641315372) (lf 9076680887656518287410) (lf 270361)) (node (lf 116561924391109) (lf 91270269976614) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827025) (lf 9002758782482003574796) (lf 1827025) (lf 1827025)) (node (lf 3359007) (lf 82470620184598) (lf 3359007) (lf 3359007))) (node (node (lf 61026049810447) (lf 7896134305132256542774) (lf 1126010965705195594) (lf 61026049810447)) (node (lf 61028197556239) (lf 1157560357452955718) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648386740299874350) (lf 6051207674188580175886) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3391829) (lf 1098962979258712090) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1368215) (lf 3457393) (lf 9002902905366661087258) (lf 1368215)) (node (lf 11879702701) (lf 8855364999165921312826) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125297806) (lf 130852689133676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194321) (lf 693632415188598798) (lf 16175194321) (lf 16175194321))) (node (node (lf 927837191354318991) (lf 7896026202248525037592) (lf 945846088949710884) (lf 927837191354318991)) (node (lf 9076626847213796245654) (lf 1157522969896304648) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 7231871349203642138632) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130777) (lf 8781596013080202592270) (lf 16712130777) (lf 16712130777))) (node (node (lf 119857371906203) (lf 6862999530218191224862) (lf 97863783039018) (lf 119857371906203)) (node (lf 8523341883) (lf 141303619682324) (lf 8523341883) (lf 8523341883)) (node (lf 6241869853) (lf 6124994649384040972300) (lf 6241869853) (lf 6241869853)) (node (lf 1056895) (lf 111057922768916) (lf 1056895) (lf 1056895))) (node (node (lf 100617059377319) (lf 7600896323561772761134) (lf 7748524331441874059332) (lf 100617059377319)) (node (lf 114912455614661) (lf 107762944606250) (lf 114912455614661) (lf 114912455614661)) (node (lf 958533) (lf 9076599801972504543244) (lf 958533) (lf 958533)) (node (lf 3506477) (lf 891795196839772182) (lf 3506477) (lf 3506477)))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 747687700915863588) (lf 110511187435657)) (node (lf 133603213615283) (lf 9371864833728054919240) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027432081) (lf 5239505895649074839560) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867093) (lf 747675606287958030) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7674638256168252850316) (lf 6715326497336932417564) (lf 909818389160345638) (lf 7674638256168252850316)) (node (lf 12416524441) (lf 725164211797442572) (lf 12416524441) (lf 12416524441)) (node (lf 5973401625) (lf 801715507710803976) (lf 5973401625) (lf 5973401625)) (node (lf 139105067163867) (lf 945838390622994452) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 990895282853224588) (lf 9297996769550045495326) (lf 1071965570347876394) (lf 990895282853224588)) (node (lf 9371806279240076607646) (lf 1107974029086474262) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087631) (lf 7231817308207136849932) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 6125057705276382412822) (lf 3547567) (lf 3547567))) (node (node (lf 12416524453) (lf 8855401021365870575662) (lf 1098986069003436100) (lf 12416524453)) (node (lf 129206509478091) (lf 909824992068845618) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712081609) (lf 7748542315054057996300) (lf 16712081609) (lf 16712081609)) (node (lf 3473729) (lf 9003083047152732979222) (lf 3473729) (lf 3473729)))) (node (node (node (lf 24740957921293) (lf 7895891089861657165840) (lf 90167201579044) (lf 24740957921293)) (node (lf 134702322573477) (lf 9298239990318203011150) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 6051171642093026263048) (lf 1744981) (lf 1744981)) (node (lf 1117027414004367540) (lf 78072573673486) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1252047979033116695) (lf 8043591149838238384156) (lf 7748515307749944885286) (lf 1252047979033116695)) (node (lf 138001528610995) (lf 725164211931660302) (lf 138001528610995) (lf 138001528610995)) (node (lf 1794139) (lf 8781596009781667708936) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 1098968476816801812) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 105014032031887) (lf 7600842277067709333544) (lf 135247849947178) (lf 105014032031887)) (node (lf 1515697) (lf 1157559254988521498) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 738667311950757900) (lf 14966972575) (lf 14966972575)) (node (lf 3293463) (lf 7453232285785140805654) (lf 3293463) (lf 3293463))) (node (node (lf 97318390243469) (lf 9298239976024551850036) (lf 1071965570348187718) (lf 97318390243469)) (node (lf 112713566560397) (lf 1098986072023400516) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930605) (lf 738668406630416398) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195211) (lf 7453232287984164061210) (lf 3195211) (lf 3195211)))) (node (node (node (lf 5301739535) (lf 8043744265628499492880) (lf 8781532974780047196196) (lf 5301739535)) (node (lf 101717107957927) (lf 9372063014101892137072) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 7748308125674411048968) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310421719) (lf 8781532962685419290638) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 972878685320454294) (lf 8043744272225569259548) (lf 9076707902657212792870) (lf 972878685320454294)) (node (lf 8389107757) (lf 141296774512654) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066955) (lf 7453124193896525578252) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457138711704186097745982) (lf 137447141097492) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1319065) (lf 9297996777246626889772) (lf 891810590002561074) (lf 1319065)) (node (lf 1630279) (lf 882796795087323174) (lf 1630279) (lf 1630279)) (node (lf 1810641) (lf 882782497342308364) (lf 1810641) (lf 1810641)) (node (lf 3178789) (lf 1125982378402332694) (lf 3178789) (lf 3178789))) (node (node (lf 131404458746023) (lf 9371900852629469298742) (lf 1071972167417954386) (lf 131404458746023)) (node (lf 114912858300615) (lf 1157540566511796298) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735759) (lf 7231799294908138962958) (lf 140203907735759) (lf 140203907735759)) (node (lf 3424599) (lf 7305712378589747757082) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1122313) (lf 3211639) (lf 8781559990880253329434) (lf 1122313)) (node (lf 11879686289) (lf 8043744288718243676218) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 141303753916524) (lf 5436465169) (lf 5436465169)) (node (lf 16846332147) (lf 6125057700878335901710) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175854089) (lf 9371864807339775852568) (lf 9224317882944665042980) (lf 26939175854089)) (node (lf 8120639543) (lf 909815644542287880) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164807) (lf 9002758780282980319240) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812229816) (lf 1071934784022609934) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1286173) (lf 7896026205547059920926) (lf 1125997771565187114) (lf 1286173)) (node (lf 8523341871) (lf 141297310842902) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 7305586270103599759372) (lf 8389369885) (lf 8389369885)) (node (lf 2105599) (lf 134148204101652) (lf 2105599) (lf 2105599))) (node (node (lf 1035927981531660455) (lf 9150422825756193669166) (lf 9076689904751377694788) (lf 1035927981531660455)) (node (lf 14027399367) (lf 111061479538730) (lf 14027399367) (lf 14027399367)) (node (lf 2023655) (lf 7748515293456293724172) (lf 2023655) (lf 2023655)) (node (lf 3277107) (lf 7748542320551616135190) (lf 3277107) (lf 3277107)))) (node (node (node (lf 122893) (lf 3391869) (lf 7453232293481722200100) (lf 122893)) (node (lf 133053122248883) (lf 9371909871923351961676) (lf 133053122248883) (lf 133053122248883)) (node (lf 1728595) (lf 6124949611188743929864) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 7453232281387094294542) (lf 8389566517) (lf 8389566517))) (node (node (lf 46731190542357) (lf 7600770212876601507868) (lf 1098969576328478758) (lf 46731190542357)) (node (lf 34638576115755) (lf 88520081621004) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901705) (lf 882780301003620360) (lf 8120901705) (lf 8120901705)) (node (lf 9372081034555501134042) (lf 1125982378402168852) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 52228882915351) (lf 9371864810638310735902) (lf 945866977925742634) (lf 52228882915351)) (node (lf 499761) (lf 1157516374034399258) (lf 499761) (lf 499761)) (node (lf 6376054815) (lf 693631315676971020) (lf 6376054815) (lf 6376054815)) (node (lf 3293449) (lf 7305649325995941199894) (lf 3293449) (lf 3293449))) (node (node (lf 3154485291) (lf 9298140893534214635566) (lf 9076870048736472842308) (lf 3154485291)) (node (lf 119860593524939) (lf 1157559256599134258) (lf 119860593524939) (lf 119860593524939)) (node (lf 136355549855944) (lf 945832894810177548) (lf 136355549855944) (lf 136355549855944)) (node (lf 3178821) (lf 6567779565245240213530) (lf 3178821) (lf 3178821)))) (node (node (node (lf 95118293082253) (lf 8043483056850111528976) (lf 1125990074983727140) (lf 95118293082253)) (node (lf 9002857885867424759972) (lf 9298239993616737894484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 7231763262812585050120) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827109511255) (lf 1125977980355821582) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12282224791) (lf 9371765730346996776988) (lf 9076680881059448520742) (lf 12282224791)) (node (lf 1126004373065261234) (lf 1157516373229092878) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 52232909840411) (lf 1098953083654602760) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153060609606975708) (lf 945847186716147732) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 7010483411371519295630) (lf 9371765736944066543656) (lf 1126034055449444394) (lf 7010483411371519295630)) (node (lf 2105521) (lf 1157532867380150308) (lf 2105521) (lf 2105521)) (node (lf 778329) (lf 9224110704167666089996) (lf 778329) (lf 778329)) (node (lf 3473689) (lf 9002758787979561713686) (lf 3473689) (lf 3473689))) (node (node (lf 103365905588364) (lf 7896044233139708969014) (lf 9003083073541012045894) (lf 103365905588364)) (node (lf 990906280989769924) (lf 1157562556342026308) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68726792233005) (lf 882783596853755918) (lf 68726792233005) (lf 68726792233005)) (node (lf 3490125) (lf 9076545766473557393434) (lf 3490125) (lf 3490125)))) (node (node (node (lf 3154370575) (lf 6715317487938654404632) (lf 7453376408669798318116) (lf 3154370575)) (node (lf 105015642841255) (lf 10805583892) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098999269653364932) (lf 7231817306008113594376) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372063017957968363734) (lf 7453376396575170412558) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 2080612379) (lf 9371927859933582409756) (lf 9224317884044176670758) (lf 2080612379)) (node (lf 12685107357) (lf 1157560353694859278) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 9002650696090946486284) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578824383) (lf 1107983372787269652) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3557138469) (lf 9371873825534146887724) (lf 9224263847445717893170) (lf 3557138469)) (node (lf 118211393167559) (lf 1157536166049300518) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 76973062045708) (lf 2105561) (lf 2105561)) (node (lf 3260711) (lf 7748434234160559046678) (lf 3260711) (lf 3260711))) (node (node (lf 1071953480082833550) (lf 9371909859828724056118) (lf 1099009158747635820) (lf 1071953480082833550)) (node (lf 131405666967695) (lf 1098989370558283850) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773452495) (lf 675618016679084046) (lf 140203773452495) (lf 140203773452495)) (node (lf 3375457) (lf 8781451904489196240922) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 40134926082057) (lf 3342711) (lf 945840591391571994) (lf 40134926082057)) (node (lf 16174686353) (lf 9150566947541339553850) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 1157560360137310318) (lf 5436416017) (lf 5436416017)) (node (lf 16577880275) (lf 7305649321597894688782) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907356971112272592904) (lf 8855401009271242670104) (lf 1125990074984267812) (lf 82209907356971112272592904)) (node (lf 8120639529) (lf 1098966828892192776) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068439) (lf 909801896485928968) (lf 135804653068439) (lf 135804653068439)) (node (lf 68727731871803) (lf 9003083042754686468110) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 33537051025421) (lf 7379535385880762466334) (lf 107759387836458) (lf 33537051025421)) (node (lf 12819325087) (lf 1157533965952270358) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 8781325796003048243212) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 693636808805924886) (lf 3187075) (lf 3187075))) (node (node (lf 10920724719606218145800) (lf 9298077843139431333934) (lf 8781560013969997512772) (lf 10920724719606218145800)) (node (lf 14564270277) (lf 10805411882) (lf 14564270277) (lf 14564270277)) (node (lf 16040911047) (lf 9076680866765797359628) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 945838392368316438) (lf 3424565) (lf 3424565)))) (node (node (node (lf 221199) (lf 3506557) (lf 9002758795676143108132) (lf 221199)) (node (lf 33538661834773) (lf 9372026965513663807564) (lf 33538661834773) (lf 33538661834773)) (node (lf 185823505580115) (lf 7305541231908302716936) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664576181) (lf 9002758783581515202574) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1243039680132481045) (lf 8855148809891132719132) (lf 7305712385186817523750) (lf 1243039680132481045)) (node (lf 67623924949035) (lf 945844441829752844) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384969) (lf 9224254817156718952456) (lf 14564384969) (lf 14564384969)) (node (lf 9298289549712696230074) (lf 909811792090447892) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 34636696838159) (lf 8855401012569777553438) (lf 1126010965704917034) (lf 34636696838159)) (node (lf 1564857) (lf 882794047985975322) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 9224065668171392303116) (lf 14967070935) (lf 14967070935)) (node (lf 3457297) (lf 8781388851895389683734) (lf 3457297) (lf 3457297))) (node (node (lf 1417261) (lf 9372026949020989390894) (lf 7748542346939895201862) (lf 1417261)) (node (lf 1679437) (lf 909834887673495620) (lf 1679437) (lf 1679437)) (node (lf 136355549610152) (lf 9224317869750525509644) (lf 136355549610152) (lf 136355549610152)) (node (lf 3227975) (lf 7748371185964799000602) (lf 3227975) (lf 3227975)))) (node (node (node (lf 94568470151309) (lf 8043492064049366286352) (lf 7748434241857140441124) (lf 94568470151309)) (node (lf 1098981675520925860) (lf 9371927891819419615318) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 102762974726248130400518164) (lf 639585921125171208) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1684412239320891446) (lf 7748434229762512535566) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 963870386419859607) (lf 8855274910680699322396) (lf 891803992932794406) (lf 963870386419859607)) (node (lf 1126004372998078618) (lf 882794047180668942) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 67626072629275) (lf 5534662810227242549260) (lf 67626072629275) (lf 67626072629275)) (node (lf 2089087) (lf 107756703268884) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843072142) (lf 9372080988917983051816) (lf 7748515314347014651954) (lf 8191210140627843072142)) (node (lf 46734412161093) (lf 1157559255659610148) (lf 46734412161093) (lf 46734412161093)) (node (lf 729121) (lf 7305658327697637818380) (lf 729121) (lf 729121)) (node (lf 3391773) (lf 882787994900447254) (lf 3391773) (lf 3391773))) (node (node (lf 26941189349415) (lf 9371783759039157452854) (lf 9076743951245441122378) (lf 26941189349415)) (node (lf 44535523139655) (lf 1157555959406379078) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856700463) (lf 1071934784021889038) (lf 62129856700463) (lf 62129856700463)) (node (lf 3227987) (lf 909811792090578970) (lf 3227987) (lf 3227987)))) (node (node (node (lf 10671497359) (lf 6862900447727854010392) (lf 9076689887159191650340) (lf 10671497359)) (node (lf 135801968418967) (lf 1157502079175065608) (lf 135801968418967) (lf 135801968418967)) (node (lf 47834326425623) (lf 9076491713382424199176) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372063017957162926262) (lf 9002902898769591320590) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 3959676955) (lf 8043537107742221467678) (lf 1125991174495895590) (lf 3959676955)) (node (lf 16980091061) (lf 141297579147284) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855771) (lf 747674506507747340) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204310257855) (lf 1071964470836232212) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11544101029) (lf 9372026947921477763116) (lf 9076707909254282559538) (lf 11544101029)) (node (lf 14430101703) (lf 1098969579348983846) (lf 14430101703) (lf 14430101703)) (node (lf 9445732885817342951584) (lf 1125976880844193804) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424553) (lf 7453367393773962166294) (lf 3424553) (lf 3424553))) (node (node (lf 3288719401) (lf 9298276005921082507318) (lf 1126035154961088620) (lf 3288719401)) (node (lf 131406606491851) (lf 1157562556744679498) (lf 131406606491851) (lf 131406606491851)) (node (lf 8855513644349823500462) (lf 6051225688587089690638) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490145) (lf 7453367395972985421850) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p35580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4c07953218e2e1c744fe871914060d944f285cd07422a6a98fc0f50e2e1c6c500871d13fa1c64501870d0af615dc2b88359069a11e4096862b11ae1a2498a8119104a173c2e6872912d2279439e83db00b62194106931d8842029298dc20d0842183298cc2eb0da54c5e46b805d025d4c5617885170d121b4c4119313907220da988d30d10ca0064987c0f311214c362bd835906ae4c32921d2430b714c3602d80b28eb71cbc3ad530b82f616e2301cc29174e0afc5db41c397422b0c0e18b5a8c03180c2c08600a61315dc1ac835301de000c07953078ae20d641a6812ea4e3188c93853058c4a0b4c11d5303974230440f28b7aa6032fac1f18c22a44b186c91252ff857e494a97ec59d0bf520be169810c8e6720bc39952718e321c5c35b84ff0e451dee3bd927106e54bee1319244a5f30d5c1a2800f001207ca97bc4db087d4bd638b854d0afd4bce10a817b03694b8621592e0a59f15a438b92cea5e30d142b4815ca5df188414452ed82da04b2963c561258e1fea961c5612586117a975c5610dda210c3fb52e9904a1a1a973c16d05ee0c6c1ad52e58c2e161a971c20f03ad4b861b283a2a5bf131423952d1884a150496d92d10afe0eb4262836ca5bb187414652db8a32146c1b652d98f560cea96bc481111d4b4621292d10afd4b06960833aa53319ec94c86790c3e0dec25152d584ce223a969c6150cf14b461c8840ca59f103420885c30bf919ee33d85830cfd4b363108238a597187433b52c9857e08a2926c72f10051d2e926874aa58f1a1c962c72910494b0e3fc87ff90721f9a3ebc72d0ffe15823c7c5150bae07341e3878f10021f5a960c7a91087211442152bf90621d2a95ec2c1220d4aee37a8678a5730b3c13b8b658c4a08ea5b1cb6316ca0d6a3cfc16f253a15dc1ad47618252091c3b088270f3d4ade30e858681d705bc075415782d6055a95ad10f0b12444a959cb8d17160d6a958d0c9255f162486252ad8b1242ca955cb6716d20d6a954c59b0b0d4a9e85292a58b12427a951cee70b123baa950c44117232e443a5529f8b12421294ec16f01e14a6e0b5831f02ad4a662d285a300294a5e3928188a52b2e443b952938fa21f7a948c5891b11487623f921d06e54a3e2ce8586a51b17042c3528b90721d7a944c7150c160cec40788110f5d4a1e41c880aa50b1f7c419c81910654a0e1c98382a50318842c347ed908a1fb23ecc809108a1f6293fc7770e9b201c3a64a4f8e3a1c6438b8a550bba293a93ec1e503d22b6a93dc71d0e321c5c4e189bf0b9a268293cc357068a170c0fa52498c3e49223e1c7f50f851c963bd84410e4a1f9293bc76f0ee149d6392877aa4e71dec1ba92718e4a1f12922d245031949be1329241166949b638e871b0b6e16e41c2819906e206243e187f50ef149ae2ca85b6a4d3486c1ba52678b2a161a932c5c124c71c7438b92618b2a17ea92fc47d24ab0dd490ec44124371ef45c8c8310fb91f4640c87d08e471c6438b921b0e461af435b862517212cd613282288e472cd4391921b0b0e185c312925497c718942c34b4f879e0db259ac58317c62d3c912921d166a2d2a90ec04516aa16345d04b4fa43a2e9c0228b4ea43b162490e522da45a1f6a90ed21d169549565db858917652f8e90d858324a91d1641787448e47486c38c87170e46160c5f186b893d317842ee89e8a4bb099423e9252a4b718c43179257844e494421f52198fea1f8a5f1c22117230d341a282d48fc3201c3f047239722495c30b861d0e4648324fcc71d0e361c5c50089f90bb627aa3cbc3930b6d1c8e92d8723182a0614110834506a60a2c613871d0e361c642bb85690b162f442db839309422f8c23e89f30b9227d2391d25b030a08841a283530516133c38e871b0f2e1c8c3bb921893ff06640c547978e361c643cb87e1044a27fc21f525b84ca309c92cc589182d495e110921b24ab1c6438b834d068a0b5435c5253888208a4928c7e30fea1e62927c1e903192e4631184fb172149364188792a497307c1f18be6a4931c6c38b8353068a19dc33c849b051127fe31a863913fd491e0c592458ee61c843c98228a4871c7438d857b0aee16641d185bea48306349048792a47f08943c987210ee6062a91ec263166148ee2c68b5ea4731664205476f905e1dba91bc591182948d64038796a46700a405852318cba2702915c65b14a5489638d8719049e19325c8d22517222e82912c04500922d1290dc7190e2e16142e2921b0d7648949158047169548ae2b885690a0a16149158b91972248be2c48ba697231c6c38c864b08d2162c5c8522d905e1eda915c049244948a62c58bcca44f162460e52258ae215a4282858517e61c6c38c858917f2192c2348bc18b162f0290dc185068a17142c2871b0e320d3416a921b17e616245fc864d049e2d5a911c589184d48869088c1ca43716141a6834505aa011c90d521f838a2d7290ec04517412d5e2c0871d0e360d5c1a9858b0b1a2d5c2db85b9074206d290dc71b0e322d2c2c48b4f0c9a093c59ac58d166948660c581990b71485e41887bc8f0f20643c352158e361c644c189a90c6226aa909c5850933126422652118b123042907c5d10bae29a2906cc070b12300a905c785241320c43b9520787c60dd2902cb2903ca2c5a901c1e503192de660281e516f1480620e820b0c15) (ReplayFast.packedGroup 6 0x7ac033812f11d107ae38b871b14821c64521862d0e3a1c6c2dc85950e2e29044ad829f0b7e21940b987170e32290c1a6857106b204bc47482f10a2e05942bb83530f9221a40f580170032082e079889683d71c7438b8a3f0842082c38c8a430e1a0d5c1a281a10efa1dfc3938729106e1cf43d6880d0da6028c19d860b00d207ac0fd927a8f931c7438b8a3f04161c6c520870d0af60d641ab80b3002e00bc0d088970f0212ec39588290d11019e38b87c9139a1c64521871d147e15ec1ac835702f606c44b980b300ce21a2432c71d0e36166c0d385b88f931c6c38b8a410e32290c38e8353068a08f431887c9182a48943268bb30b0618542dc8c17034e1f563db8b7a8f931c5c38c8a430e3a172451f47b984420d4c1a2859b0b2e2e0461387b785161dc613280228e431c6c38b8a410e32290c1a9834d0c5618c412f89cc8e3f1d7c41c875288331cac407439b86a60d34315825e80cf045c0df85cf009e019c561435f90221f220c3c5970cf1008e38e871b0e321c5c38685770ae2280c4fe8a010046278c20e84b7030e0e6c1af8969040e173c306880d0e521f1c38f841907191c7e38f804b0e2e4c24448802313c615ec1ac8357002e006c05988648e3f1c5c38e89fd0046278c20e871b14021c64501835f12d2173c38682070c1a202c393878b0736305431889c505de0d4c1a681cd0c1305cc12f435f8e2e0e6c38d8a0100461c645018353069a0d7c31889c504be144638e871b02f616fa20cc35d08f10d7e38b871b14024c2444882a107361c744fe802313c612dc20e871914061c342bd8571182a1a242e6882913ca1cac3e48419071a0d7c1ae83da88331c5c98488910046278c00b801b261a21921e3c1b102fd0e6e38b871d13fa1c6c500802313c612dc20e871914061c342bb835906a618ac1cd8969040e173c306880d0e52209434482a126450e6e38d87190e3a008c2db85830c9a166c2df862b0e2e0d5c1a9834d25e605ec00b81db06be4c24448435f80961c5c38e89fd0e36280401189e3096e107438682a10d122094394835f02ce1cf446b805710ca0834052435f80961c5c38e89fd0e36280401189e3096e1c64501870d262a4c1c2e6886500b627920c3c02306d61c6438b8a030e3628044f7862f0e3a27f401189e30af615c41a9834d030e27941ed804b06be30542e7896900b6017443288d7262e0a7c14d851112ad0d7e38e871b0e32192c2c185b6830f17341af8bc88047061c1ae87170e3a27f401189e508321c6450185cd0a2a1c6c500870d06a60d341cd804b078e1f4c3ea87270e56202c41e860d066e081c10586d312d2255c31586310a2327140bd825e87371c5c01189e50736005c2bd835906ae02cc3048864830f0e6c00b85770af60e8c38b871d13fa1c64501802313ca17341cd80170ad20d641ab8353069a0d14006801106f6057c3cf8b2713ee2474062889080470e6c00b871d0e36008c0c383652485061e38b871d13fa008c4ab839b002e1c64501857706b20d4c0c385cf262225a20c3c7190e2e280c38d8a0113de18bc0c38c148047144498e8c150046061e38b871b0e3215dc2b489ef0c96185430c8c171806061c5e4839317ba128423e89f6830f115c58640238a2206641df839b002e0e142bb844f06ca4b845e483630f6e1ee438f87210ee21cd41cd83850e2e0034009837900462bbc5bd89ed00ea061a98ec7170e36280438c8a030aee15c4315862f13de4c3e1b284788a230e6c00b87170e3a27f438c8a030af615dc2b885cf264a25a498688650a220f6c025805d11ae4c5c4f7930f264e4c1a987c39b002e1c5c38d8a010aee0d641a984bb261d4c1e38c871714060bc428b871d13fa108410681690e3628043868359260d4c5e38c871714060bc428b871d13fa108410681690e36280438683590c5e12cc983c6891046209439387290ebe1cf43fd81270142158407a813b00d24bc448e45118e2e1c744fe87191406173c4b493250736005c38d8a010e1a15dc2b8835906a60d341ae836513de18bc25985110d12208c39387e708be03cc44880b7262d182638b871d13fa1c6450185cd1586014498388d687371c5c38d8a010e3a27f438c8a030af615dc2b8835906a60e6c2e785cd12d22794992931d26420f6c025805b00ba219446b8169041a145c17886090e761c9c3af812702524c7c25d932391224c8c995c00301dd4c9638b871b140215dc1ac835305424cb4987531d8e2e1c6c50089ef09661c64501862f0e3a27f41cd85cd13ca173c4b4870d06ae0d3434488250e521cf498e930d1542219410686530c9618242c1930b03b54c7638b871b140227bc2598719140618bc3868689104a1ca439e871d13fa0e6c2e689e50b9e25a42bd8571264a18241d083da8c13012c02d886502d24c721cdc7170e36280438e89fd0e32280c3868a9b07360e849928609101a1ca4412932d265627bc31784b30d114cae38b871b14022a6c996839b07421c744fe93250c122034394877f17924cac25d88910066255c2c981a0a65b0a7c150895700662242995ca9b07360e8438b871d13fa4c94304880d0e52209438d8a010e1a15dc2b893298d124c9e31584788c131c5c38e89fd0e1a15ec2b885690c1a182420c8415084217644f289ed10ca0f6c0538410a64b082c106895700622192991c57706b2)) (q (ReplayFast.packedGroup 6 0x1cf4052809d082e01a452883791389091e10480190e2e1c6c38e8a6f054212ec0b3870d0eaa1dfc41280e70182072c0cf8687030a19544f241cb8e3a1c5c2b48359068a0de40068a511502057c039894a827f1c5c38e887112ba082498488a300321c6c53782a10976059c025870d0002000c00380050396029439e87290eaa209409f80e683971c5c38e871b0af615a420b8a510822070e2ca85b8820f1c5c38e88710e3629bc98488a3054212ec0b3870d0386041c20d8417083e015c5288a3306f2091c4ae801901d22a0c3ac8003000a072a123c71d0e2e0de438c8a710e3629bc2bd85770ad200b44e283a325c216b404583cf14b2102c31785fd0efa2c3a0e1c7170e361c74537930911460a8425d81670e1a08041048205137e25744bf8191038603a454187590006001c0e5c72d15fa20ac09fc9e50caa1a1a083c7170e3a21c438d8a6f2612228c15084bb00961c6453885770ae20d5c1a989ed002e006c00c8a3312ba27bc0da81c312fe018c02f81070c5618bc9878a58820f0d342b88359025a1c6438b871d14e20bbc0b9871b14de4c2445182a10976059c025870d161e1a249128823104a04fc58187270e52252c3c587ad020e072c19d82b71451070e00b835306ae1c5c38e801912ba27bc0da81730e3629bc15084bb0e3229c438682eb25e6274431881c3048d27be38e87170ad20d641a2800b001e0644565815f137e01c44a542eb8e321c5c38e8a710ae20d641a9834d05e20bac17388f913a228a409692f3020e002c0c8894b159601c44df49ed82ce03a40528755104e1cf209fc167104a20ac394872d0e7a1eb43ac80a1067604fc07249e58e3a1c5c2bb856906a60d14254829113c729840638022939b137c535437f8e3a1c5c2bd835906ae0dfc003837b14a202c45198871003601cc54049c58e2e1c742bd835706b202c443885770ad2105c20f841b14a228cc02b840d079e0e8a4d0c1e716f91e8642287a092e70d641a9857701dd25a623f8a6092b720ac4abc8010eb124de5b98b9503ca2f7a094c2f102512476318931882872edc5c08353068a2cb4144814291d31d5441387fa91af1cac39f40d18aee15a41ac8353068a034494e800102bd225e39888698ece0512319c7190e2e305438d8a730c66296a41cc6610f26205e41888168fab1c6c38c87170c2a19dc33c864d08f6098411e87b9887a1e7692882248f1b2c9c5d98353068a0a3460b826700451e2691a82248c1b2f74601847d182d081e38e87190e2e081c3068a708efb161432547619766305c1a983450fa91cee059887087832f541e08bfc8e431c6c38c871714e6196c53346cd8ac21a2496287fa8c1b17444c045559386177c52a42078e3a1c5c10342b986ae0d4c1a68345000a003c3cf4245977248f45c2420b8e3a1c6c2df42078b9a175c4bf41c38d121e7441c882280af1c7438b8a3f0e32290c2e481c31766015c5ad8717040e27341208b0c840f0d4c1a68254839b0e841b441c3839a070c007800b040d070e54d805716b61c5c1ab83530385081e38e8717147e15ec1ab8359016221a4106870d08421834407872b0ffa1ebc4068729104a2bbc53c871b14821c64521856906a60d341a28b270f3e057c44b893709760a840a0813f0d121584366833a839b015c38b871b0e3215dc2b48359068a001c00180010e422c9c577815f182a24dc30d81330c9a192c5a59309112e030c0628023146e08ac25184430229070e0da8b7b033a256a0a1c26300450426397874280cf0d5c02b87170e32290c38e8a3f069a076c4b985cf0385015e38b80570e361c64521871d147e0d5c1a288650b7216540fa89a10b924c0a02bc067009605cc38b871b14821c64521871d147e1c3402b8a2f096e1074084897302f627341b4863105d60a6c34488230e4e1e7412281430f7216da0a1c71b0e3215dc2b8864d0ca618642384109840e173c17781cd0c1a4a1c3c5405780ce012c0b987170e32290c38e8a3f00ae005c018886902d2083421080a50e761c9c3c58109139a05ec4b985cf05de0732084c71700ae00cc44b803110d21c6c5208719148618c4084405780ce1c5c38d8a410e32290c38e8a3f0af615dc1ac835706a6015c31889cd02f625cc2e78a9b01e62c3444b80e100c62c9c00480b080af019c02581730e361c5c5208719148615dc1ac8353057221a402b88e900ca145c178817b139a0a6c0a180b50415050e0b2876080af15ec1ab8359016201a4033804b02e61c5c38c8a430e3a28fc38685770ae20d4c1a6805712e6081c2e782ef14f22a6c0e687890f1a1cc43958767107a03cc586812d0da6225c07080f50aaa2c9c0a18149126d0ae60338091057205ec03142b98e2e15dc1ac8353139a082c084c71b0e2e290414d871914860bac38e8a3f041a05a40b9870d0ae20d641a684bb0efa02d4474812d11ae1c9c3ce8837048a042419d87ad0e522094344410984421c5c38c8a430e1a247449b81070212282c51e82b90a1a1b3a48ec71706a60d1418a83131342008c0c892f90511235e38d871714820a6c448c70d0f93208c344477d8e361c5c52084bb05361c6452182eb0e3a28fc210820d02d2019c02581730e1a15a41ac8345048e1e74393873b0ea61eac05080e5067601a4060813f02be24da0f5c57b06b20d5c01880b280cf1c5c2b88359069a) (ReplayFast.packedGroup 6 0xbe38b871d068a15a401980c106b2056c4a5834d026e03e451481eb14b20e6c45180b7005e1a6416d439b806603044b941eb8e2e1c741a28569006603041ac815b129603e451480d30aee0d4c0e4c095038f03bc45140958e2e1c741a28569006603041ac815b129615dc06280c314c2008c2218095094900be38c87170e3a29c4178851702ca00b438d8a6f0e1a15ec1ac83570c5e12cc3678837107620fc39387290e5a1d4c3fc87e90eca158422f81290786019c1d68a51082e104c4388a33016607ac017801712ba228c14f80e881a70d341a285c505b502562cb86710b0d00ce06980330e4e00b438e87170af615c41ed8095155a000c04b83c514b20d94519409587361c5c38e802d069a0d5c04a81db12fe071c0e48b5487371c5c38e809500661c9c41b871914e20bc428b871b14de1c3448e86d307362742069c095005a1c7438b8357069a015c0ed897f040e0154561409581a6025401987270fce1c6438b871d14e2145c016871b14de15ec2bb857106b20d4c20d83db06ba0d9452c862f0966117c05b932b1145106e069809500ae082c04a802d00062ab2105c71d0e2e0144014887081a702540d8820a812b1c7438b80330e4e025c52c875f01a6025438b871d06b20d4c2bb80f3114602d44e8857b06ae00b405988711466082c1e2817b009e25fa069c7170e3a15ec1ab8359005a02cc438871914e2145c0b285710252014403383db06ca28cc38b871d0af60d5c1ac802d016621c42bb835301e62a0c00d88a2812f1c5c38e857b06ae0d6401680b310e21f9c3af871914e2145c0b2871b14de15c431784b301a604a422f805106ba025a069c71d0e2e15dc1ac8353016e034a1e2c7170e3a15ec1ab8359005a02cc438857706a629fc00d80d381e6228a04ac8650e2e1c742bd835706b200b4059887100661c9c3e9875f0e3229c4178851702ca15c42b4809506ba0d9402b80510836049c55a83c501ea1c8c1d28ac90a12273204ac7170e3a15ec1ab8359005a02cc43885770ae20e8c04a8051012f0f6c033409580222ab2019c7190e2e1c7453882f102ca00b438d8a6f0e1a15ec2bb857106b20d5c3a988230066274498488a309760a8407380e5002e02dc0598a5910e2006400d895d146602540b9817b12fe013c994820506ba0d9402b841b0f1d02563868353069a097c315868880671eac3b487530e321c5c38e8a7105e20594016871b14de1c342bd835906ae0a6c3c088a30f5a155c25684b714c228cc4b980d301aa252c01183130676051c03480af10e2025c38e87170aee0d4c19a8209012a25740a380331296034c94e40978e2e1c7438d8a6f0f5a12dc51984ad14c2155c3a9878111460a6c3d587690e3229c41788165005a1c3455680d301aa252c01183130676051c104809712ba00cc53f47ad8e2e1c7438d8a6f05361c64538863111211e2e38686888f030a6c0b284bb016a03923aac1670a2e02d4094473f8e361c5c2d2827d0e63188433c472b90221e0228ac353069a219412a43118e361c5c969413f8e361c6423486190c9504b64138754820f1eb419d408b8e4e1f22016c7170e3a00b401380090016020404189bf0c02022c9028b1281171c5c38e802d2612228c013807f1296020c528853b010226fc18a800d00160024034871b14de0a8425d816700961c64538870d0ae20d641a9834d068a2794061865500461a1c144882110461cc439387670ebe051407a812d11f2145c07c8129145202d411589d0804f1c6c38e857b06b20d5c0588029004e16fa016c7170e3a1c6c1ab834510e204fc04580170002000c0038005005a28cc20f8107137e49ac0fd41078e2e1c742b4834506b2057c4a5871b14de4c2445182a10976059c025870d040201c40528acd0e7a2794394865525d1027638e87170af64b3c300408b8e2e1c7443893091146091c0458a330036027408382ef8e3a1c6c935410795022a4c38e87170af615a42088a9d07d6294204ec71d0e3600240058a8713ca165c2db408b827e041c38b871d10e21c6c537930911460a8425d81670e3229c4386857106b20d4c1a6851500d20024005808b14a2105c18889bf010e252c29d809d066a08144bf92f313a218c405a868911f22084096873101ea21a204ec7170e361c74537930911460a8425d816700961c341a9834501421cf4177872906260272188c7170e361c74537930911460a8425d816700961c341a983450402028439e82ef0e520c4404ec82500461a1c32a8290811714540058069027e1c5c38e9309114621c412381070e3629bc15084bb02ce012c38c8a710e1a15dc044808b129626fc18a820105de028404e85590836038402b814725c21d9c52c87310c5e208434442ef8e2e1c6c38e8a6f054212ec0b3871914e21c341a9873d0e7e1ca439588250f5e1a2419d863105de2744979897e8a2b1c5c38e9309114621c409f82470aee15ec1d185ad06ae0d144e2851505d64b3a28ac13f0e2e1c74438871b14de4c2445184bb02ce012c38c8a710e1a29441bf89bf0c0201d41008af115ca02841f483e30e7e2ba439583cf0ffa015c28a856086ff0d5c1a282eb832207ca123c71d0e2e1c6c2b48359068a0044006815f129616641bf85b714c20de40628a5100e62b3209fc7170e3a21c498488a302ce012c4ae8019041204fc10582470e52))) (q (q (ReplayFast.packedGroup 6 0x1c5c38c812310e608340b4870d06b215a41a280170006057c4a680730c16028c409814190021d02091c3590af60d5c91940d18e321c5c016871b0aee15a41ab83450bb2177c4e181fb05720654007800500262294501929901a101f638c87170e3629cc016870d0c564c244528167054212ec3448825104e1cf4406807d0096048c0138873041a108430580a50bb2006c00c8a3512be080c52a837f0281080e2bd856906f21042091c07d00961c6438b871b14e618ac98488a505421c3425d8689104a209c406873d02ce00b4034809310e6020404189c314aa080c20a85df0c15024e1068421014101f638c87170e3629cc3159309114a0a8438684bb0d122094413873d02ce00b41ac85770ae20d4c1a6812f11f60e6c439820d084201f40498069001a002c05080a3009e014400d80191302290c51a895f25e64b843294093805a1c5c38c839b10e60834386871b14e618ac98488a5054212ec3448825104e2034210860b0bb215ec2b48357068a048c0498011001e10440fd85548283177c4e140938282024c56580e11599050655480e11559048e38b8719073621cc03e802d08420d342b88359025e23ec38d8a730c564c2445282a10e1a12ec344882b10021d6441288270ff6059c2b48345150229fc54180e7024603042b0815f0282253203ec02d041a1c3438c87170e3629cc3159309114a0a8425d8689104a209c40684210c16176439e816706b215ec2b48357068a005c003800500060004051815f082207ec4a68a5500fa270a1cdc3590af60d5c0598001015d0e562548a6685b31c6c38b85970ced034625480d0848f19ec068420b8c2a081e2cb858680ab015402b41eb872a0da20e5c57107b5034638c87170e42034453341c98c2a1f540e3c44f0c9504960b382a1097603944ad8688822f18542c340d1818e2cc2033c06711ee239408188c480cf019c49880fb144502662cc8586812f0d941ed408b8116025c16082c31719025e5d682bd17750256397876c81172cec5a882bf1679019e07e80f9129100ce2cf85fa805f0e4c1b5402d8e3a1c5c2b88359069a00b4017812f11f100be01687170e3a15ec1ac835706a60d341a28033018200bc059879f10e2228c04c805700a229fc0708aa880ab081c561402f805e00b42bd857100ce059438c87170e3a29c428b82f1002e022c52c8095012e049c0168357069a01540eb897e813315c4017802d0af60f6204bc02f005a15ec2b8809700cf0f6403340978e2e1c7400b808b14b215dc2b880970c5611e401683bf06d202641058ac281330d34016835703ae081a04bc75f0e4e208c38b871d0736228c38d8a6f09760a843c54095805e00cc060871d0e2e15dc2b8856906b20d4c1a280f502b6252c07c80fb145229ac28486b50391022e017803301821c6438b871d14e20bc428b871b14de1c342bb85710ad20d641a983450c5e12cc04580f502b6252c07d8a6b0a12141434c84370d9e20ec39487e908ba02dc0e3408b8e2e1c6c38e8a6f0e3229c401980c105e2145c2bb835906a6071c2598165054202dc074871f024900be045802f0e3a1c5c04a8a6b09fa00cc060871d0e2e15dc2b4835906a60d14000800702be128c4a58a61018a071a045c71d0e2e022c52c871b0132160c2db871d0e2e022c52c81170e3a1c5c01780f50116296404c871b14de0d5c1a2834d06a600cc060879f11460a8425d809514d613f4280871914e20bc428b81650e1a15dc2b480e1024a1d7c39388230d121a1c31586310caa274431484a5045a278a045c7170e361c745378357068a0d341a9803301821e7c45182a109761c64538870d0c5e022c04b40998e2e1c741ab8345069a0d4c01980c10f3e228c2bd8359005a02cc438802f012a29ac27e85770ad2026408b801912ba091c2d684a301a22984062894a822f1c5c38e857b06ae0d6401680b310e200cc060857714fe072c02892e100cd026638b871d06ae0d141a6835301821e7c451857b06b200b405988710aee15a4519801b048e2a6425189691525025601980c10e2e1c742b48359068a0254297853314a2252c044815e812b133c01781170226133c01780f50066030408b871d0e2e15dc2b4835906a60d1404c81eb021e057c0778095114602d44e8822b045e008c0638a6105b21c6c38b85770ad2160433c800d095103462b480c1068a0d640af871d0e361c5c2bb80d1001a002c45184a30cee279216cc569006603041a28359005e045c087815f01120ef20f5c34d068a0b5a04ac033018200b438e87170aee0d641a980ef1552025445140d386a60d1414485a505190266267802f0066030438c87170e3a15dc2b4835906a60d1416985c50d6e1874311828d094a008c53080c7038d00be01980c1005a1c7438c87170ad20d641a9834502b6252c0178a6b01f614cc558839b1146030c0118095016a274404c8b510b8a1af435b822b25b9026638c87170e3a29c41a683450d321a7c514822b05b1025638b871b0e3a29bc15084bb0e3229c4178851702ca00b4386857b06b20d5c092875f0e4e1d4c3fc80e90ac2005c04c873a805f00cc06087170e3a15dc1ac8353038e00bc38b871d068a15a401980c106b2056c4a587190aee15c406280c314c2008c04a81eb14b2110c28384a50b8a19c435c40958e2e1c7401780d3012a29640f5c0b715fd) (ReplayFast.packedGroup 6 0xf8c0048b1709520a44134848313cd0f7e1ef8ae90b36165c2ca8bf516ee07941ab834503ea2ff42cc87438aee15a41a98345001212a414883c287bf165c1ef473b932a1a744de465b984607945c443df8b360f7a26fc6e10bcd0f0e38d8717078512de5ef8b29176a120c15f826713ad0f7e26f8595096e1c6c38b857b0aee15a41ab8353068a07d439d859908160024254829107be1d0c1e1c3c30cb6196432b89888cb71c5c38d83c30046196c4da474386a60d1400482910ad215dc25487190e2e492c5988987135a26ac4d282450d36032439389a7021624221efc353068a002414885690aee12a438b8741126e1d0c39383df03ca16b43708b130906291a1efc0f50e3a1c643868a7b16fa2ca40ef81e104d2120c01189f313ea279c371869b07be27c4305810b1012225c48b47438e2e0d341a282d70e8607942d686e116d60afc509474396fa2ed45948265057e120c4eb4741983e07945c2473b8e361c5c2bd856918462e2461681e50b32102c5f59301135226b432c86570e7349cc0c644b786ae0d1457d840f15e22bdc0fc86e1096e144638b851113591cbe2c185770ad2113408a814909511cb66138c09027e2f52394ca5d0d3a297a393c58306a60d1411d800905211b4e5bd8c1704ca2eca319c6a10d3e00aa26fc5710ad20d5c1a6834505b61424319871f175a2e6459d84df0b2a2e8c39385a70b4607d43698baa8e4f2e8c5cc87190e2e15ec2b48b9508160f8c390c6b514961a74524471f8ae215a4284834d068a0b6c2ca804917fe2fd41ab83450b36165c0fa8bfd0da71b8433846338ae215a4284834d068a0b6c3198bad17322cec26f8595174616b438f86d314191c7e2bd856924711b4e2d68717149e1a745254633869a0d1416d8595009215c42b4850917fe2d145fa82c303ca16b45bb86330d6b1c6438b8a0d14261a6c50846718e2e00ac4dc869f1335194e38d8717005618b44e0463d92c6176c4b046338af615a42d085a70815103e2bd8569081a103a314c96b0d3a25ea2d6c5e10bbe00b22aacb4d0586308a288c3e30b322b9225bd27d0b362b5a259c07300ea242a256cb3b17321c5c2b88569175a142426f86e11495117651d8a390b9e25c2206c5810af615a422e859f0819117638e871706ae0d1430085fb0b4207ca20ec165016e0a74074441b8c7a161a057c217015d0f162a1870a8787262c91889b08737099415f818d0717482c0de4337886a087c0584305860a1b6a16cc1450ece211439c875d01420cdc09342038856146c2bf41fb8e2a182a0e5c719055a191434b412f82da04ba0c3c621089903c617886d081a3158c2b383d880fb12fc2a384250afd015615084bb0ac223a4072402b80aa00ac00087190e2e01f42bb80f10ae211e452d802b06b215ec1a980f3114a034447d80b7160e2a0c00683a316120e1c51a40d180fa1c5c38c857701e215c423c8a5b0e3629cc0c3863513a607ec015804b0af600341d18a350a2203444c0887300b2080a0c3c7170e320d641a9857701e6229403e802b15422c3c070800916590156015800100a9050e30e86b880ab1c6438b83590af60d5c1a680b310e6050c0eb87170e32290c4c0805300a9050e2bd81cb01e300ac03e87190e2e0d642bb8353069a0004005800901e222940c3825902860e2c4e982431632038454741878e2e1c641ac8353005600242bb800101e2229400582b90e3a1c6c1a2818704c20a442cb86210b7216dc16c8199070a11ec1cd83c3048e2c4c0708a8a87872c7c0708a9287372c0458482478ef6062a0c3c7170e320d641a9802b001215dc00080f1114a0ae438d8a03048e1c6c38b85770ad2128c2548627030d0e2e38b871906b20d4c01580090aee000407888a500160ae438d8a730ad20d141448a030716031c53384a309520e562cb9248871712ec15081670e1a039458c8b130eb20994400882b0d0d07ee03e87190e2e0d642bb857106a60d3412f80f303f611e44e988a5161e02e452d42b987260ae2177c61f05b10a7e14f81a085731c7438d85990b6d034638b871906b20d4c2bb80f3114a01f438d8a73005a006c15c8aa101a22a0a175c3cf00c10ae625d8421041a05a400d80a5071a1d0c3da87cc84071c5c38c8a4300fa00b42e8863281a301f438c87170aee15c41ae845b01a107ee03e87190e2e1c6c53985770ae20d4c1a6825f08f2274c31a8a5a824713f425040d188f2296a015c7190e2e15a41a283590406000c0af894d02c600140038017005a1c6c0688a35083a1c74386857b06ae009c2df88730056083445282b90c16176420881fb02450ae638c87170e3629cc15084b7005a107438685770ad2203c4098811100220a43ab87cb0d0e039c1c5865509060e52101c7190e2e034451a83590af615dc2b4835706a60d1405888730406004c00880f102be22944a6801b150201c417781fb1385080e38b87190af60d5c1ac80b110e6034438e871b0ad20d142df82ef0822048c0c881fa82471c6438b8a55005a270c2ef839a81a31c742bd80d106f2080c2ca92cf0e3a1c6c1ab834505d616e2068c7170e32048c4398a5501a20ae497c839b8e321c5c52a871d1386180403a8af085731c6438b8a550572034409188730e3a0d642bb856906a60d14078815f114a25340398a8115e20064300837f12bd0ae6068802d082a)) (q (ReplayFast.packedGroup 6 0x160c38c870d06a60d1432a87730ee21c9c148871f134a030411580d50c9a19c490a89831112110c09280b9134512b606985950e8215a42bd806908220d5c1a281f30b061c6438b834d095a1d7c16d8597047609841ac89ad1356263c38f869d18590d66069835917d60fac61143598f560d341a282db06b201a4978879f0aaa0b0c1f58b408f572e541f58ba28f3f1d041ab834500d207cc03c89068e3f1c6438b89ad1356263c393869d17121ce45f544ad81a60f942c084ad24e201045b444ad81a6165421c87410ad215ec03484110e3e165c5d184ad17551e2e48d807310c51e0627e83bc8ee7261c3b8c71b0e2e26b432c89a88ecb1ef4418879316691d7e1f285830b021d6638c871709f61ada3a1c3750cbe1f04397c80710350f962cc83e48e4f1c6c38b89ad0cae26a2391c5010e450f962cd83e4848b091452346d38da6307a371cbeb0dc630b21f2c59707c919c62b4857b01a601a420885810e321c5c1de8439135a26ac4d392150d3630a221cc7270ce22f7a1f2c3e501a601045d543e58aee15a425080d300d20d5c1a281f30b2a1d041f280410e5d0f961e182610ad215ec06980690822160c2c0871d0e361c6438b89a5135e26d44d989b10bb62df45ef8c05031a0f943bc8bf50fea0ef43f184cf0872113c317864b18391d063a081e303d22e8a3a0c9a116d11cbe5ce847d17291ca6362802a8e4f0f9c1f58bda80e3218403889168dc711f460546d397be11f4602467187ca2fd232dc71d0e3200b4534869d1439144638c87170a2218cc50d869b1431103620683748c17206440245e78dc2177e01585a78b9200b2288c7190e2e1ca450b440f8b12301a206c7bf07bf1b840efc819100a179a091ca531352177452640d38246077c56d859b0b321c5c2c185810e321adc1ab834506a60d3495587230a022e6435c82d30af615a45ca83df0b3a07d45d1840b07c6002406943df8e2e160c2c0871906ae0d141a9834d25561c8c35b85010b2a1d620efc5970b36077a122c9e70cb229120f0c65924a5077e09181df0b32160438b85830e321ae435b84cf0b2a09140f082d30e461e2a0f0c357068a07d438e857b0ad20d4c1a6828b05aa1404205800903c2008c4f48743130e492c5fe424585662df460f872324e20b4c6028bb504ca494c23e800d17bd07863b28b13048a099c5b541df8e2e160c2c0871902461adc26786b905660d5c1a9834503e62b5c57b872324e214041698aeb15d2103c206828b15ba2bc4132925303ca144432b89f882470f7c2ca812315b600342cb859b17462eb45d586e1172a1c5c1ab8353069a0d140fa92ab0eba07842d382610bbe2e7423e81de8bbf0d341a2860b05b61c9a2d3c02304d2002458b41e18aee15a425b41238b36048a0efc02d136a19842ef881d0f860dd20e3c6a9250a1102091c5990b2e0d5c1a2859503ea1d7c1ef835302460a4400485810e2e15ec2bb856915f62bc456b8af708222b940f286e1077a13f457584a108fa26d2091c357068a16540fa875f03be0f7c2c1871d0e321c5c2bb85690476169c0918009095207840e383c317ce2cc43058c0908fe26d44d789b30bb61a6c92a460b8b0613f422641c78ad215dc25485830e361c6438b8741126e16b40f286e1162600ac3c0848306ea291c53287bd075a20c422687dd16f218b45c081c7087907862b48577095203d438e87190e1a29ec5ef8b7d183e2ca41e1848304d2078401189f313ea1b8c34d89f109fa042c6028917088205143ee876b106220043de877310260dcc900818a824716042bd85770ad22bc456b8af7082207941e181230779169e2bb856915f6196c61683c3096f002425441df8ebe16541ef835706a60d140ef85a70b4607d414584b7001a0d141a9828b15e22b5c57b8add0dc21dc225bc5a30b4e16042bb856915f6196c61683fd07860ef400484fd0949077e2cd859707be16543af834d068a0b5c1ab81f50e5e12dc1a9828b03be19c45dc82bf0da6182a338c5770ad21b841e181230ce1077e1a2835305160d5c2ca81f5069a0b5c3af83df074a1d040f286e115ae2dac3c08023057e099c0ef8b13075a1e3e0a481148e5f2bec32d85970aee15a41a98345051630b41e184a109fa1cba25bcaf11846165c1a983450516002425b476d88fe110225bcc1f0aee15a425484b68ed316b438e8717141e1774509475f8b36165c1a28769069a0b6c3938357068a16540fa834d05b60f7c1d2808b0ebe077c369876d0f17011459b4781805a00ac02b85cd26051b4e1a2835305161c7438c8717133626644ca89850d36264c1d6898d0b9a1b4a3b6c34506a60a2c38e87190e8207945da826513ba276c2e48c1083bf0d141a9828b0e2e182c3a081df16fa1b842d68a128c171c7438d8717131e266c4cb8995130a19642ed8c1e83bf0d141a9828b0e3a1c343a081e503be2ed4132802313b6275437184150c161f641f6475f9712196c3af4769869a0d1416d85950e2e0d5c57d8af103f22b442cd859705862b5c57b927d0dc2266a3b3c7f50fc611023b2c24504ca09a458c475f985a49bc5dd43df87be2b6c2ca859b0b2e1d7a069cb170e3a0d5c1a9834d068a4acc0698263004627a44c3475f8b321d623aecbab06ae0d141a9834d25561edc959475997560d5c1a28353069a4aac5d18b990af615dc2b48b950816) (q (ReplayFast.packedGroup 6 0x1b840e34a1989fa0eea509c9271226031c43f4729975a1dc43948ba692eb1da44ba4a0f879e0ee22e8c5d10b9e2822369c58d16b914462b4857709421b4c2888c228e63022c38d87170e61282e3708c1c940702542b049ad84ca1ce24bbc19913591dc64bb8ba28bf7022c38e871706ae0d140fa81f3080617ea0a1c34d068a050c3b882d48eb3188c3ac495381161c7438b83fb0bf5254643281f4929f1c7438b895312a2176c4a7473b8e3a1c6439d4a01a6261f4a31ec86516bd048e31e871d0e361c5c09149c18bb626f24ddc2b917ad263e5c48c2d04ca2eea4bac98f0e3a1c5c4ba899a932b30243708c0a92ef2eb43708baa92eb176c4ca475d97561b84432875c887310e43a0867086731c7438b833890931064424496585661aea31ec5ad0e3a1c6c38b89bb0bb6270219cc3390c7a259219cc5ad0e3a1c5c4ba85dd12ed05a60b487e30faa235c09680a3067203a24fec30103ad27e6109861293eb131425e838293e32b7c570857e93df188c27f844a93d71a0c32f475f8ebe08924f4c18105f64b8a4f2c54d081525fe367931325b11e9e4bf832713ca1b723d2c7a70f4927962b1870a93c7170493349db89fe252a4ebc267045120ee0df883a93ab08540eb49d385f6083c1ad49738d821ae428e897293a32b0455f835a8fb31f640fd49cd8c2e192435f49c584ca08924e1c5891b3926fe22a8eda8def189412686f6936b0aac4d9c4c901dd26c621689af8432184a4d6c23d030126a63978776934f093c0c049a5890209a406749a388fa0dca4d0c5892351265e96086ee931b093c11b498b835e09461288180815f10bc057498788d2112a4c1c3e306b126061d0836a92ff1afc35c832707890be636086b705f21b724b9c2ff0db925a615386968527162c835428f85260cfc14749638b123d024b0c39306d1257e234836c85630ac434b435f871a0d7c3f1495d870a0da2278c4e509e215fa4add0cf03c639aa4a6c4690891252e311844c929316248384937885a184a0f6c4270c2506a62cd8341069e07b40d48931851a065a48ec5891c51246e2e092e4922f043c0b6812b0afd242622c843c8d7b162c83746bb8d7a161435d48fb88460da247cc00d0022379a47bc00d002237ba474c269031923963ee88c5a57e033a452c76b0675228e2c58e1c8fd31cbc3f448978b1240fa448c36b06d212f4290857e911316ec2db82b110e7130434b48718b1a21a62c5903290c70e14422c44f06d520ee0cc817e906f0da41b68831870a113c413c373104b486c21e48238f320892407c44f08791bde164823885970b2c40746d58c2e170436086bf0dee1b541ad481b84a206940c04819844a02e421e4811885e02c2407c2d106b5203641193130d9d20261ea836c900f0c940af480588fa120479b480384c24c12400c45904861ee23fec5c10b3e4b923fdc2f503ad1fe63eb884a8fef093c3fac62505a608e23f9c75f06e51fbe112874b01991fa633084410dbe133c36042d982ca0b6202ac16700a919fe1ca867e883b12d420e40f18e2203c2094c16502511a2638986888d0f1c4c343412782ca049a376c70f0dd91bbe38786ee8dd71c3c375409f82d2027a342c7130d0902960b480a4814305a405040e982ce03a2072c16701c9039e0b380e68d9f1c4436746d18e221b423d3c8010fe51dae400876a8f371e9c3cd47518f4e1d423a7c7f50e9d1d1e3fa87468e6f1fd439b47e7904e1fba3e3c8270f8d1cd641887348ac3200c2b047e38ffa15823eac7fb0ac11f4e3fc85608f631fdc2b0433b8f620cea3d7c7af067505160b18144814705a4051414782c6051a3b8c5c50ee10f1638b83c4860b1c6418240af82e202ba049c16901251f3638a931a813b022c04e47cb898a4b823e4c2a925e51ef62d68a4e816705c405940b182e202c20afc16b02bd056e0b5815a8c271c7430940f382de03ca076c16f01d903be0b780ee8dbb1c6436e470b8e2e1c2a34bc71b0d2d05660b5815882bb05ac0ae47098e2e1c22383c7170e0d1c1638b87048e071c5c38146db8e321b6a36cc7190db11b5e38c86d6866f05c419b431181160c423bfc8270efd1ece19d8561249a1eca3dbc58d23b51ea63d4833a8f6b0cec3da87b28f5b133c21f41fd88fa136c92a41f783ee0d040fe47ab81a616b41e1479f8c32161a3b9c77316f91c860c785b8848b188c2c340d381a61c6c38b824482871c6438b81428d6b1ad431987190e2e1c823b9cbb504ca307a3b8c7190e2e140430e86b68ebf485c3c9467f81161c6c38b85770ad20d4c1a28289094619fa393c58917011c7e31c8a628e1b0acc9224671811649b22aac4dd087d12b6045871b0e2e19e433b83e584c211ec39c435989060dd2092c4dd0881035690f8ba281a71c6c38b80d32456008a069c6570cba27aa045c59b01aa034c2cc808a81a70f942c185810e321c5c1a683450d721adc27f82d48117034c2ca87410ad215ec034841106ae0d140f983e50b021c6438b8353069a0b5c0458781087226b44d5898f0d3a165c616828b0ee5022e1a6834505ae034c2ca87410ad215ec034841106ae07cc0458359131d03562cc83e501a601a42c185810e321c5c2bd85690b2a1044256878101aa13fc35b40d581a601a41ab834503e61d0421c859701aa2ff40248baa81ab15a42bd80d300d2104438d89a907ca) (ReplayFast.packedGroup 6 0x27402b8c1117420d5c1a2804115de000400581f502460ce40e092250c5a3052188c83b037907065bd8a9b06ae0d4c5ad81b5033a253a09fc09d00ae30445d0802706ae0d341a28bb305ae0afc4ba81f500ae2e840138bb3057e0d341a282d701161c6c38c8717027e19e460b86e1005628b43168311182904fe045871d0e361c82069c99913361a6c4c9409d80ae2e8404e886516f64c0c01183dd00822bbc1fe867117b9027602b80230116161c1d78b5b01161c7438d857b0ad20d5c1a980d30b2610445e485b9039a002c0da405780ae008c04585870b861b4c02b8023011602742c385c3244a489a04ec08b0b0e009c02b834d068a0b5c04e802301161c7438d871906ae170c5da8ba3057e04fc3628c1d0c9a07044b68395a616074a0e0c5c9027f015c01185c31746009c5da82bf069a0d1416b809d0e320d5c4b781d70e32009c15f871d144e04fc01185c3079e48a206ac84903f50276011871d0e3202742e180d5176a2e8c15f81c1072a289c2e883af07621ad4510852f10ca1c6438e8a27082a008c2e183a524f226643a087d907d90e56011871d0b9e175c0168a070d360ec432d409d8116161a02bc08b0b0e009c02b809d0d36169a04ec02700ae18cc2ec808b0e3a1c6c38c8717069a0d14015809d0ee219e41ca85dd144e0b5c115864d245d0e562ec802b013a1dc4045871d0e360d5c1a2839503ea0ce41ee85b701161c5c38d86770bb20d5c1a9834d068a07d49558339095a0ddc5ca409d8bb2008c38e871906ae0d1404e839503ea0ce44de83af0b96267a1cac0dd0056009c02b863300461c7438c834d068a1cfc16b8a270bb628441d7813f8b96282206ec02700561b8443285e6813b009c01586e100ae18cc38e8719069a0d140f285dd03ce289c16b809d0e7e002c57b409d81161c6c38c8717170a19e4115872680af1764011808b0e3a1c6c38c871706ae0d1406e8587072a015c2d686790e7e09840fa809d244a04fc19c83b3136e177453443398f7a26aa09fc0270d8a1a745c081e5031a1dd43c385d5037902762ec8357068a03742d6873f03ea1c6c04587170cf2098433b847b004e161c02b8395069a074c04e8339038a2d4c0f2818d13561b1434e8725027d16b601380dd0116161c02b86e10b5a179e2c68b608b5b009c02b86e1244a488a02bc5d900461c5c1ab834d068a00b401580570b9e0ebc1d88a4b12fa16b40e9895113710e56011808b01ba161c2ec871706ae0d341ca87290ee24894016802b00ae074c2e785e6872b022c06e85870e7e16245ab9225174d03762c4802701161c6c38c871701ba19dc1ca864b0c9a113c11e863d0cfe2ee415f92570b161cb233fc08b0e2e1c6c33b85d900460d5c1a983450dc200b401580570b9e19fc14581f50f561b8e1d785868cff008c045871706ae0d342c383b1146e25f231ec5d9004e008c045871706ae0d343b8802d0056015c2e7875d0b0e074c2f3c3b112f9037606e858b0bbe009c2bb85690dc21cb45ea8437057212821cac0270bce309a06ec47b004e022c38d87170cf2098406e8ba7176e4bfc603839506ff163431e40dd8e36022c38b8679068a0d4c1bf80dd0511145639d802c86ff1c6c38c83118a2a193209fc08b0b0e0d341ab81d30e361c6404e813f01aa25d4115864d145e2d7a06ac0230b86035209fc0230116161c2e1871b0e320ce46028c1d0c961934221822b12d5027601183af07660272013cc1b06fe19fc5f58c1b01161c7438d835706a60d341a285b7070a162c2c68bd716c604fc912831118162eec3bc80270f861b8c1b94731879e0732188c71b0e3a022c2dc819910ca48945c4818b04c20c444c7467f9836162c4dd45718a7a0c6497540718b1601c222ec8bb018621ea1f3c4ff021d0f06454890301fa24021bfc58918510dee2bb857108e50bbe46b8762839321945ad40d38b260ae45e440579446015a04ec71d0e3202744b8897b0b9a25e204ec1bf0e3a1c64907845c80e316245e8402781161c6c38c81c880470bbc1ab8353069a0d1451a80232556002c0218ada804728d4177808b0e3a1c6c38b857b0ae206142dc85b7013a004400682b906f20dec013837f07ae28ec300802315ee305c60f83c103d20f9c4ce402386a60d140c28a3b05221c7438b86010ad2057c06983c30f562ca45788269004601c204ec71d01161c6c2db83850b7206640c28a35172a02740048b1708722eac33f8a3b0e621e2e23d8261048d10e62418269048d027651a8b950e361c7404585b9030a0dfc56d809d0871008e011871b0f16195c5d547278c9a1c9a51bc86503a528d602482ef85de21945ac858d17e50bbe51c8a3503ba2ddc045871d0e362f6c2dc85b703320e140c487790f860dcc17792f9164528d65bb8bf301161c7438d8717146e28e45ed8b9903ca16e42db8bf503320e142fe86010b0a0f741b887c524ea062c130867917fa09945d88589146a2d5a51dc08b0e361c5c1a983450cf64bbc33b4a3796ee28dc045871d0e3628e45ed85b90b6e06641c281890ef21f0c1b982ef00122c8a177c47b08fe120c5f782ef17f928e65f982b9178128de5748041173128d69128bf89467288407c88f488bb1c7438c845c945f30540e28ba694532e840f3930300162bba4e0cc17038a2d824d5c02b0e3a1c644e089aa944700b42e6802a9437))))) (q (q (q (ReplayFast.packedGroup 6 0x7622b4c2a3030112ae106842103f5129e2558565094d0576313856904764a6c18f815d092a1a122b4c627064a15a40ae86858a8a113233fc3cf06d107460e781d1005919ee19385490cea1c2a338c5a5256d196e2e184030771196623f843c8caf10b44fc4653865a15440ae463f8a3a1b6a31ec1a7055a060231bc4cb098e0daa319c6bb0d82185c36e460d864e1c1a301c3210e0d17ee2f383b88bd701f42a3836b097a015a2f3c36d07760da426285410a32109402b457b8a7e15ea2efca010d9d175e294812e8bab149409745d383060aa40bf45d1897a12a22e5c17f05f606022d6c1a702fd16a626d84408b4f1534384402581c200922bfc4fb129515ee25f80dc8aef0a9417a4569864a036c2a5815e85eb085417a802c8abf069c2cd85bc8a2b11fc92a451186960d540e944f185ae0432256c17110d605ac03c885c882b189c224440f8a9605621f6c0cf06ea0f0e3a887c4875f12f41bfc54700ad0dee312823886b70c0497643578b8a0eea1a9c66d12d10d362e0859525c90d162ad855d0abe1a74187897e8673126c30f844885370a6c318868485bf0c0c36d421f843e02ca16ec2cb0b52161a165c5eb0c250ae630986db0b52170414bd2e50db909b631f82ff0b0e170436d425d873e16f212dc4fb0775095e30e928e8463146c290844a8407019403082170161008e01189d283c3008c36a41c9804622420e2c023122d070601184f08287008c16540dd8046080a03ec02300f9022e01192d080e3008c9734057804615fa016c02306b500ae16e833d05bd009e12e834704b5008e013802d0c2e022c06e923b004e00b430b802b01ba2edc01185c50286309c02b8c1d00e21c6438b886517021c8c0f282650e1a1aea06ec5890117015c013802d0c2e008c2e2802b02861d642bb856906a60d1460b8c1501162d6c2c78bc910ca0ae498185fb051612841e1408b804e00b430b923680af009c93283dd0ad2008c2e287590aee00ac0a189530942037401686170e321c5c0458bdd1766183460a837524aa1f04267896500ad022e01180270b8a1c7438b808b0bfa17ec01686170b120dfa06ec027005a185c01185c50eb24832038c027174200b430b922e80af1c6c38c92350fc2089c21e86350e3d00b60158023004e171438c8717069a0d1435b86b90a020b52015c023004e17140458be2804f00ac2c6802d0046015c2c2871d0e2e022c01385fd0bf621945aa402d8056008c02b85850e3a1c5c04580270bfa17ec9318403008216344328ad28057015c2c280270046498c2018ba100822bba013c071005600b42e48057004e186c03886150f1a003c3b0408d899e0f741de402780e200ac01680270b923052013c02700e200ac0468357068a1b1406e81c100e2194a06ec0710056009c3628a28811b0fb46084071804e015c38e871906ae0d341a280dd0c2a188416b81c500e22e845d98c15057e023451385dd133207062c881c903e902360388ba1004e015c06e862117660afc0e08615182a0d341a282d70e360d4c34d925b0c6e09644e4407180ae0374310834d068a0b5c30a802703c2023434e80230e3a0d5c1a680710baa174c4b68a07079e075a0f0c5c9011b015c06e8621011a18542c48602811b009c0e286e70dca0d341a2805701ba188416b81c1086e008c045871d0e361c641ab8a270bba176c4cc8a1103ea07e40c2806907fa023449787210e321c6c51586550e2e15dc2b4867b13ba128c14b80c104da051c3b587a2838b015c06e861524410376013805701ba30440f080dd183e071432c8657046230440e08437004e0d341a282d70672494c267858b0a220ae45e641c58462071406e8c1100ae1c6c38c834d068a095c60e861b05ae1724515425781ba4842118c02701ba30443b88057057e2ed40f0c61b0b120eba0e2c0dd183e1dc40e0843700ae009c38e871b0e32078434e82bf14da2ed432c861b13f60ebc116837b0389078606e8c1f1822070402b80270e3a1c6c1a6834504621a6c3628c1d0c360b5c19c8a250cae0782118c0570e3a1c6c38c834d068a289c53682d7046219644fd40dd8ee2009c02b80230e3a0d341a286e1182e095c613861b05ae0ce415f80dd0d36172432d840f0ed20eb42e98a06881f009c06e86e1182e17541ab8345004e1dc43708c1700ae095c613861b06720afc06e85c9069a0b5c28a81f50e3a28dc4b640dd8ee2009c02b86e104ae309c30d8339057e0d341a282d7182e1c7438c835701b9095e01386e124b1037651385dd01ba07d44cc41c58e3a1c6c38c8a6d139e18d452b41c180ae009c12b81c10c32187c1d781c518221b8460b43af9416309a0e2c25700ae070430f8771004e189c19c82bf0d8a071219cc339176907161a6834500ae070431382d70c3e095c38e871906ae0d4c51381c510ca07d4145899913ba17743b941c5869a0d1402b81c10c4e0b5c12b861f0ee2009c38c835703a625bc0e289c10dc22d720e0c25700ae300c1d781c084af015c013802b04ae185430f8c070d8a300a12bc02b005a095c2e48c0284af00ac02b80270e361c5c1a9834d068a186431382d70bbe2e845d98c150ec20afc4328a2d04ae18c44e543ed8d8a30721d7c615081d0ce63708bb883832654602413f9466251a091c0fb11c5015e011808b00ae02762e1858680af015c6088a29027e) (ReplayFast.packedGroup 6 0x237451082f1125214f418c817110ce1c3c2be83550bb2184c50e85dd041a1084069816f112605c4433816b125205841aa834303ea07e4034814713b2063c4ac8019053a028e05188d70f5d051e0618295114a051a09fc16b02da1a8434e813e8d3705ac0b6869b0247048c49747cf88fa24223dec51f25d91eae28f835a8f470b1c11c478f8a7e128a3c6c2ab01e7132407947858e0e0d34385477380ba175a10bc21701651dc6235846d00ad1dae1dd842307791da62a887068ec71e0427e87618b0a11323aec239054608ea2f3c3cf076d0be62e282f887670ecc1d685e68aef0c6c0c1857703011c5e1c8836a875f108c31182310c46252c1d7844a8a0b11841b5445d88ae10fa0dec5c30779007626785730ad606f421b801d0a0a140c22e816d02d620bc38b47598b320e4c2dd47178e2e01245c5816d00122c540b5810d0566002c0068b670e762e4a38bcbaf172e088438b4741834e16ea38bc009164205b40b5810d0566003438b847f17b11c762be857307ae1c9a22ec01d0e3901be4ae8370803b00741d6872700de002422e801d07ba06f4267925508fe01b222ec74100de003422e4741803a0eb4393c17102da018238dc481143513c62c58b3e895b1bc497e445d972600ec55d401d803a05c40b683b10b860b5c030806e85af05c40b583550686023c00581f480db2aac01d8b14803b06f421b85790ad605c40b68343099e1d7400e806d05d6117416b84a5095a13c42cd85990b2a1c2c38d848108821f7490b87270e820d644f3826916e11d062be83550c2612043a085db1796162c607474182d605bc4f9893f0186227a393c16b02de27dc4a080c3114113c600e856b037a10dc2b992e50b0e141c30d84f08e372c6c2c58b24895b0d441a1828d0522186c95442d78eba06f421b85790ad605ac0b784ad037a1d74036801d0ec20b5c0048acf008a2b6216bc17102da0bac21b857902d60d2c2b98501021a1b6c16b861b045611c432842d786960d0c16b445d88ba2bd40208ba8895b037c00884a088bb2f4c21b85790ad60d440b5857d068605bc006800109420e8c5f28aa3001600243b4838705222cbc4f0893301862252036c1bd02e205ac267806f001a000404781dd0016117200ec17102d600740ee806d011e2bcc2c48aec803b1d8c00e800900df1d645538041156d00760de875d0ec610dc2bc856b094a00742cc800d07061d641c98726803b133c0de875d0ec6007400585790ad606f421b84a5099e1d043b492550eb22a9c03784ac803b05c40b7801d0e3600043b484410fba485c9048373070a00d40cc8189156600dc56a445d8012007638d876906860d4414884370af215ac250876b08821f7490b9209003a2e0c5638b2f08ba063200ec17102de0dcc3b88a85003a007c427477182e223a45598a8908ba0074430471b86860d4414884370af215ac250817102da2aec5f28b1d16e21204134871a8ed710dc2bc856b09421dac5f28b1d16e2120494b476b86860d4414881710ed211043ee9217257e48240c48ab316222a2422e837310c2006c066476988fa11fc59747638eba15e41a8869702e205b42be835506860bac3b48719001a00041d1800b001207d42ca85bd03321d8c2c78c2517c22a7c5bf86d516551d762cb875d0b0d1da63b4858f0b16304a3b4c5790ad615f42b989f100822e3a3b1cbcf0b122f1a3aec1bd0ae615ac21b861d0eba141a3b0c0410e411d7630e862109e305ac0b6834b068613c23acc03b006e2b6222ec17102d605b40b7845c8e832aec01b8ae28e7f11fc13188008e7711fc131925280db05c40b5807700f601b442d4729870a1a160cc85bc88bb117402686848e4f2b142c78ab88e37218402688d2837b06f40b8816d0e4e011401d872905d61cec38d8b468e77011427e8b3f0e5b162c5a4472986a20d2c1aa834313a213f45574727837a2e6c27e8b3900722adc390c17102da0bac5c7871f8b162e7a0dec1bd0e3b1c74024804315b11c765cb804115cd06f60de817102da0184390871e87cf090411341bd837a07660ec8b97008a2d0a0ecc04700922ce20dec16b02da04340de83e717da01245cd41bd856600240068001001615ac0b8816b02da0d2c2b983550686133c28182d70c4e1c7404781dd037a012438f805f05be07640e98b9f0b121c9c5d241d9951a0d0c1aa835106964aac5c98b150af215ac0b8816f17520a44254848304d21cb20dec17102da15cc5cb8b750e42017c0df82df037a1ca43c28bfb241207640c6471d8c4e15e42b5835102e205b42b9834302de1c745cb8a9717b22c84390805f05be1ca45fd829109520764241872d846e223c43087c900322552394c62706960d545f881d30b122fdc393c24f0e4b1a2c326471d87ba0efc02483ab17261f3c90b837506e211ec38e8415171e11a45cf858917491c8e2ce861f0b0d1c86024803b15791c7e55b803d172d1c765c9838715191c6e1a8834b06aa0d0c01d84fd13a205c40b682eb1786162c600471982e205ac0b6808f075a018238bc04100922b9c5d7800924a62c84131800b16e91c3609681068dcf14f418c814485df0bc43674127824e0bbc05046e58d1616f236ac38708711b4e0a4878f0d73043428f812e8d6b16e42dd84cb055a18ee31d86970c420962342c85d0186213a0eccb7504d22c820eac1d50692)) (q (ReplayFast.packedGroup 6 0xad449c808f1216105c259830b14ea028a096c13f053a05c40b580f910be082400c82e502c215f41aa870f061e03ec3da833b023221340a080a50ab2108437789430bb2184a05cc16b013603e40b8885f027e01cc0b0816d069615cc05c812d06660a5415082991232251448885b112861084145806703961954336893d0a6a1bb442587d7028e106632286dc839705ac0b680f90516019c0b8885f08420b942bc8161039625a40a389470d7618ac61586cf107a20fc20c87d70dd212aa145c5790ad60d0c335878512d104b604d80f902d601cc0b6812d06160c24187890b1232019c0c782b5128612144a384d30bea14dc2b5835106861c1c14586250d7d14de37884d98b923062269c355068607d2242c34b0ae61b6c1cac0c90db90ad62be83550be2184a096c09b01f202e40b8816b10be01cc0b0816d069615f42b98355025a0804106890b12860b2c30985b30bb217cc2f889351272019c319841f0a721b6c37781470ff104b604d80f9017205c40b5885f05ca04fc0b08107067604b40a08205126a0ad42da894485c71b3c4a342b5813603e40b5813f02e2217c0b080b905ca041c096833b0282081449a85b312861ed4420882d069615cc15a86dd0c561a2215ac09b05ca03e4039816b02da0d2c1aa8147128e03c436786310b9e24441e0826b82f6074a102c01b083e061e07480e78232029205cc16b0e2a1c4c4a185b11289026e09f817102d605840b6834b0ae622f442b830d013623d436e80e70c8a190c46788ed05c20a6405c84b514ee03ec46385b111e20834083812d01d2006c2da88e681f70064104870d01d1039e0b6809b11ea04fc47982a1097605b447987130ae60d2c36d86dd0c2e18ac0b588bd061a05c442b81610afa0d541a686890c2620b4478820d0f6a0b8c17088c9119e03243608581072903262b583430d5a082c3c2409b82d605b445e830d02e2215c09f857d0d860b9c04d88f3054212ec06486bb01ce0814100820d1192233447885f1135d039e36186bb09760a84388816d0ad60d440b0834b06861ed441686870d12195431586310e16233c2e086bf0c4a0962064c16d02d601cc2b5834318320324383806702d605b445e853d0e2205c442b816101ce23c410684210f6a1ecc41686cb0d11039e0b5816d117a14f4388817110ae05842be83550c26176437788471096213496287b50d12080436588cd0fae17cc20b88ea81931c440b6817110ae01cc0b581610afa19543438821105a210c3da82050402083446488cd11e226bc2f885d90dd6019a04fc621047619d40c3409b8d8604fc04d86bb00e605b40b8885702d622f404f8aa50036006447385b5118d027e000800315f204cc599409b8d8615e42b583510686026c38587070d2e170430b86be81370b9c388816b02da22f4186817110ae04fc03981610afa0d540b786550cd619a446a80df01860a5459986f10c2623c458a820d057a1ea43d0826a80e715ac0b5816d068605bc34c80730e0e027c335866901be026c07382c3027e03ec07c88ef11aa032458a40fb82d605bc06f8919127a031c58a40e782d605bc06f857306961a6436d89291442285c4ec80c9164a1b143458b2a81371a642b583430e0e1954384857306961b6c0b5816102de134c26e84d9056a0aec0918711013603ec29b8a13124e12bc3ea87e70909026e388816b02de037c0b8816102da22c442a88d111b6030c14a8313095e121459287f10fda1b243ad87a90f62026c07342b582d605b434d409f80e615cc1a586990db605ac0b6809f056a1a6e08180fd0d3e230a15ac6990ad60d0c38386550e1205c40b68629056a14dc07d88550842105c46f85ef11b10ad615a82ba8c5b05c40b58859041a24aa314c16b02da24b407d88e0824705ac0b681228a6f05c40b588590842105c49585ef12450aee0b5816d02de21e407d887e856b1364269816101a505a6049811901c9027e34c856b068601cc38386550e1215cc1a586db02d605b404f82c1056a0aec0b4853711e603e44a24537827e19540b8816102da1c4c15084bb0d0e2084414882d0f4210643da862901a618b407c853b0a6e04dc42b88eb11de09ac10085f90cea232a316c5d902e205ac42f84ab0402250c2f8890a8c5317640b8816b0c5203e442f84ab082e250c2f789388c5317640b8816d10ae12ac20b88f10bde23aa0b4c2c30ae60d2c34c86db02d605b40a388f50d8e2e7a0a3c0f90a2e251a09fc16b02da05bc44180f910f9034e38982a109764b1a04fc5d902e205ac0b0816d02de24a44338a2111ba224c50f87110a2e0a8425d8687105220ac20c84ab143a17bc506853b082e1f5a039c57306961a6436d817102d605840b6857d02de019c387813f0d3624a44338a2111ba224c29e8517028e18b4102820d041208043148a1d12b2034c4d785b10b6617cc50f8a05141a12ec00d841f00e61f8c0b488d70232027a316c16d11ba15cc1a586990db6288428b82f102d624a429e831902de224c0b888670e1e058434e87b5105a1a8450e862d143e16bc502841f09721eca316c57306961a6436d8a2102de224c25d862d0d111a860b087b5102a05c425588668d3b05ac494853d02de224c0b888670e1e058414e82a112b2287c2d88a1d084216d40fd8a05102612e43eb41478ae60d2c34c86db02d605b4033813f0d36) (q (ReplayFast.packedGroup 6 0x19c45588c1061e0804150899680a3013c039817102d605840b6834b0afa15cc1aa82bb00aa22c442c80fb014618a415080510ab2108420b841f1256248c48f861301aa17cc15c85d900ce241c091831704020bc44cb4051809e0aec051862909760a8407d816b02da0154458850f02e2216403981610afa0d5402880670a621f5c2b0884b02121d6c05086130bb21bbc19a820501e2247c00c85b311f9028602782bb014618a425d816102d605b402a88b10a1e03ec02880670a621f5c409882b054205c442c892b0d1216243e64051809e0aec051862902d605b402a88b10a1e15ac0b0834301720144385865501a5014607d804f0576028c31484bb02d605b402a88b10a1e058405c85610eb604243eb882b054205c442c8107124603e415a80c9120e1a24091820100ea18bc10280a1124a014448f40f982d601542ec80fb009e0aec0518629097605b4458850f02c202e43eb881301f1041e2ec80fb009e0aec0518629097605ac0b680551162143c0b080b90fae204c06a80f9925618b40fd40f18eb604240c340e78cde161a072c70b0e1219cc33780e50b8a161a072c56b0afa102c24b8bec817301540b5804f0a5e248c06a862d0a5a249c15d80a30c5212ec150817110b205b4458856b069615f42b9834301ca1c2c38486550cde1a1c41580b9123e0ddc4f285c504161b7435f40e580aa18b40b5892b009e0aec051862909760a840b688b10a1e05c442c80730bb2165406484ab0246204c40582f102824c4c07280f10c5618bc31885cd0b9e2494487892101ce0f0206ac57d06aa17bc30940a381f605ac02a804f02da035407c80a30a5a14c449380b500cd03ee0b5805500e605b41a585730e1e1c4453e8067072a24ba07cc16b00aa05b402782bb096a12bc25c8925124e247c05a806700a216bc316816b125603540b8885906aa0d0c2da88fd00320a74052873d02821dfc409819f03f606142ec85dd03ea241a028c16b02e221640b688b10afa15cc0258051012e248206ac16b02e22164210841f125616bc48f40a3809e05ac0b680551162143c0b88859057605843eb87d30ac220fc3c1928b0ffe04243ad80a3125616c42d788fd123e082414e82048147013c0b5816d00aa22c4287817110b20aec039857906a20d2c2be85730c0e0834051862b0dba1a5c091859701e217342e789210782035449280e7121e0a643aa82050096025c48f40e782d605c442c83510696039c02580a50032097c0bd88fc81cf0d2c2be857306aa076c1ed817b06ca16ea06ac16b02e221640b688b106960d5405b86390252243c02581db02e605ec47e8019053a0682051c16b02da22c41a5857305de24bc36e8643124a02dc22f858b1615026e06a86ee80ab0404027c16b02da013c4948055143a026c18c831500ce0ad44c9409b82da013c46e816b125215f41aa8055143a184c0648a3305e2145c2ec816f1126026c50f84bb0542028c0b8886700e6058407380670a7a1bbc425884d0fae1ed420b8201141a17cc4c940e78afa0d54309817110ce05ac4948161056a17bc4c98a0d040214ec20b87b281cb203434440c9869615cc36d834d0db901560b7804f1126026c50f84bb0542028c0b688dd02e2219c0b5892902c20d2c2b98355041a108402a8a330db61b7406480e505d20bb408d811f138e25ac4f6801904d62562064c16b125205b418c80c900cd03960738421041a1ecc19d811d024205044ab809302660392073c20d01cd015610684bb05420bc402a80e7827a04ec09b833b0282255c0b4405585e2145c210820d09760a843d98561027204d408480930232015204dc0a3009e05bc449816d11ba05c4433816b125201cc2bc835102c20d2c2b980f901360a7414a829912b227644e385b10516287403384210a7a039c36e86970b6a28cc32a8a050a2e12e42b840e782de224c0b688dd02d624a40b0862b0c8e191450a8a330a2612d42ef40a3809e05ac494807302da0d2c2be857306aa1c54387871114fa28740338a330d5a184c2f682968137013c07d80f9013605bc449816d11ba05c4433816b125201cc0b0834b0ae60d5419d92d9020e05044ab80b926261dfc50280e712b2006420e8a1501461b7451985af0a2e03c40d08a1d02e610842e780a512d6012c0ed40e7809e03ec07c809b01cd03ee0b5892902da0c6418980670516276207cc16d009e23740b58929069615cc17482f1138e106451940e782de224c0b688dd02e2219c0b0833b017216d450240b992ae050425c8204814718ac3218a330a2e1b3a04dc17110ce082410689590b622872027c07302e205ac0b0816d027e026c07c82e510be013c2ab855d0ab612d425784b9097624ec49e8935128a028c05a80670172039c3da8209041a23fc2d9894281cf05ac14e85b511fd02e62bc835102d6213442086ed0caa1a5c315864305c502d62bc856b06a20d0c33487850d2d028e0b5816d06120c3c48c828b00cd013e0b5809b01f205c442f82e5027e01cc1a8816102da0d2c05c88ff0032082414e812d00ce028c4a187150842039c18489190516251402789ed014a02d439e8911258a1dfc344829f0c561822027c29d041200640b5816d06960d54025804f02320f0407481db0eae05cc395829e81cf0a741048019067603ec0a080e6814705c40b5885f02c215f41aa86130bde) (ReplayFast.packedGroup 6 0xd16462879286771f143f2808c86670e1c1b843198fba494c95f80ff019d0c5e1338838862b1e6c41a431384fa19f2187cc77008a326a185c47f06e90c2623f92690cb10c1623f8372860711f41ba43018ac615b4251405f80be018c29492ec85e301240238e0285df080402b83ef07710bb61de83b90a7e146c28342e987f20802173c05f10220192172c16d02e2017a171c4bd08f10b7e3a280be85bb11ec33e42cba4a210f215dc57509510ae61958678856b0c6c016420187960802150c38706e50a7e1ad8062853b0ef43b5837e8537158c2b28478853315bc2ba847882b315140ac42978892113428c8478852b183c21585be8517147436b426d8dbe19e2135c27d046d096e28c85210775095e1f883cb077102361ba808d088108d627d813f075e0ef210fd2bf019908360ce8c5e841311dc2b68474840b0b0426e925284030f4402b41fb8582137492b41e189860e0a0edc5830d69074e10982dc823f148408f41cb80320782084c4230211068630c894c833f0a942b441878b82095a02ac59700a9014e2cb805282d3189c22641618b8212b20a3c39f0a09050610782ca827f171412d40e9864203a209ec3010ee504ee1968768827313041a94137886a087a09ac52705bd04b6313823a8253189c11c41238a560c12090c24d0469047e238857507b5047618185230db5046e11d811985e6097a084c42506d1041e1f581e90e71040e241837281fb182c3ba40fb8c4209fc11b40f98b020f241b480f1884a0ee2074c6b301cb150c38440d581d2117c3ff875281a711f441b40c98b4a161a05cc6ab0b0d02d630c8986814b167408b40a38c3e125c22640a1880606f204dc355068607cc2d081f881271b84330407383ca0e6a00cc16b02da04440ec816b02da044400c8b49167201cc01d8aae80e705c40b682eb09e1019e01d8b3880ab1a2c2db40538d1616e2028c82506e9013e23e89ac803305c40b5816d00e6013c028810301fa214c02a88bf041a108405080190bb2014c033830f0135014e00c85d9014205b40278051020605c40b580fd10a6015445f84210e2a05841a585730146165425588130fae143428588c311721b6c36e86ad083500662b5834300a6160400c809304161c2a049c0190c56014c2c080a102da013c028810302e205ac07e885300aa22fc210820d0e2a05bc43a807302c20d2c2b980670c660c3c36d88c30a1a0b9c367883f1082166c2cc87d70f6a2e1c5f484af09720a7414a82468033014c050816d009e0144081817102d603f44298055117e1084106871502de21d4039857906a20d2c2b986dd0032230c033850d05ce0c3c04984bb0b2e1a5c4604053814205b40278051020605c40b580fd10a6015445f8421041a1c540b7887500e615e41a8834b0afa15cc02986dd11861434173801900ce1aec1878c19184217342ed88b5116e024c25a84af097212ec45c88bb116623041b286970cc61b8c1eb409382d605bc0b688750af205843d887b310860a5415086ed115e230432a8968803305b40278051020605ac07e8093115a15cc1a586dd11860b9c28680a102e2214c02a88bf0842083438a816f10ea01cc2b581610afa0d541a1870b0e12028c30e86bf0fa61f8c2e2931311ae1b442e685cf116a0f041ec81d3009605ec0528019114d024e028816b009e040c07e816d0ae60d2c36e88c305ce1434050817110a6015445f8421041a1c540b788750ad605841a1829901261c2c32a80a30faa1ecc9628309053622bc14588c0814705b40b5816f10ea12bc25d88bb016a2302049c04f00a2040c0b5816d01fa15cc1a586dd1186015445f80730d761362029c0a102da013c028810302e205ac07e885300aa22fc210820d0e2a05bc43a807302c218ac02988c30a1a0b9c367883f0fae12d425784bb117222ec4608647016a22b403382990689014e31580a102da013c028810302e205ac07e885300aa22fc210871502de21d40b080530c8a192446088b9054212ec28586cc80a715cc1a586db014205b40278051020605c40b580fd10a6015445f820d0e2a05bc43a807302c215f41aa8343115a0b8414c80a300ce18cc18785c506761ed40a0884d0dde177445581f900d2024c02583d903ae22d402983c0814715cc1a586db0c2e1ab42c340a1809e0144081816d02d603f42b583430a5a14c426b84d50a5e22ec03388b701ca05b4027805101fa040c0b5852f116e14c4033834b0ae617dc05082e705c2230c456826d0db90286028804f020603f40b5816d0a62019c29788b70bf222ac18585d902de21d429688bb016a2304150817110a6015445f8421041a05849444055809e014407e810302d605b42be83550c260154298852f00ce17bc45b4055809e014408180fd014201540b5816d0afa0d5430980c911860b9c286871102e2214c0b7887500e615e41a881610fae1f5441f87830f8e1b3c31580a31166006c1c6835d017223042d88697006a2a9437886ba817318ac0b5816d0af215cc31784791171028e315816b02da15f41aa86130192230c0b8885302de21d41a8834b0b5e16cc46088a70c620064104829f0c1222b2050c16b02de05b443a84b9097622cc2d788c080ab01440b5804f020603f40b6857d06aa184c06488c305ce1c442ec817110a605bc43a807302c2156420b841f116e22cc06a85f30b5e)))) (q (q (ReplayFast.packedGroup 6 0x1c170823d044a1e642c5874719463b9c22b848485c3170c2c2858106ba162c8a682c589c2453a052c58f014a03fc16280e30dd90b162c587a9014b163c05280ff001a162c020880c814b163c07f82c50732163c387858b014a12041fd83bd099e156422040a5a29a02948a742c5858a0b821ccc39901c63b82170c0ff0b16163c8e8820b23a6038c78442c5801a098c07f83a50b1e162c8a58451249e07a43bc8777248a1d3c90c92350e5e0894170914d101e12041f882c4901f166408b914e88a3394c1058e5501c6374a162c2c508a210f2406ce990b32045c74d80e31bb90c3601b8d42858b033c220830d0a660b12071c45701c51c3e38786070ce7098c3d087790f3219ca3f8c387033a091a2adc5970ab514de212853683a710c40e944ad88ea12b211ac5c504691c5630f826a85e3010c17842578b86095a387c5930c0e1fc400685e58b16010471242ef8e2a1c3c2f242e985de13dc17444cd811204520f0c4cd03c1202e01b8e52873344cc105913081bb0e6406e472b899e0452365ce1f0b9b010482442ef85d213ac17741638306058c0bf45558b16322228ec58b1cf50c560f192fa840b0f6c1db41fb808a00fc71740ff81fe1732082c58b23a103fe2c580ff008a00fc0058e4e81ff162c07f8105008a42ca07fc1fb0b1e0c5407f85990aaa198c10240ff8a3a03fc02290ac83f7165c2c586cb0a5601148a884dd03f51b2e2c78315862a1caa18cc431135d059e21884bf0745041623f82630632041408081668d4f011472b46a58b36198a102c0ff0902099c1028045217503fe24086cb0f32275c07f810525411556022803f001a395228ec045226503fe07f89a4862b00fc022800d1ca507ee0fd844f05820c52136c1b1030107ee3458615058213742cb855503f61f7c3f2823d10661e6c39282290d86098413686a4862b185428e873d047a1b0c11383150d4d1ffe2c891128c0f162c30347f9808a41223f8c5930fdb162c83d436186c2268a3f3c3dd00a11f8e3e087c5246a1f6693a8223938a088c59a47d7a4360dca20fc5c5083d0d6e2e2835a8fab162c896431988fe0c6422047d38b2e4ada165c47d059610f43ee87e524121e6c11189c48f9b162c8c547878cbe0e1434185bc8cdf07941884223847a088c33742cb88fa0b2c59a43118f8e08f411387930f2a48243c3831103111f1e0c08183033206fc1c581888f6b12f433e47b38b16413a3d8c181030606940e847af807a35c23d4d1d10416474a3bfc42d0efd1c4638787110d451e9626d83e30a29143e131850e8f431f0c90c830506c219622b0c75124ea1582270c68b0a3a1384262857500aa1e0e2de877f843a184a3b9c58b21fd1da62e180a48eb7162c83047258c2a1c923abc58b1dcd1d562c787538b1645323a5c58b21f51cf630a868b0c951cae02291308e27162c8b7470d8b163e3a064c61501911bbe2e186128ddb162c78440f78b16163c8c340bd81ee02f2375c269090223a44d480928437086c05846e98a921c0a373cb9108791b8e2c5910e8da3186c2c346cf862a1aa211fc58b23e507fe02290b082c708f40cc923e81c7098c240843d0fba1f9495f9209102e1e6c4d280cd11d2062c33089c513ae058c18680e300ee07fc38786e7047e2292365c4810d951b36196870a8d971d3c90c89a502021102364c58f207d1b1e2c58e248d8b162c84f46b58b26162c2c7909a8d67099c24087b88d57162c84e46a18b163b3234fc58b20751a762c5869b80924212344c13303d22412343c265249d19d601b8d108ce706340dd82288cdf27fc0c046638b8a4b92322c0411bed190e240843d0ab3098c2ac463981c20332319c58b21d518c630a84e08c5f1d2c112462d8b164212314c03b19dd18262c590b28c0f164c82745f981c208941cdc39b017d17de16091508bdb162c2f6441784c6105a2fac47b101d105e15f84168be7163c8f845ef8b1e3a622e7c58b0b9d17b62c78f168bbf010474345dd80923b9a2e7c58f204517362c584748b6b162c2c78faa8b67149423845b18b163f4a2d3c58b1ea515c62a487088ad31e6c4e244bb84ce12ea122c5c104891586474807713491576131826721e91386345851d0c9a148c23842c589c21e94162440b881619da2adc68b00aa16f410e81ec8ab31f743f292090f36062c4bb89c48aaf1cbc049453d8a4a080a29cc5c5077914de2b785670856141c1db45358092010c7174531a082185481f452d8c2a1472295c5c5256d1476345864e8a2f04ac101451381c208f405f450f831625dc112450d8d1619da282c6252519087e3c980e1043d047634581830c9e047432644f18402015c27583b689b317145f144d784d2062a26ac52707b5134e02480431c9912ee79682631fad12e62e2824489670bcc12c44af84860892256c421202912ae22d8ee4890b038405f4479808e01148854477808e011489d4475808e011489c4407803a0ef21fac40707ea015a210c04700923f8a20fc5010775107601d8d32883700ec6c244198ef2062a053c0a700c10ba61de82e90775105e0f29244881719f419385a687e3099c049434588b210fa0b3c345045105960b2816701750f6601d80451a590f06182921b0cb10e6e3a28790871b115c1c6439588b219621c6c4551dd50dfe241826707d90d6e28083bc86a7449c80482bd22d1) (ReplayFast.packedGroup 6 0x11f47a84867873a015a432c241247d21862c7905890bf13a41dd485d8b26441a1ccc399223a116476f438d871a448a42bc0411cc11ec63d8904e90a321a481d482b9032364415e8d3e90330b0c15f8d2c8fcf01146bb47b18b16411a3d0c58b1a6d1dee2c9919c8a33162c6a343f586920d3c12c42ab855603aa19cc5410a3211841fa8057011623ea085c339093605b408581688ee315142a581688e5b098c393c18d24fe033a38fc7930fba206238ecb4f141e113c3f34673873a0da2332c5930b1a400a31dc61908d211522fdc36907a607222f5d0150b1a3ef22bec58b211d15ee1c383c088ab115422445798aea159c00680090945084e9398188803300641094455803211522bbc0190af50a7600c829c8ae70064339456b803220aa2acc0190ab10ad600c82b485eb006417a40dd80320372174c01905d1145600c87b089e3006427843f580320fd211ac0190469080600c8200880f00643b841d1803207421d9c01907650f5e00c8576875f00641d74357803217aa1aac0190bf5008e00c8022839300640e441c1803207020a1c019028501f600c807c8117006404542d780324bd202bc01900ad00b600c802c845b0f241dc4217803207641dc83bd06ca15641c14171803207640b8806c83b30e3c1e4836882e315641de416f91d24a5421e416d84fe1e820b5c05b042d031e87f8589220902de2d29280803300640b5816d018d01b62cc928280cf168c33b4019803205c40b681d905d601b4033409b8c461112033c067155d01b60228039156d007622783c0803308b400c857d0ae6026c1ed40198032133c0b5816d0c76043c59f4019845a0f5c00c8bc306aa199200dc26302c5006600e8437003205b40b588bd02de220c2bc8573160a11c405b893a803305bc0b8801d086e15e40b68573160a11c400c885110ae02dc4364019803201ac56f4019803a10dc03680190af215ac0b8857d02de00345de84a308fe21bc44e800115220e8c00d8a30845b101c16b8adf045a1c7420f803f167d0b5e203871d045a01b4006865b05ae0d5c09f8bbd07ba133c28a8bc28e3b101c5df8727007a2ae2203c71d045a101c20f806700721c7611684070136107c5578045156d08b638e822d0e3d1c862cb86808e3b2e3c116c03b02d605b4116801d008a043c557422d803a08b2036c01900da006438e8b2102e205b4175809b16351c7600c885c86ab13f438e434b8e6e10621a1c77b0319006600c840685ab16542824019803a00640b5816d06960d0c00482d5021e0b6c31285c5077a0d542c342d5803a00640b5816d06960d0c08782d485cb170c2ce9280813705c40b682e50136018238ec16b02da043a38cc19d0311199659f863b808a2e3a2f4c26108f61ee22d5c59d0cf217a42db40c7803a043a061c0c313c2031448a40c3818e030c4994511834e166c0cb440782d605b400e810f03b10f5e2be857307ad0d562b5857d0b320d462ca8410838b16ac325409b81360d7438e885f038908b600c85790ad605ac1a5857d068619920e2c22d06ba1c74390801d0af215ac0b5857d038a01140208ace845b0d7438e822d0806101a116c35d0e3a15e42b5816b0afa0d541a181f50e32071439080450e59026e0058511045a0d7438e885f013600142bc857d06a2004c1d14351834e06042c3857906a20d2c31d855e845b004c1ae871d045a217e2bc856b02d60d2c2be83430762171400c8665838a0b6a116c57d06ba15e4288800507460d441a1885f135e16840d3855f0b0e06040cb800f0cca08b4146485f8b3615f41ae8579000a0e8c3a0485d80922c5242dc621046d215619082da90a7186c4c6484f8a4211ca426c1a504920602406c627063e2032077c4c301dd212e1e1837285eb060417a81828db3150c0b4452382d2209425e85470951139636c86dd09ca148c412470b89520a5a264c6d90c7e119c36d43c58e160f142a481688987130c264844886f70b241bd484985124b34148484786360a42421c5810b75016602c83da908308544fe483f8a4a11ca41ec481087920ee422865890730bf4097483585fa1752233c46703290ad615182b4905f07940c4439b88b2090c1cd84ae905b0e742dd482b8a32150c02b4829900a11fc83f42e385c62096313844a8af7096c2bd48218a360eb42844815849209c43d443398672126c13f80fb00061e363c680de88b7116c86790d508b23b4a22dc45b137e3b5a22dc45b08ae43ca409d2db0a0d20462ca8604901f0434406c32504751ea631382368f43188411d45f18a4a4bb2109c61b049e08dc2bb8238832b186422541918d1618542d2800b032a064433c80530be20cac10981f88f3b08943c9921702051c3e0d381808283069c2cd85ad0282065a376c6930abd10a603084290106080a339c5830b020eec225844d0a4215ee25e829c8ab3146425e853f00ad115622a836a89c309843ce42a785460a9c32644ab8c8e16f222ac36d0af6112a228d12103d242aa1ccc45509550b860f181e922210b162c58da481c7162c65140a584c610dc1ae870f014a11fc33980e30b0216142e185c50b1e1e842c58799103a452c8a8914d044a0fc411e82c481c711fc19d92750f36143a052c0a50b861714071858b05c2473c20b91d485c301040068e97082e3a72071c0a50faa163c17080ff01c61d5a170c263086e)) (q (ReplayFast.packedGroup 6 0x37aa502cfd91e3e3f840528fc8940303741c149ff80820114703446f80820114706425b808201146ff42178b3e0fec4fa85c3046a085c12d834d08dd27f61fd8543037905c61c9817106d527ee97181d7043217fa0b8c5c307f605c24f8c1a3034a00b228ac1a3034a14544f6c2530059279e1b5884f06d127963df87df1075131e26384148cf713bc271887b08291396312823b0d7e1aec2e0867a86f7139417f837a93c3209409488350225277623e833a93b3140408a40978a42025a057c53b0289016e02d80ae919f393c15f8e60831f0a940c741ab8b0a160400781ab0d2219f410d85bd094712fc25141d38b0206ac34885b90b0a233c0e9855e8e4f2764393807b07d927664ec87c500f20dd24ecd27500ee06324e9c2690c71274623e8826939f04cc37349cd807201146a149cb969e19fc50789c984b613144e3c40100ad27060229054937f00e46aa49bd8b163cf2222c463091211124ddc57d20d51aae35590729373010470e49b7a0e2162483649ad8e3e03324d5ce1d0082411a4d2cfb500923ef24cfc045007634c24cec3cf0cb5265602480411cb9256613189948f0711642fc477f8b7a1dfc2db44518f0616da0f3c1e712b238ca0f3c45103c6079c869493589c6015a072c68b0a1a19f419380e4905712341c148198c22070a2b5c4c50ad506d641588191ada0b046bf418f8422063c0da48a9819a49fc0c6488984720f5c42d487d8d16165c02985bd08620e8a414c34110f91e363c687a8897712ec49a448f8b2e123a410c0c1105112ee06084ba8943159c25043138b4a0c4a407c2cd101d1d062cd87408a1b185428646cd8c4622a22a0c541104109ae310826a8847146c2114551898a222216cc5510d99049e09382d893331a2c30a864b05fe14b20c8c5970322065a10dc67d0a9219e2018c4330062086a3c6c003001210540ae878c893f0da42cb849f00aa1a2c2b38782932f45842c69058932b099c86b45598efa15624bbd21712ee0dca4c9c4c100ad263e2c68d08931b01247274987809238624bfce1d12fb1634736497b808a446a4bcc049215525de90492bf019a007c0c549758b1242224b8c7db0e8a1f7495f80e108b202f4065496f8b1a393a4b6c58d1c7525ae0f28e9692cb109c30244a18aea1df414284a092b339bc0f28e4692af164c7374955891a015a4a9c68f25952546201835a929f115c2bd494d8092422a4a5c04918811af635e9098928f08442dd434986924bb24a2c19d1889250e7248941809239da49fc049237d24f602491c690d321a449e90e508fe43d249ec4810906437249dc1e51f6124e67d282651eed24d678e82651e5924ce2c6910e925f162c7bc40c3803e030a496c31d004524ae19580228feb146c29f805681ff38047188de901fe38ca390c5a3092e0e0a074c27f02da126c07483c58c4e1c8204fc4ff13de1fd416993050c92273435d83270b82027c1e246cf8d9e275a494c5c509f60ed205cc6ad0171249e1fc83ef00ae131c45c49258c3e1132490c1cd13020e841e3826d0362016c48fc9b5006924662198368855f0abc0754917851a00b448ac21900a5244627b85e6921f13f450c83b70b0a0fe41f7844b089a22bc25e852500ad242e132818a920716641c985b7098e00ba265c4cb074524062c58d8887330fd40be438d87320e348a2477d8ace15d425146af8d5e1df247fc0e3193523f603e836891f70f2402b48f58b22329a45ec5c5141e19fc5a78425117923ce345858100aa16f410ec21d036923c61f58308840b13bc2b38563040923be27785670ac605a42a38204845b0fbc11645718cfa19e4190857091db1244475c46500ad239e2c48ca68f5701843d5806291c709f498248e18b1a328a46fc593193523762c2864e896b160c32740d5896a03520b7c48102dd127e1b58055085a101a247c6150d1619f4247849f00ad236e1f983b891b310b40e448d789e6220a41dc305070a20ea46ac3850cfd1b9e24086e713491d2623e843c8e871ccc3a4463588fa1d0c1ba80510c6a1d7a469c58b0b1e335a468cc890b12322a43ec87d06520432467c5a5034a09d40cb48cd805a07440d6817e9197099408348c98c46278a463c58f23ed23168a085892289107602480450839230e74b858b1cdd0ad617982b48847150421180569183132c34b43398726166424b861f070600bc19c844c917f1a2c30a859708160ddc2ad47b5898e1ed2286c5970a1922f62e2840706ca13d41dd45fd8b3a17f245dc18302fe08f40cc848510c6009245cc61f08961124271848900ad22de27e83cf07920f34230805705ee22d62a5854f0ec50bde08a810f05ee175a459c27505060742458cfa30b123e7a457c10f063e044a456c5ff114a00ca455c4f7029a043a454c4fb089501be2f383cf07ba01ba453c1690aee2092397c35909061f0439783f08bfb1bc42e085fc90bf171442f4029886600a405848a586561c1a40ccd2b103234fa44fc46506d922762c69022912b163469b4893833a09944324891897e015a19ac39f06d50cc68cc82bf22310c7e18f815e824f0cd4198812691131484215805682d710bc0b548838c3e124c226487d85e60c74016487b88c2015a43cc5811111022e04583ba90eb170c437c3cf06a921b6134848301990c5e18b89d690d7109402b486190c2418a434cf4d1eb2) (q (ReplayFast.packedGroup 6 0x22e680988b911c923de070886c91d722e47ff46b185e604b433c86b110a9239631d8ffe9173162c80a43d78f520f5c09444d588c612fa1ddc3bb0ed61352456c2bf248d22660248f98912314fc4c945438a861a02440c59322c921ee29f889090d7010489247fb808233ca3b0c03b18891ae635c8114857b162c15e475384c61b5a3a1c5931ebd1c5e6f5803f1e3d1b5e939818a8bef163466145638c3e112c2bb8924857b158c15e85f71fc50af615f82bd204d158e887918b05863fd2261c4c301d90a2e36b828b08ca2092275c46b169d12fe30f88b909de112a239c76114310fce232847307e60bfc48c87aa87e711941f9447389fa0fce0b488fd0bcd0b5e21282d6845b0fcc4e34171845a05c21dac4fd14320edc90984ea8723131425f841486cf158c2b28472845b11841c8836682e31c5c11683b507f205c238bc3770b0a11241b4838f05fe1132290c52110f512d62c184b50e2e192a39ac169082a13cc43d415b811e0024406815a85ff118418a4135826a1b6c17f81828e2f0bfc36d468587ea0bee17d81d68cd3168c30f89270815191631b82ec8967060c2e984b28ae708642df43ef897a23aa1bbc5730922121c0e383ef06ee23b41b345738922121c0e38573071e0da22b9c491090e071c18a83b6876b08b418a83b48ac308543fd453780fa19fa275c3fd121d12962468056893b0f4c1b4448d88ca202221fc6390e8600921fdc81d07071d3c31c4363893a2552176c59907261142174c1c708ca24a44358368852b07944d442178b324b920e3c3cd11f505c644f805681e303c41b341618586071a07fc63917222422073c4fd0ae500ce008803281bb162c7e040798b1a3f8a035c43f245a0d8a019c03300f201ac04cc58b1ecd01ae019858f002600cc03c860902c200cc03c80a500d6085c3a9406b806601e4371403382e201e40198fdb001a00fc723403387f6167c2e181bd077213ac0b8806b07b610b42158033091a039c1c1406b80f205c47af8079013205842cf83fb0b860ba40de83b909ee05c426780070026037438b838308f6130422087e500d6323c2b08cbc80d71a143ee8735257e03fc0358ed281ff1f7490492bf0e6a135c781806b81c2008403580ca813305c40068e4680f301e404c80ff052a05842cf83fb0b8606f427b84cf000e0ee40098a0f001a037438b838308f60bb40208e3318ae39cc134843b88822e4431c42ed8082375a14ac1610b3e0fec2e182e9037a13dc1dc84cf0026003406e8717070611ec260858f052a115c0208de11ba21b440528dd4852b10ec02087dd2412162c2de8e9b1c76066426b40ff80f20fec2e18a0f001a03fc0fdc0411bdd03fe2c5864481330fec2e180790026283c0b08437001a02644ff81fb0c3603fa03cc3fb00f206f2108d0070b12400a0e3c4dd038d07ce05e8fec80f307cc03c81710a6d01e60f98161086e01e42e183fb05d907ce0b0843707f6167c2e1800d09ee13ac00983b902e203741ed83830aea10b425285ff00661bf433481f304220a5229bc161086e01e41fd859f0b860e0c29b81bd0772146c1ed482b8b1647f23fac58b1d391c1e0bf85cb13f50bce11d82f3046d085e2e1859f0da105860b0800d00f2085c00980110e0e162c7cf91f51d1a43c48c080bd22811c5e1fd859f0b8613dc17480dd10551c1e2cf85c302c2085c36885f38b1617ca274c58b1f3d123603c83fb0b3e170c2ff803313fa22921a9c70703e6181218ac4ef126905860b0821787f6170c1dc83fb0b3e085c1c181bd09de037210bc07907f6167c2e184970922121c0de87f5085a22b20f0c35303c20b0c15f8fec83c34af47ed416182e200347358041223902f615f831480f30fec006835b046a220403c901f007e3a3203cc8810b3e0fec29c84e909ea004411a85c30772058402b81e1099e0d6c0068159042e001c009889911ca1c5c22b848d00f2317c7078e3b1d36038424080bd0dcd01e622b807901c200fc63d471791020fec1ad800d14120fec2e183b90a7213a427a8011046a058402b82170e2d2396440800d1bba0fec1ad8881007e3b0244cc011110200346fb83fb06b60044440803f1e4d22062cf83fb0a7213d42e183b9110211ec500488187f6170c1dc853909d213d4008823502c2015c24688e50b3e0784267835b001a056410b800711ee254c4408dfb007e3cb2440c35b110231fc01f8c649103038444c8e1512e202f4440497188b2246c75140bd88761f6c3a280bc9133038401f897100f3220403c889892e3116448d902a92a7408401f8e92891b167c378848d12a523de2c5897107f614e427484f5002208d42e183b902c2015c10b835b0e2e0044791803f11ed25c62cf85c325ca162c47283fb0a7208d4267835b001a001c009817112e2273c800803f1cd5273e13484410fba4afc31c8cbb18ee315c22c89ce92e343547e58c8f219e25c422049a984d226a447448e587f614e427a85c30772167c2c58a0107f614e427484f5002208d42e183b902c2015c267801306b6003423d848d02e23b4c7558efb1bae3af47818441026609a447249a9935219820b0c59f0aea10b42158161094a0e0a504ce6d007e400a503c58b0b1216348384a05a23a11be2c5914083f70104022858f1c2503fe0fd8041008a11bc07f8e05014a37920fdca05007e07ec7228e4d014a) (ReplayFast.packedGroup 6 0x1992184cfdd00663f92061c56912d22254061830906b62544266800907ba283c01d8d51146a3432184c9cd0ad2030c0a4c03b1a4d030e44a896906de15a421b85c5030a27241ad841f099a0f7420090450292071c0048f3108fe098c184833b0ea60fb4227875102621f4c4c0839f019a0a3c25380c3190105262b4889513921334822841f0a02411c05281491e6127262b489cd1f6922562b48895147215a401d889492d315a44b489c9001a28ee01d8d48939325a42b489c91473010467149c9807625a62b4896913920d6c1fe9048939327342b48969001a3eea4b4c569112b0c3470c456992d222541ad8951099a28e42b483dd0b8a00ec3e989c90b1a37146e081e5009d15a651c889512d213342e287d30b1a443c8a785691dcd28e64b4800d147200ec41e4a3992d228de0068a338b1a44b244ac9cd146600ec44a4a3583ca201a266c50106b60b4c266414982920bda403c26308fe1ce206bc50106b6171406b88069467273403c4969946628040208968946700ec01b896e946301043f14a2f806e3922516c0411a5528ae2c88d3a944b2894020803b19d5201e31282d3100e15343604807a60a0b4c4038114945301047ed4a278082399a512ce47006e35ba510c0411cb1035e280930505a6035c08a4a13807633824e6ca21142627342e287e8944726f479a4a21808a04243d84a1f8fda419a48ec91d1c49287630e8a1b8b8a081a50bce1f0066389a50ad04900664142046d2190f8611f404649cd82122732509c109007e011470c4a11a08a283e01d8d4490bf164c50743bd8b8a217c1dc83bd09ea080242fc401045a080442f4a0f8b1a469a504c5930b1a3e0a4e5c593120716348b04569848215a44ee434984060d240584109941217145088a0f0212272c4818a089423164c02289a6941b164c505c58d236128260228039140316346bb49ff8b1a3b9a4fec7c32432264a4fdc58d23f527ae2c691409327264c3a449cf8b1a39824e4c58d1b11271e3e98d9e934f163488f49a58b1a3c522a4c54905f125a62c68cf29233164489149038b8a022c481490b8b1a32da481c593007e25f2475c58d188923962d1852a9173164c2c88e70913b00e4022803f19cd218e0208e5a908b16442c691d0907b16346d2470989021c22045c67f079e022c50747e98cfe2d3c507810913911f6e2c987da8fc7163473d47db8b1a46423dcc58d1d191e5e2c691ca8efb1f5488c475f9c9200dc6b847598a3a399a384c26911d21ddc2c185810fc21fa226fc1e909bd1bce01e80491a55072630a81c88dcf1a5c4b482ad046d072634581c88d6712042d446af8b164032356c58b1c1d1a0e90b83328957187c25546618c2a161c96586f30d5a101c32545098c3e15b42b285090889197e30f84450d1a1aba2f5c007072602e22f0c7330049155e3108571047509fe0b6827f0ae112ae24b80e501450ac63ac879712060ac20fec3e303f910864d28421003d12162c8889c884316342104251902e094214ac6e1052910e613282691e410f7e1ef877484a327ac394401f91ca007c2f581a704a2239480d8439201617ac475801f1172069c0078181134e3c9411e8ff10f3a218c35944398026007a20ec48105510fee3ed874509090c4e34586150b4a09f4007831304361df425185ab08a107262d2867d0436003c3be84a303910b7e2ab87c085530fec04942a188fa0a8200fc8e5003e17ac0d882de803f31e425585e10552239480e801f0b2e3afc2f5861513161a2c08e823d04a6093c7ef8ff1057e089c3c992bf083a233437e850d0cf211ec13082850c723c92154cc790956178480a843905523f3c45c801f0b2e23ac2f586150d16047424f87c9049e0e7c1c9839d1fe2402c0b182610cfa086c23d840700ae20dc293873c8bc34054154801f11d63f7c75f8fcf030e405c41787790e6e0104705849f070a00940048f248957066421cd01505520b7e00f82518b2e23ac2f58181047a172c0bf8615049e0944029868b1fe208642de802d070a0e4c18c86fd2016143433c847b04c21d7c1b942a98b124062152c47f04c61ee205cc5970c2a1a2c10588f30b7a0cfc15282a9043619e42d5872501721c2203dc68b1251007e00f88b920363f3c47583a11302001c227900b08fa1d2402887dd2412205c0018f2504d2135c0b7865f0cc206642f08683123216f200fd01b003e17aa03bc7e3138d007e63c84ab20323f3c45c88eb00ee402c23e801f00f63c94134897708721f741c28845087901ee00f807720163afc45c847d1f9e11643e780510fba4824004807b0311007e03b900b117211f40cc81811d7e08f422c87cf104e1f6c00f82de80ef23ac7e788b9005e0044227800d1e4a05bc37380771c1512ae00c8ff111d63f3c45c84ab0332242c3bc87c32432271c805802f0022113c41e8f24895723ac7e788b9030208f44e28793242e271c8058393005e166425549c78596264e43189a292e306644aac48104d218e44a9d27f09ad24d61f581e9042508762de821d0b6d24a6348825e924f169430f8587034e074c0c085cb0c76096248cc595202d243e2418103078618e23cec2670f39242600281a70c7621f20b3c59b034e16e40b3855e84ab266412a852c91fb213447dc511125a16b203dc07b1c1522e645c88e5a032162480a4729a42e48241b987290315)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1484158864500da109c0f64405856200bc202860f0a4d1016158860f08090bde503890905ee41b2484c58f0b26426a476c03d0086012467348d980860124723419f833e0a4244fc58b21f922262c58e3282cf00140b342e988c20ba2334c0330cd103962cb80e4823b185408e44ab8b2e12aa13fc62104fd20a600989088c8b15d432240978856025a0d5c27503551bce31088888cbf0cfc41445ab8b0a16aa2f5c4630cbd0dee00985ea85170dec14542b18b320ac2078c3c901e1149e23088ec826b149c09a40598a5201622acc0470de511ce27e8472899b0f3444f44458c3e1112221c4430ab1035e26680d6875305cc1d446c98d9240ca290c3390b3218ec1588491072623644b041ed8b320ac417681ed069e1a5a202c06d12c21014290802e8e971d2c86a4a9d8c1242aa54dc58b21892a662c691b2952f010c70c4a93a246162488f4a918b1638ea547c5931507163486848a391463892273c5931ce9119e273846694e3163486249038c4a240a537c385089e27424d6c7c1242e1d344d64a479b62162c6ca402181c200823c4c7c102ea1e22522c14f022928de2c68f66934f29bc88d4973a2f623d62c5915c91bf120c13480e111511d0e0c4927702f10ebe372831900a50ea654183a9013e13fc4b980c30e86269c00080b5001201241d788df148e067443282631489237e2c88f1090bb01243bd474395060ea44ed847b013e13fc4b980c3146e1d0c00080b5119228d43ff88f5033a00243f882630ea621941f18ee88fe316447b54743946e2a0c1d489db08f6027c4b9885d14e2237c0ce80090e86098c3f888651dbd29c6000897287530ea44b980c314e22a3c0248001198a3c340ce886504c600247cb4a8f94e227aa53cc26310c929c61d48973018629c40248001151616340ce8f0f10ca098c53c4a8b8b1a2a2a546c03b1b692a2e0248cc694e30ea44b98001018628dc2c8858d2272328c0ce914d069a0024538886504c63d9a538cea91dd211fc1f1875287530ea4538858d018601248ed4a718b1a0124061917b12e62a0c00080c3260a0b541308f0f198e47840f28a79001a03848e0847f11510ea64f58a8312e600045388a3700121634651819d221e4c1413083a908fe3d9a51bca3712e52a262c6803d1aed2a1e0248c9a950b01248834a75869a458a4d3ca750b2601244d34a8381861084023804514692a06023842094ff16348e04a7d807636ba4bdc04712f529ee02280391ae529e60048f9894ef16342c991ac9233164c48c4a7581861dee2c6877a922b11f423f8f88836706cc48a4a738742127a538c0c3146929be2c5913894db163462f47678b1a33621d4c18b0dae1de41d4876694d711a44f7472b8b260df2098c1310e5529a62c98ede94cf010c0248e4494bf163452f4a658b16441a52fc591230d22062c8888092e7297c4b94a638092393c530c58b1c8d297e0218a5d809225ba272c58d0b22453204fc9db09fe027c169837b09c90f962cb83e492e7030c4b980c3008228d252dce590b16398252cc3850171295e74485891d0d29566f78a538b1637da4b2c58b1c9d1bc62c591848bfb1704378859d12ca17f2528c5911f0d293e389915a949b1b8c8834a4ba52a135a524c58d19990f96345850d07ca19e2523c591199129162c88f9a948701248844a418b12475a51ec58b23dd1b962cb86e4947316348bd4a358b1a44e24e6c5891ca526ae2c685911d3125f62c9897c92e71634743490392e608e21d7c59122f90df62c68d9885ef16448d742938b1636da061c235018504262a3837d0821030e17b8293077a042406189bb06ff0e7c33f42938212030c14982f785ee030c084833b8076353217bc10901864132149d08f0b8a022c14941098186042417b8501083e0f3c1ad83af10bd0bde4d581090a020d6c20f83af06760ff448180c30b8a1e5c3e9800907ba0bdc098803b1a360dfc6de49ab82120d6c280841f075e030c4f54969866a071a481c33b018604241ad841f0a0213341d7910d0b26457c1e7803b1b0d042611a833b0212030c2e2859320023f8401d87e91a690cee11a80c302120cec481841f079e217a481c5930b8a022c800433b81860cec1ad841f0a020ebc3dc80c306760104280835b083e0ebc4f5433b82120cec5098041067704247018109006e34aa17cc5990971030e061833b06b6107c1ee83cf120626ac17c8951099a00244b4904720b241bc51a8f3492d327343ad42f993560dbc48180c30676107c1e583d1079e0d6c1ee85010b8a035c4b490471c3a41640f1804f20e618740c3820b0822153417c49cd814a26f24d5c90301860cec20f83cf06b626ac26683fd0012419c82d80a51e6d26ae48180c30676107c1e789ab12060cec06b8a39147a27340528a3f8082379a51ed045014a3cc251cc0c30676240c20f83cf12d200448334969920617944b449cd8676035c481875a92d31ecc481c0c30676107c1e7835b07ba25a44e68951099a00242c989a7120616347c18a352359273620f83cf0b2627244d3496981860cec20f83cf06b625a41fe87da92d3030c19d841f079e25a42c989c9808225f24b4c0c30676107c1e788958b26269a2b4c59322310cee06189cd0b8a0cec44a85690fd23ee244ac0c30b8a022c19d89cd1f7215a64e6833b01b90fb622b8eb88677030c2e2886f139a) (ReplayFast.packedGroup 6 0x229c27e8859104a05a405a89e108ca22dc163812f076e043c2a3841100fa0c7c21380e910f10c0e1f58302912b01147e2488b88ae274226ac9bf1f89092e138824a84af170c12b856309aa0c5242cc4fd104a05a425e84650fb322dc37347b1879e0fcc5a74763a1321c862c490a08dcf08b41db46d9912e40ea074c627093603a4226451787aa145a20ec26708391ab602490b28d4f00f40248d008d1300f40248c388cd300ec6a5465d8f361f622aec55d12723d42329c58d206d14a601e8d7a8957156453d801e8933125c024803d1ab1125e6b0803b215d12460ae8d950076446a0aec04902b9121e3bd90688497092c11b441b84d20aa21fcc0491e710ed60249086872f355c14a8d5086ef41bc83a82951e690ce62c48dc4862f270c6cc43098b1a336a17cc04914990a9e2c590bc853b0124022801e82e3012420d415fa236057601e8d6e80db003403640c593b611ec31c40a3912a1ec2036c01100da028c19c803306de0a747088041061101b600980a3067201b41bb829d02be0314709858f1c0d0316009829d02be028c19c806d06ee2a94373806d02e2028c19c80330db2057417c80411f9203147f4415f82e21b9c03682a702bd0be60208fea853b01b419c84fd053a05a2051c011067201b41bb8171007e057c3738013014505c619c839700d9028e15385ee80eb1d54549406d802201d419c806d02e2239401984ab0bdd01b603680a300ea0ed40fbc6ad1c0d028e03680750146011472240a380ea0ce401980a3118504062c58e96814701d4009828f03ee295403a869901ea00ac0518e41082e3952051c2c10d321b8405181010d9d07de03a833905f21a9a0f9c6e1062d01d619c849900e9055e7ab85891ea5028e13386e1122604ec4ef4075807e01d400883b500823c7a03ac6e701820ed400980750146162c0208fe281473f2c7ed81f3201101d606083b507f2168c24b861f02ae0ce401986e7002607dc0158133090e028c22484e30cd21c844fa831508660af4483892300ea2162243c1f70056079c0f0890682af194c0ab83250d010fe606083b50dce0ce4019801307f200fc7eb90291fd240b420b8ff887f30dbc19c80330dce004c06083b50cba0a3c0fb803f07f201047ec43f98056099c1fc8487057a2612243c1e903c60c221fcc0411f910ed619c815f09fa0ed414e8763089a0fe430c88af027a174c0c182fd04b10a7619c83b509fa057c2438491040222bc294829d0b0a112c41a88408cbb079c060828f03ee00ac34481e10276103c4cd89850cba2642374c03714591b9e17c83388d5300dc0208d588d1307dc0f386550d1224145144339959e0ce403646958c6619ee2c7858b23c518ce8ce8589234115468d1858b23c9139e31990cc897f47a42c491e4880b162c866415f82be0ce4202815f06722aca1bbc1d906ee19ec0b4449980662acc0b8c37702e215fc1e681d90cd21c841b284be880b18ec202415f82be228c4be815f95ae139c2a884e715ae1a540af839713823f120afcad709ce15442738ad70066057434a86e702be12640088a228933030c32a86d9018a23e20afc6e715ae030c34a895682bb189c0ae880d116a13f424c815e818b09a406081850c4e07a4370924f13521dd423d883302d2105426786a9056608e44da81f71116031448646e78d2a004c42846958b26139c56b8adb0aa30e5c2cc80110066189c27e83b5002620940b48487092222bc2a882010efe20d44f086e70d2a08dc1668290872f0be42cc84970146105427186690e4227d41cb46d98dd21b6438148a789fa229a54cc58922f5139e2738033155a2b4455684e700661dea3d9c5931531139e2738add09ce272a1cbc3970629139e0098ad715a60dbc27387b3142e28560208a1491f300fc7e147b38f66385c71688f9082e38623d9c95715c62b9c3d9801100823cc23d9c0bd0f652b9e34f8ae3a0662b8c0088f3495cb01147dc4ae3817a411a570c0451f8d255e020905689cf139c4ab859300824482273c01315a6294427380110b2638cc6f784171c8d2b7e23d844695bb1d6c82c48c1918216e256dc041007e3f6a56cc49d1c412b5e5568ad1155a1dea56ac045007e392a569c2f9159f2ab45678acc95a318b48344acf8082269a566ce690b163a1a24ec04120950e3e1c7849c959708dc179825f067e0b6a564c58921a11b7636e86ba8d13459c7f69163217a09a43444ac783c60c42482c95902662412562c1e3057e0c42561d1510b12455a560cfe7157f16247f148e791ce328a55eccb70b1232ea036c63b080a01b255dcecf0b123b3255cc26502c50a9e3138853049e04a418d82a6956f37842c48ddc956b171c1034ab38c7601b2558c5891c9d17be2f78e6d0b1239c22f7c58b0bdd2abe675858b19e52ab60218a630c762ab2531c04314c52ab602489cd939a393a555ccf30b1233da552cf2b0b1e3c8a2dac5b515490a9e148834709920a9a550cf670b123daa07bc0f715412aa677e85891e012a9e8dc858923612a967c385891f052a8e8da85892359231e2c588c6908306044208182954345942c49160930f010c4c346ab941a1aaa54fca5100821ec2350c6a11d8d29462c9858d0082447a503d1251103162c8a748618b1647ea293c63b12f90f7e0f483df0d0d1486290859314a114867a0858f1e6907b6440886080db)) (q (ReplayFast.packedGroup 6 0x7f4037904b07c60884247905503560322247d04b08fa481c0218e1900123cc47628267135907f6037904b0b8e415c06481fd20a90956037804908d506ae2c0836f03561a2c24f8255073a113c330847b00a111ae020800b1c410fc634d804912e904be0249082824b010479c80091c4101be097806f20a24264092872108d22d3c49c41258e4200ec6a8867f070a2d3c227812521210a1e235846d080e072611684f50a7101be1f8806f025e123c0e48b4f0cfe0e7420382870082388c2a78956850f19fc1c28b4f089e04961e083cf0d4a166c41b847b08fa049430a868b01ca102c2f341c9825e0a1c03783f1091e00ec0028c351a9a1a946ab836f19fa137c0e4826b04c23434964847f043d137e67e8c351a9a355423e84df001e3432247c46902c22d3c45a43f180de04bc24783f1211e00ec6a78b4f0cfe113c1c283c1001e3cf21f8c48f00de04bc1f885890cfe0e145a7844f21260f040078f40891f01bc097848f0082002c712448f80de04bc00283f1079e0dfc005848d0cfe2d3c1ce82ff094a080c2f3854708e60d2414f43f18b1200ec6a9406fa09e04bc03783cf0b12414c4af867f169e41341c2844f0782003c798421d889e2d3a037d04f050e1624829821d209a04bc3529057000a3204762806f06de0fc42478f3108fe137c82a820b0356095226fc2670551123e007812e881b1a4c22843f1a09a04bc3528ec5089e003c79886590fba4afc40b904d000a320482b836f01c211fc06683f104c2072482a428780de41840978a11079e19fc5a78385089e1624831895f20be0f040078f3284d70a1c0e4412f84d604bc206903d018624e41e7837f0cfe2d3c4af8385089e11b484889d1104e0104851847b1c4e185407286e6881b04bc135840d091e410c45e83c2891f18ac34c803b1a820f3c1bf8b4f12be11b481c8837008211ec23e8e17208214c411680e50bcd1036097826b081a030c01d8d57079e19fc5a7895f070a0e742279097080e172441b8045214e11ec7e385970c2a1a2c2058910881b09ac037812f081a0afc0f284df116a0f3c33f8b4f12be0e141ce844f08da23e444a924504c2123a26fc26b057e07940978161007649142d2826506fe19fc5a7839d08da101c488807d05ae143426f45a584d6105c68680411219103620680451f6d10360b0905f0076351433f8b4f070a0e7422789d1080e41942a7840d1c3504be3b186d904d601bc26c80c30b4a4a9420b812f0b1201040048e248b4b030c8528417025e01040048e2889b3418c2c49060863f162481d426b80de4114817905101863b1482b904f0b12414c135904d063e415413f80b9070a103470c831309ab098c182847f1359103630a83eb03d20dc41f287bf03bf1b7c0ef431f84ca11f420680931c32207440b874f0e3e21b4189c0091e6109ae2348b4f043b350c18f816189fa02d20a4c0b7209d04be4b18f3c8233010471140b78b12414a037c36f025e046403780b70c42169413e820709b20c4c08dcacb047502de0378119025e02dc2cd84d90236255c4618b4f089e19fc1c28ae10782049423e86e102c2003c78d4125801e3d0a08dc59b09b2255c26a88c315c211f43708161029102de0378119025e3ed482a904d08fa166c26c812480df0464097836f00de188413e826b016e06ac0e4811a80df0464007812f043a01bc8488f3f0e0a24e2037c21d0232035c007812f00de425c7a289130e0b19fc5a78397870a0072037c21d02320014007812f072e0dfc33f8b4f00160e141ce844f00de42541e08f42872f046410e80410076002c67142ab8076355210ec36f0232035c002812f20a23b1482a904d20ae3204370847d209e1624829861b001e129c79882a901c2098411b823b05560b3438288a0823304bc10e83970b2e136407d8119116a19fc5a78385089e23e64ab83c1008a3c6a1cbc12f043a0e5c47c867f169e0e14227889592ae274444a4957808a3efa47cc12f043a22d41cbd02f1f6a415482680c308fa049682b81250fba485c01c89a311aa350a10ec36f025e035c1cb80fb023209fc348821d12711a461e7837f0cfe2d3c00a839d0a9e101c2f1c4f1107e10a22a7c4011221087613f821d078700ec6a0421d843a00ec67e427f8b2e0e840e68a730efe1a3c4f3421d83ca03ec3108597067600ec61a8d4f1a1a038423f88a90b1209846a9823b02db1a2c2b8411981f6165c3108ec5209e4134798847f0b12414c345824b14e6155c10e8c8104c20e1431c83c3060903ee2cb827f01f605b4348868b02310e5e06b812f09be0e5c398837f0cfe2d3c1c2839d089e23e42e4854f13a242422e4c9d1212d153e03780090a9e40e41e08f2e8a9f248c4e88f3a80df1b8428b805709ee24442a7806f022a0f743df82b30c1620cc02086a30bc6172471248f9825e137c47c9050872f0e5c8288939807635421cbc12f09be0e5c47c49138076355a1cbc0d7122600ec1cb492389060a521cbcd411a9a343423e83969227010401d890d8012338a483cd4f120b16246a948f981ae40bc7629057209a11f42068e1900023204004841b1e6110361f581e90819137e84a90550076355433f8b4f070a113c1e08f4300120104715442787d6137a097c36f025e1ec421348c3808a3f0a213c427116b01140a448978076338a213cd43063f00e47da412f8f62) (ReplayFast.packedGroup 6 0x15562c8858d1f55137e2ba868f073f0e7c22844bd8dde16ea076c2530ca101c608a8071021d033e2ec8027019e01b407684bd013e155226ec5f1104912f6067806d0bb2009c36580cf00da176401390490bca176401380cf00da41240058049019e01b42ec8027206a079476480ed0c4e41dc00484fd01ce3cdc0b4882508f612f40008c8501c222a413082690f5208ec179907f110615c426f89288357012433440cf8bb217444c380cf0146033c82585d10b4a15da067c5d1019e17440d585770afa041a161c4dd058517460068576852b120414a42c385861c6a2bbc0270ba2009c2bb80c3206a03b42e28625255115de2bb80270d96009c50f80270aaa009c2f080ed000241dc8409079209217ec83f80fb00761a446a445fb804e412481a80091e6e201414a45e1804e17822f2c0451f7503b607685fb130d04c696f836c81db03b42f281310ce62b442e280c3042e1b22339c0130bc903b62fd85e502620e4c0098ad9018619fc076463f83ca22a22fdc00d0bcb179401386ca8bcb009c8248131004e287c01385c90b8a1fa451d45e180161b2a2e8d0490b93012483b45558ff23eea28fc8090e7a266436d4131826215544c345038a3e140a2bbc02703fb012482441318aaa2b6409880a3019e04c601385770d9607f4098904483fb07f42d2ce19006e350c2bec3cf12c107f60fe80110082385c20b8de68aef009c2b1c0130d95155600580270aaa003482d9049206a105c0048f368aab0034840454b83321782298c46909eb02d44cc863f0e7912e62c5879f12110f2e1e588da87db187c22a846107da24942798427894a0f4e1e9867287db124c03785fa83bf13f42b1418d831a0f940ef877485bf0e1c22b882683e7120c13482df06b103f610582f681db385c01b8d4080f7120c0f94027804e01ec35e40c98d0e03f4213407b81da012403d862d0192179403d40dd904a17440b440c9804e032403d83ed0972037427e8169104a12f411a86c5137a13d4491800b0d3d12e603d84b901b9081627e844b089a12f42548547040912e6064823500f61b143ad80c907da01ec01382bf001612e42a5861f0a61152e7a18417208114c601380c900f60fb415f84b909fa112c22684bd09eb1aac44182f709bf13f407384670d1608b402b83b708561dfa25cc4b90b0a186426f44b989fa12e226fc78107ba1cbc29044b9889a11ec0f989bc891f15dc22643ed80f600242f240dd808a03721dac1e524dd096e2cd84b880f70324013825b20d23cd41da80411c3a08d400590752066248c02281e520e63ee427e906d104a05a4441847b097a00ec6a3807b04020e141db855b12910ed611a905920ea26e415f804500763ee46a384fd20da1624838861908ce0654226846308f608b40f983b720e60dde441820084b7009c00489b88193032401380ed04b6010400086c686870124834425b8082000470e41318082386a08cc3a308a1032606480270d79032606480ed804e028a064c049004e032408c8ae512ae03b40228f1b07da15ea08cc0c90012096a076c04518e5032601380c920d2420c64380411c42002479c857b08ae3b2a064c0270262032408c89b9147e03b42bd84570082373a064c0c9137501ee2cb86210686098442d855705e601ea064c48f076a035c79a847f001640cc1bb81e520e641b479a8c831d8e165c0708589115241c413080c8876b0ed42be848f8aaa26f42bd84570d410fbe15f81f2876b41ac82c8f3508fe0ed406185c506b640cc1ee830b0ce241cc13389ad1d8d0ed679a905920ea105c0059032826300242f280271371041e020889681db010462740cf8bca26e2037c39d07dd009e013905100de0ed2013c0ed004e413431d8148804f01bc076904b150204c403780ed2096009c82280011c32033c81780031e621e9423f90571006041a098c06f01da412c54080ed00de3204247904d004e4114825809f20ae04c479880431c32002c81784df1d8a106c82a44df8c4e2ad220dc4830835123e0768c8100de412c1f18027208a04c479887a508fe0c2c82b87c10e9a011c7da930504c218e4762413181da13d2067c3e3001e3cc43d2847f0616415c3e0874d008e3ed498282d311c6098482a80cf0262497a235c04920b903b6037829d009203b2092c4430952152c08740ed81da009c037905d0c4e027c2359037024a2ad48454125813e42344918124855b0ab412f446b80de11aa0fec0411c5903b6024806f210603b402080011c4103b60378c87004e41740fe8f3908fe010414e8e21001640dc0f280ed08474a7c84440ed9e723b2c07088a904c209a4982908b0b2e03263458556804f01bc24780272096010c0008e18804f123c03780c909be3cc4640904b07c618ec82980431c32002c81781471d8a098c110824301c212bc01380ed0bf21e4c446844f12ee0db42118ade891f0124064806f08d640dc0fe8f3904c6105c0229203211a10843bb84ff246a3b2c05a84af211107f603781fc81930324826806f025d0326064806f091e412c817853109ea3cc2298c3e308fe098c18589ad1d8913d603784dfa096002454b448f80920324037903703ca123c79c847f04c622a490192090e3e3b2a247c003019201240379037190e07940fe8f3904c611fc454825581c23b2a0fec0090357010471040c984aa413c05b8255209a))) (q (q (ReplayFast.packedGroup 6 0x1e8602287a0852700ec1494b0b80762402584c04119f52c1e688803d1ec52c162378b03814a0262580c0a50ce92bfe7268e4515b2395257ecaf91aed2bee2c58d7695f300dc72745ff89fa028209bc5950c0a2bd42ff813b026e023a57bc04900763652546c04915192bd630f820695e746ec2c491b28dff098c9234503865e045408686ff0a052bc600480f7014a16d2577c4310b711bae8928f5f224e1bac8904aed95b239ca525cf8b158a37ba415c58f10551ace52586b28a5314a489d4aeb80822ba601d8cf69197441c8908e4711964492573d11b07c644824ccc04312c91c5e38b804113312b967b180411be519d633a80410076337a33ac6751bd52b8e0e8817e95c324542204adfa25644640528f608c5318a44764ad58b16472a150c65d0f8a0a84469410595aa041256ecad5232921862c7886095b701042f74ad98cba277256bc58b23e126864d091a695ab163c2c4919095a71d548914acf8b720c642de416fa2fe45e48858f751cba078c0b749df93be39ea565c0091ec12ace0068564948329048e74565938644b20e4c565039121be2e2886e955b35ec552c5891aed2a7e8ee858923b52a668aa8589229d2a5e03b8fe095033a8403b8e8e94fb162474d4a7b9d0a01dc7454a75a26e01dc89e4a739c9a01dc72a455386e60dc423d83dd0aa5297689d85892271211e423912c938b27148e048d191a245ba52ad00f0b12403251fce130b12383a51cca9922f91e263c48246900f0f744034847808239ea11cc237108e08e2516cf5d0f4a4442514c03b009236c2511d139143f010c727496b86222b1c4b549138092177a476c8ed1226392a50bc0a1099e267415f8589142e1cec01d8d20942f44c47c984170076475c4ce8da8942b060c0c088410ac2044a508ccf519ce27ee15f866e93bf162473f49d7a2b244d403b9148938b16248e249c38b1244c2287c7790f32143a468c58922e522762c48f9a89bf165c26f440d8aea10322aec2210ab9039630a80e48b43168446846e98dd2227248ec9ab1239225644a92a68a2f15bc28b40dd80da037235eca770d790fce1e783f28a4701b42914629808218a2125c61504951ba601f86e8930f011c56a4059885e01624abc02720f924360b980508e3b002c02843e58c2a0f92186c30d0e3a3862451c61924cd1c76186871d1c46255c30c806d1c3e009c0248e21112f170c933471d861a228c186890d1c3e009c70c8957130e38842e187691c5611f438e889692af0c3448e490d861a38641b780cf142e24322e6c5c5042d0c3618685cd12ae0c3402180cf142a421a4abc03312ad240e13292411389224616989028f5b0f3c1b48b4f06f2113c3d685e68e47170c368c5950da10c36021830c893b11ec286430d953e127418680268c6b1f0c25ad21910750686132863481e3170c39140b58c3211a405a858701e2133425a889103412706234851e937f40bc02490369373220c45749b59192009a25cc5950971252679d806d1e6d0c364a4830c913b227470142e385c605a24d4c03f1fd1266e13b826f032620640164999808a37924bac6c712c739540248e8a8d8f01042b1c0432279152602080371af9041e01d8cf2811716342c88f1680a3152402889630a920144363854900a238742b180271c32170c04581068a93152454f47f389061fcc4eb45498a9225d4028895692eb158c0288949004d1526028830d80820c32174c46509f615fc2a482e8803b00741b648f9808223e203cc7c50fca264a028c07900a2297203cc05112ea01e44cc858d0b263a1c0b08e6c933301442b189990b1a164c736858d1d0e1634746803b19e619fc5a78385089e003c1e08df6933325bc028c04112ea01442c685930c76447a135c68b0c32192c4cc84c880a30104021858d2282028c2c680512272170c04580371aed01464ba858d0ac60dbc89c914b00a211f423f914f04d63d9a028c3eb00a200dc2278b4f1aed26464d6830a930b082c8a349759356249602084e48b4316444ba434994ea45a214fc349053e080a03cc079124a01e4022896e813b168404e4079807e010403c497b8b0221ba4bac58d19ad24962c68e0e8ac724942b14963921a38624abc043093925262e1808a924b004c49287e29273122443e448f8c32123c0ca492988d22d3a492c0130b1a01048964537879e13f4239848d0a6e179a314c0490c51244e01b8d72921b012471049098b1a164c65b48f9806e35d2471c03d2215236e9038373194a0e1c89048c3951228d2460c58b1b8d22562c8858d23f9223e30c92a8911b168412244a5828e1292332c0450cc902a6054805e909701247c6481d8b2227ea404c6a71dc520162c8858d0092478a401c58d0aef16442bb47bf804e1efa3fcc0491dc11fa651990488f7f033c83e47b78b1647d23c3c0cf21211d8e02487b68e5f163401d8db68e43033c837471f92f6108238dc04914711c1626892c28ddf01147f746cb88fa11fc69146c98b1a45421bec03b06f91b162c68d1c8d5716346e046a58b26009a350c0490076341234fc58d1e3118be31c82410c5d1a6e0248a7c8d0f012434346918b1a31c2343c03b0b1a36c2339c58d1f3119a6070888e8ca301246c2443b88fe10ea2fdcd7700723f8a2f0c4830f0e040a2e8c84b0c7116ee46085ba8b4b120c31c45778076370a2b8c03b1b8d) (ReplayFast.packedGroup 6 0x16246e042d98076085c09b81dd9b9a16246e34137807601045558403057e0c440ee85c30b2a04dc383800903321bfc58e8a171161085e01d80491b6a05c62c48a2882bb162468440f9803a077c01d8316803b007407c815d02e2198c00686e907020d6a0aec62b008200ec10b804e81f300740ef80f902ba35b401b800d1c8905760ef801d01f2010401d800d19d103e603680f902ba05c401984d51afe34046ba8d790a9235f420e82d88a9300cc0e444d582e200cc036803709aa003472b8dd31c9a3944008841d1bd5135601b8033001a072472a42d9802234420e4c393093d05c600688ec82bb003451240f9809e00cc01d8041001a33ec4fd8cf4809f0034314401d809e057400e81710b8a198c16c8d6d006e00e41aa80f91c8a07247ec42d9803a013c0ae81710cc61714020803b07b20d5407c8ce903930f34143417182e20b6200ec15d009e072488b8edd1ada442416c8037007239147ec8161001244347ae801d222a0eec20d911085b3238c6b641c982ba013c02081c900760f646c88d031b0633a40b080091b0e344c00e8d8f0776106c6c5401d8c2a1da4345849f070a2c3c00e41c982e20576027815d0c760b6426a85c50cc60d5407c83cd143a15240e485008a9323e401b854900ee35c2143c35b050e0cd4116450195fe392226ac2d90c76102e476876500121a9c01e8d711aea0e0c68842d98c76047c2e286630082011401d835501f20f3416c8ce103930a1c0e4896885b3171430b850109aa19541328ab9027a278c16c82b3062208a40f287930816369c241897685b31b0416c811089ab0d6c1ee866309aa030413185971a1636f46d586cb1321135650e8cf90012348a205cd1f001233d20aec04f0c76291c0ae804f09aa35c46ba80771afa18543b4868b0b2e127c587883708f6102a26ac63500721ba47ee8fe11d7601dc5818769093e0e1426a80091e3d18d601b886d0c6a195403b89d71dc2392458483bb083a44ba31ac185106a098c0b188ab0c6a143a455d1330ed20ebc3e4811c906b00dc58886751caa18543b4811d0d16127c1ce8b0f06da101c41a88aa962300247b686150ed21a2c24f84df073a2c3c1b6846d080e08b427b83b6961f04d43e5864a96132b2c724486d830a3b948958e4d00123d94131850f01c2058c3a7886d130a451c08e85c30f920eba581c0391fd1291e027863b02ba23b43b280090d4e00f46bf8d711aea344426d8a1184c610ea3c2ca230d7f00247b3415d809e18ec027811f0082011401d815d0cce1e1435f8009135b284467d47858a1e1f0c90c883b1b7e105c6dc46bf9a4a27ec68f46678ed2100405083bb099e06d469a925d1a79100667c807719e10eee2e183550792028427b815f838e101c19a415d807636b467682bf00120c4468b81e50dfe369c0cc85c308061654383411f809200ec3148da31a0a36bc0048d19012f098c23f89ad096a143a027c09703be18c4027811f02ba08d488d411f9ade185c0af85c525ca289401c8fdb06b6107c2808401023e0eec35b86bf0c960c843338784809f013c11a8af692a300ec0228d2e809f185c57b85c525ca291c01d8d97008a2894697895106b6107c2808d9b07ba047c1dd81e5009e1adc32586671b3d2bee1a6919e812f077c04b86319b0200ec883409783be18c430c8afb1ade28940ae803922363f6c23380e709fa002422580a1040a118c345822d076e025c3bf48a38b86228a57dc0450076289457b8d2f1b4213f400480a11a2a105c6cd463183be18c476f9119223a289400483831ebd102e072840b076d18c60ef8a47007636846cb82bf15ee18c43378d9b0b861da40468d9e8c630afc3cc92c9044e2cd4130823d1b3e18543184a478076364a4a5c5970d164aea3c0cfb300123a9a3b2d13711da44a477180091ec60e0e131847f0706143a149cfa700123a520efc2930eca077c587803b0f01240667c824303ca240a3c0c58f0082085e2e2800d042e33da0efc1df058b00ec162476583be0a4c3b28901058a291c3c0800d16111e063c080a5001a004433a4781806601b46dc84170022346a3b2c03b0525194624d848e85272bec3ab81df052601b43ea42938dc6162c8968011160645020efc29303be19443b28c39046a252a3b2c03b01c619460ef82930f022bec11a8651070e012414e86291a0a276c004847b0eca34623d0c7c30a1d1e0601d81df05261b8c1c38b17007a23b42558ee30012276c58a8f6283bf077c3c087a1148f0d740248a468f432bec3c0c03b03be1d5e2c587568ecb098c2e8448f8c32039422641df85262c640ef8b1b1876312c0208c2f16220cce27e8009014230c420b8c4683bf2c641498b1b12021e8427e858f0b162c7c3c081df091e0f746e68dcb06660afc3b24b1f8b86371c6e08041082e2c7667980091a392c6e01d8b1995f6038c14986e3162f162c1c380370072163c773914d0c32393c7f1800909fa3d9c2268b1584c611ec2e84b0f8b1628a242bc58b10ad1d5e01e913885272c3c14987568c6314b431885970f692c3e5878b0b0ead2c460228c32961f1d5c5878b11162700ec4a54b11870e1a8426a803b0082012467780091a312c3e3ab80a50b1600ec586cd1d00820024679475788de1b8c57d875708ae2c34587803d193d2c3e2bd88ed007a00247b14b0d8b1600dc72780091605)) (q (ReplayFast.packedGroup 6 0xa400c8091895a162423b8fe680c300a402dc01900e900d62ca81c30b7a183c1d140298032189c17487b1005213f417183d707a204ac1248065101e0742014c2e90122000c00087b10032189c036826d03620f1c12481cf01de00a414d84ef067215d41c8803500b601842c38351077101862c084bc805309b4126838106c20f1c0e781b100021ec400c86270b2e081c13d86b10d1e0a5c249820100c202b401484bc81230ba4313809107e61152048c3d7049a0e041b0818505d20c5403680190c4e0c74096826104f20c8c00a829b09de0ce42ba8391071a06643e4805f01220cdc1acc0450b9d0cde0c587790e6e0d642da431d87ae09341c0834106c206141748315003201b418d831d002a1e3424a848b040210a403083b9066e00a443c431d87ae09341c0831d05d208d442a8361030a0c5403680190c4e002414d84ef067215d41c8838d0f92017c0328083076220441dd85b5020a231c415892310c10eee0228210871b13bc11a817f071a05ac2a0815a871b196c21489af10860ee218ac2350c4e01b42cb83d701e2093407483610702005413d823b0aae215434783c5092608042148061076e02ac18a40b584f602d21c0c3d7049223321b0c7bd09b90a6e412829b01b90ba6174801906b7012434a4359957a0084554433980da1c2a054c1d1015200b2199c1f108121c0430042e987ae092412688cd07a6129414e82c5901a0b342798114850f01248f241b58c1e20b20d9c049138902d6166823a809b0074003804c809f06c41e3826d0742260434282fb0c8e15ca026c04f009a02d400e416183620ebc1e340b580021ba2027c01d009e000c05a815d83620f1c13683a1039a260402d891e816b000400e404f809a00740ef800300ea06c41e3826d0b960bec0d982190002076c1028a250b162c048a0404d803a001c00e804d0082011401d800119c101360ef804d02ba00741ad833307ba02d401d81610a1e1f0c1ac830b009e36f20b0c003058902d620f83cd0792010401d8ced1b4a16241438da8809f061c13f404d809a0574020804f008a00ec4cf81b51a6e19bc2c48d391a76170c05a8666809f12ac026c01d0082077c01d83390076057400e804d009e0eec0b08400858b000433a41df86c20072026c04d0039057600e800702ba0b1400e826d047a077c01d8d9b03ca240c6cf85970a562bda0efc01d03be0572162c03b058a057400e82e9070208d41b0438184da08f40d885cb00820e042e287d3000233c456c8cf8870301246d9869b0d4212ac314866f08ae0acc15286d31a310ba600e81df869a013a0aec01d0076077c01d815d05d223021b0c0010c510ba600e82bf158e162c1748339800226b2174c04f114628a20aec01d007605740efcda1057e2b1c0008cea82bb00ec00e815d0082077c0008cfa83bf0074136823d00820afc33782270f26485c2c58db705b2077c0268dc085b30d8416541df800233e20aec01d00820004676404d809a013a08fc01d009f0f1c342826c809b06c41e3868b0b9620640eb401d803a013464c803b1875013600e81df009a013c64d811f0c760ba43448c9e823f30e416c8ca1193a01dc654861d007a286c64f404f809a00740ef811f009e18ec1748b12823f013400e81df009e00ec621815d023e30fa0aec0771892061c62381e5008201240228c2f188230cc004835b100e30c2027c03b1879013600e81df009a013c61c815d0d1200e464f8c7506670584259415d803a013c61c81df009a057416cc037001a314a0aecca118d2327401b8c53026f002404b8c6a809f0074027803b18960afc5638c2f0d12011462083331865013e00e81df009e00ec08fc041001a30ba07ccc5f0b12318a027c04d007630fc6258c43057e01dc3378c49023e311c3b48136809b30f401d8c9a803b013400e92b505b2013602780f9003a05741448011009a19d2144c36f15650576019800d02ba2394020803b19ba33d44808cf682bb00340198041007633ec15f8380809f013c07cc01d01f20a2495a40f9803a03e40ef838d0816057417485c50922287419c80370a010ba631182e90d99124650e8041007610062008cec83430114509415d83be007407c838d081608d42e2815d0fa60ce401c81a11dca3b8403b8eec867335c46ba80771af9068611a8339092214a41ad800907ba068439f88c483433d940d08f6c8a532a5c7f4449184862b2c89582630f050ce6898915500ee45120aec2350b8a00ec3e98491067209940ae84af0b121e646d2808d1b6d12466d48dbb00ee372a205c62903be007407c838d0bf212ac404840b001227bc2948491160d17e635084ab0012012401d811f1b6a34644f784918486098c22785f8871b1244512863522323b7c8918243046a0e3488e82a50cc700247af463592a2171411a835b07ba18d401d8d931b2e06844e3463580763672259c4cd09fa285434288390966044a2a4c5891e1d13560048eb481f3007407c92b501f20b6600e828980764a446c640f9803a03e402682d901822ac401b8aa48183202c6bd404d803a0614060826302c61a140c0884103320abc4ea818b067a0d1c3bc877705121cdc91a804d095e1624773404d9dd635ec0708021009a21da16cc009154107760ee8589144507767298043227503e600e80f900760b641c082bf03b90e0618881e51b92) (q (ReplayFast.packedGroup 6 0x189446682cf0dea1a04180878f0db9036e01e82d5009200a434a80c1a60a09c40608625063a00b40d6817f03a20b4c2cb80db01a2044c0edc4ed010d03fe3fb829c810f021c02b8637073d03be0d6817f043216ea060c2cf04f62d92053c625260a0b4c3d3889081130b3c13c8b64810f15d41ce89e6807b006401e405b88ae162c651822f229d00f602d8075007a02240778029169e0f3c33f836706aa131496f813b107e15bc2f38087014e07ac20840878052016c044803d079e2d3c33f92df0ade131441f8385089e021c101800915660f04550408980b601d4044805b01fe022402d9131001a030207fc5891aee44b40068af8811303fc19b808881ff016c9514089807a016c04380ff047a03bc556803904220dbc01481851fce022406040ff86de06140c082c703061bcc0cc81db0466002413080ff08310846556858919460ce47b3800915f103be02d803d01de082643a807481df016c03a833701dd03fe07f89fd0ebd03fe6be80371ca903be02d807500b64a8c01e805b0462061407f80ef00c103fe01e805b010e165401982e5030a00542e184030e0e066455088e712aa2a62043c38d00b7006401e805b010e00341748ada80b700f404382e904ba00f402d8087042a03fc2f68087007a016c10a80ff05d22aa207fc2e901fe115c2c7858b11a604140208e990af600242da40ff85d22bcc55e8041016a17bc00480eb15ba16d407080b50052082423f80ff236a07940228295115208448dc82610c420c7411d82cd119903fe23f80e108b20ce407f889b047a098442d84a6862b01141084215807a016c04382e904020ba4172821508ae234c430822f0209085617482e5016a00a41048041157a17bc00480a101d6129c2da84cf042a1f7495f8add01c211fc47b889b08b246e2174c029066a05360038352810f00640a6808704bb000456d414d866e021e043800d029908be1c389d08423173c108421588ba0d14570919483b727542b0833d068e2124119419f90562bca043c08703b601040c18181042a1bcc0c281d70ac20cf4119819f001217ba0edc08700b61bcc0208183030208540cc8185058e075c119833d068e0984424818b0012277c3bc8aeb13fa29f2043c08703b508062f68aa883b700ec18b82e90401021e043814d808200ec5554087810e00f40148185035e022612680db049205340448355109e1f2c31b877f0b06203c01681ad0ae605fa044c249049a16042c2813b101e043c0168089035a0edc427863704b906be01d8045062904ee1d892db026304c41b440b3808200ec66e4087810e06bc1178583007a09241268029030a02cc016813b02960d64512414b8b86028432d840303e2146c30287010a0d04ee35c814f02960052059c611035a076a043c1af045e160c01e82e504920934014818501b60104022803b010e02cc67040878b861ae408980ef02760ecc00a80870c0902ce2e180a10cb6100c40983c90e0e15140d680b2835f225c01e405b803206bc01e805b06a2001c0148353005200340d94353969e07641e7867f25be003429e435180b600f401489a1066b00a45a788750cfe0d9c96f856f25b60b8e29285e705d6020e041841083670104735414d84620db419a81c709ee043c0a8814d002903be00488970b860b942ca80ef06aa044c08683ad09ee052c38381ad06a5016e014805b007636ea02dc03b00520b8a01ec1b3007a016a0d9c019009219ec01e80490c6506be2c7802915ad02d612481af030100f600c80b514ba00f40d98029016a16641c9802f12c2279c22783bf13ea0f7456184db25ee4a4c1d5403d816a00f40218ab31c9106ce1c680b5803202d4024800d077102d60d9803d80320d4452e8351007a4a8c05a83958006248205ac351016a002402189cc816b0eec1a8803d11ce2a8404880b5072a2a621ddc01906a20e3601488c486a300641a8803d00920bf41c680090773010452b438d853a24841b08381071a02d48f4839580f21d4447b40b58c421bcc18e8249016a23321c6c47f067203fc11e82690de612fa1c0c89d1f310d866648589198d0d4600c802900922a7a10bcc5d001231ba01ec019042e00f219cc45907f60e5219bc0030002057218ac3151a750bf62a48f1085c716246db42c7830615840c0423190820bf406d40ef845e0b1c0c189d5030103461b380d106d9036e2ea85d706d900a601480ef01b60b4c27f89e082e301043ac410b8b123e3a06dc0ef0c4e036c22a8465021613f445b816906d201f41db410b821600a400c803d955a00f452e410b803200a4546802902e1036e31380ef063a00a4036833709fa209447785d5021e036c085820481b713f44128169114e170c313806d0012036c42982e3053208c420883b68217189c077831d099213f40b4810b10a6093c336864c821703bc27e810b0c4e0c7401488250baa26e408782e3046202241db4337866e0ce400c8ad2867300640148a8d066f18ac03a803b00520ba218ec24d0f450ba6315858f062d02ce01680b303e2023a077c2e9003200a418e80ef1fcd0c761748029062a00ec55f43158b1234da174c2e9003200a401c80451af50ba62c4802900721f9a14dc00302b908062c58dc2838700e46bd40ef807634ea030c0090dd100a6014806107ae092412688cd07a60b1425240ad870e243a014c0610f62) (ReplayFast.packedGroup 6 0x3d8421f8c9c826f1bd42864135931607445718183035a27b2095c06b069a020a090c045202103b6090810500d603b401482f881db020c30b89e307a60244014898b0092326488883e308f2010c7ec8e4500123d74535910d08fe0c2c3dd87c10e661d143a688bb11ee18e40e8911504c2252a048c3c7036209b44c083a1135e0242035c06b01da01240218e488227098410d40ed81da01ac024877c81db01ac0898105010603b42e3820b026a00040958049225632748979133083a2b2a09ac61912be11a43cf8135038a0daa076c0ed0257012489a40ed810606144c5800101da00a4024912b193a2b2c0cf800904c6038414784a7226603ac96b40ed87a6262c30c895f08d2129409a836b0c9603b42d783331199038e74d858b1ce501ae0718a6301c60a6c03540e3800201ae089810501c604dc0958049034206bc26980431c8e115c03541a1809206840d7c0431cad068604184d30086067c539412b8226038c09b804902560d742c58a0508ae4544035c38709b64bdc03587dd074e1a0a095c0e3022601240959149224e025c0048f6e8257038c0898137009204ac88e84db1422198a095c1050226038c09b8049010604ac03b8097033e00247b6419f87a618542cb868b023a147c11e844f080e4bdc270821a8257020c4c580091eca098c28781630e9e074447b8639130a451c23d812b0b8d035e30a868b01ae147a09bc1370092010c62941378092328409b88fe81c7044c0828111033e038c021814d80922592071c111033e002407180490b163d9c1c380831316098c0b1890f0ba222040a681d081c70124071419f833e002446c419f8106262c54380491ebe098c0b1850f03a21d3c47b8639224a053623d848f02571bf42864113822604860148a42823f00a442b41138226012401486e2822700a45428105072a00a45338111010600a40249117193244340048a2d09b63d7490e843b070a098413491150c2a081c34585aa822318ec04141058052077a081d1db01ff115c165404d8052013206bc21b080d024632385be8113162c77c408589fa22dc2234083810a02440418029009a022403a806d02990226042807501ae02440148083009a022408140d7810a01d401480910106035c0264089810a00a4048808304120132043c4df0726279a042c085010e01041ae8105001a17ba043c09101121714042835d010601042f787d3000221841508235010d0226042808301220d740148041011217cc57885ee811301041ae882b0bde0afc3378045118e17fc2e74085810600a4026809101fe02144378adb001a2b72042c08901fe00a4041804d0122021408f803315b902161e78b4f10ea0d540988367027615bc29285e705d6044c1fe8085008a295408882b30622079452041138822001c10140ff812200a4041804d011203fc2e2886f010e2b643e98aa681ff02240148083009a024407f8113023f067c15f866f1545044e1b78103879e2d3c1aa813106ce04ec2b782e281ff02240148083009a024443a8087033e0afc56385ef01420024267873b0b69022604882350052020c02680910112010408185ef008a03fa081c0a701b6067c20b8aa281ff14dc51f40db8012029c060cf8513f63e2a053c0a7169d02260148083009a024443a8adb014213f418a4083805203dc048808901b600a41e78b4f10ea0d540988367027615bc2f38083029a03042084083811202441e78b4f01b604c429283550276179c175856f06ce21d41b7808281b700a404480f70122035e1e78b4f099a14dc05380c587a6073414f40a788c214dc26683cf045a179c17f80ab0f550226014808901ed024606b807501ae297406b92a301ae024400380a701b601b44738011118a2a8413180e100860e6c72940a78122035c14440918122035c0ee409181ae4a8c05380010121029e06b85648123036c048800901ae231447383831541024606d80a70012000407f80d71542035c28782630e9e031404840ff81ae239a053c0d701b6029c2b2800111ce03fc8ab914509b600245088f6a81ff16243c2873f2281029e05380d70012159455083950a1e1d3c47388f701220fb454c40db81ae00a495a40d786b6029c1ca80490772036c06b804905fa2a7c00689c500120e041c1836081b701241dc806d01ae01240538009070227141e9848d028e015c131850f02c601143e1801f07da13cc0a884bf021e040c09e895c81af01240148a3881a31abc7fe40c1801a2342053c029023d02260448029009d0226014801c80df187c10385ab0cfa086c03740619ae200e47ee403d80820682014c01900c201d4014803d10de035c0308ac10bf616240e140878be62682030c02900c200f406b831480c300a401e886f01ae06ba014c01901a201d40c2803d01a201840148091016a0b54312831d010e029c044858101de00b2030c06101a201d2030c03d05aa034401484df0182279c1c98a5d016a036c04486f7119a018206dc0b505aa137c089855881a3034407f803c81a3036c01e82d5016a034404486f7005a03bc2c080a7053903460248695030a00f406d8029053a021e05a82d50c4a0c7498282d3014e0a441928581010e08c406881db0221021e1a09305064a02d4312880f00e204ac27c80868227044c13d88cd03a209340c140db81b60a72089c62502260b2409041138b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x4d41a0816d0d1618542cb818b02c20cf44c5802900ca3bc48b18cab03ca00247b880eb01c222140dc888680cb0f3c5a784eb07a611b4032822d080e24442f8407f805e007404180291252228c8ad916303ca01fc8b38a21005200bc00e808312523bc400480011ee2237c655407f810600bc451801d125204d41a08029030a05840488235023a194404b817b02da13f40268063022a01fc00a40ed9d3a233c4b54077800e01da04bc0451fd9022623384fd009a11143734077879e2d3c33f81d908da0de42038911053d01ae65f8c6d1972105c64d404d89fa11141bb401d809a007202dc3c902bd013e30a868d08c6192a00ec029003a013c02d86e3005200740278b0b00b700a4318402f805e016c771802f00b601ac00680411bb101ae017805b1e1e02240418105026a00bc02d8f0700523bcc0888f0d00ee3c4c105806701b2171a033c5970d16185409a834d0dfa047428f850d0cf208f422785e880b700bc2ee805b005e01242c58ede80b700bc02d800d0092010c6e9405b80ce016c01781110ff2020c09a806b00ee025c1a680d900923bb206cc08301da0664048409780ee020c0248eed033e3bba035c0491dc9019e026805b805200bc0248edc80a7162c734402f80a601b402d80070106019c017806b134e03640088cb3233609947bf809701c2120431f8afa81b300342c585de812f466c65991a51efe4b24240821e805f014c0338655005201b402d802f00220034227816f012e010489b86431ec5025e02d805300da3a143218df280cf019c02d89a700a6016c020800d159901ae014805b12e5019e041806700a6016c3fe8393001a127c89e80411d15019e0358053012e0e3c02d8083005e003409a846d00ce44f48f68ac51d15019e30a81c90d161bf41b1806680d7014c02d8029221601040068e5c80b7025c02d8053000e020c024804301b21ff4035812b020501ae021804900da020c008800d00d607246f584d318a606044b88e5481b3010c02480d9025700344b240d981b2040e00688d881b3010c024806d010600bc006844f09a6395c97b819f0fca197472a409780a600a4003801c80d70e3c017864705d9016e0148053001a299a02acd1d12aa3712029c05300b6470404b80d900a6016c894802922d601548e38265020a020c4c58185020601040354103a37e471c7c684a7051e248407584810cd2330206cc05b00a6470408880978b16463202dc0831316014c02a8029030a04ac02d80d9012e099402081a1020639a400484a7051e000407581ae8207025c095805b00a6162c08141afa33624547bf86691965068602980550256016c06c8097020a010403b8a7b001224847cb8cc5026f23dc3a7850e812f0154095805b01b2014c8ef8551012e3e74004804114f503660299137227a29d416584572235016e029808300b644e42c5863b2235016e041812b020a04d402980550222011400f8041026e0b444f784ff13b6118c08a80d900b504de02980550aa204dc2c585df23ce002400082bf1f32331c1c387f2826f099402991a51cd24b2400480010f263dfc65992bf11ed04ae0298055020a00a48bd910b22fe04ac8bc858b22ba01e409b8395195904de3a88053005223dc0208f7500123972095c02900a645ec08888f480b7054c254405580a60154894805300aa020c02d81611982470c8e08091033201044178e770ef2162c39b918d093e00241c280251f1901560418105026a016c048819900aa04ac076c0830d16165c30a86f5026e03b433c838509421142095c02900a6016c0418161020a0244095805512e6185409a85970d16062c1a0811d02f605b40b182610cfa19e423d832d0a06007c022911b193e0b7c89b405580b6041457a80550b8d062e19182b880ab020c0488199026a058434585970c2a061437a813701da19e424d8385064a0c8c02a84510ab610d4047801482db165c30a82b502d904ae041810500b602440cc81350c2a081c24f83850b8e03b634585970c2a1bd409b878b0cf101ae0048e7680b7020c30a8053020a167402d81350d161bf433c867704c20a1423d8f8d00d6061c8e4406b8052014c8b59129259202f43c98e77257e000431c8cc080b7167404181050c2a262c09a868b06821bf433c867704c20c6c142832308f61ca402d85c1048a072c2fe8605060221ec1ee86e503321b5a02dc7dd0f2611ec041810504c2014c014811d047a016c112897280b7270428f844f044a10f48bc40538092014c3be810500d6020c09581350092014c0c5898b01da016c136823d0086011c0d08a0704ca08943c99217035e0b6423741af800223620d0c1a10002266202dc10500d6020c09581350092014c0c5898b01da010c02381af140a016c892847d0cba1f1446d41af940e09940d0858b1946393c1c38009121e3d9a0d0c3411c8e3f6c27f8143828629120c5c0830c2e165c34581610dea04dc33c847b04c202440cc818b0ef21f0c46d877c81230ebc0bf405381060414035812b009204d44c580ed005206141e9809100a6068464e913304ca010c0238e491fba2c24535800901c244ac07584a7051e4b5a0d0c1a1008629cc00481af00ee450c7b287a1130506be8a380971ed90686041861708d2051c0e0844a80a70d0430986170b2e1a2c24f86610dea014c1c2847b0cf206641308285048e) (ReplayFast.packedGroup 6 0x3b428e40b180be025c060801b00d6036c014802f008203b42e180b081db00bc2c58e8d15b23a6a060c01b00d6020c00e8135005e186445180c10b8a4b9427d876b0a720424208809b0df21b0435b82b30c9201043e381e50201030604b801b018201aa06dc58b108d0306020802f0106228c01480b18b1603b2056c0ad13f637f2056c4170fe902ae0208100812f006c08f806a803701ac00d80ab012e02b4004870c815b00bc0528ad4812f0024035805f003600bc0418097069a171405580b103ca00a400e813506820f2c3098185051e129c022866f056602b40608ad909d10306796814f13b102b6041801d026a00bc05280ad047d02c600480b0815701ac01487130052006c04b8083069a017c03586f100120794014801d005e020c09a8341069a17141e5861300d6061414784a7000202ac49780ad84d2120c4c4873913e60cac2ed89f6812f0024035802f003a020c09a801b06ba036c056805f021a025c0f28311057e03047ca410d801200740178069010604d41ae80db016219bc15f80c11f663adc07f8292818300bc05287b6816302c47d88eb301fe3e82058c02f014a28f2056c05f005e00740418135003601ac1ae80db005202b48ba916d22e245dc14a80091ee502b60008029003a00bc041813506ba036c3788009005202ac497802912461f32055d1831dee32c44a78f7a8037017c035835d0106007409a8341005e186445180090156006c1de84fb027e15b434984630a7224dc04d864f07ba01f423d85bf033205ec0568ab90242084c3a9893a815b00a408886ef0dae011421c401b803a020c017806b06ba017c05580b100360114357401b815a006a055c0090002228c30c813501ce13f40558195089a060c23186470952159c08c40ad80520af4337401b810600bc00e80090002228c09a8185015a006c2c58fa8815b02ac02284bb20523ca476180ad18f902c602f806b00521c4c0048001005202c40bf81990b1632bc8c486d51ef102c6041802f003a00244518135005202ac08880451fee3c844918ffa8157119c27e814f021e065409e84630dcd017e035835d0106007409a8341005e06143b4820b02c2165c04885c5023a05ec02f82e702461cf4292807f08e21314206407f84161714328801480bf01fc02f4097805e473405280091f2101fe00e8083005e04d4035835d0ed2058410585c5068204740b6809102f6013c34585970c2a01ce0b18261043619f400485790946114202fc06b00521c4c014802f01061da4048819902c21bc441787790b161cdc6578ef5070e00940048f78809f082c2e2868b0b2e1da419e807300be02ac22883a30ada1b6c027407389fa2912035c07f005e025c060806b00e602c42e28a27005e043456c81b2821b010473940b1818201fc04b806b00e6289c017818502be079c0f1895b0b862bb2039c083003a04d41a0802f117a0f3c43a83d30e6202c403181bf021a04ac0208e7d00e63a0a095d1d9158a3a02086c01d010600bc1e78b4f08da031409a83d3080e24442a684f702a619fc1c288bd10ea154c3e087c50f8648d493a850f00822a043378223057e1e02035c0c1012e020c00e8135005e00a40c2808100d61714972834d021a465c8c7919303ca01147fe800905a21c247be410d805e01ac2e28097018201fc0048029030a020c017801d0102262c14784a7000203ac0868ad91df632d409b8f80821b46ac65e8f031f122454131866880d7025c0608029030a020c017801d010201fc09a80db00d6465c8c98331076901ae004800100d6043409581bf157104ae0958f8b00e63e12095c2650a1e120c3a789770c721e4c9648f04821b04ac7c440db8b861654201865b03e2052c302814f0642023c02c810c810304d445e83cf169e19fc27583d308da101c116854f02aa179c01587ab0ad600241478081065d030604b8083005e1da400e80910416171408e817b0b2e058430a807f026a0d0406d810305ce048c060873d050a04163da85b281b7020c0178769003a024410585c5023a05ec09a807f067a019400480c1810600bc3b480910416171408e817b02c6098c060409780fe007401780831252228c04b8041046a399c0048104812f025c041802f11460074494861900fe04d40c280db03ce057c2e292e509f61dac29c81090822026c37c86c10d6e0acc32487c682bf0c4415f80411ce9036e0178235010600bc00e80090002228c494806b01b6143c3a7812b11ee3bfc4918f04825746f420b91b6812f020c01788a3003a24a403f8091046a0474328817b012e058c1318a4a820b464c8cc84171ef9025e041802f114600740b1826301b501fe014807f012e04144318029144200740178029169e19fc2278385008239944e88e5e820b025c041801d005e00a4082915b169e13ac1e9846d00ae01142a78fee820b00a400e802f0106041434c85c510de0d248af916703ca277493a88e902bd041601481050256457c8b1916922ce0a540afc0091ee104ae014801d005e020c5a7867f09d60f4c236844f070a015c2a7811113a201147f94111805201147fc41058052007401785c310ea0004778915f1956459c00489dd08fa3dc43a889d2812f020c0178769041602442e2811d02f6025c00e802f00522884081c3cf0cfe00c40314097810600bc3b4801d0122082c2e2811d02f6)) (q (ReplayFast.packedGroup 6 0xa400d806b00ca170c36889b6805300740398029075200bc004805500b2267403b858d23a6473c8ea82951f1d01de4ce800900ee06742c6808301023ea403e882e810726748fc8fad03ca011423f8213204a20741ee854f09d60f4c2784077933a0004004876700f249d434882692406163466a4059800200241d4805900ee067449e80831e0e3c2c3598eac8107255442540778092330202cca8b033a163402c80771d62020626b807da4ea01e203bc0491e2501660ce858d050e255444c4055800200240348059133a1e5c1d480770b1a015478a407799a2085c6698923199d016649f89a51492163402ac19d23e6020c7cf402f8e5e00ec4c7800111d606742c6800900a900a6039801d00361efc017800900022674014801b00b220842e480590036253403c82690ea201240668255190d00be03b861b010200ba03bc01b0076241a039c01d0036188403980c3010201dc004899d00fa13ac5a7846d045a179c22180e480fb00041e7897b169e4a04098813b0a4a10a42f34077807620f400088030ed2002403b803b0d8a00ec00d818500fa0674355882f0ef21f0c52c8304804303844548261046e0084065823d017e02ec229812680fb00ec47540778036061401d8d071886346c6dc819d105e1de439b8a59004901ce00e807d00ee1a1c00480010ec6012453f80490ce60ea400d818500e501de00d802f001200042e4801b0f7e061c0c2802900b201ce05c83970a3d016600d83f88053006c097401d8052007431d8072803b00a400e863b00ee024c3328001030a229c07384fd0012170c0b488250a460edc06e84630f961dc4162812500b2023c32b894703e9024e03b87db000201dc0048a0b009232cc77c8f7f033a020e4a988f680ef006c035872300c9017e29f84b68053017c014807d0c4e01dc040407d900a006c1f8402f803606aa00ec01d00fa00bc039c01b132d00be041801d00fa0004125801b030a00bc07880e901260224022830f200a3af4791882f0ef21cdc039409391de2544125801b030a229c23384fd088a08b402b83b7085623ca040c01b0101020e00e807d0051020644b87be80fb01f4234801b018613d203ec61f00fe029c03e83d880ff133427e844b08c21f6203ec01b01e21efc03bc8590f6200ec0228a2a803b00741d4801b030e1efa039c025070a23cc105406f803607b2035c02720cd007600e861f1569019600d8342803b007400d8049090d007600e83ed0539007600d801d00be18ec4cb405f94be006c26c401d803a2bda017c1990dca0e4443e402980360bda00ec61f003618ec0a3845508ca0074000802900ae124c39a84aa80531674307839d07ee06d42db818f0cd6180200ec59d0c3e1ea417982ad00dd006e00d806d005e00a4035801d00222c1200ec083005e007400d806b00ca01dc036805f0b9a00cc0c2911d03ce0044375406b8052006c041802f0b9a00cc032806b0022010405680aa80d7020c017801d0036019403b80290b9a00cc0c281e702bd00a60148083005e007400d806b221e003403b8a6480d700a4017801b0106007403280770082296a032c00d0035017e0038599006601b409a8341012223940e488bf023a05ec00682e702461cf429289f508e1006e00d80730faa019400d806b00e6024c02f809700e5017e039835d00d6020c017801d00ca017c09a83410c2a1da410581610b2e02442e2811d02f60b9c0b1812304c2041439e407380d6006c041802f003a019402f8135067a262c03e8073117a0f3c5a7867f10ea0f4c236873113ae080c07985f1070a101c488854d07ba0d5c03f9133225e0f7c724407f805e13dc041801d026a054c1a0898b0aa61f043e287c3246a49d428782231eda01c406f407d80d6006c041802f003a017c30a87690416165c34580910b8a066408e817b0206058c88c8e472242098416e893480d7006c014806500be443c884910d14ca00a4041802f003a39141e78b4f0cfe21d41e9846d089e0e1488882e1080e03144e883eb122215341f2911480cb00bc11a805f00fa006c3ea8083005e006c02f807d00ca228c035858b1c9e4544064914a80d7017c03e8185010600bc035809680fb0614041802f003a01ac03288a31252006c0149119224a232c7239121019211ec2bf912680d7228c0b0807e80cb020c017801d1252006c0148a4c80bf006c041802f003a00a40c2805f00ca01ac040807d00122b7a03ec06500fa017c03581850052020c017801d010201cc00d80938b16450407f8ee680fb017c032806b030a00a4041802f003a020404b8073805e006c88e9119224a099456c847d0cba17142e1881f224e024c890406b810600bc30a87690416165c34580910b8a04740bd807280cb006c0148083005e00740c2910f00ca020453240658036017c041802f003a00a4884910f026a0cf43b4809101b204740bd806514c9017e00d8083003a04d41a0802f1252186445180090002013c02f806b01620ef427d813f0ada1a4c2318539013624dc327807d0b7e05ec55c88808163006c04b858b19463d9c8a8914b1dce106c896409780362202035c05f00363b7c88c8f5f193604dc892405f803600a476e910722123d7464c8387222a09a4487404f8002228c49481350682024411a811d02da05ec027401b812e030400d805f00d600bc05885c50082) (q (ReplayFast.packedGroup 6 0x185434587690122127c08e8031161e1f24717806301f1050609d8a911c6638d405f8e3901a60f3c0a0413b827638c408c8127152238cc0798e43017e38e40198e3d1ba2001c62881c90022390420e8de882770464093814b1c7503ce09d8ce510de03ca088c00302ba04420a5c58d00320c320a0cce5027700ec71741378416049a029c63b00a60124530407381ea01542c48127013e01ca02ac13b026e0154091c12300a1015602a80be826f050409b413b8276049a0a0c62700a2213409d859b034e4aa42dd814b0abe10c4387814102fe09344cd89ae829721cc2638696827704c409bc0bf0442008400d896f061904c600c8050813f04c431d809f003602fc0368005026e052c09d8e751d06378c7538c671bfa0e1c09fc48304ce174209dc09f003602fc0a5806d000a18ec30c813f058204ec62c8c6518ae313403d8c610b16225c23a414b800a069c31d861900da20a401788970a1104fe31d81f682770b04036801b017e069c30c85ad008a1c5c4c38e491c8e02741c383af0fe6395209bc63b14b504c600d800f017d049e04680491ca50236744891d003638fc0078df9003638fc0468e910bde05746318de101c204ac0938ea28257048c49341278bde006c71f81a7030208f42d6859b011a3a440368e7f0caa120c0928e63109a03bc3d882fa824b099c3f7408d824a3a9408485c51c7e01443388ea3024e37e42cd81a700262f8c0c08e7f1cc608f404682671045049e0848126824b04946fc891d0036049e0078e3e824b394c092830d15d2006c71f85ef086e0f3c00280451c26145c09841258bde243471f8021082e00ec74f887519ed048631d85370965047e548863b1c6504464b6830c81f300ec67240bf81e618ec05f8e3a813f027c0938110813f0444028812b013e047c44681810b9609641fa833f054607e4288409f81f201b408880512572213437b809f13e23824571803919d9047e07c806d023e39dc53582f081f3048409280f90092394207cc11100a20484092812b07c604dc2c4813b070a0dc43dd8745027e257c1b68ab7089e00140d3800f01f206042898df8827f0d944f782f0827701441b485ad13621d0209bc98d024904ae092814d11b20492093c1a700a1049608f8e87024a014e31d8052824b047c52b4123909a09f438a88fb025904864468110823f096c08841198b1238ea088c109046a043629a8e368213006c1d4830c80c3267c030403d807a1ba2083c03b1f91041640d851515c5040e27e8a19027a22ba061c01b01850406067903c81ff09443c940f3911238ea076c535215e010471b408f8e3a40ba02fc01b01b2017c82a80ed011e4132076c01b00be415406c9057061a061407980ed070a03fc00080b881ff006c0a440f388fe3cc4004830c81db1f5c2d4405f8036028c00d830d00be120c189405f803603b482680270b2a006c76282650caa0c341b782510f260894257823d20a618643cf846911ba112422584c100bd03b613280d90036415c01384db08fa165422082510fb9036600d83a901b2009c076904d0b2a061c82a826508fa246c762880120a503b61d4801b136a036600d83a90d32036482780ed20a217042cf92e5016d03b600d80ce81d3088401040df8106001c184808301d2037c44980210d91037e041801b01be0dec2c691fe81d31a7c04140e585620bb4309834f0c8a1a5a06fc01b112903761ff84f70379036e133863881b3006c82483a9226903268ea83a920f503167a68f47001a01046f440c18082010c85740bf8b1238fa05dc0391ac902c62c8858d21f5026e2c690de812f026c04b802105ca28d2055c01b0145026e00d80210146025c010809b015600042c68a1e81572a241e983a900360614272858d0172147c203912d070a113c37d849d104d026e0108097075213942c685312281025e31080210036026c04b80210156006c056c001061902ae00d90490c42278c00d905709b6006c18681850012413c2c48f3120a6296490e40978042025a04dc8972095025e00d904d00362324047c0a3209e14c405b40218042164c00e8021011e025c006858d072619fc489408f803a023c0104097801a2722047c58d001a00ec3fd4083803601f6006830c8043006c186800d003b00742c98021003a01de00d87ec804300742c98021003a006c3ad4021803a164c010402f9272123a010c01b0042007401385c30da21ad2010c01d0b26006c34e801d8082006c00e830d139e007403e8021003a0104017807700360c342c6808300360c341d481851d1a00ec0478cf3002e19fc5a78015070a113c07d809393a23a6a047ccf30e62317a041c01b061a225c30d89aa80ef01dc3d8810680fb010400d897e80ef006c039c58d06190196020894080b30104017405580361644186402f80361f8c1864021803a006c186858d1225007600e802113961c6c2c6803b008a362433f8b4f14be3fd41ce80298a9e101a010c01d0036416482d8027004226745074021803a006c235401d803a00a401787db10ba008442f805500120ea453b8a0d14120a543d9405580361c8c17b402190ba0ea400d82e510be03ec310806900360df400086bd03ca242c0ce882f008a1de43ba87c30e6e1d1c3a792190c160bbc504819d0b1a164402583a908fe084c1f483e1060a008432c84410f662f141c48704805f) (ReplayFast.packedGroup 6 0x6c35240c5821603140368f610082002c6f8410b80da042c7c9863b1efa10dc0f1410b80da042a139c27d04e60a24149801f07010a4e14980010536228c2da42938526228c29042938c7600042aa830c85130a2479f85930b223e1431d8fae8513006c0028f5484e701b42ec82731ec20a2401382858b260a12144c01b000a3d1a139c28904e6006c00280c484e70a2421b8272851718ec7bf428980020a24020801b000a00c2144c5d9004e164c0fd80410c7609f42c8808c850f2824013427d84fa0124021800b1bd509f613e801b0b4e01247af863b154109f61d282210e3a0124143827d050b3d7c31d87f084fb09f41d2858f0b26009c00f8f4084e72524036827284fb01b40248f6084d7164c31d9118848b164c0e490aa823f007c007811e842f002c314411f803618ec11b89790036085c08f858b0036010485942178012007a0e5c01904f906560e590aa803f014c024801e82b3008485e4133804240c200fc01f006b18ec051401f803e04cc0ac888d0069056600d834d018d04ce00d801f0c761a6454e80358c3218ec036809f006a065422484f302ce1a4c2544035834e001431d806d08c600d4323870e813f069c04f40538c76014c4d3409f905209ac26286e480a718ec029809e826341a41d491a4813f1dec5684053813e244c0208052813f002c11b401f850a007c00d863b013e002c54e409f850a007c00d80450016085a015c63b0489007e142801b0c760a7400f8a9d0262010c04f401f8c320564142801b00ae392c00f8f63111a04cc0028131005644fc64f84c322163b8c16080e110fd0a1638e827d08420a142c98045050f01b481781f720910a1631d871e84fb18ec38e827d050a028c110802115050a1681980e9208d09f638e863b0442028c2c9858b004240ea139c5910b263e4c31d8f7c80ab015472c427180da41dc2c88593238a18ec8c6426d80da211431d87da84d3157c18c85b884bb37c46fa89931bf5096e13982810059095644184930a850946218861282b3103c0ac844c81f3091c0d3859b0b760c6407c89ae849715d434b4247834218f418c855e842b08546ae424580da043608690ca8487057c2c8831e842f18ec10b422d899e11320d2c22d151d06860d2859b034102ee05d8fd2845b16442c6815f0c7643c2063c0c7045a43da063c773018e4362116c77321b242ec11681f8821304246f141238016048a088c615022108fe31d828a817b02f4010423b882e008211bc01b00ad08ce034830c831b18540c6422d801a00248738f5b045a35ac23f90bb106e01241e78056818f18ec063422f8e3a40d2116c03b2175088e2c68d64843f0c3405087be843b18ec77541ed83da42aa10cd0ab0c764ab408c42178b623f2a10ac58b1ac9084e0cc82a6842306bc86542098076358a103c0dd00b507e6020803083ef006c825805f2089075e1a7834703ae174a0facf4900423d720f6c63b02bd07ae687803b1e8d078e00d85931291077e0458aba83bb01147e541db8b0e186c27241cd8442008405541cb80763572089c0410225072631d80b0838b07140af418b831640d486f804500823f3471a816909fa028487080091e9a08d487380190c32022485f844d21ca11ec1f7418b831614dc3ed41c58b12437a083c1071a51070e0af858f217906fe2e581b4803b006c00e90448347068c1cc41bd800a166c0d38741099616e20dac00b030207e419f8258836701243d741b18036097a0d7c63b02d1053631d814d0b123b620d0c63d0b71067e0058994833318ec957814c817f030405f418f80ae0084894418ba15a01147e64185804242fa0b7c15f02db163c56441698b12057a0b1d2ad02bd052e006814a810b021423941618b1e057e3a5814d81da440485b814d02ab21d40a9414d9ace00ec85b40ed81da1d2c0a690b702be015c437815482bf012485b414da16e0534879874b0232054a0a6d0b7029a054e0248056829b054c0a68031086e176485b815f1eae1d2c00690e309be279c01d83851ace08741e0415f829a0576004803082a70534018800922064414370814d0062176485b8f57058612047ea83ef02a643220aac03b1acd054e8818f5709023b6c21b90b7001a000487184a7192e03840a9803b1ace02d45a7854f13661c0c4504153886e435422d857a829b010485b40ed81da43ea08cd0b70076359c29b80451fa903b62c6903e80af125c08c90eb00ae00643294057a1d6194c076800d00ae436a0a5c03700610506020813b801a00c208cd0ed0b1243aa043c1c9010d044e000803080af0dbc76a90c1026a015c87480090002186431d8f4f192243341c3813f21de044423d848906e621f42a587ba82231a2c2cb867d064e143202bc4e7086e262c1b78ed507a600247a7800101d611fc648883701c20f5408c859702221854345849f09be0e1402b81130ba104667a790c121de0a3c25392d48223430424c811121d6019c20241119daa430400090ed1922090c19c80091e9d04362c590de81e7088401080a2812f088404b405181e60144426824f049a043413b827d005a03be2cd80ee821b0144127824d109a018c028859b034e16b407785110b7600b40f789f9063203e62ba86970abd03ce387805080c7213413e862110b623ec11d4031821a04ec5488e330232049c0798e3b0b1a0c3408881411c82)))) (q (q (ReplayFast.packedGroup 6 0xac085802b00da1c740078061005e293a0aec5ad041e06fa01fc02b00da00fc091800f005e05748ad806d0e250576095871c807f00ac0ae80f90c7601b4015803f001605c20b1c1a70b362bbc2af41318e1e1c7205fc61900da094c323825b017e112207cc71d034e166c07c81a302fa0a8c2dd81310496184a0aec02b027f048438e41318b7609442de4121834e006407c817e821704b43d4805f91fa1c7201fc06d0056017c01f910880bf01b4896805f0032270a015c06d0056438400d826d12ad00ae036810b0056006c090410b8216006c036812184da1efa085c06d21be03b62c480ec820f0084863410383ee015a071c045020d037619f834705b61d72068c63b0361017e036805e818b186444b811e817f159c15d407f84be08e2039c0210ffd014e039810b00e600fc029860880f718ec2724073805e00240398027007e00bc03d83a900fe031405f81e71cea0afc93788b90ca239ca062ce47017f18ec48e407f80e6009c03f807b008202fc31d8924817f0ea40178c9b1dbe164444991230ca2449203dc073004e00fc03d803081330024017407f800600ba039c01b007e01cc06290aa80e7006c029c03f005e013e020815c807f003c017c221009e1c74017803f034e16b457a81d30b96073c4598ae30a2206440f781b48097095c00f403f809e012c04c803d009e1c742d6800b00a6161430c80f9007e3a6c039896300fe385201fc041007e1b1c7f4807f81ba040a029c04f0e3a16b4005805301f202744ba4053809e002c31d80e30c7621ac0208880807b099c38e859b034e060411e82250f26485c40b803c809b075c0bf81810b960bec9718341126100f613385e0805f00bc027806d007601341ae805300fe00f4102861906ba00ec03a403d807a013a03fc23506ba1c7404f807480a70134017803b0ead0136027803d009a085a01ec00b00790136110804f0e3a04840058a24805f014c027804b0e3a02640368005034e30e403f863b111e35bc0268d01070e04fc6be887d0bd600ba03fc221009e1c746bd858f1ade01840d3812b0b5a06040d482fa80a70884027871d0082002c314803d02422aba026c00b0b8618a2025c04f001601b4025804d19da01b4025804d008235c2026c22100fe02fc02780050016039c03680d109fa013450c8473076e16142e185470896104414c8463105212a2026c0bf009e01fc0058221000a039c036877d00820344110807f017e013c002800b01ce08d404c806d1d0617bc30c804d013a3a040298e7c81a3088405f806d009e001403f800b01ce04c402280d0826301b43be40e782420f3c2668369053e10cc21287ab0bcd02fe05f804e80c318ec0958060817f01b405f80658016019205fc06d010b44a40058043128501fe38e804e80c303e42d6404b809601b401d8061036644a2030c03b00da1df4036803b04da4124025822102420182029c2bf07de1b8423d822d0d9d013e04c8053009e01fc13680c3003601b4824830d210208ec4ab80a109fa179203fc04f00a60264131801b074a02fc31d80e709fa021406c847b0b221c9c046800100fe187c40e81df11261682073c63b0036039c08cc4e50291039e31d8041008a247424280a7116902fe027805301860264131801b044202fc07381e1248a028c17b81e511461af2073c01b01ce13f406c811901460bdc11d879f0b8629da08cc0c30f65036618680a1004d02fe02780530036164c01385c30971013e02780bf018b18ec0b140bf953a013e02780bf0076085205fc04f00a618ec08c8589017b00ec6b2407b80820912027c04f000200c403d80410c1101ee029807b0431022631d8589023101ee089804f80a602f404c806d017e031400a80a702de01ec3048235018e01ec1c382bf0fe6227c036804e80f708d445180a7018e42ac86982bf008a01ec7e5808921ad0316036801500a602f4062802711461b62062ca8f014e014a05fc05300da005464a80a70b16323a05ec06d215a014c0c5806d1abe01b401d90ac80a702f4029806d21be162c10840bd817a014c00d804904e102f6029806d215a01b400d805fa0921644135913080a7017c05e8053191a000405f40bd8132014c02f80bd003e18ec06c822103ee098c2c9912115ce449c64d81f3224a063400081e6817b088427281f680bf014c04c815300be006c05e830d0002168205ec591018a02f4024812700023322062c3a9009247aa02fc01b003e009c31d80990b26012406240538132014c09880490c76071c131805f033a219453441c78c762a72098c053013204c400d815f255a01240294157803605ba098c243044204c402481f68263098c0ce859110ca012410e891880a7026411b805704c6014c211819d0b22219478840c5a23604c411d919e813309f404c80c5046e3ce42c8859305163e6a062c27d0132002c5724099818a055c52980410131055e0ab80c504e601b400a4157813203140fd82210e3a03140e34099818a088404c8f5f02ae3d1c38e81c782421c5a0abc01b050a0c32062c00b02ae006c0f18287018a3e1c2c88f34818b031405084ef0cb6051c0e3415783c6055a062c1e3018a0a1e1ae816100361482062c0c51e8e3d2c01d80a71a1d0316062801b004e0a140f1859100763e1c0538d2083c7031431d88a303c63d2c00d828683c7228c06285a70217) (ReplayFast.packedGroup 6 0x1ec2c6914f1c9e010c89c857d169e19fc537805880f7163457e407380e601ec02c81a50b1a02148598a8f169e19fc22783850782013c7a940858b1a35942c6803b216501ee0a5822300e616342c9857d21a101ce2c681532165018600f803303b2021c072405980b228cc030405980920162030c05900c207f202cc05900c208bc38e809a80b301ec030871d00b241dc6609129031e0ea40ce8041239239dc15f86ff00123e32032c00f009901860398061003602140328056810b0124039c06100360214856406180c201cc6b8801b215a002c517407381320184044801b215a0064884807b193a003c8968ee11ec2162c88c887510de44bc89a841d005e44ca030c061011201cc00c800b10c501ce030818500320222030c01b00c20104039803080ef0f4c203406180c20884044800f0b36069c2d6802f009a060443a8b4f0c8e2b3a030c077013a002c030409d8082006c039851c8133007c00d912b00e6010473c40898aca0224005804113bd022600d81c480ff002c028407780360432039c07300ee002c86540778b16002c86f40738016437c2c4815f007601146af8fcd00532d3c1e9802880b301ec00d807f00b201cc03b90670f7e267451d40738042163404482bf00e5022601085f7033a1bfc2c6805900123e3a03fc01b0fd101ee000807b000a07e4856407b8002006c186807b00fe164c513407f8002006c186856900f7000414d830d146228ca012c26106960092039c01b019101be00d802100022384640406d88fa1f0c90c89a306ea1d2422084b1082614bc285835e80c3289c88c405f8e3a083c0d140558e3a069c0ae40539bbe00cc6ec404b87261a2c3bf8368807f26746ad403582fe060443a82fa805f1c740d3800f032209d4141870f04a6245c2d6402d801e37aa015c0190e39007e015858d003e00ac01685910a4e049a016c02b005a00bc31d8a50805f01048a6402d8b2200ae00f830d003600b40188041003600b4859858b0b1207b200fc035003e00ac00d802f0b16411c31d80b6806b1634017401f805e163401d802b006a00bc00d801f0a3100d6015802f003e18ec01d801b120900be015801b003e00bc6a7803b209d00be017807b005e02ac015402f807600bc00f872a805f007c31d8576805700ac016802f20762a3c016802b005e072481d402f805a06bc015802d10e100ae016802b006a03140af8589005a00bc02790b2806b007c01a863b005a02d201ac01f005a0654015802d006a015c32d801f0142138c1ed842f085a13f427782350806170c01f8a9b0056056c4529260807f00ac016803500ae170c2ce811702c100d6016802b074a047c0b7401f807e00b400f809900a9007e00f862b007e01b4004802f0095007e01a803f001200ac017801f0042444a01fc035039600b401f801b046e057c2c4802d0d5900fe0e5802d0486072c0748118806b00ac451899d005a0024017803500de070a01ac009005608d445180a109fa13bc20185c3006a00b431380dd047200fc12680a903e220443068603025900fe31380dd005a046c03f8290806b00ac078802d006a006c004802f007e06640298427005a00d4004802f003600fc0cc86f3049a205430f802b0b3a235c12a827b015100fe0158035023e00b40ab4035806a00b431d8009007e057c2c889be80a712242308414807f00bc31d806d007e012e039801c807f00ac0368096806b00ac004804b05ed00b638e81a70302003c005802d0e3a0014017803507ea16b417d803f01ce03da01fc71d005e00d4016819f256900d60158619013a047a016c71d005a042c13b826f05ea04a2016c10b04ee09bc126802d0246093c077402b807e014c09687a900be00fc02987a9005618ec12780f3011200ae015806102dd00ae01f80530f5200ac01a8249004e03b4015803f00a61ea401a82490162009a01ac053006a00fc31382f30f52034402b815f0b121ab2030c1cd00a500d60298061003603a401a802b00c2006c01380ed00a5018603080410062014c044815f02da162405388590175022601f80530f5200ac31d824f020d018685980891539015610990c480a7027c015805300aa2a6c01580bf00a6002c42b4055805602fc04f805300c218ec85e800b00820152030c02b00a603dc07c80610e3903e604f802b00a64ac205fc09f0056014c88790a90e3a0184532409f8056014c03680211266007201fc02b00a6027c01380bf007e0084499403f817e00ac04f8027007e014c53840bf807e03e404f802b017e041e547802681f3027c07980bf8056027c013863b017e03b607484e480ff0cf419f827904f601fa05fc02b013e009c31d803f0161027e01f809f003602fc31d80b582be162405e90b2813f027c00d803f017e0f5c0a6824d045602d431d815f028e08fc130802b119a0f4c1ca827904f60c9c07680c70b123d4c87e8c9509060aa487c40ed83821aea05fc09f003200fc0ab409f803600fc0158053218a0a9c0158053003642a408390c50c7603b201fc06d007e1c7404f80f90c3e04ac09c855f02ce02fc26284488273187c09c868f052d02fe002855f02c60e8a04fc71d111e02fc41485eb013d02fe38e80bf0b5a00fc38e81a7048e003c146818106820bea05fc63b0e3a069c2cd806d020a0d042d6818104d202fc30981bc807f048c09f402b807e)) (q (ReplayFast.packedGroup 6 0x206c02c81d1000a166c0cb892d12560ca4005847f106e004402e83cf0cbe0a72005c011003e002c0128059000a01140248de51be604541e78b4f09d61e3c06986410d0237ea015c011026208f40058041003e1c7401280190026016472f8df50f3a00bc74940258022002c002871d034e144403f805f00aa00d401681270b12244a002c00b00261c7414d807f000a0984007801100b2010400f80111cbe31546f68dd508fe00ec4ca85d111aa33a2002c00500220104012871d00560414140828304c200dc3cc8225047a1c3a01bc01f00b21f0c3a7921904ba20ec7498c5d0b4a376a015c0250326088438e859b005e0192012c2210e3a04c41518259034e172a00ac015004a0014015803700a200e40168059003e162c7468ddd18be00bc22b8387012500e601685ee806f004c00a402b80160052012c015004a002c016800f1bdd009603f8025001600b472c40258022004c0058059007a0104739802f0bdd005601580250036008c11b81950022006c868858902be005400c8158802b006c0b7801100360774008801b0282004400d804f003e016400d8ed301ea433c01b8c8f16de2db47a5801501c201a409a8307029e00e43cc804305a22762021c0110036436415f8227259208f408e8958807311fc3e1874f24320c2c18280cb088219641c484130a7602bc2858a02806f004400d8112805b0104008402b804a007c008858b003643c40208031000200340048ed9192a01644a78f52804b009438e8850804b007c4dd8011004a00840119069018641d415f802b00b201ac06c85c3099e497407e9072805700cc39040258022008401280a5061a00244de40258c5a008e0248010803b1e241b94011805a008c016802b003200dc02c801d002200e4007802f004a3aa44458f6c804b00b401581a7030208f400c802f004a00e401b8059003a00442bd84571dba1e747764025804a010c0078c6a808700740128039006e016400883c108ae31a201cc02d00560064012803700b200441ae8385070e1bb400781a7193221f4635803d1951009601280ad000a008a01bc0130046009403e402d8c0e0042015c7550021008e00d86090021007600f846f0023007c0128011209a006c858807f003e0044012904d003642c403a801f00224434011801d228e0094826801b2162003c01e8f648047007c00888c4803b007c0088025209a006c01790b08023009401180112156006c8234011804600ac008802d003a00c400e8059216600dc85a8043007200247a340399ab2009404790b308fe20dc2c484990072057c7e4805b0462054427b810e8087009404780091e8e11fc4f288370fa216241df83cf02be040c4c5813507c6011c3d2834107563f2406384cf028500de00f801d216642a4012808f00b200dc00480011e8e323423f858902be019c4c590b9094e0a3c76880eb04ce19a201bc4991ab2196c2c4803902be081c7e4401d80b2009400d801d03ee0c347628001043e3204267800914223cc2016c025010604ea008c02500d208cc00d802d00b2052c0088d59010a0302016c01f004a08cc00d8069053600b41e980c106fe0f3c5a7883701a6080c23d90b9107e044409a402d804a08cc00d86a8805700b40158025019d00b611080250056023c1869051001a16542828ec500b2415c04b905500de11f4016904b0b521f7495f800911ee3cc2016c0250b861b440a4402b803600640af801b2559008e016802b0016008c01b80511c8900de011871d034e003c2cd807f2222010c88588750b86013410592b480471c740d3801300b2002c00782210046195401e8f691bd606a402180351ec5008e110871d034e002c0078023005e39548a981a9006a158a011c00f1542002c01189cd008600dc43a8a5c806f00dc556402b8e3a00140d38c9b005601ec8928013005e003c02c91231ebe060411e83391dbd00ae0158a92805b018c016807b80f6441c38e81a71dbe003c7af80051936060400c8013047a448c19c805880f7003c7af803d00eb004c02c402d8026003c005805900ea00f4069802d008600dc7b183cf1a2101d638e801300b2002c007865500ea00b47ae830300321f043f0808880eb1c740d3800b001e19542ec859b02421c7400980590caa39144788043089e442c1b683cf0099018e031807500fe445401792b480eb003c2ec822100463db40178aa08047088438e81a7030208f40098059001605fc23f883713621d040d08385243a0c1426787c1246a08941138261056614440118329022a015401789a91ca9018e38e912500c600bc03a402582e6028c040807b0b1a00040b9871d00e600944ff89331946067453c8009146d009601280811185009601285950b86076a012c081140200940408087000201ea043c08702e61c7403989ff11c206742c68037229e393c4aa86be81133db47b587cf1d510096272858d003e05cc38e807304fe0ea407d8ee71ece00946514087803e27aa042c57d0e620052012c1730e3a01cc0ce83a90d1602e42cb8385004a155a040c1730146007c2c681730e3a01cc1d484e52282021402c8087000200246518f67033a11fc040914f017220c428f4087803e0f4c8a08e4f008644e45a7867f079e13ac3988875089e11b42038385053e452c4e8891103d20fac8a782d707c9021600f858d228205cc272800d06f6) (q (ReplayFast.packedGroup 6 0x46c4812802923f5000e0028011001600042c6803b1b8a004c0088005001e00542c6803b04ca2514015400180020014008858d008200ec67980050022004c0058015057e00741f3879510661c4412087990e8e059490c8793242e005c0208049000e00640018059004a01b441d8e72803b00440028013001e005c00a82bf0b2201040248001003a001c0018059004a098c37f82290032066c0ba879308fe1cec15292bf019a134406a401d8166004200ac0050b1a005478c8005002a002c2c68021000200748ff40218022001400a858d00823a7200ec013000a003c00a88930611002e002801f002a002c2c691f5000a0044009800f003e010400e819d00160afc37f80211bb6002475740218026003c0028011057e00740ce824107ce1e4c3c892090ede008438c401d800a007c00e800b14910076008800b00820066002801f00021ee2005c011000a008c00580190002001c02c859300821634013801d00060092013c97d00090076002800f0026098c23f801d070a19fc7434025800237cc3988dee8033004400c8041002200ec000800319bd0066002800f00221644020858d0076006411d8db1004a170c6e04025800204da005c005001e004400580250b1a009c0ce8760804f004c007826300560062012c011000a00ec2c68b0c8033004400a85708017004c008800f000a0104011801900b200940168027033a00bc120886504c2002c11381bb03721d0a017c00f002a04240048eb6805b00140088013001e16442c98041008a098c23f801d005a0674317897707121bfc3ee81bb056e19643b6872d0a16117c2998145012a1faa016c005002a0c22012c0130022001400780230032016415f802d04c61bfc964819d0f261e640129217096900b60088013000a003c0118041004e06740158261057e164400583e7005e00b426a808c805f00440098005057e089c11e83e7040200440098615057e165c3458725006219e436187df0dbe20cc351400b801e0044002800b0082009c0ce87930f321e4490492190ede1c640db8179047a00bc17b80318b2e1854345852d0bea19f2017c02f005b0f4c016402f80260014120808a805b00542cb80d68057004c00888ad001d009e002858d004e0024638402794da0012012c9090009006600c80050026003c00882bf0082164c012824102ea05dc01381e5071620ba013c00d00a50096009800f000a00442c682bf044e1e4c3cc8791241248643b7801b031200860db817880370044002800f0082067400d87ad001a316a00dc005001e067465b4019800a00543d9800f01be005600783a90009004e00780210021003e00780730009003e38e800b82e600160088015000a003c0058049046d002e00980330016168c00a804b00c1004e008800f0036005400281f9003e01640098019002a003c5a7867f098a113c1c2801b000a0f04878858903fe057c7e8846d0a9e219a00cc011002a003c5a7801b000a00247a980451e3a153c2c4807702bd004e00a8005001e002400d81eb0022007c00c8015000a003c00d8013041200440058615002a003c0eb801b000a11fc07188370122165c02d81ad0d16054427b80710435004e00a8005001e006c0094019802a003c00d800b000a1da4009c15f0b12004400a800f0036001405e400f8022005400280130202055400740138022007c009833b003e004400980150f0e21d4097401380220054186800b001e0004004800d00b21efc0c38875009200440108c871e724234131847f12ee1e4c964400f8022033c00581ab007635443b489068017002c02c807d002a002c02c8011003600140a0400b802a003c19b800a801f02b4005c00b002a003c008801f01d2001400c815f004608dc01d8041008a00c42c48fd31aca0f4c1bf83cf169e153c2f1400f8022002c0748015000a054c00880e9004e005400285c320761b440b4400b80220094009800b001e00ac024801f00221654841908b1d9611f4132880121120d3484680ff259100ae00f8011004a00540028013061a002c007836f133a036400481d5099e0a3c253802d00560cea016c2ab002100ae008826508fa49740dc8966804b005400280130016008c02b8011061a0054002899d0785004e008800b001e0054002801b002607e40088015000a054c00f8011000a267410440138022006c002801302aa004400d8005007635a2009c0110036001402080250061003e0088015000a00840998049007607e401f823680170054013801f0022006c002800b2186012401d81f9046e356c0048b4f0cfe0e5c0fa400b8022007c00d836f000a002c11e8181001e3b5c649804100620024434828f094e3d442ae82af0cd1003e005823d0306006c0078013004b004423e801b000a012401d807901a608dc0048751079e30dc68780db19fd004e00f801100360dbc002800910d220dc01d816b027a01246b482eb046d003e008800503f1002e008801b000a002c0fc801f0022006c1b78005001e00244348837007601246b483cf046d003e008801b000a01e4069804900761e6c11b822500120f3c1338d0e8017007c00d836f000a3b5c64990f5001600244348f5101c20492005c1f90021001638e85ad000a002c38e81a713d21442005c71d004a04c4005838506d6191c2af400b80220104007802b0e3a04c40bd8013004a) (ReplayFast.packedGroup 3 0x50b260014008800f0026002c00a858d0082000c000802b04ca3a6a000c011000a003c00180010b1a0104106400380260014007801f000200542c6800704ca00ac0ce8ccd00260044002800f002a0afc003926f03ca0994015819d0006003402c8b350f2a20cc388879b0f3216344ee806d0b863032001c0050022004c00f800f002a0afc0038b350f2a20cc388879924320994015819d000600042c68049198a2a5400d806d00b1001e00880050026003c0058001002a0afc02480071996067400486ff1f39001e00280110016000c2c68591008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35580 : (runProg 6 (evenMask 217) (s35580,get4 s35580 0) p35580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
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
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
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
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h74 h85 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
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
  have good : Claims4 f s35580 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3763,Z7446,(R u67 (R u65 Z115 65) 67)⟩,⟨(R u32 Z1209 32),Z5706,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2018,(R Z6634 u118 118),Z2018,Z2018⟩,⟨Z2837,Z7069,Z2837,Z2837⟩⟩,⟨⟨(R u67 Z332 67),Z4930,Z7538,(R u67 Z332 67)⟩,⟨Z1403,Z5960,Z1403,Z1403⟩,⟨Z2205,(R Z6794 u85 85),Z2205,Z2205⟩,⟨Z3051,Z7143,Z3051,Z3051⟩⟩,⟨⟨(R u5 Z633 5),Z5211,Z7627,(R u5 Z633 5)⟩,⟨(R u96 Z1559 96),(R Z6184 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2341,(R (R Z6905 u74 74) u85 85),Z2341,Z2341⟩,⟨Z3257,(R Z7254 u74 74),Z3257,Z3257⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5508,(R Z7713 u118 118),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u67 Z1810 67),Z6440,(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨(R u113 Z2511 113),Z6982,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3512,Z7355,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3858,Z7472,(R (R Z162 u2 2) u3 3)⟩,⟨Z1254,Z5745,Z1254,Z1254⟩,⟨(R u48 Z2050 48),Z6698,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2934 113),Z7087,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z377,Z5046,Z7561,Z377⟩,⟨(R u32 Z1432 32),Z6020,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2236,(R Z6822 u85 85),Z2236,Z2236⟩,⟨Z3121,Z7168,Z3121,Z3121⟩⟩,⟨⟨Z680,Z5259,(R Z7648 u85 85),Z680⟩,⟨(R u96 Z1602 96),Z6262,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),Z6929,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3320,Z7296,Z3320,Z3320⟩⟩,⟨⟨(R Z1015 u52 52),Z5558,Z7745,(R Z1015 u52 52)⟩,⟨(R u116 Z1860 116),(R (R Z6476 u85 85) u118 118),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2614 113),Z7000,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3572,Z7379,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z3879,Z7499,(R u5 (R u1 Z206 1) 5)⟩,⟨Z1315,Z5815,Z1315,Z1315⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6723,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2982,Z7105,Z2982,Z2982⟩⟩,⟨⟨Z512,Z5070,Z7580,Z512⟩,⟨Z1485,Z6076,Z1485,Z1485⟩,⟨(R u112 Z2274 112),Z6848,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3157,(R (R Z7197 u74 74) u118 118),Z3157,Z3157⟩⟩,⟨⟨Z742,Z5302,(R (R Z7668 u85 85) u118 118),Z742⟩,⟨(R u96 Z1645 96),Z6316,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),Z6946,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3397,Z7317,Z3397,Z3397⟩⟩,⟨⟨Z1099,Z5585,(R Z7771 u118 118),Z1099⟩,⟨Z1930,Z6540,Z1930,Z1930⟩,⟨(R u113 Z2718 113),(R Z7027 u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3647,(R Z7406 u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4843,(R Z7517 u118 118),(R (R Z295 u66 66) u69 69)⟩,⟨Z1360,Z5859,Z1360,Z1360⟩,⟨Z2164,Z6744,Z2164,Z2164⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7123 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z567,Z5145,Z7601,Z567⟩,⟨(R u32 Z1520 32),Z6132,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2319,Z6886,Z2319,Z2319⟩,⟨Z3222,(R (R Z7229 u74 74) u85 85),Z3222,Z3222⟩⟩,⟨⟨Z777,Z5423,(R Z7692 u118 118),Z777⟩,⟨(R u50 Z1726 50),Z6396,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u48 Z2471 48),Z6963,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3454,(R Z7334 u85 85),Z3454,Z3454⟩⟩,⟨⟨Z1159,Z5666,(R Z7808 u118 118),Z1159⟩,⟨Z1983,Z6590,Z1983,Z1983⟩,⟨Z2807,(R Z7050 u74 74),Z2807,Z2807⟩,⟨Z3703,(R Z7427 u85 85),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3826,Z7452,(R u67 (R u65 Z125 65) 67)⟩,⟨(R u32 Z1218 32),Z5723,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2023,Z6648,Z2023,Z2023⟩,⟨(R Z2862 u52 52),Z7073,(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨(R u67 Z344 67),Z4971,Z7543,(R u67 Z344 67)⟩,⟨Z1407,Z5978,Z1407,Z1407⟩,⟨Z2218,(R Z6801 u118 118),Z2218,Z2218⟩,⟨(R Z3078 u52 52),Z7149,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z648,Z5227,(R Z7634 u85 85),Z648⟩,⟨(R u32 Z1573 32),(R Z6200 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2345,(R (R Z6912 u74 74) u118 118),Z2345,Z2345⟩,⟨Z3261,(R (R Z7260 u74 74) u118 118),Z3261,Z3261⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5526,(R Z7725 u118 118),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1827,Z6448,Z1827,Z1827⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6987 u118 118),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3527,Z7360,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3862,Z7484,(R u67 Z174 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5749,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z6708,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2942,Z7092,Z2942,Z2942⟩⟩,⟨⟨Z382,Z5058,(R Z7567 u85 85),Z382⟩,⟨(R u96 Z1450 96),(R Z6036 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2240,(R Z6827 u85 85),Z2240,Z2240⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7176 u74 74) u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z697,Z5263,(R Z7652 u85 85),Z697⟩,⟨(R u96 Z1606 96),Z6280,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),Z6933,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3333,Z7303,Z3333,Z3333⟩⟩,⟨⟨(R u116 Z1022 116),Z5563,Z7751,(R u116 Z1022 116)⟩,⟨(R u5 Z1886 5),(R Z6486 u85 85),(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨(R u116 Z2660 116),Z7006,(R u116 Z2660 116),(R u116 Z2660 116)⟩,⟨Z3614,(R Z7388 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z3884,(R Z7503 u85 85),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1335,Z5830,Z1335,Z1335⟩,⟨(R (R Z2133 u73 73) u97 97),Z6729,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2991,(R Z7109 u85 85),Z2991,Z2991⟩⟩,⟨⟨Z531,Z5097,Z7585,Z531⟩,⟨Z1499,Z6100,Z1499,Z1499⟩,⟨(R u112 Z2281 112),Z6860,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3167,(R Z7206 u74 74),Z3167,Z3167⟩⟩,⟨⟨Z761,Z5306,(R Z7672 u85 85),Z761⟩,⟨(R u96 Z1649 96),(R Z6330 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),Z6950,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3422,Z7321,Z3422,Z3422⟩⟩,⟨⟨Z1114,Z5605,Z7775,Z1114⟩,⟨Z1951,(R Z6552 u118 118),Z1951,Z1951⟩,⟨(R u50 Z2745 50),Z7031,(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3656,(R Z7411 u85 85),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z300,Z4875,Z7523,Z300⟩,⟨Z1380,Z5864,Z1380,Z1380⟩,⟨Z2170,(R (R Z6752 u74 74) u85 85),Z2170,Z2170⟩,⟨Z3031,Z7129,Z3031,Z3031⟩⟩,⟨⟨Z591,Z5164,Z7605,Z591⟩,⟨(R u32 Z1531 32),Z6140,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2329,Z6890,Z2329,Z2329⟩,⟨Z3228,(R (R Z7234 u74 74) u85 85),Z3228,Z3228⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5453,Z7696,(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z6404 u85 85),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2475 112),Z6969,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3462,(R Z7339 u85 85),Z3462,Z3462⟩⟩,⟨⟨Z1167,Z5683,Z7815,Z1167⟩,⟨Z1994,Z6598,Z1994,Z1994⟩,⟨Z2815,Z7055,Z2815,Z2815⟩,⟨Z3710,(R Z7432 u85 85),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3830,Z7459,(R u67 (R u65 Z129 65) 67)⟩,⟨(R u96 Z1232 96),Z5730,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2028,(R Z6676 u118 118),Z2028,Z2028⟩,⟨(R u116 Z2873 116),Z7078,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z353,Z5001,Z7548,Z353⟩,⟨Z1411,Z5990,Z1411,Z1411⟩,⟨Z2226,Z6810,Z2226,Z2226⟩,⟨(R u116 Z3087 116),Z7155,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z668 u69 69),Z5242,(R Z7639 u85 85),(R Z668 u69 69)⟩,⟨(R u32 Z1577 32),Z6242,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2360 48),(R Z6920 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7269 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u67 Z968 67),Z5536,(R Z7736 u118 118),(R u67 Z968 67)⟩,⟨Z1846,(R Z6456 u85 85),Z1846,Z1846⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6991,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3553,Z7366,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z186,Z3868,Z7490,Z186⟩,⟨Z1293,Z5774,Z1293,Z1293⟩,⟨(R u112 Z2073 112),Z6715,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2959,Z7096,Z2959,Z2959⟩⟩,⟨⟨Z404,Z5062,(R Z7571 u85 85),Z404⟩,⟨(R u96 Z1457 96),Z6044,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2253 48),Z6837,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3146,(R (R Z7183 u74 74) u118 118),Z3146,Z3146⟩⟩,⟨⟨Z724,Z5267,(R Z7657 u85 85),Z724⟩,⟨(R u32 Z1627 32),Z6288,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2404 48),Z6937,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3341,(R Z7308 u85 85),Z3341,Z3341⟩⟩,⟨⟨(R u116 Z1031 116),Z5574,(R Z7761 u118 118),(R u116 Z1031 116)⟩,⟨Z1905,Z6504,Z1905,Z1905⟩,⟨(R u116 Z2672 116),(R Z7011 u118 118),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3618,Z7393,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z262,Z4746,(R Z7508 u85 85),Z262⟩,⟨Z1348,Z5834,Z1348,Z1348⟩,⟨Z2141,Z6735,Z2141,Z2141⟩,⟨(R Z2997 u114 114),(R Z7114 u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u67 Z543 67),Z5127,(R Z7592 u118 118),(R u67 Z543 67)⟩,⟨Z1508,Z6112,Z1508,Z1508⟩,⟨Z2301,Z6867,Z2301,Z2301⟩,⟨Z3182,(R (R Z7215 u74 74) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z765,Z5336,(R (R Z7681 u85 85) u118 118),Z765⟩,⟨(R u96 Z1653 96),Z6348,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),Z6955,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3430,Z7325,Z3430,Z3430⟩⟩,⟨⟨Z1138,Z5649,(R Z7788 u118 118),Z1138⟩,⟨Z1959,Z6560,Z1959,Z1959⟩,⟨Z2750,(R Z7040 u74 74),Z2750,Z2750⟩,⟨Z3665,Z7416,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z308,Z4900,Z7528,Z308⟩,⟨Z1390,Z5871,Z1390,Z1390⟩,⟨(R Z2184 u74 74),(R Z6774 u118 118),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3041,Z7134,Z3041,Z3041⟩⟩,⟨⟨Z616,Z5183,(R Z7613 u118 118),Z616⟩,⟨(R u32 Z1535 32),Z6156,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2333,Z6894,Z2333,Z2333⟩,⟨Z3248,(R Z7238 u74 74),Z3248,Z3248⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5476,Z7701,(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6414,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),(R Z6973 u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3498,Z7343,Z3498,Z3498⟩⟩,⟨⟨Z1194,Z5693,(R Z7824 u118 118),Z1194⟩,⟨Z2006,(R Z6610 u118 118),Z2006,Z2006⟩,⟨Z2822,Z7059,Z2822,Z2822⟩,⟨Z3724,Z7436,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3854,Z7465,Z158⟩,⟨(R u96 Z1242 96),Z5741,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),(R Z6686 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2927 113),(R Z7083 u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z366,Z5029,(R Z7557 u118 118),Z366⟩,⟨(R u32 Z1425 32),Z6004,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2230,(R Z6818 u85 85),Z2230,Z2230⟩,⟨Z3105,(R Z7164 u118 118),Z3105,Z3105⟩⟩,⟨⟨Z676,Z5253,(R Z7643 u85 85),Z676⟩,⟨(R u32 Z1582 32),Z6252,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2375 112),Z6924,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7286 u74 74) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z989,Z5540,Z7740,Z989⟩,⟨(R u116 Z1852 116),(R Z6464 u85 85),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6996 u118 118),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3560,(R Z7372 u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3875,Z7494,(R u5 (R u1 Z199 1) 5)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5807,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6719 u85 85),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2965,Z7100,Z2965,Z2965⟩⟩,⟨⟨Z475,Z5066,(R Z7576 u85 85),Z475⟩,⟨Z1479,Z6062,Z1479,Z1479⟩,⟨(R u48 Z2260 48),Z6844,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3153,(R Z7188 u74 74),Z3153,Z3153⟩⟩,⟨⟨Z738,Z5287,(R (R Z7662 u85 85) u118 118),Z738⟩,⟨(R u32 Z1636 32),(R Z6302 u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2409 48),Z6942,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3392,Z7312,Z3392,Z3392⟩⟩,⟨⟨(R u5 Z1050 5),Z5580,Z7766,(R u5 Z1050 5)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6528,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7018,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,⟨Z3633,Z7401,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z288,Z4773,Z7512,Z288⟩,⟨(R Z1356 u74 74),Z5849,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2146,Z6739,Z2146,Z2146⟩,⟨Z3006,Z7118,Z3006,Z3006⟩⟩,⟨⟨(R u67 Z556 67),Z5140,Z7596,(R u67 Z556 67)⟩,⟨Z1515,(R Z6122 u85 85),Z1515,Z1515⟩,⟨Z2311,(R Z6876 u118 118),Z2311,Z2311⟩,⟨(R Z3206 u118 118),(R (R Z7222 u74 74) u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z772,Z5368,(R Z7687 u85 85),Z772⟩,⟨(R u96 Z1657 96),Z6372,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2458 48),(R Z6959 u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3437,Z7330,Z3437,Z3437⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5658,Z7796,(R (R Z1146 u85 85) u118 118)⟩,⟨(R Z1974 u118 118),Z6570,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2787,(R Z7045 u74 74),Z2787,Z2787⟩,⟨Z3680,(R Z7423 u85 85),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u5 Z315 5),Z4910,Z7532,(R u5 Z315 5)⟩,⟨Z1398,(R Z5934 u118 118),Z1398,Z1398⟩,⟨(R Z2188 u74 74),Z6785,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3047,Z7138,Z3047,Z3047⟩⟩,⟨⟨Z621,Z5189,(R Z7623 u118 118),Z621⟩,⟨(R u96 Z1549 96),Z6166,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2337,Z6899,Z2337,Z2337⟩,⟨Z3253,(R Z7249 u74 74),Z3253,Z3253⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5499,Z7705,(R (R Z904 u2 2) u17 17)⟩,⟨(R u67 Z1798 67),Z6424,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2483 112),(R Z6978 u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3505,(R Z7348 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R Z1198 u85 85),Z5702,(R Z7844 u118 118),(R Z1198 u85 85)⟩,⟨Z2014,Z6620,Z2014,Z2014⟩,⟨Z2833,Z7065,Z2833,Z2833⟩,⟨Z3759,Z7442,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3764,(R Z7448 u118 118),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u32 Z1210 32),Z5707,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2019,(R Z6636 u118 118),Z2019,Z2019⟩,⟨Z2838,(R Z7070 u85 85),Z2838,Z2838⟩⟩,⟨⟨(R u67 Z333 67),Z4932,Z7539,(R u67 Z333 67)⟩,⟨Z1404,(R Z5964 u74 74),Z1404,Z1404⟩,⟨Z2209,Z6796,Z2209,Z2209⟩,⟨Z3052,Z7144,Z3052,Z3052⟩⟩,⟨⟨Z634,Z5217,Z7630,Z634⟩,⟨(R u96 Z1560 96),(R Z6192 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2342,(R Z6906 u74 74),Z2342,Z2342⟩,⟨Z3258,(R Z7255 u74 74),Z3258,Z3258⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5513,Z7716,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R Z1812 u97 97),Z6442,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2512 113),Z6983,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3514,(R Z7357 u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3859,(R Z7480 u118 118),(R (R Z164 u2 2) u3 3)⟩,⟨Z1255,Z5746,Z1255,Z1255⟩,⟨(R u112 Z2058 112),Z6700,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2936 113),Z7088,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z378,Z5053,Z7562,Z378⟩,⟨(R u96 Z1440 96),Z6022,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2237,(R (R Z6824 u85 85) u118 118),Z2237,Z2237⟩,⟨(R (R Z3127 u53 53) u57 57),Z7170,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z689,Z5260,(R Z7649 u85 85),Z689⟩,⟨(R u96 Z1603 96),Z6264,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),Z6930,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3324,Z7297,Z3324,Z3324⟩⟩,⟨⟨Z1016,Z5559,Z7746,Z1016⟩,⟨Z1866,(R Z6480 u85 85),Z1866,Z1866⟩,⟨(R u113 Z2615 113),Z7001,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3578,Z7380,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3880,Z7500,(R u5 (R u1 Z207 1) 5)⟩,⟨Z1317,Z5816,Z1317,Z1317⟩,⟨Z2110,Z6724,Z2110,Z2110⟩,⟨Z2984,Z7106,Z2984,Z2984⟩⟩,⟨⟨Z518,Z5071,Z7581,Z518⟩,⟨Z1486,(R Z6084 u118 118),Z1486,Z1486⟩,⟨(R u112 Z2275 112),(R Z6851 u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,(R Z7198 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z746,Z5303,(R Z7669 u85 85),Z746⟩,⟨(R u96 Z1646 96),Z6318,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),(R Z6947 u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3399,Z7318,Z3399,Z3399⟩⟩,⟨⟨Z1101,Z5586,Z7772,Z1101⟩,⟨Z1937,Z6542,Z1937,Z1937⟩,⟨(R u113 Z2719 113),(R Z7028 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3649,Z7407,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4846,Z7519,(R (R Z296 u66 66) u69 69)⟩,⟨Z1374,Z5860,Z1374,Z1374⟩,⟨Z2165,Z6745,Z2165,Z2165⟩,⟨Z3028,Z7125,Z3028,Z3028⟩⟩,⟨⟨Z568,Z5146,Z7602,Z568⟩,⟨(R u32 Z1521 32),Z6134,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2326,Z6887,Z2326,Z2326⟩,⟨Z3223,(R (R Z7230 u74 74) u85 85),Z3223,Z3223⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5427,Z7693,(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6398,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2472 112),Z6964,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3455,(R Z7335 u85 85),Z3455,Z3455⟩⟩,⟨⟨Z1160,Z5671,(R Z7809 u118 118),Z1160⟩,⟨Z1989,Z6592,Z1989,Z1989⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7052 u74 74),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3704,(R (R Z7429 u85 85) u118 118),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3827,Z7453,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1219 32),Z5724,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2024,Z6652,Z2024,Z2024⟩,⟨(R Z2865 u52 52),Z7074,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R u67 Z345 67),Z4978,Z7544,(R u67 Z345 67)⟩,⟨Z1408,Z5980,Z1408,Z1408⟩,⟨Z2219,Z6803,Z2219,Z2219⟩,⟨(R u116 Z3080 116),Z7150,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z660,Z5230,(R Z7635 u85 85),Z660⟩,⟨(R u32 Z1574 32),(R (R Z6214 u74 74) u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),(R Z6915 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3262,(R Z7264 u74 74),Z3262,Z3262⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5529,(R Z7726 u118 118),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1843 u52 52),(R Z6450 u85 85),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u50 (R u49 Z2528 49) 50),Z6988,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3528,Z7361,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3863,Z7486,(R u67 Z175 67)⟩,⟨Z1281,Z5750,Z1281,Z1281⟩,⟨(R u112 Z2067 112),Z6710,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2946,Z7093,Z2946,Z2946⟩⟩,⟨⟨Z383,Z5059,(R Z7568 u85 85),Z383⟩,⟨(R u96 Z1451 96),Z6038,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2241,Z6829,Z2241,Z2241⟩,⟨Z3132,(R Z7178 u74 74),Z3132,Z3132⟩⟩,⟨⟨Z706,Z5264,(R Z7653 u85 85),Z706⟩,⟨(R u96 Z1607 96),Z6282,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2390 112),(R Z6934 u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3335,Z7304,Z3335,Z3335⟩⟩,⟨⟨(R u116 Z1024 116),Z5564,Z7752,(R u116 Z1024 116)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6488 u85 85),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 Z2662 116),Z7007,(R u116 Z2662 116),(R u116 Z2662 116)⟩,⟨Z3615,(R Z7389 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z247,Z3885,(R Z7504 u85 85),Z247⟩,⟨Z1337,Z5831,Z1337,Z1337⟩,⟨(R (R Z2134 u73 73) u97 97),Z6730,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z2993 u114 114),(R Z7110 u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5103,Z7588,(R (R Z534 u3 3) u9 9)⟩,⟨Z1502,(R Z6104 u74 74),Z1502,Z1502⟩,⟨(R u112 Z2285 112),Z6861,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3175,(R Z7207 u74 74),Z3175,Z3175⟩⟩,⟨⟨Z762,Z5309,(R (R Z7678 u85 85) u118 118),Z762⟩,⟨(R u96 Z1650 96),(R Z6332 u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),Z6951,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3424,Z7322,Z3424,Z3424⟩⟩,⟨⟨Z1116,Z5607,(R Z7777 u118 118),Z1116⟩,⟨Z1954,Z6554,Z1954,Z1954⟩,⟨(R u50 Z2746 50),Z7034,(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3658,Z7413,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u5 Z302 5),Z4877,Z7524,(R u5 Z302 5)⟩,⟨Z1383,Z5865,Z1383,Z1383⟩,⟨Z2176,(R Z6767 u85 85),Z2176,Z2176⟩,⟨Z3032,Z7130,Z3032,Z3032⟩⟩,⟨⟨(R Z612 u74 74),Z5167,(R Z7607 u118 118),(R Z612 u74 74)⟩,⟨(R u32 Z1532 32),Z6144,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2330,Z6891,Z2330,Z2330⟩,⟨Z3233,(R (R Z7235 u74 74) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5459,Z7697,(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6408,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2476 112),Z6970,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3465,(R Z7340 u85 85),Z3465,Z3465⟩⟩,⟨⟨Z1168,Z5684,Z7816,Z1168⟩,⟨Z1996,Z6600,Z1996,Z1996⟩,⟨Z2817,(R Z7056 u85 85),Z2817,Z2817⟩,⟨Z3715,(R Z7433 u85 85),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3831,Z7461,(R u67 (R u65 Z130 65) 67)⟩,⟨(R u96 Z1236 96),Z5731,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),(R Z6678 u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2890 u118 118),Z7079,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z354,Z5007,Z7549,Z354⟩,⟨Z1412,Z5996,Z1412,Z1412⟩,⟨Z2227,Z6811,Z2227,Z2227⟩,⟨(R u116 Z3092 116),Z7156,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5247,(R Z7640 u85 85),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1578 32),Z6244,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),Z6921,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7270 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u67 Z970 67),Z5537,Z7737,(R u67 Z970 67)⟩,⟨(R u116 Z1847 116),(R Z6458 u85 85),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z6992,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3555,Z7367,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z187,Z3869,Z7491,Z187⟩,⟨(R (R Z1301 u73 73) u81 81),Z5785,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2074 112),Z6716,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u50 Z2960 50),Z7097,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z405,Z5063,(R (R Z7573 u85 85) u118 118),Z405⟩,⟨Z1466,Z6050,Z1466,Z1466⟩,⟨(R u48 Z2254 48),Z6840,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3147,(R Z7184 u74 74),Z3147,Z3147⟩⟩,⟨⟨Z735,Z5271,(R Z7658 u85 85),Z735⟩,⟨(R u32 Z1628 32),Z6290,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2405 48),Z6938,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3351,Z7309,Z3351,Z3351⟩⟩,⟨⟨(R u116 Z1034 116),Z5575,(R Z7762 u118 118),(R u116 Z1034 116)⟩,⟨Z1911,(R Z6516 u118 118),Z1911,Z1911⟩,⟨(R u116 Z2673 116),Z7012,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3619,Z7397,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z263,Z4751,(R Z7509 u85 85),Z263⟩,⟨Z1351,Z5836,Z1351,Z1351⟩,⟨Z2143,(R Z6736 u85 85),Z2143,Z2143⟩,⟨(R Z2998 u114 114),(R Z7115 u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z545,Z5132,Z7593,Z545⟩,⟨Z1511,Z6116,Z1511,Z1511⟩,⟨Z2305,Z6868,Z2305,Z2305⟩,⟨Z3184,(R Z7217 u74 74),Z3184,Z3184⟩⟩,⟨⟨Z766,Z5339,(R Z7683 u85 85),Z766⟩,⟨(R u96 Z1654 96),Z6352,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2453,Z6956,Z2453,Z2453⟩,⟨Z3433,(R Z7327 u118 118),Z3433,Z3433⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5652,(R Z7789 u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1963,Z6562,Z1963,Z1963⟩,⟨(R u50 Z2751 50),(R (R Z7041 u74 74) u85 85),(R u50 Z2751 50),(R u50 Z2751 50)⟩,⟨Z3672,(R Z7418 u118 118),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z309,Z4903,Z7529,Z309⟩,⟨Z1394,Z5872,Z1394,Z1394⟩,⟨(R Z2185 u74 74),Z6779,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3042,Z7135,Z3042,Z3042⟩⟩,⟨⟨(R Z617 u74 74),Z5184,Z7615,(R Z617 u74 74)⟩,⟨(R u96 Z1546 96),Z6158,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2334,(R Z6896 u118 118),Z2334,Z2334⟩,⟨Z3249,(R Z7240 u74 74),Z3249,Z3249⟩⟩,⟨⟨Z883,Z5480,Z7702,Z883⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6416,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),(R Z6974 u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3500,Z7344,Z3500,Z3500⟩⟩,⟨⟨(R Z1195 u85 85),Z5694,(R Z7825 u118 118),(R Z1195 u85 85)⟩,⟨Z2007,(R Z6612 u118 118),Z2007,Z2007⟩,⟨Z2823,Z7060,Z2823,Z2823⟩,⟨Z3739,Z7437,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3855,Z7466,Z159⟩,⟨(R u96 Z1244 96),Z5742,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),(R Z6688 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2928 113),Z7084,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z372,Z5036,(R Z7558 u118 118),Z372⟩,⟨(R u32 Z1426 32),(R Z6012 u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2231,(R Z6819 u85 85),Z2231,Z2231⟩,⟨Z3108,(R Z7165 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z677,Z5255,(R Z7644 u85 85),Z677⟩,⟨(R u96 Z1599 96),Z6254,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),Z6925,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7293,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z991,Z5541,Z7741,Z991⟩,⟨(R u116 Z1854 116),(R Z6466 u85 85),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6997,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3561,Z7374,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3876,(R Z7496 u118 118),(R u5 (R u1 Z200 1) 5)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5809,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6720,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2976,(R Z7102 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5067,(R Z7577 u85 85),(R (R Z480 u2 2) u9 9)⟩,⟨Z1482,Z6066,Z1482,Z1482⟩,⟨(R u48 Z2261 48),Z6845,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3154,(R (R Z7190 u74 74) u85 85),Z3154,Z3154⟩⟩,⟨⟨Z739,Z5293,(R Z7664 u85 85),Z739⟩,⟨(R u32 Z1642 32),(R Z6304 u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),Z6943,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3393,Z7313,Z3393,Z3393⟩⟩,⟨⟨(R u5 Z1056 5),Z5581,Z7767,(R u5 Z1056 5)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6532,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7019,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,⟨Z3642,Z7402,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z289,Z4776,Z7513,Z289⟩,⟨(R Z1357 u74 74),Z5852,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2156,Z6740,Z2156,Z2156⟩,⟨Z3009,Z7119,Z3009,Z3009⟩⟩,⟨⟨Z557,Z5142,Z7597,Z557⟩,⟨(R Z1516 u85 85),(R Z6124 u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2312,(R Z6877 u118 118),Z2312,Z2312⟩,⟨(R Z3208 u118 118),(R Z7224 u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z773,Z5389,Z7688,Z773⟩,⟨(R u96 Z1658 96),(R Z6384 u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2461 48),Z6960,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3439,Z7331,Z3439,Z3439⟩⟩,⟨⟨(R Z1147 u118 118),Z5659,(R Z7798 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1976 u118 118),Z6572,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2795,(R Z7046 u74 74),Z2795,Z2795⟩,⟨Z3697,(R Z7424 u85 85),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u5 Z316 5),Z4915,(R Z7534 u118 118),(R u5 Z316 5)⟩,⟨Z1399,Z5938,Z1399,Z1399⟩,⟨Z2189,(R Z6788 u118 118),Z2189,Z2189⟩,⟨Z3048,(R Z7140 u118 118),Z3048,Z3048⟩⟩,⟨⟨Z622,Z5192,(R Z7624 u118 118),Z622⟩,⟨(R u96 Z1556 96),Z6168,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2338,Z6900,Z2338,Z2338⟩,⟨Z3254,(R Z7250 u74 74),Z3254,Z3254⟩⟩,⟨⟨Z920,Z5501,(R Z7707 u118 118),Z920⟩,⟨(R u67 Z1800 67),(R Z6432 u118 118),(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2484 112),(R Z6979 u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3506,Z7351,Z3506,Z3506⟩⟩,⟨⟨Z1199,Z5703,(R Z7846 u118 118),Z1199⟩,⟨Z2015,Z6622,Z2015,Z2015⟩,⟨Z2834,Z7066,Z2834,Z2834⟩,⟨Z3760,Z7443,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3821,Z7449,(R u67 (R u65 Z117 65) 67)⟩,⟨(R u32 Z1215 32),Z5712,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2020,Z6640,Z2020,Z2020⟩,⟨Z2839,Z7071,Z2839,Z2839⟩⟩,⟨⟨Z335,Z4952,(R Z7541 u118 118),Z335⟩,⟨Z1405,Z5966,Z1405,Z1405⟩,⟨Z2212,Z6797,Z2212,Z2212⟩,⟨Z3075,Z7145,Z3075,Z3075⟩⟩,⟨⟨(R u5 Z638 5),Z5223,Z7631,(R u5 Z638 5)⟩,⟨(R u96 Z1561 96),(R Z6194 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2343,(R Z6909 u74 74),Z2343,Z2343⟩,⟨Z3259,(R Z7256 u74 74),Z3259,Z3259⟩⟩,⟨⟨Z936,Z5521,(R Z7723 u118 118),Z936⟩,⟨Z1818,Z6444,Z1818,Z1818⟩,⟨(R u113 Z2515 113),Z6984,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3519,Z7358,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3860,(R Z7481 u118 118),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5747,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),Z6702,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2937 113),(R Z7090 u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z379,Z5056,Z7565,Z379⟩,⟨(R u96 Z1444 96),Z6026,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2238,(R Z6825 u85 85),Z2238,Z2238⟩,⟨(R Z3128 u57 57),Z7171,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z694,Z5261,(R Z7650 u85 85),Z694⟩,⟨(R u96 Z1604 96),(R Z6274 u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),Z6931,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3328,Z7299,Z3328,Z3328⟩⟩,⟨⟨Z1017,Z5560,Z7747,Z1017⟩,⟨Z1871,(R Z6482 u85 85),Z1871,Z1871⟩,⟨(R u113 Z2616 113),(R Z7004 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3595,Z7381,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z3881,(R Z7501 u85 85),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1329,Z5825,Z1329,Z1329⟩,⟨(R Z2130 u97 97),(R Z6726 u118 118),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2985,(R Z7107 u85 85),Z2985,Z2985⟩⟩,⟨⟨Z519,Z5072,(R Z7583 u118 118),Z519⟩,⟨Z1490,Z6090,Z1490,Z1490⟩,⟨(R u112 Z2279 112),Z6856,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3163,(R (R Z7203 u74 74) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z748,Z5304,(R Z7670 u85 85),Z748⟩,⟨(R u96 Z1647 96),Z6320,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),Z6948,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3412,Z7319,Z3412,Z3412⟩⟩,⟨⟨Z1102,Z5597,Z7773,Z1102⟩,⟨Z1946,(R Z6549 u118 118),Z1946,Z1946⟩,⟨(R u113 Z2724 113),(R Z7029 u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3651,Z7409,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4848,Z7520,(R (R Z298 u66 66) u69 69)⟩,⟨Z1375,Z5861,Z1375,Z1375⟩,⟨Z2167,Z6746,Z2167,Z2167⟩,⟨Z3029,Z7126,Z3029,Z3029⟩⟩,⟨⟨Z588,Z5147,Z7603,Z588⟩,⟨(R u32 Z1522 32),Z6136,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,Z6888,Z2327,Z2327⟩,⟨Z3225,(R (R Z7231 u74 74) u85 85),Z3225,Z3225⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5430,Z7694,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1749,Z6400,Z1749,Z1749⟩,⟨(R u112 Z2473 112),(R Z6966 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3456,(R Z7336 u85 85),Z3456,Z3456⟩⟩,⟨⟨Z1161,Z5679,(R Z7810 u118 118),Z1161⟩,⟨Z1990,Z6594,Z1990,Z1990⟩,⟨(R (R Z2809 u51 51) u53 53),Z7053,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3706,(R Z7430 u85 85),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3828,(R Z7456 u118 118),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u32 Z1221 32),Z5727,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2025,(R Z6673 u118 118),Z2025,Z2025⟩,⟨(R Z2866 u52 52),Z7075,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z346,Z4983,Z7545,Z346⟩,⟨Z1409,(R Z5982 u85 85),Z1409,Z1409⟩,⟨Z2223,(R Z6806 u85 85),Z2223,Z2223⟩,⟨Z3081,(R Z7153 u118 118),Z3081,Z3081⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5234,(R Z7636 u85 85),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1575 32),(R (R Z6216 u74 74) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),Z6918,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3264,(R Z7265 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5533,Z7733,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1844 u52 52),(R Z6452 u85 85),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6989,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3531,Z7362,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3864,Z7488,(R u67 Z177 67)⟩,⟨Z1284,Z5751,Z1284,Z1284⟩,⟨(R u112 Z2070 112),Z6712,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u50 Z2957 50),Z7094,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z392,Z5060,(R Z7569 u85 85),Z392⟩,⟨(R u96 Z1452 96),Z6040,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),Z6831,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3133,(R Z7179 u74 74),Z3133,Z3133⟩⟩,⟨⟨(R Z720 u74 74),Z5265,(R (R Z7655 u85 85) u118 118),(R Z720 u74 74)⟩,⟨(R u96 Z1608 96),Z6284,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2402 48),Z6935,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,Z7305,Z3337,Z3337⟩⟩,⟨⟨(R u116 Z1028 116),Z5565,(R Z7759 u118 118),(R u116 Z1028 116)⟩,⟨Z1899,(R Z6492 u85 85),Z1899,Z1899⟩,⟨(R u116 Z2664 116),Z7008,(R u116 Z2664 116),(R u116 Z2664 116)⟩,⟨Z3616,(R Z7390 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3886,(R Z7505 u85 85),(R u5 Z249 5)⟩,⟨Z1338,Z5832,Z1338,Z1338⟩,⟨(R (R Z2135 u73 73) u97 97),Z6732,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z2994 u114 114),(R Z7111 u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5110,Z7589,(R (R Z536 u3 3) u9 9)⟩,⟨Z1504,Z6108,Z1504,Z1504⟩,⟨(R u112 Z2286 112),(R Z6864 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3177,(R (R Z7210 u74 74) u118 118),Z3177,Z3177⟩⟩,⟨⟨Z763,Z5312,(R (R Z7679 u85 85) u118 118),Z763⟩,⟨(R u96 Z1651 96),Z6336,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),Z6952,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3427,Z7323,Z3427,Z3427⟩⟩,⟨⟨Z1121,Z5624,Z7778,Z1121⟩,⟨Z1955,Z6556,Z1955,Z1955⟩,⟨Z2748,Z7035,Z2748,Z2748⟩,⟨Z3660,Z7414,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u5 Z303 5),Z4884,(R Z7526 u118 118),(R u5 Z303 5)⟩,⟨Z1385,Z5869,Z1385,Z1385⟩,⟨Z2179,Z6769,Z2179,Z2179⟩,⟨Z3035,(R Z7132 u118 118),Z3035,Z3035⟩⟩,⟨⟨(R Z613 u74 74),Z5173,Z7609,(R Z613 u74 74)⟩,⟨(R u32 Z1533 32),(R Z6150 u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2331,Z6892,Z2331,Z2331⟩,⟨Z3234,(R (R Z7236 u74 74) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5460,Z7698,(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6409,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2477 112),(R Z6971 u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3467,(R Z7341 u85 85),Z3467,Z3467⟩⟩,⟨⟨Z1181,Z5686,Z7817,Z1181⟩,⟨Z2001,Z6602,Z2001,Z2001⟩,⟨Z2818,Z7057,Z2818,Z2818⟩,⟨Z3716,Z7434,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3832,(R Z7463 u118 118),(R u67 Z139 67)⟩,⟨(R u96 Z1238 96),Z5733,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),(R Z6680 u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2921 113),Z7080,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z356,Z5015,Z7550,Z356⟩,⟨(R u32 Z1419 32),Z5997,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2228,(R Z6813 u118 118),Z2228,Z2228⟩,⟨(R u116 Z3093 116),Z7157,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5248,(R Z7641 u85 85),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1580 32),(R Z6246 u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2362 48),Z6922,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7273 u74 74) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u67 Z979 67),Z5538,Z7738,(R u67 Z979 67)⟩,⟨Z1848,(R Z6460 u85 85),Z1848,Z1848⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6993,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3557,Z7369,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3872,Z7492,(R Z193 u66 66)⟩,⟨(R Z1302 u81 81),Z5788,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2076 112),Z6717,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2962,Z7098,Z2962,Z2962⟩⟩,⟨⟨Z471,Z5064,(R Z7574 u85 85),Z471⟩,⟨Z1476,Z6052,Z1476,Z1476⟩,⟨(R u48 Z2255 48),Z6841,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3151,(R Z7185 u74 74),Z3151,Z3151⟩⟩,⟨⟨Z736,Z5272,(R Z7659 u85 85),Z736⟩,⟨(R u32 Z1629 32),Z6296,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),Z6939,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3352,Z7310,Z3352,Z3352⟩⟩,⟨⟨Z1036,Z5576,Z7763,Z1036⟩,⟨(R Z1918 u97 97),Z6520,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u116 Z2674 116),Z7013,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3620,(R Z7399 u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z267,Z4757,(R Z7510 u85 85),Z267⟩,⟨(R Z1354 u74 74),Z5837,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2144,Z6737,Z2144,Z2144⟩,⟨Z2999,(R Z7116 u85 85),Z2999,Z2999⟩⟩,⟨⟨Z548,Z5133,Z7594,Z548⟩,⟨(R Z1513 u85 85),Z6118,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2308,(R Z6874 u118 118),Z2308,Z2308⟩,⟨Z3191,(R Z7219 u74 74),Z3191,Z3191⟩⟩,⟨⟨Z770,Z5357,(R Z7685 u85 85),Z770⟩,⟨(R u96 Z1655 96),(R Z6356 u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2456 48),Z6957,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3434,Z7328,Z3434,Z3434⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5655,(R Z7790 u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1968,Z6564,Z1968,Z1968⟩,⟨(R u50 Z2752 50),(R Z7042 u74 74),(R u50 Z2752 50),(R u50 Z2752 50)⟩,⟨Z3675,Z7420,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z310,Z4904,Z7530,Z310⟩,⟨Z1395,Z5883,Z1395,Z1395⟩,⟨(R Z2186 u74 74),(R Z6781 u85 85),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3044,Z7136,Z3044,Z3044⟩⟩,⟨⟨Z618,Z5185,Z7616,Z618⟩,⟨(R u96 Z1547 96),Z6162,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2335,Z6897,Z2335,Z2335⟩,⟨Z3250,(R (R Z7243 u74 74) u118 118),Z3250,Z3250⟩⟩,⟨⟨(R u50 Z898 50),Z5484,Z7703,(R u50 Z898 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6418,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R Z6975 u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3501,Z7345,Z3501,Z3501⟩⟩,⟨⟨(R Z1196 u85 85),Z5696,(R Z7826 u118 118),(R Z1196 u85 85)⟩,⟨Z2010,Z6616,Z2010,Z2010⟩,⟨Z2828,Z7061,Z2828,Z2828⟩,⟨Z3756,(R Z7439 u118 118),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3856,Z7467,Z160⟩,⟨(R u96 Z1245 96),Z5743,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z6692,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2930 113),Z7085,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z374,Z5042,(R Z7559 u118 118),Z374⟩,⟨(R u32 Z1430 32),Z6016,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2232,(R Z6820 u85 85),Z2232,Z2232⟩,⟨Z3109,(R Z7166 u118 118),Z3109,Z3109⟩⟩,⟨⟨Z678,Z5257,(R Z7645 u85 85),Z678⟩,⟨(R u96 Z1600 96),Z6258,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),(R Z6927 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7294,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z992,Z5551,(R Z7743 u118 118),Z992⟩,⟨(R u116 Z1856 116),(R Z6468 u85 85),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2612 113),Z6998,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3564,Z7375,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3877,Z7497,(R u5 (R u1 Z201 1) 5)⟩,⟨Z1307,Z5810,Z1307,Z1307⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6721,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2978,Z7103,Z2978,Z2978⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5068,Z7578,(R (R Z481 u2 2) u9 9)⟩,⟨Z1483,Z6070,Z1483,Z1483⟩,⟨(R u112 Z2269 112),Z6846,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3155,(R Z7192 u74 74),Z3155,Z3155⟩⟩,⟨⟨Z740,Z5298,(R Z7665 u85 85),Z740⟩,⟨(R u96 Z1643 96),Z6308,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),Z6944,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3394,(R Z7315 u118 118),Z3394,Z3394⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5582,Z7768,(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6534,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7020,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,⟨Z3644,Z7403,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z293,Z4778,Z7514,Z293⟩,⟨(R Z1358 u74 74),Z5855,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2159,Z6741,Z2159,Z2159⟩,⟨Z3018,Z7120,Z3018,Z3018⟩⟩,⟨⟨(R u67 Z558 67),Z5143,Z7598,(R u67 Z558 67)⟩,⟨(R Z1517 u85 85),Z6128,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2314,(R Z6884 u74 74),Z2314,Z2314⟩,⟨(R Z3210 u118 118),(R (R Z7227 u74 74) u85 85),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z774,Z5414,Z7689,Z774⟩,⟨Z1712,Z6388,Z1712,Z1712⟩,⟨(R u48 Z2466 48),Z6961,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3451,(R Z7332 u85 85),Z3451,Z3451⟩⟩,⟨⟨Z1148,Z5661,Z7800,Z1148⟩,⟨Z1977,(R Z6584 u118 118),Z1977,Z1977⟩,⟨Z2796,(R (R Z7048 u74 74) u118 118),Z2796,Z2796⟩,⟨Z3699,(R Z7425 u85 85),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z320,Z4916,Z7535,Z320⟩,⟨Z1401,Z5951,Z1401,Z1401⟩,⟨Z2203,Z6789,Z2203,Z2203⟩,⟨Z3049,Z7141,Z3049,Z3049⟩⟩,⟨⟨Z628,Z5197,(R Z7625 u118 118),Z628⟩,⟨(R u96 Z1557 96),(R Z6172 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2339,(R Z6903 u74 74),Z2339,Z2339⟩,⟨Z3255,(R (R Z7252 u74 74) u118 118),Z3255,Z3255⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5502,Z7709,(R (R Z931 u81 81) u114 114)⟩,⟨Z1808,Z6436,Z1808,Z1808⟩,⟨(R u112 Z2485 112),(R Z6980 u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3509,Z7353,Z3509,Z3509⟩⟩,⟨⟨(R Z1200 u85 85),Z5704,(R Z7847 u118 118),(R Z1200 u85 85)⟩,⟨Z2016,Z6624,Z2016,Z2016⟩,⟨Z2835,Z7067,Z2835,Z2835⟩,⟨Z3761,Z7444,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3823,Z7450,(R u67 (R u65 Z118 65) 67)⟩,⟨(R u32 Z1216 32),Z5721,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2021,Z6644,Z2021,Z2021⟩,⟨Z2840,Z7072,Z2840,Z2840⟩⟩,⟨⟨(R u67 Z343 67),Z4968,Z7542,(R u67 Z343 67)⟩,⟨Z1406,Z5968,Z1406,Z1406⟩,⟨Z2217,Z6798,Z2217,Z2217⟩,⟨(R Z3077 u52 52),(R Z7147 u118 118),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z647,Z5224,(R Z7633 u85 85),Z647⟩,⟨Z1572,(R Z6196 u74 74),Z1572,Z1572⟩,⟨Z2344,(R Z6910 u74 74),Z2344,Z2344⟩,⟨Z3260,(R Z7257 u74 74),Z3260,Z3260⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5524,(R Z7724 u118 118),(R (R Z957 u3 3) u17 17)⟩,⟨Z1822,Z6446,Z1822,Z1822⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6985,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3521,Z7359,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3861,(R Z7482 u118 118),(R u67 Z173 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5748,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),Z6704,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2939 113),Z7091,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z380,Z5057,Z7566,Z380⟩,⟨(R u96 Z1446 96),Z6030,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2239,(R Z6826 u85 85),Z2239,Z2239⟩,⟨(R (R Z3130 u53 53) u57 57),Z7172,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z695,Z5262,(R Z7651 u85 85),Z695⟩,⟨(R u96 Z1605 96),(R Z6276 u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2388 112),Z6932,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3331,(R Z7302 u118 118),Z3331,Z3331⟩⟩,⟨⟨(R u116 Z1019 116),Z5561,(R Z7749 u118 118),(R u116 Z1019 116)⟩,⟨(R u5 Z1875 5),(R Z6484 u85 85),(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R u113 Z2617 113),Z7005,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3613,Z7382,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3883,(R Z7502 u85 85),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1333,Z5827,Z1333,Z1333⟩,⟨(R (R Z2131 u73 73) u97 97),Z6727,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2988,(R Z7108 u85 85),Z2988,Z2988⟩⟩,⟨⟨Z522,Z5083,Z7584,Z522⟩,⟨Z1498,Z6094,Z1498,Z1498⟩,⟨(R u112 Z2280 112),(R Z6858 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3166,(R Z7205 u74 74),Z3166,Z3166⟩⟩,⟨⟨Z749,Z5305,(R Z7671 u85 85),Z749⟩,⟨(R u96 Z1648 96),Z6322,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),Z6949,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3418,(R Z7320 u85 85),Z3418,Z3418⟩⟩,⟨⟨Z1105,Z5603,Z7774,Z1105⟩,⟨Z1950,(R Z6550 u118 118),Z1950,Z1950⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7030 u118 118),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3654,Z7410,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4854,Z7522,(R Z299 u66 66)⟩,⟨Z1376,Z5862,Z1376,Z1376⟩,⟨Z2168,Z6747,Z2168,Z2168⟩,⟨Z3030,Z7128,Z3030,Z3030⟩⟩,⟨⟨Z590,Z5152,Z7604,Z590⟩,⟨(R u32 Z1523 32),Z6138,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2328,(R Z6889 u85 85),Z2328,Z2328⟩,⟨Z3226,(R (R (R Z7233 u74 74) u85 85) u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5448,Z7695,(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6402 u85 85),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2474 112),Z6968,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3460,(R (R Z7338 u85 85) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z1164,Z5681,(R Z7811 u118 118),Z1164⟩,⟨Z1993,Z6596,Z1993,Z1993⟩,⟨(R (R Z2813 u51 51) u53 53),Z7054,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3708,(R Z7431 u85 85),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3829,Z7458,(R u67 (R u65 Z128 65) 67)⟩,⟨(R u96 Z1229 96),Z5728,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2027,(R Z6674 u118 118),Z2027,Z2027⟩,⟨(R u116 Z2872 116),(R Z7077 u118 118),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R Z350 u69 69),Z4996,(R Z7547 u118 118),(R Z350 u69 69)⟩,⟨Z1410,Z5988,Z1410,Z1410⟩,⟨Z2225,Z6808,Z2225,Z2225⟩,⟨(R u116 Z3086 116),Z7154,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5236,(R (R Z7638 u85 85) u118 118),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1576 32),(R Z6224 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2352 48),Z6919,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7267 u74 74) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z967,Z5534,Z7734,Z967⟩,⟨Z1845,(R Z6454 u85 85),Z1845,Z1845⟩,⟨(R u50 (R u49 Z2530 49) 50),Z6990,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3533,(R Z7365 u118 118),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z185,Z3866,(R Z7489 u85 85),Z185⟩,⟨Z1287,Z5760,Z1287,Z1287⟩,⟨(R u112 Z2071 112),Z6713,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2958,(R Z7095 u85 85),Z2958,Z2958⟩⟩,⟨⟨Z403,Z5061,(R Z7570 u85 85),Z403⟩,⟨(R u96 Z1456 96),Z6042,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2249 48),(R Z6834 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3139,(R Z7181 u74 74),Z3139,Z3139⟩⟩,⟨⟨(R Z723 u74 74),Z5266,(R Z7656 u85 85),(R Z723 u74 74)⟩,⟨Z1624,Z6286,Z1624,Z1624⟩,⟨(R u48 Z2403 48),Z6936,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,Z7307,Z3339,Z3339⟩⟩,⟨⟨(R u116 Z1030 116),Z5573,(R Z7760 u118 118),(R u116 Z1030 116)⟩,⟨Z1900,Z6502,Z1900,Z1900⟩,⟨(R u116 Z2671 116),Z7009,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3617,Z7392,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z261,Z4745,(R (R Z7507 u85 85) u118 118),Z261⟩,⟨Z1342,Z5833,Z1342,Z1342⟩,⟨Z2136,Z6734,Z2136,Z2136⟩,⟨(R Z2996 u114 114),(R (R Z7113 u85 85) u118 118),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5122,Z7590,(R (R Z538 u3 3) u9 9)⟩,⟨Z1505,Z6110,Z1505,Z1505⟩,⟨Z2295,Z6865,Z2295,Z2295⟩,⟨Z3181,(R Z7212 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z764,Z5332,(R (R Z7680 u85 85) u118 118),Z764⟩,⟨(R u96 Z1652 96),Z6340,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),(R Z6954 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3428,Z7324,Z3428,Z3428⟩⟩,⟨⟨Z1133,Z5648,(R Z7787 u118 118),Z1133⟩,⟨Z1957,Z6558,Z1957,Z1957⟩,⟨Z2749,(R Z7039 u74 74),Z2749,Z2749⟩,⟨Z3663,Z7415,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u5 Z304 5),Z4889,Z7527,(R u5 Z304 5)⟩,⟨Z1388,Z5870,Z1388,Z1388⟩,⟨Z2183,Z6772,Z2183,Z2183⟩,⟨Z3037,Z7133,Z3037,Z3037⟩⟩,⟨⟨(R Z614 u74 74),Z5178,Z7610,(R Z614 u74 74)⟩,⟨(R u32 Z1534 32),(R Z6152 u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2332,Z6893,Z2332,Z2332⟩,⟨Z3235,(R (R Z7237 u74 74) u85 85),Z3235,Z3235⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5462,(R Z7700 u118 118),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,Z6411,Z1765,Z1765⟩,⟨(R u112 Z2478 112),(R Z6972 u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3488,(R Z7342 u85 85),Z3488,Z3488⟩⟩,⟨⟨Z1192,Z5692,(R Z7823 u118 118),Z1192⟩,⟨Z2004,Z6604,Z2004,Z2004⟩,⟨Z2821,Z7058,Z2821,Z2821⟩,⟨Z3719,Z7435,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3852,Z7464,Z141⟩,⟨(R u96 Z1241 96),Z5738,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),(R Z6684 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2924 113),Z7082,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z359,Z5028,Z7551,Z359⟩,⟨(R u32 Z1420 32),Z5998,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2229,Z6815,Z2229,Z2229⟩,⟨Z3101,(R Z7163 u118 118),Z3101,Z3101⟩⟩,⟨⟨Z671,Z5252,(R Z7642 u85 85),Z671⟩,⟨(R u32 Z1581 32),(R Z6248 u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),Z6923,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7284 u74 74) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z984 u81 81),Z5539,Z7739,(R Z984 u81 81)⟩,⟨(R u116 Z1850 116),(R Z6462 u85 85),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6994,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3559,Z7370,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3874,Z7493,(R u5 (R u1 Z195 1) 5)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5806,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2083,Z6718,Z2083,Z2083⟩,⟨(R u50 Z2964 50),Z7099,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z472,Z5065,(R Z7575 u85 85),Z472⟩,⟨Z1477,(R Z6054 u85 85),Z1477,Z1477⟩,⟨(R u48 Z2259 48),(R Z6843 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3152,(R Z7187 u74 74),Z3152,Z3152⟩⟩,⟨⟨Z737,Z5284,(R Z7660 u85 85),Z737⟩,⟨(R u32 Z1633 32),Z6300,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2408 48),(R Z6941 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3357,Z7311,Z3357,Z3357⟩⟩,⟨⟨(R u5 Z1045 5),Z5579,Z7764,(R u5 Z1045 5)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6524,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7017 u118 118),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,⟨Z3632,Z7400,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z287,Z4763,(R Z7511 u85 85),Z287⟩,⟨Z1355,Z5848,Z1355,Z1355⟩,⟨Z2145,Z6738,Z2145,Z2145⟩,⟨Z3005,(R Z7117 u85 85),Z3005,Z3005⟩⟩,⟨⟨(R u67 Z555 67),Z5137,Z7595,(R u67 Z555 67)⟩,⟨(R Z1514 u85 85),Z6120,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2310,(R Z6875 u118 118),Z2310,Z2310⟩,⟨(R Z3205 u118 118),(R Z7220 u74 74),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z771,Z5362,(R Z7686 u85 85),Z771⟩,⟨(R u96 Z1656 96),Z6364,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2457 48),Z6958,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3436,Z7329,Z3436,Z3436⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5657,Z7791,(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1971 u118 118),Z6568,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2754,(R Z7043 u74 74),Z2754,Z2754⟩,⟨Z3677,Z7421,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u5 Z314 5),Z4909,Z7531,(R u5 Z314 5)⟩,⟨Z1397,(R Z5887 u74 74),Z1397,Z1397⟩,⟨(R Z2187 u74 74),Z6783,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3046,Z7137,Z3046,Z3046⟩⟩,⟨⟨(R u5 Z620 5),Z5186,Z7617,(R u5 Z620 5)⟩,⟨(R u96 Z1548 96),Z6164,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2336,Z6898,Z2336,Z2336⟩,⟨Z3252,(R Z7246 u74 74),Z3252,Z3252⟩⟩,⟨⟨(R u50 Z901 50),Z5487,Z7704,(R u50 Z901 50)⟩,⟨Z1796,Z6420,Z1796,Z1796⟩,⟨(R u112 Z2482 112),(R (R Z6977 u85 85) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3503,Z7346,Z3503,Z3503⟩⟩,⟨⟨(R Z1197 u85 85),Z5697,(R Z7843 u118 118),(R Z1197 u85 85)⟩,⟨Z2013,Z6618,Z2013,Z2013⟩,⟨Z2830,(R Z7063 u118 118),Z2830,Z2830⟩,⟨Z3758,Z7440,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3857,(R Z7469 u118 118),Z161⟩,⟨(R u96 Z1247 96),Z5744,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z6696,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2933 113),Z7086,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z375,Z5043,(R Z7560 u118 118),Z375⟩,⟨(R u32 Z1431 32),Z6018,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2234,(R Z6821 u85 85),Z2234,Z2234⟩,⟨Z3115,Z7167,Z3115,Z3115⟩⟩,⟨⟨Z679,Z5258,(R (R Z7647 u85 85) u118 118),Z679⟩,⟨(R u96 Z1601 96),Z6260,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),Z6928,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3318,(R Z7295 u85 85),Z3318,Z3318⟩⟩,⟨⟨(R Z1014 u52 52),Z5557,Z7744,(R Z1014 u52 52)⟩,⟨(R u116 Z1858 116),(R (R Z6474 u85 85) u118 118),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2613 113),Z6999,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3566,(R Z7378 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3878,Z7498,(R u5 (R u1 Z205 1) 5)⟩,⟨Z1313,Z5813,Z1313,Z1313⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6722,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2979,Z7104,Z2979,Z2979⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5069,Z7579,(R (R Z483 u2 2) u9 9)⟩,⟨Z1484,Z6074,Z1484,Z1484⟩,⟨(R u112 Z2273 112),Z6847,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3156,(R Z7194 u74 74),Z3156,Z3156⟩⟩,⟨⟨Z741,Z5299,(R Z7666 u85 85),Z741⟩,⟨(R u96 Z1644 96),Z6310,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),Z6945,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3395,Z7316,Z3395,Z3395⟩⟩,⟨⟨Z1095,Z5583,Z7769,Z1095⟩,⟨Z1924,Z6538,Z1924,Z1924⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7021,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3645,Z7404,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4779,Z7515,(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1359 u74 74),Z5856,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2162,(R Z6743 u118 118),Z2162,Z2162⟩,⟨(R (R Z3023 u51 51) u57 57),Z7121,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z561 u73 73),Z5144,(R Z7600 u118 118),(R Z561 u73 73)⟩,⟨(R Z1518 u85 85),Z6130,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2315,Z6885,Z2315,Z2315⟩,⟨Z3211,(R (R Z7228 u74 74) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z775,Z5417,Z7690,Z775⟩,⟨Z1723,Z6392,Z1723,Z1723⟩,⟨(R u48 Z2467 48),Z6962,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3452,(R Z7333 u85 85),Z3452,Z3452⟩⟩,⟨⟨Z1149,Z5662,Z7801,Z1149⟩,⟨Z1978,Z6588,Z1978,Z1978⟩,⟨Z2797,(R Z7049 u74 74),Z2797,Z2797⟩,⟨Z3701,(R Z7426 u85 85),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4926,Z7537,(R u67 Z331 67)⟩,⟨Z1402,Z5956,Z1402,Z1402⟩,⟨Z2204,Z6791,Z2204,Z2204⟩,⟨Z3050,Z7142,Z3050,Z3050⟩⟩,⟨⟨(R u5 Z632 5),Z5203,(R Z7626 u118 118),(R u5 Z632 5)⟩,⟨(R u96 Z1558 96),(R Z6176 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2340,(R Z6904 u74 74),Z2340,Z2340⟩,⟨Z3256,(R Z7253 u74 74),Z3256,Z3256⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5505,Z7710,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u67 Z1809 67),Z6438,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2487 112),(R Z6981 u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3510,Z7354,Z3510,Z3510⟩⟩,⟨⟨(R u32 Z1206 32),Z5705,(R Z7848 u118 118),(R u32 Z1206 32)⟩,⟨Z2017,Z6628,Z2017,Z2017⟩,⟨Z2836,Z7068,Z2836,Z2836⟩,⟨Z3762,Z7445,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35580 ok35580)
